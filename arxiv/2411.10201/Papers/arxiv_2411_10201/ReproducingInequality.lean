module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_10201.LeftInverseKernel
public import Papers.arxiv_2411_10201.LegendreMinimization
public import Papers.arxiv_2411_10201.SobolevSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reproducing Kernel Identities and the Sharp Higher-Order Sobolev Inequality

This module establishes the left-inverse reproducing formulas for the integral kernels $b_k(x, y)$
and $B_k(x, y)$ on the zero-boundary Sobolev space $W^{k,2}_0(-1, 1)$ and proves the Fubini,
Cauchy–Schwarz, and monic Legendre minimization chain yielding the sharp embedding inequality of
Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, and Eskil Rydhe, *A sharp higher order Sobolev
embedding* (`arXiv:2411.10201v1`). All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10201.integrable_bKernel_sub_poly_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.integral_bKernel_sub_poly_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.intervalIntegral_bKernel_sub_poly_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.integral_bKernel_sub_poly_mul_iteratedDeriv`,
  `Papers.arxiv_2411_10201.intervalIntegral_bKernel_sub_poly_mul_iteratedDeriv`:
  reproducing formulas for $b_k(x, y) - Q(y)$ when $\deg Q < k$.
* `Papers.arxiv_2411_10201.integrable_BKernel_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.integral_BKernel_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.intervalIntegral_BKernel_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.integral_BKernel_mul_iteratedDeriv`,
  `Papers.arxiv_2411_10201.intervalIntegral_BKernel_mul_iteratedDeriv`:
  reproducing formulas for the Lagrange-corrected kernel $B_k(x, y)$.
* `Papers.arxiv_2411_10201.integral_abs_sobolevRep_le_integral_integral_abs`,
  `Papers.arxiv_2411_10201.integral_integral_abs_BKernel_mul_weakDerivFun`,
  `Papers.arxiv_2411_10201.integral_abs_weakDerivFun_mul_abs_nodal_le`,
  `Papers.arxiv_2411_10201.integral_abs_sobolevRep_le_nodal_l2`,
  `Papers.arxiv_2411_10201.integral_abs_sobolevRep_le_of_monic`:
  triangle-inequality, Fubini-swap, Cauchy–Schwarz, nodal $L^2$, and monic-polynomial bounds.
* `Papers.arxiv_2411_10201.integral_abs_sobolevRep_le_sharpSobolevConst`,
  `Papers.arxiv_2411_10201.sharp_sobolev_ineq_wkp0_succ`,
  `Papers.arxiv_2411_10201.sharp_sobolev_ineq`:
  the sharp higher-order Sobolev embedding inequality
  $W^{k,2}_0(-1, 1) \hookrightarrow L^1(-1, 1)$.

## Source correspondence

* Section 1 (`main.tex` lines 91–95): the main sharp inequality (`\label{sob_ineq}`).
* Section 2.1 (`main.tex` lines 186–211, 249, 265): Proposition 1(iii) (`\label{repr}`) and
  Proposition 2(ii) (`\label{repr_prop}`).
* Section 2.2 (`main.tex` lines 344–393): Fubini reduction, Cauchy–Schwarz bound, nodal polynomial
  identification, and monic Legendre minimization proof of (`\label{sob_ineq}`).
-/

public section

namespace Papers.arxiv_2411_10201

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Topology

/-! ### 1. Reproducing Formula for `bKernel` -/

private lemma measurable_bKernel_succ_uncurry (m : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ bKernel (m + 1) p.1 p.2 := by
  have hpoly : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ m / (m.factorial : ℝ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 - p.2) ^ m / (m.factorial : ℝ)).measurable
  have hind1 : Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 ∧ p.1 < 0 then (1 : ℝ) else 0 := by
    have heq : (fun p : ℝ × ℝ ↦ if p.2 < p.1 ∧ p.1 < 0 then (1 : ℝ) else 0) =
        Set.indicator ({p : ℝ × ℝ | p.2 < p.1} ∩ {p : ℝ × ℝ | p.1 < 0}) (fun _ ↦ 1) := by
      ext p; simp [Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator
      ((isOpen_lt continuous_snd continuous_fst).measurableSet.inter
        (isOpen_lt continuous_fst continuous_const).measurableSet)
  have hind2 : Measurable fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ p.1 < p.2 then (1 : ℝ) else 0 := by
    have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ p.1 < p.2 then (1 : ℝ) else 0) =
        Set.indicator ({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 < p.2}) (fun _ ↦ 1) := by
      ext p; simp [Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator
      ((isClosed_le continuous_const continuous_fst).measurableSet.inter
        (isOpen_lt continuous_fst continuous_snd).measurableSet)
  have hfun : (fun p : ℝ × ℝ ↦ bKernel (m + 1) p.1 p.2) = fun p ↦
      ((p.1 - p.2) ^ m / (m.factorial : ℝ)) *
        ((if p.2 < p.1 ∧ p.1 < 0 then (1 : ℝ) else 0) -
          (if 0 ≤ p.1 ∧ p.1 < p.2 then (1 : ℝ) else 0)) := by
    ext p; simp [bKernel_apply]
  rw [hfun]
  exact hpoly.mul (hind1.sub hind2)

private lemma measurable_bKernel_succ_snd (m : ℕ) (x : ℝ) :
    Measurable fun y : ℝ ↦ bKernel (m + 1) x y :=
  (measurable_bKernel_succ_uncurry m).comp (measurable_const.prodMk measurable_id)

private lemma abs_bKernel_succ_le (m : ℕ) (x y : ℝ) :
    |bKernel (m + 1) x y| ≤ (|x| + |y|) ^ m := by
  rw [bKernel_apply, Nat.add_sub_cancel, abs_mul, abs_div, abs_pow]
  have h1 : |(if y < x ∧ x < 0 then (1 : ℝ) else 0) -
      (if 0 ≤ x ∧ x < y then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hfac : (1 : ℝ) ≤ |(m.factorial : ℝ)| :=
    (Nat.one_le_cast.mpr (Nat.factorial_pos _)).trans (le_abs_self _)
  have hxy : |x - y| ≤ |x| + |y| := by
    simpa [sub_eq_add_neg] using abs_add_le x (-y)
  calc (|x - y| ^ m / |(m.factorial : ℝ)|) *
        |(if y < x ∧ x < 0 then (1 : ℝ) else 0) -
          (if 0 ≤ x ∧ x < y then (1 : ℝ) else 0)|
      ≤ (|x - y| ^ m / 1) * 1 := by gcongr
    _ = |x - y| ^ m := by ring
    _ ≤ (|x| + |y|) ^ m := pow_le_pow_left₀ (abs_nonneg _) hxy _

private lemma integrable_bKernel_mul_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 1 ≤ k) (u : Wkp0UnitInterval p k) (x : ℝ) :
    Integrable (fun y ↦ bKernel k x y * weakDerivFun k u y) volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ((integrable_weakDerivFun u).norm.const_mul ((|x| + 1) ^ m)).mono'
    ((measurable_bKernel_succ_snd m x).aestronglyMeasurable.mul
      (integrable_weakDerivFun u).aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
  · rw [norm_mul, Real.norm_eq_abs (bKernel (m + 1) x y)]
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hb : |bKernel (m + 1) x y| ≤ (|x| + 1) ^ m :=
      (abs_bKernel_succ_le m x y).trans
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hy_abs |x|) _)
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · rw [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hy]; simp

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous (fun y : ℝ ↦ p.eval y) :=
  continuous_iff_continuousAt.mpr fun y ↦ (p.hasDerivAt y).continuousAt

private lemma integrable_poly_mul_weakDerivFun {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Q : Polynomial ℝ) (u : Wkp0UnitInterval p k) :
    Integrable (fun y ↦ Q.eval y * weakDerivFun k u y) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) (continuous_poly_eval Q).continuousOn
  refine ((integrable_weakDerivFun u).norm.const_mul (max M 0)).mono'
    ((continuous_poly_eval Q).aestronglyMeasurable.mul
      (integrable_weakDerivFun u).aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM y (Set.Ioo_subset_Icc_self hy)).trans (le_max_left M 0)) (norm_nonneg _)
  · rw [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hy]; simp

/-- For $k \ge 1$, any polynomial $Q \in \mathbb{R}[X]$, any $u \in W^{k,2}_0(-1, 1)$, and any
$x \in \mathbb{R}$, the product $(b_k(x, y) - Q(y)) u^{(k)}(y)$ is Lebesgue-integrable over
$\mathbb{R}$. -/
theorem integrable_bKernel_sub_poly_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) (Q : Polynomial ℝ)
    (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    MeasureTheory.Integrable (fun y ↦ (bKernel k x y - Q.eval y) * weakDerivFun k u y)
      MeasureTheory.volume := by
  have hsub : (fun y ↦ (bKernel k x y - Q.eval y) * weakDerivFun k u y) =
      fun y ↦ bKernel k x y * weakDerivFun k u y - Q.eval y * weakDerivFun k u y := by
    ext y; exact sub_mul _ _ _
  rw [hsub]
  exact (integrable_bKernel_mul_weakDerivFun hk u x).sub (integrable_poly_mul_weakDerivFun Q u)

private lemma intervalIntegral_mul_weakDerivFun_eq_integral {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : ℝ → ℝ) (u : Wkp0UnitInterval p k) :
    (∫ y in (-1 : ℝ)..1, g y * weakDerivFun k u y) = ∫ y : ℝ, g y * weakDerivFun k u y := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  congr 1; ext y
  by_cases hy : y ∈ Set.Ioo (-1 : ℝ) 1
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy, weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hy, mul_zero]

private lemma hasDerivAt_taylorKernel_succ (x : ℝ) (r : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x - t) ^ (r + 1) / ((r + 1).factorial : ℝ))
      (-((x - y) ^ r / (r.factorial : ℝ))) y := by
  have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  refine (((((hasDerivAt_const y x).fun_sub (hasDerivAt_id y)).pow (r + 1)).div_const
    ((r + 1).factorial : ℝ))).congr_deriv ?_
  simp only [Nat.add_sub_cancel, zero_sub, id_eq, hfac]
  push_cast
  field_simp

private lemma deriv_taylorKernel_succ (x : ℝ) (r : ℕ) (y : ℝ) :
    deriv (fun t : ℝ ↦ (x - t) ^ (r + 1) / ((r + 1).factorial : ℝ)) y =
      -((x - y) ^ r / (r.factorial : ℝ)) :=
  (hasDerivAt_taylorKernel_succ x r y).deriv

private lemma absolutelyContinuousOnInterval_taylorKernel (x : ℝ) (r : ℕ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ (x - y) ^ r / (r.factorial : ℝ)) a b := by
  rcases r with _ | r
  · have hconst : (fun y : ℝ ↦ (x - y) ^ 0 / (Nat.factorial 0 : ℝ)) = fun _ ↦ 1 := by
      ext y; simp
    rw [hconst]
    exact continuousOn_const.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) intervalIntegrable_const
  · exact (by fun_prop : Continuous fun y : ℝ ↦
      (x - y) ^ (r + 1) / ((r + 1).factorial : ℝ)).continuousOn
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable Set.countable_empty
      (fun t _ ↦ hasDerivAt_taylorKernel_succ x r t)
      ((by fun_prop : Continuous fun y : ℝ ↦
        -((x - y) ^ r / (r.factorial : ℝ))).intervalIntegrable a b)

private lemma integral_taylorKernel_mul_iteratedDeriv_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp0UnitInterval p k) {a x : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hbdry : ∀ j < k, iteratedDeriv j (sobolevRep k u) a = 0) :
    ∀ {r : ℕ}, r < k →
      (∫ y in a..x,
          ((x - y) ^ r / (r.factorial : ℝ)) *
            iteratedDeriv (r + 1) (sobolevRep k u) y) = sobolevRep k u x
  | 0, hr => by
      have huIcc : Set.uIcc a x ⊆ Set.uIcc (-1 : ℝ) 1 := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ⟨(le_min ha.1 hx.1).trans ht.1, ht.2.trans (max_le ha.2 hx.2)⟩
      have hac : AbsolutelyContinuousOnInterval (sobolevRep k u) a x := by
        simpa [iteratedDeriv_zero] using
          (absolutelyContinuousOnInterval_iteratedDeriv_sobolevRep hr u).mono huIcc
      have hfun : (fun y : ℝ ↦
          ((x - y) ^ 0 / (Nat.factorial 0 : ℝ)) * iteratedDeriv 1 (sobolevRep k u) y) =
          deriv (sobolevRep k u) := by
        ext y; simp [iteratedDeriv_one]
      have ha0 : sobolevRep k u a = 0 := by simpa [iteratedDeriv_zero] using hbdry 0 hr
      rw [hfun, hac.integral_deriv_eq_sub, ha0, sub_zero]
  | r + 1, hr => by
      have huIcc : Set.uIcc a x ⊆ Set.uIcc (-1 : ℝ) 1 := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ⟨(le_min ha.1 hx.1).trans ht.1, ht.2.trans (max_le ha.2 hx.2)⟩
      let P : ℝ → ℝ := fun y ↦ (x - y) ^ (r + 1) / ((r + 1).factorial : ℝ)
      let V : ℝ → ℝ := iteratedDeriv (r + 1) (sobolevRep k u)
      have hP_ac : AbsolutelyContinuousOnInterval P a x :=
        absolutelyContinuousOnInterval_taylorKernel x (r + 1) a x
      have hV_ac : AbsolutelyContinuousOnInterval V a x :=
        (absolutelyContinuousOnInterval_iteratedDeriv_sobolevRep hr u).mono huIcc
      have hfun : (fun y : ℝ ↦ P y * iteratedDeriv (r + 2) (sobolevRep k u) y) =
          fun y ↦ P y * deriv V y := by
        ext y; rw [iteratedDeriv_succ]
      have hPx : P x = 0 := by simp [P, zero_pow (Nat.succ_ne_zero r)]
      have hVa : V a = 0 := hbdry (r + 1) hr
      have hdP : (fun y : ℝ ↦ deriv P y * V y) =
          fun y ↦ -(((x - y) ^ r / (r.factorial : ℝ)) * V y) := by
        ext y; rw [deriv_taylorKernel_succ, neg_mul]
      change (∫ y in a..x, P y * iteratedDeriv (r + 2) (sobolevRep k u) y) = sobolevRep k u x
      rw [hfun, hP_ac.integral_mul_deriv_eq_deriv_mul hV_ac, hPx, hVa, zero_mul, mul_zero,
        sub_self, zero_sub, hdP, intervalIntegral.integral_neg, neg_neg]
      exact integral_taylorKernel_mul_iteratedDeriv_sobolevRep u ha hx hbdry (by omega : r < k)

private lemma integral_bKernel_mul_weakDerivFun_eq_sobolevRep {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 1 ≤ k) (u : Wkp0UnitInterval p k) (x : ℝ) :
    (∫ y : ℝ, bKernel k x y * weakDerivFun k u y) = sobolevRep k u x := by
  by_cases hxIoo : x ∈ Set.Ioo (-1 : ℝ) 1
  · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hxIoo
    have hne_x : ∀ᵐ y : ℝ ∂volume, y ≠ x := by rw [ae_iff]; simp
    have htop_ae := iteratedDeriv_top_sobolevRep_ae_eq hk u
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hae : (fun y : ℝ ↦ bKernel k x y * weakDerivFun k u y) =ᵐ[volume]
          Set.indicator (Set.Ioc (-1 : ℝ) x) (fun y ↦
            ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * weakDerivFun k u y) := by
        filter_upwards [hne_x] with y hyx
        by_cases hyIoc : y ∈ Set.Ioc (-1 : ℝ) x
        · have hylt : y < x := lt_of_le_of_ne hyIoc.2 hyx
          have h1 : y < x ∧ x < 0 := ⟨hylt, hx0⟩
          have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ not_lt_of_ge h.1 hx0
          rw [Set.indicator_of_mem hyIoc, bKernel_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_zero, mul_one]
        · rw [Set.indicator_of_notMem hyIoc]
          by_cases hy_gt : -1 < y
          · have hnot_le : ¬ y ≤ x := fun hle ↦ hyIoc ⟨hy_gt, hle⟩
            have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ hnot_le h.1.le
            have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ not_lt_of_ge h.1 hx0
            rw [bKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self, mul_zero, zero_mul]
          · have hnotIoo : y ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hy_gt h.1
            rw [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hnotIoo, mul_zero]
      have hae2 : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (-1 : ℝ) x →
          ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * weakDerivFun k u y =
            ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              iteratedDeriv k (sobolevRep k u) y := by
        filter_upwards [htop_ae] with y hy _
        rw [hy]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxIoo.1.le,
        intervalIntegral.integral_congr_ae hae2]
      have hrec := integral_taylorKernel_mul_iteratedDeriv_sobolevRep u
        (Set.left_mem_Icc.mpr (by norm_num)) hxIcc
        (fun j hj ↦ iteratedDeriv_sobolevRep_neg_one hj u) (by omega : k - 1 < k)
      rwa [Nat.sub_add_cancel hk] at hrec
    · have hae : (fun y : ℝ ↦ bKernel k x y * weakDerivFun k u y) =ᵐ[volume]
          Set.indicator (Set.Ioc x 1) (fun y ↦
            -(((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * weakDerivFun k u y)) := by
        filter_upwards [hne_x] with y hyx
        by_cases hyIoc : y ∈ Set.Ioc x 1
        · rcases eq_or_lt_of_le hyIoc.2 with rfl | hy1
          · have hnot1 : (1 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1 := by simp
            rw [Set.indicator_of_mem hyIoc, weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hnot1,
              mul_zero, mul_zero, neg_zero]
          · have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ not_lt_of_ge hx0 h.2
            have h2 : 0 ≤ x ∧ x < y := ⟨hx0, hyIoc.1⟩
            rw [Set.indicator_of_mem hyIoc, bKernel_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            ring
        · rw [Set.indicator_of_notMem hyIoc]
          by_cases hxy : x < y
          · have hgt1 : 1 < y := not_le.mp fun hle ↦ hyIoc ⟨hxy, hle⟩
            have hnotIoo : y ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2.le hgt1
            rw [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hnotIoo, mul_zero]
          · have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ not_lt_of_ge hx0 h.2
            have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ hxy h.2
            rw [bKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self, mul_zero, zero_mul]
      have hae2 : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (1 : ℝ) x →
          ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) * weakDerivFun k u y =
            ((x - y) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              iteratedDeriv k (sobolevRep k u) y := by
        filter_upwards [htop_ae] with y hy _
        rw [hy]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxIoo.2.le, intervalIntegral.integral_neg,
        ← intervalIntegral.integral_symm, intervalIntegral.integral_congr_ae hae2]
      have hrec := integral_taylorKernel_mul_iteratedDeriv_sobolevRep u
        (Set.right_mem_Icc.mpr (by norm_num)) hxIcc
        (fun j hj ↦ iteratedDeriv_sobolevRep_one hj u) (by omega : k - 1 < k)
      rwa [Nat.sub_add_cancel hk] at hrec
  · rw [sobolevRep_eq_zero_of_notMem_Ioo hk hxIoo]
    have hzero : ∀ y : ℝ, bKernel k x y * weakDerivFun k u y = 0 := by
      intro y
      by_cases hyIoo : y ∈ Set.Ioo (-1 : ℝ) 1
      · have hx_out : x ≤ -1 ∨ 1 ≤ x := by
          by_contra hnot
          push Not at hnot
          exact hxIoo hnot
        rcases hx_out with hle | hge
        · have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ by linarith [hyIoo.1, h.1]
          have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ by linarith [h.1]
          rw [bKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self, mul_zero, zero_mul]
        · have h1 : ¬ (y < x ∧ x < 0) := fun h ↦ by linarith [h.2]
          have h2 : ¬ (0 ≤ x ∧ x < y) := fun h ↦ by linarith [hyIoo.2, h.2]
          rw [bKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self, mul_zero, zero_mul]
      · rw [weakDerivFun_eq_zero_of_notMem_Ioo (u := u) hyIoo, mul_zero]
    simp_rw [hzero]
    simp

/-- Reproducing identity for $b_k(x, y) - Q(y)$ on $W^{k,2}_0(-1, 1)$ over $\mathbb{R}$ when
$\deg Q < k$. -/
theorem integral_bKernel_sub_poly_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) {Q : Polynomial ℝ}
    (hQ : Q.degree < (k : WithBot ℕ)) (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    (∫ y : ℝ, (bKernel k x y - Q.eval y) * weakDerivFun k u y) = sobolevRep k u x := by
  have hsub : (fun y : ℝ ↦ (bKernel k x y - Q.eval y) * weakDerivFun k u y) =
      fun y ↦ bKernel k x y * weakDerivFun k u y - Q.eval y * weakDerivFun k u y := by
    ext y; exact sub_mul _ _ _
  rw [hsub, integral_sub (integrable_bKernel_mul_weakDerivFun hk u x)
    (integrable_poly_mul_weakDerivFun Q u),
    integral_poly_mul_weakDerivFun_eq_zero hQ u, sub_zero,
    integral_bKernel_mul_weakDerivFun_eq_sobolevRep hk u x]

/-- Interval-integral reproducing identity for $b_k(x, y) - Q(y)$ on $W^{k,2}_0(-1, 1)$ when
$\deg Q < k$. -/
theorem intervalIntegral_bKernel_sub_poly_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k)
    {Q : Polynomial ℝ} (hQ : Q.degree < (k : WithBot ℕ)) (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    (∫ y in (-1 : ℝ)..1, (bKernel k x y - Q.eval y) * weakDerivFun k u y) =
      sobolevRep k u x := by
  rw [intervalIntegral_mul_weakDerivFun_eq_integral (fun y ↦ bKernel k x y - Q.eval y) u,
    integral_bKernel_sub_poly_mul_weakDerivFun hk hQ u x]

/-- Pointwise function-space reproducing identity on $\mathbb{R}$ for $b_k(x, y) - Q(y)$ and any
$f$ satisfying `MemWkp0UnitInterval k 2 f` when $\deg Q < k$. -/
theorem integral_bKernel_sub_poly_mul_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) {Q : Polynomial ℝ} (hQ : Q.degree < (k : WithBot ℕ))
    (x : ℝ) :
    (∫ y : ℝ, (bKernel k x y - Q.eval y) * iteratedDeriv k f y) = f x := by
  obtain ⟨u, rfl⟩ := (memWkp0UnitInterval_iff_exists_wkp0 hk (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).mp
    hf
  have hae : (fun y : ℝ ↦
      (bKernel k x y - Q.eval y) * iteratedDeriv k (sobolevRep k u) y) =ᵐ[volume]
      fun y ↦ (bKernel k x y - Q.eval y) * weakDerivFun k u y := by
    filter_upwards [iteratedDeriv_top_sobolevRep_ae_eq hk u] with y hy
    rw [hy]
  rw [integral_congr_ae hae, integral_bKernel_sub_poly_mul_weakDerivFun hk hQ u x]

/-- Interval-integral reproducing identity on $(-1, 1)$ for $b_k(x, y) - Q(y)$ and any $f$
satisfying `MemWkp0UnitInterval k 2 f` when $\deg Q < k$. -/
theorem intervalIntegral_bKernel_sub_poly_mul_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) {Q : Polynomial ℝ} (hQ : Q.degree < (k : WithBot ℕ))
    (x : ℝ) :
    (∫ y in (-1 : ℝ)..1, (bKernel k x y - Q.eval y) * iteratedDeriv k f y) = f x := by
  obtain ⟨u, rfl⟩ := (memWkp0UnitInterval_iff_exists_wkp0 hk (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).mp
    hf
  have hae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 →
      (bKernel k x y - Q.eval y) * iteratedDeriv k (sobolevRep k u) y =
        (bKernel k x y - Q.eval y) * weakDerivFun k u y := by
    filter_upwards [iteratedDeriv_top_sobolevRep_ae_eq hk u] with y hy _
    rw [hy]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral_bKernel_sub_poly_mul_weakDerivFun hk hQ u x]

/-! ### 2. Reproducing Formula for `BKernel` -/

/-- For $k \ge 1$, any nodes `yNodes : Fin k → ℝ`, any $u \in W^{k,2}_0(-1, 1)$, and any
$x \in \mathbb{R}$, the product $B_k(x, y) u^{(k)}(y)$ is Lebesgue-integrable over
$\mathbb{R}$. -/
theorem integrable_BKernel_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) (yNodes : Fin k → ℝ)
    (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    MeasureTheory.Integrable (fun y ↦ BKernel yNodes x y * weakDerivFun k u y)
      MeasureTheory.volume := by
  have heq : (fun y ↦ BKernel yNodes x y * weakDerivFun k u y) =
      fun y ↦ (bKernel k x y - (BKernelPoly yNodes x).eval y) * weakDerivFun k u y := by
    ext y; rw [BKernel_eq_bKernel_sub_eval]
  rw [heq]
  exact integrable_bKernel_sub_poly_mul_weakDerivFun hk (BKernelPoly yNodes x) u x

/-- Reproducing identity $\int_{\mathbb{R}} B_k(x, y) u^{(k)}(y)\,dy = u(x)$ for strictly
increasing nodes `yNodes : Fin k → ℝ` and $u \in W^{k,2}_0(-1, 1)$. -/
theorem integral_BKernel_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    (∫ y : ℝ, BKernel yNodes x y * weakDerivFun k u y) = sobolevRep k u x := by
  have heq : (fun y ↦ BKernel yNodes x y * weakDerivFun k u y) =
      fun y ↦ (bKernel k x y - (BKernelPoly yNodes x).eval y) * weakDerivFun k u y := by
    ext y; rw [BKernel_eq_bKernel_sub_eval]
  rw [heq]
  exact integral_bKernel_sub_poly_mul_weakDerivFun hk (degree_BKernelPoly_lt hy x) u x

/-- Interval-integral reproducing identity $\int_{-1}^1 B_k(x, y) u^{(k)}(y)\,dy = u(x)$ for
strictly increasing nodes `yNodes : Fin k → ℝ` and $u \in W^{k,2}_0(-1, 1)$. -/
theorem intervalIntegral_BKernel_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    (∫ y in (-1 : ℝ)..1, BKernel yNodes x y * weakDerivFun k u y) = sobolevRep k u x := by
  rw [intervalIntegral_mul_weakDerivFun_eq_integral (BKernel yNodes x) u,
    integral_BKernel_mul_weakDerivFun hk hy u x]

/-- Pointwise function-space reproducing identity
$\int_{\mathbb{R}} B_k(x, y) f^{(k)}(y)\,dy = f(x)$ for strictly increasing nodes and
`MemWkp0UnitInterval k 2 f`. -/
theorem integral_BKernel_mul_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) {f : ℝ → ℝ} (hf : MemWkp0UnitInterval k 2 f) (x : ℝ) :
    (∫ y : ℝ, BKernel yNodes x y * iteratedDeriv k f y) = f x := by
  have heq : (fun y ↦ BKernel yNodes x y * iteratedDeriv k f y) =
      fun y ↦ (bKernel k x y - (BKernelPoly yNodes x).eval y) * iteratedDeriv k f y := by
    ext y; rw [BKernel_eq_bKernel_sub_eval]
  rw [heq]
  exact integral_bKernel_sub_poly_mul_iteratedDeriv hk hf (degree_BKernelPoly_lt hy x) x

/-- Interval-integral reproducing identity $\int_{-1}^1 B_k(x, y) f^{(k)}(y)\,dy = f(x)$ for
strictly increasing nodes and `MemWkp0UnitInterval k 2 f`. -/
theorem intervalIntegral_BKernel_mul_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) {f : ℝ → ℝ} (hf : MemWkp0UnitInterval k 2 f) (x : ℝ) :
    (∫ y in (-1 : ℝ)..1, BKernel yNodes x y * iteratedDeriv k f y) = f x := by
  have heq : (fun y ↦ BKernel yNodes x y * iteratedDeriv k f y) =
      fun y ↦ (bKernel k x y - (BKernelPoly yNodes x).eval y) * iteratedDeriv k f y := by
    ext y; rw [BKernel_eq_bKernel_sub_eval]
  rw [heq]
  exact intervalIntegral_bKernel_sub_poly_mul_iteratedDeriv hk hf (degree_BKernelPoly_lt hy x) x

/-! ### 3. Fubini Swap, Cauchy–Schwarz, Monic Minimization, and Sharp Inequality -/

/-- Horizontal interval-integrability of $|B_k(x, y)|\,|u^{(k)}(y)|$ on $[-1, 1]$ for all $x$. -/
theorem integrable_abs_BKernel_mul_abs_weakDerivFun {k : ℕ} (hk : 1 ≤ k) (yNodes : Fin k → ℝ)
    (u : Wkp0UnitInterval 2 k) (x : ℝ) :
    IntervalIntegrable (fun y ↦ |BKernel yNodes x y| * |weakDerivFun k u y|)
      MeasureTheory.volume (-1) 1 := by
  have hnorm : (fun y ↦ |BKernel yNodes x y| * |weakDerivFun k u y|) =
      fun y ↦ ‖BKernel yNodes x y * weakDerivFun k u y‖ := by
    ext y; rw [Real.norm_eq_abs, abs_mul]
  rw [hnorm]
  exact (integrable_BKernel_mul_weakDerivFun hk yNodes u x).norm.intervalIntegrable

private lemma measurable_BKernel_succ_uncurry {m : ℕ} (yNodes : Fin (m + 1) → ℝ) :
    Measurable fun p : ℝ × ℝ ↦ BKernel yNodes p.1 p.2 := by
  have hfun : (fun p : ℝ × ℝ ↦ BKernel yNodes p.1 p.2) = fun p ↦
      bKernel (m + 1) p.1 p.2 -
        ∑ n : Fin (m + 1),
          (lagrangeBasis yNodes n).eval p.2 * bKernel (m + 1) p.1 (yNodes n) := by
    ext p; exact BKernel_apply yNodes p.1 p.2
  rw [hfun]
  refine (measurable_bKernel_succ_uncurry m).sub
    (Finset.measurable_sum Finset.univ fun n _ ↦ ?_)
  exact (((continuous_poly_eval (lagrangeBasis yNodes n)).comp continuous_snd).measurable).mul
    ((measurable_bKernel_succ_uncurry m).comp (measurable_fst.prodMk measurable_const))

private lemma integrable_abs_BKernel_mul_weakDerivFun_prod {k : ℕ} (hk : 1 ≤ k)
    (yNodes : Fin k → ℝ) (u : Wkp0UnitInterval 2 k) :
    Integrable
      (Function.uncurry fun x y ↦ |BKernel yNodes x y| * |weakDerivFun k u y|)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let boundFun : ℝ → ℝ := fun y ↦
    (2 : ℝ) ^ m +
      ∑ n : Fin (m + 1), |(lagrangeBasis yNodes n).eval y| * (1 + |yNodes n|) ^ m
  have hcont_bound : ContinuousOn boundFun (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_finsetSum Finset.univ fun n _ ↦
      ((continuous_poly_eval (lagrangeBasis yNodes n)).abs.mul continuous_const).continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont_bound
  let M₀ : ℝ := max M 0
  have hg₂ : Integrable (fun y : ℝ ↦ |weakDerivFun (m + 1) u y|) μ :=
    (integrable_weakDerivFun u).norm.integrableOn
  have hdom : Integrable (fun p : ℝ × ℝ ↦ M₀ * |weakDerivFun (m + 1) u p.2|) (μ.prod μ) :=
    (integrable_const M₀).mul_prod hg₂
  have hmeas_snd :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |weakDerivFun (m + 1) u p.2|) (μ.prod μ) := by
    simpa only [one_mul] using ((integrable_const (1 : ℝ)).mul_prod hg₂).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y ↦ |BKernel yNodes x y| * |weakDerivFun (m + 1) u y|)
      (μ.prod μ) :=
    ((measurable_BKernel_succ_uncurry yNodes).norm.aestronglyMeasurable).mul hmeas_snd
  refine hdom.mono' hmeas ?_
  rw [show μ.prod μ = (volume.prod volume).restrict
      (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1) from Measure.prod_restrict _ _,
    ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  refine .of_forall fun p hp ↦ ?_
  have hx : |p.1| ≤ 1 := abs_le.mpr ⟨hp.1.1.le, hp.1.2⟩
  have hyIcc : p.2 ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hp.2
  have hy : |p.2| ≤ 1 := abs_le.mpr ⟨hyIcc.1, hyIcc.2⟩
  have hB_le : |BKernel yNodes p.1 p.2| ≤ M₀ := by
    have hb0 : |bKernel (m + 1) p.1 p.2| ≤ (2 : ℝ) ^ m := by
      refine (abs_bKernel_succ_le m p.1 p.2).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hsum :
        |∑ n : Fin (m + 1),
            (lagrangeBasis yNodes n).eval p.2 * bKernel (m + 1) p.1 (yNodes n)| ≤
          ∑ n : Fin (m + 1), |(lagrangeBasis yNodes n).eval p.2| * (1 + |yNodes n|) ^ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_bKernel_succ_le m p.1 (yNodes n)).trans ?_)
        (abs_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hB_bound : |BKernel yNodes p.1 p.2| ≤ boundFun p.2 := by
      rw [BKernel_apply]
      exact (abs_sub _ _).trans (add_le_add hb0 hsum)
    exact hB_bound.trans ((le_abs_self _).trans ((hM p.2 hyIcc).trans (le_max_left M 0)))
  change |(|BKernel yNodes p.1 p.2| * |weakDerivFun (m + 1) u p.2|)| ≤
    M₀ * |weakDerivFun (m + 1) u p.2|
  rw [abs_mul, abs_abs, abs_abs]
  exact mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)

/-- Triangle-inequality step bounding $\|u\|_{L^1(-1, 1)}$ by the iterated integral of
$|B_k(x, y)|\,|u^{(k)}(y)|$. -/
theorem integral_abs_sobolevRep_le_integral_integral_abs {k : ℕ} (hk : 1 ≤ k)
    {yNodes : Fin k → ℝ} (hy : StrictMono yNodes) (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) ≤
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| := by
  have hint_lhs : IntervalIntegrable (fun x ↦ |sobolevRep k u x|) volume (-1) 1 :=
    (continuous_sobolevRep hk u).abs.intervalIntegrable (-1) 1
  have hint_rhs : IntervalIntegrable
      (fun x ↦ ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|)
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hprod := (integrable_abs_BKernel_mul_weakDerivFun_prod hk yNodes u).integral_prod_left
    simpa only [IntegrableOn, Function.uncurry,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hprod
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hint_lhs hint_rhs
    fun x _ ↦ ?_
  rw [← intervalIntegral_BKernel_mul_weakDerivFun hk hy u x, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs, abs_mul] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun y ↦
      BKernel yNodes x y * weakDerivFun k u y) (by norm_num : (-1 : ℝ) ≤ 1)

/-- Fubini swap and constant-sign vertical integration identity reducing the double integral of
$|B_k(x, y)|\,|u^{(k)}(y)|$ to the nodal polynomial integral. -/
theorem integral_integral_abs_BKernel_mul_weakDerivFun {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (hNodes : ∀ n, yNodes n ∈ Set.Icc (-1 : ℝ) 1)
    (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|) =
      (1 / (k.factorial : ℝ)) *
        ∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |∏ n : Fin k, (y - yNodes n)| := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hswap :
      (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|) =
        ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| := by
    simp only [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.integral_integral_swap
      (integrable_abs_BKernel_mul_weakDerivFun_prod hk yNodes u)
  rw [hswap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hyuIcc ↦ ?_
  have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := by
    rwa [Set.uIcc_of_le hle] at hyuIcc
  have hnodal : (k.factorial : ℝ) * (∫ x in (-1 : ℝ)..1, BKernel yNodes x y) =
      (-1 : ℝ) ^ k * ∏ n : Fin k, (y - yNodes n) := by
    rw [factorial_mul_integral_BKernel hk hNodes hyIcc,
      neg_pow_sub_sum_lagrangeBasis_eq_nodal hy y]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have habs_int : (∫ x in (-1 : ℝ)..1, |BKernel yNodes x y|) =
      (1 / (k.factorial : ℝ)) * |∏ n : Fin k, (y - yNodes n)| := by
    rw [integral_abs_BKernel_eq_abs_integral hk hy y]
    have habs := congrArg abs hnodal
    rw [abs_mul, abs_of_pos hfac_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      at habs
    rw [one_div, eq_inv_mul_iff_mul_eq₀ hfac_pos.ne']
    exact habs
  change (∫ x in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y|) =
    (1 / (k.factorial : ℝ)) * (|weakDerivFun k u y| * |∏ n : Fin k, (y - yNodes n)|)
  rw [intervalIntegral.integral_mul_const, habs_int]
  ring

/-- Cauchy–Schwarz inequality on $(-1, 1)$ between $|u^{(k)}(y)|$ and the nodal product
$|\prod_{n=1}^k (y - y_n)|$. -/
theorem integral_abs_weakDerivFun_mul_abs_nodal_le {k : ℕ} (hk : 1 ≤ k) (yNodes : Fin k → ℝ)
    (u : Wkp0UnitInterval 2 k) :
    (∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |∏ n : Fin k, (y - yNodes n)|) ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, (∏ n : Fin k, (y - yNodes n)) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let g₁ : ℝ → ℝ := fun y ↦ |weakDerivFun (m + 1) u y|
  let g₂ : ℝ → ℝ := fun y ↦ |∏ n : Fin (m + 1), (y - yNodes n)|
  have hg₁ : MemLp g₁ 2 μ := by
    simpa only [g₁, Real.norm_eq_abs] using
      (memLp_weakDerivFun u).norm.restrict (Set.Ioc (-1 : ℝ) 1)
  have hcont₂ : Continuous g₂ := by
    dsimp [g₂]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont₂.continuousOn
  have hg₂ : MemLp g₂ 2 μ :=
    MemLp.of_bound hcont₂.aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun y hy ↦ hM y (Set.Ioc_subset_Icc_self hy)))
  let F₁ : Lp ℝ 2 μ := hg₁.toLp g₁
  let F₂ : Lp ℝ 2 μ := hg₂.toLp g₂
  have hinner : inner ℝ F₁ F₂ = ∫ y in (-1 : ℝ)..1, g₁ y * g₂ y := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine integral_congr_ae ?_
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with y hy1 hy2
    change F₂ y * F₁ y = g₁ y * g₂ y
    rw [hy1, hy2, mul_comm]
  have hnorm₁ : ‖F₁‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun (m + 1) u y) ^ 2) := by
    have hsq : ‖F₁‖ ^ 2 = ∫ y in (-1 : ℝ)..1, (weakDerivFun (m + 1) u y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine integral_congr_ae ?_
      filter_upwards [hg₁.coeFn_toLp] with y hy1
      change F₁ y * F₁ y = (weakDerivFun (m + 1) u y) ^ 2
      rw [hy1, ← sq, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg F₁)]
  have hnorm₂ :
      ‖F₂‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, (∏ n : Fin (m + 1), (y - yNodes n)) ^ 2) := by
    have hsq : ‖F₂‖ ^ 2 = ∫ y in (-1 : ℝ)..1, (∏ n : Fin (m + 1), (y - yNodes n)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with y hy2
      change F₂ y * F₂ y = (∏ n : Fin (m + 1), (y - yNodes n)) ^ 2
      rw [hy2, ← sq, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg F₂)]
  rw [← hnorm₁, ← hnorm₂, ← hinner]
  exact real_inner_le_norm F₁ F₂

/-- Nodal $L^2(-1, 1)$ upper bound on $\|u\|_{L^1(-1, 1)}$ for any strictly increasing nodes
$y_1 < \dots < y_k$ in $[-1, 1]$. -/
theorem integral_abs_sobolevRep_le_nodal_l2 {k : ℕ} (hk : 1 ≤ k) {yNodes : Fin k → ℝ}
    (hy : StrictMono yNodes) (hNodes : ∀ n, yNodes n ∈ Set.Icc (-1 : ℝ) 1)
    (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) ≤
      (Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) / (k.factorial : ℝ)) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, (∏ n : Fin k, (y - yNodes n)) ^ 2) := by
  calc (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|)
      ≤ ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, |BKernel yNodes x y| * |weakDerivFun k u y| :=
        integral_abs_sobolevRep_le_integral_integral_abs hk hy u
    _ = (1 / (k.factorial : ℝ)) *
          ∫ y in (-1 : ℝ)..1, |weakDerivFun k u y| * |∏ n : Fin k, (y - yNodes n)| :=
        integral_integral_abs_BKernel_mul_weakDerivFun hk hy hNodes u
    _ ≤ (1 / (k.factorial : ℝ)) *
          (Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) *
            Real.sqrt (∫ y in (-1 : ℝ)..1, (∏ n : Fin k, (y - yNodes n)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_abs_weakDerivFun_mul_abs_nodal_le hk yNodes u)
          (by positivity)
    _ = (Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) / (k.factorial : ℝ)) *
          Real.sqrt (∫ y in (-1 : ℝ)..1, (∏ n : Fin k, (y - yNodes n)) ^ 2) := by
        ring

/-- Monic-polynomial $L^2(-1, 1)$ upper bound on $\|u\|_{L^1(-1, 1)}$ for any monic polynomial
$p \in \mathbb{R}[X]$ of degree $k$. -/
theorem integral_abs_sobolevRep_le_of_monic {k : ℕ} (hk : 1 ≤ k) {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = k) (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) ≤
      (Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) / (k.factorial : ℝ)) *
        Real.sqrt (∫ y in (-1 : ℝ)..1, (p.eval y) ^ 2) := by
  have hleg := integral_abs_sobolevRep_le_nodal_l2 hk (strictMono_legendreRoots k)
    (fun n ↦ Set.Ioo_subset_Icc_self (legendreRoots_mem_Ioo k n)) u
  have hprod : (fun y : ℝ ↦ (∏ n : Fin k, (y - legendreRoots k n)) ^ 2) =
      fun y ↦ ((monicLegendre k).eval y) ^ 2 := by
    ext y; rw [eval_monicLegendre_eq_prod]
  rw [hprod] at hleg
  exact hleg.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (integral_monicLegendre_sq_le_of_monic hmon hdeg)) (by positivity))

/-- Sharp Sobolev inequality for `sobolevRep k u` in terms of `sharpSobolevConst k`. -/
theorem integral_abs_sobolevRep_le_sharpSobolevConst {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp0UnitInterval 2 k) :
    (∫ x in (-1 : ℝ)..1, |sobolevRep k u x|) ≤
      sharpSobolevConst k * Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k u y) ^ 2) := by
  have h := integral_abs_sobolevRep_le_of_monic hk (monic_monicLegendre k)
    (natDegree_monicLegendre k) u
  rw [sqrt_integral_monicLegendre_sq] at h
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  refine h.trans_eq ?_
  field_simp [hfac]

/-- Canonical `TauCeti.Wkp0` successor-order form of the sharp higher-order Sobolev embedding
inequality $W^{m+1, 2}_0(-1, 1) \hookrightarrow L^1(-1, 1)$. -/
theorem sharp_sobolev_ineq_wkp0_succ (m : ℕ) (u : Wkp0UnitInterval 2 (m + 1)) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        |TauCeti.Wkp.value (m + 1)
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) ≤
      sharpSobolevConst (m + 1) *
        ‖TauCeti.Wkp.iteratedGradient m
          (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ := by
  have hae : (fun x : ℝ ↦
      |TauCeti.Wkp.value (m + 1)
        (u : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ |sobolevRep (m + 1) u x| :=
    (value_ae_eq_sobolevRep (by omega : 1 ≤ m + 1) u).mono fun _ hx ↦ congrArg abs hx
  rw [MeasureTheory.integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← sqrt_integral_weakDerivFun_succ_sq m u]
  exact integral_abs_sobolevRep_le_sharpSobolevConst (by omega : 1 ≤ m + 1) u

/-- Pointwise function-space form of the sharp higher-order Sobolev embedding inequality for
$f \in W^{k,2}_0(-1, 1)$ ($k \ge 1$). -/
theorem sharp_sobolev_ineq {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemWkp0UnitInterval k 2 f) :
    (∫ x in (-1 : ℝ)..1, |f x|) ≤
      (1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))) *
        (∫ x in (-1 : ℝ)..1, |iteratedDeriv k f x| ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨u, rfl⟩ := (memWkp0UnitInterval_iff_exists_wkp0 hk (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).mp
    hf
  have hae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (-1 : ℝ) 1 →
      |iteratedDeriv k (sobolevRep k u) y| ^ 2 = (weakDerivFun k u y) ^ 2 := by
    filter_upwards [iteratedDeriv_top_sobolevRep_ae_eq hk u] with y hy _
    rw [sq_abs, hy]
  rw [intervalIntegral.integral_congr_ae hae, ← Real.sqrt_eq_rpow, ← sharpSobolevConst_apply]
  exact integral_abs_sobolevRep_le_sharpSobolevConst hk u

end Papers.arxiv_2411_10201
