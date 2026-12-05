module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu,
   Gang Huang, Fan Chen, "QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ
   Machines", arXiv:2403.10790, https://arxiv.org/abs/2403.10790. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Huber Loss, Estimator Unbiasedness, and Outlier Robustness

Formalization of Section IV-C (`main.tex:294-300`, Equation (1)) of `arXiv:2403.10790`
("QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ Machines"), reusing
`Cslib.MachineLearning.empiricalRisk` (`CslibFrontier.MachineLearning.LossMinimization.Basic`)
and `Cslib.median` (`CslibFrontier.Foundations.Data.Finset.Median`).

## Main definitions

- `Papers.arxiv_2403_10790.huberLoss`: Equation (1) Huber loss `L_δ(a)`.
- `Papers.arxiv_2403_10790.huberDeriv`: derivative `ψ_δ(a) = min δ (max (-δ) a)` of `huberLoss`.
- `Papers.arxiv_2403_10790.squaredLoss`, `Papers.arxiv_2403_10790.absLoss`: squared loss
  `L_s(a) = a ^ 2` and absolute loss `L_a(a) = |a|` (`main.tex:299`).
- `Papers.arxiv_2403_10790.empiricalSquaredLoss`, `empiricalAbsLoss`, `empiricalHuberLoss`:
  empirical risks via `Cslib.MachineLearning.empiricalRisk`.
- `Papers.arxiv_2403_10790.sampleMean`, `Papers.arxiv_2403_10790.IsSampleMedian`: sample
  arithmetic mean and sample median predicate.

## Main results

- `huberLoss_quadratic_of_abs_le`, `huberLoss_linear_of_lt_abs`, `huberLoss_boundary_pos_eq`,
  `huberLoss_boundary_neg_eq`, `huberLoss_hasDerivAt`, `huberLoss_deriv_boundary_pos`,
  `huberLoss_deriv_boundary_neg`, `huberLoss_contDiff_one`: quadratic/linear regimes, matching
  values and slopes at `|a| = δ`, and global `C^1` smoothness.
- `huberLoss_convexOn`, `huberLoss_lipschitzWith`, `huberLoss_le_half_squaredLoss`,
  `huberLoss_le_mul_absLoss`, `tendsto_huberLoss_div_delta_at_zero`: convexity, Lipschitz bound,
  and interpolation between squared and absolute losses.
- `empiricalSquaredLoss_minimized_iff_eq_sampleMean`, `squaredLoss_outlier_unbounded`: squared loss
  is uniquely minimized by the arithmetic mean and has unbounded outlier sensitivity.
- `empiricalAbsLoss_minimized_iff_isSampleMedian`, `cslib_median_isSampleMedian`,
  `absLoss_outlier_invariance`: absolute loss is minimized precisely by sample medians (including
  `Cslib.median`) and is invariant to single-outlier escalation.
- `empiricalHuberLoss_isMinOn_iff_sum_deriv_eq_zero`, `exists_min_empiricalHuberLoss`,
  `empiricalHuberLoss_deriv_single_outlier_bound`: Huber M-estimator convexity, existence inside
  `[min x, max x]`, first-order optimality, and uniform `2δ/m` single-outlier gradient bound.
-/

public section

namespace Papers.arxiv_2403_10790

open Finset Set Filter
open scoped Topology

/-! ### 1. Equation (1) Huber loss and comparison losses (`main.tex:296-299`) -/

/-- The Huber loss `L_δ(a)` from Equation (1) (`main.tex:296-298`):
`(1 / 2) * a ^ 2` for `|a| ≤ δ`, and `δ * (|a| - (1 / 2) * δ)` otherwise. -/
noncomputable def huberLoss (δ a : ℝ) : ℝ :=
  if |a| ≤ δ then (1 / 2) * a ^ 2 else δ * (|a| - (1 / 2) * δ)

/-- The clipped linear Huber derivative `ψ_δ(a) = min δ (max (-δ) a)`. -/
def huberDeriv (δ a : ℝ) : ℝ :=
  min δ (max (-δ) a)

/-- Conventional squared loss `L_s(a) = a ^ 2` (`main.tex:299`). -/
def squaredLoss (a : ℝ) : ℝ :=
  a ^ 2

/-- Conventional absolute loss `L_a(a) = |a|` (`main.tex:299`). -/
def absLoss (a : ℝ) : ℝ :=
  |a|

/-- Unfolding lemma for `squaredLoss`. -/
theorem squaredLoss_apply (a : ℝ) : squaredLoss a = a ^ 2 := by rfl

/-- Unfolding lemma for `absLoss`. -/
theorem absLoss_apply (a : ℝ) : absLoss a = |a| := by rfl

/-- In the small-residual regime `|a| ≤ δ`, `huberLoss δ a = (1 / 2) * a ^ 2` (`main.tex:296-299`).
-/
theorem huberLoss_quadratic_of_abs_le {δ a : ℝ} (h : |a| ≤ δ) :
    huberLoss δ a = (1 / 2) * a ^ 2 := by
  simp only [huberLoss, h, ↓reduceIte]

/-- In the large-residual regime `δ < |a|`, `huberLoss δ a = δ * (|a| - (1 / 2) * δ)`
(`main.tex:296-299`). -/
theorem huberLoss_linear_of_lt_abs {δ a : ℝ} (h : δ < |a|) :
    huberLoss δ a = δ * (|a| - (1 / 2) * δ) := by
  simp only [huberLoss, not_le.mpr h, ↓reduceIte]

/-- At `δ = 0`, `huberLoss 0 a = 0`. -/
@[simp]
theorem huberLoss_zero_left (a : ℝ) : huberLoss 0 a = 0 := by
  rcases le_or_gt |a| 0 with h | h
  · rw [huberLoss_quadratic_of_abs_le h, abs_eq_zero.mp (le_antisymm h (abs_nonneg a))]; ring
  · rw [huberLoss_linear_of_lt_abs h]; ring

/-- At `a = 0`, `huberLoss δ 0 = 0` whenever `0 ≤ δ`. -/
theorem huberLoss_zero_right {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by
  rw [huberLoss_quadratic_of_abs_le (by simpa using hδ)]; ring

/-- Even symmetry of `huberLoss δ`. -/
@[simp]
theorem huberLoss_neg (δ a : ℝ) : huberLoss δ (-a) = huberLoss δ a := by
  simp [huberLoss]

/-- Nonnegativity of `huberLoss δ a` for `0 ≤ δ`. -/
theorem huberLoss_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) : 0 ≤ huberLoss δ a := by
  rcases le_or_gt |a| δ with h | h
  · rw [huberLoss_quadratic_of_abs_le h]; positivity
  · rw [huberLoss_linear_of_lt_abs h]; exact mul_nonneg hδ (by linarith)

/-- The quadratic and linear pieces of Equation (1) agree at `a = δ` (`main.tex:299`). -/
theorem huberLoss_boundary_pos_eq {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * δ ^ 2 = δ * (|δ| - (1 / 2) * δ) := by
  rw [abs_of_nonneg hδ]; ring

/-- The quadratic and linear pieces of Equation (1) agree at `a = -δ` (`main.tex:299`). -/
theorem huberLoss_boundary_neg_eq {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * (-δ) ^ 2 = δ * (|-δ| - (1 / 2) * δ) := by
  rw [abs_neg, abs_of_nonneg hδ]; ring

/-- At `δ = 0`, `huberDeriv 0 a = 0`. -/
@[simp]
theorem huberDeriv_zero_left (a : ℝ) : huberDeriv 0 a = 0 := by
  rw [huberDeriv, neg_zero]
  rcases le_total 0 a with h | h
  · rw [max_eq_right h, min_eq_left h]
  · rw [max_eq_left h, min_self]

/-- In the interior region `|a| ≤ δ`, `huberDeriv δ a = a`. -/
theorem huberDeriv_of_abs_le {δ a : ℝ} (h : |a| ≤ δ) : huberDeriv δ a = a := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [huberDeriv, max_eq_right h₁, min_eq_right h₂]

/-- In the upper tail `δ ≤ a` (with `0 ≤ δ`), `huberDeriv δ a = δ`. -/
theorem huberDeriv_of_le {δ a : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ a) : huberDeriv δ a = δ := by
  rw [huberDeriv, max_eq_right (by linarith), min_eq_left h]

/-- In the lower tail `a ≤ -δ` (with `0 ≤ δ`), `huberDeriv δ a = -δ`. -/
theorem huberDeriv_of_le_neg {δ a : ℝ} (hδ : 0 ≤ δ) (h : a ≤ -δ) : huberDeriv δ a = -δ := by
  rw [huberDeriv, max_eq_left h, min_eq_right (by linarith)]

/-- Uniform derivative bound `|huberDeriv δ a| ≤ δ` for `0 ≤ δ`. -/
theorem abs_huberDeriv_le {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) : |huberDeriv δ a| ≤ δ := by
  rw [huberDeriv, abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- `huberDeriv δ` is monotone nondecreasing on `ℝ`. -/
theorem monotone_huberDeriv (δ : ℝ) : Monotone (huberDeriv δ) :=
  fun _ _ hxy => min_le_min_left δ (max_le_max_left (-δ) hxy)

private lemma hasDerivAt_huberLoss_pos_threshold {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (huberLoss δ) δ δ := by
  have hleft : HasDerivWithinAt (huberLoss δ) δ (Iic δ) δ := by
    have hquad : HasDerivWithinAt (fun x : ℝ => (1 / 2) * x ^ 2) δ (Iic δ) δ := by
      have hd := (hasDerivAt_pow 2 δ).const_mul (1 / 2)
      convert hd.hasDerivWithinAt using 1; ring
    refine hquad.congr_of_eventuallyEq ?_
      (by rw [huberLoss_quadratic_of_abs_le (by rw [abs_of_pos hδ])])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_self hδ)), self_mem_nhdsWithin]
      with x (hx_gt : -δ < x) (hx_le : x ≤ δ)
    exact huberLoss_quadratic_of_abs_le (abs_le.mpr ⟨hx_gt.le, hx_le⟩)
  have hright : HasDerivWithinAt (huberLoss δ) δ (Ici δ) δ := by
    have hlin : HasDerivWithinAt (fun x : ℝ => δ * (x - (1 / 2) * δ)) δ (Ici δ) δ := by
      simpa using (((hasDerivAt_id δ).sub_const ((1 / 2) * δ)).const_mul δ).hasDerivWithinAt
    refine hlin.congr (fun x (hx : δ ≤ x) => ?_)
      (by rw [huberLoss_quadratic_of_abs_le (by rw [abs_of_pos hδ])]; ring)
    rcases hx.eq_or_lt with rfl | hlt
    · rw [huberLoss_quadratic_of_abs_le (by rw [abs_of_pos hδ])]; ring
    · have habs : |x| = x := abs_of_pos (hδ.trans hlt)
      rw [huberLoss_linear_of_lt_abs (habs.symm ▸ hlt), habs]
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hleft.union hright

/-- Exact everywhere derivative of `huberLoss δ` for `0 ≤ δ` (`main.tex:299`). -/
theorem huberLoss_hasDerivAt {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    HasDerivAt (huberLoss δ) (huberDeriv δ a) a := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hzero : huberLoss 0 = fun _ => (0 : ℝ) := funext huberLoss_zero_left
    rw [hzero, huberDeriv_zero_left]; exact hasDerivAt_const a 0
  · rcases lt_trichotomy |a| δ with hlt | heq | hgt
    · rw [huberDeriv_of_abs_le hlt.le]
      have hquad : HasDerivAt (fun t : ℝ => (1 / 2) * t ^ 2) a a := by
        convert (hasDerivAt_pow 2 a).const_mul (1 / 2) using 1; ring
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hlt
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht
      exact huberLoss_quadratic_of_abs_le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    · rcases (abs_eq hδ_pos.le).mp heq with rfl | rfl
      · rw [huberDeriv_of_le hδ_pos.le le_rfl]
        exact hasDerivAt_huberLoss_pos_threshold hδ_pos
      · rw [huberDeriv_of_le_neg hδ_pos.le le_rfl]
        have hpos_neg : HasDerivAt (huberLoss δ) δ (- -δ) := by
          simpa using hasDerivAt_huberLoss_pos_threshold hδ_pos
        have hcomp := hpos_neg.comp (-δ) (hasDerivAt_neg (-δ))
        have hfun : (huberLoss δ ∘ Neg.neg) = huberLoss δ :=
          funext (huberLoss_neg δ)
        rw [hfun, mul_neg_one] at hcomp; exact hcomp
    · rcases lt_or_gt_of_ne (fun h0 : a = 0 => by simp [h0, hδ_pos.not_gt] at hgt)
        with hneg | hpos
      · have haδ : a < -δ := by rw [abs_of_neg hneg] at hgt; linarith
        rw [huberDeriv_of_le_neg hδ_pos.le haδ.le]
        have hlin : HasDerivAt (fun t : ℝ => δ * (-t - (1 / 2) * δ)) (-δ) a := by
          convert ((hasDerivAt_neg a).sub_const ((1 / 2) * δ)).const_mul δ using 1; ring
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds haδ] with t (ht : t < -δ)
        have htneg : t < 0 := ht.trans (neg_lt_zero.mpr hδ_pos)
        have htabs : δ < |t| := by rw [abs_of_neg htneg]; linarith
        rw [huberLoss_linear_of_lt_abs htabs, abs_of_neg htneg]
      · have hδa : δ < a := by rwa [abs_of_pos hpos] at hgt
        rw [huberDeriv_of_le hδ_pos.le hδa.le]
        have hlin : HasDerivAt (fun t : ℝ => δ * (t - (1 / 2) * δ)) δ a := by
          simpa using ((hasDerivAt_id a).sub_const ((1 / 2) * δ)).const_mul δ
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hδa] with t (ht : δ < t)
        have htpos : 0 < t := hδ_pos.trans ht
        have htabs : δ < |t| := by rwa [abs_of_pos htpos]
        rw [huberLoss_linear_of_lt_abs htabs, abs_of_pos htpos]

/-- `huberLoss δ` is everywhere differentiable on `ℝ` for `0 ≤ δ`. -/
theorem differentiable_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) :
    Differentiable ℝ (huberLoss δ) :=
  fun a => (huberLoss_hasDerivAt hδ a).differentiableAt

/-- Exact derivative formula `deriv (huberLoss δ) a = huberDeriv δ a` for `0 ≤ δ`. -/
theorem deriv_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) :
    deriv (huberLoss δ) a = huberDeriv δ a :=
  (huberLoss_hasDerivAt hδ a).deriv

/-- The slope of `huberLoss δ` at `a = δ` equals `δ`, matching both branches (`main.tex:299`). -/
theorem huberLoss_deriv_boundary_pos {δ : ℝ} (hδ : 0 ≤ δ) :
    deriv (huberLoss δ) δ = δ := by
  rw [deriv_huberLoss hδ, huberDeriv_of_le hδ le_rfl]

/-- The slope of `huberLoss δ` at `a = -δ` equals `-δ`, matching both branches (`main.tex:299`). -/
theorem huberLoss_deriv_boundary_neg {δ : ℝ} (hδ : 0 ≤ δ) :
    deriv (huberLoss δ) (-δ) = -δ := by
  rw [deriv_huberLoss hδ, huberDeriv_of_le_neg hδ le_rfl]

/-- `huberDeriv δ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_huberDeriv (δ : ℝ) : Continuous (huberDeriv δ) := by
  unfold huberDeriv
  fun_prop

/-- For `0 ≤ δ`, the Huber loss `huberLoss δ` is globally `C^1` on `ℝ` (`main.tex:299`). -/
theorem huberLoss_contDiff_one {δ : ℝ} (hδ : 0 ≤ δ) :
    ContDiff ℝ 1 (huberLoss δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_huberLoss hδ, ?_⟩
  have hderiv : deriv (huberLoss δ) = huberDeriv δ := funext (deriv_huberLoss hδ)
  rw [hderiv]
  exact continuous_huberDeriv δ

/-- For `0 ≤ δ`, `huberLoss δ` is convex on `ℝ`. -/
theorem huberLoss_convexOn {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ univ (huberLoss δ) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_huberLoss hδ) ?_
  rw [funext (deriv_huberLoss hδ)]
  exact monotone_huberDeriv δ

/-- For `0 ≤ δ`, `huberLoss δ` is globally `δ`-Lipschitz on `ℝ`. -/
theorem huberLoss_lipschitzWith {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith ⟨δ, hδ⟩ (huberLoss δ) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_huberLoss hδ) fun x => ?_
  change |deriv (huberLoss δ) x| ≤ δ
  rw [deriv_huberLoss hδ x]
  exact abs_huberDeriv_le hδ x

/-- `huberLoss δ a` is nondecreasing for `0 ≤ a` when `0 ≤ δ`. -/
theorem huberLoss_mono_nonneg {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b) :
    huberLoss δ a ≤ huberLoss δ b := by
  have hmono : MonotoneOn (huberLoss δ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (differentiable_huberLoss hδ).continuous.continuousOn
      (differentiable_huberLoss hδ).differentiableOn ?_
    intro x hx
    rw [deriv_huberLoss hδ, huberDeriv]
    have hx0 : 0 ≤ x := by
      simp only [interior_Ici, Set.mem_Ioi] at hx
      exact hx.le
    exact le_min hδ (le_trans hx0 (le_max_right (-δ) x))
  exact hmono ha (ha.trans hab) hab

/-- `huberLoss δ` is bounded above by the scaled squared loss `(1 / 2) * squaredLoss a`. -/
theorem huberLoss_le_half_squaredLoss (δ a : ℝ) :
    huberLoss δ a ≤ (1 / 2) * squaredLoss a := by
  rw [squaredLoss_apply]
  rcases le_or_gt |a| δ with h | h
  · rw [huberLoss_quadratic_of_abs_le h]
  · rw [huberLoss_linear_of_lt_abs h]
    have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [sq_nonneg (|a| - δ), hsq]

/-- `huberLoss δ` is bounded above by the scaled absolute loss `δ * absLoss a`. -/
theorem huberLoss_le_mul_absLoss (δ a : ℝ) :
    huberLoss δ a ≤ δ * absLoss a := by
  rw [absLoss_apply]
  rcases le_or_gt |a| δ with h | h
  · rw [huberLoss_quadratic_of_abs_le h]
    have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [abs_nonneg a, hsq]
  · rw [huberLoss_linear_of_lt_abs h]
    nlinarith [sq_nonneg δ]

/-- As `δ → 0⁺`, `huberLoss δ a / δ` converges to the absolute loss `absLoss a = |a|`,
formalizing the small-`δ` absolute-loss limit (`main.tex:299`). -/
theorem tendsto_huberLoss_div_delta_at_zero (a : ℝ) :
    Tendsto (fun δ : ℝ => huberLoss δ a / δ) (𝓝[>] 0) (𝓝 (absLoss a)) := by
  rw [absLoss_apply]
  by_cases ha : a = 0
  · subst ha
    have hEq : (fun δ : ℝ => huberLoss δ 0 / δ) =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [huberLoss_zero_right hδ.le, zero_div]
    simpa using tendsto_const_nhds.congr' hEq.symm
  · have hpos : 0 < |a| := abs_pos.mpr ha
    have hEq : (fun δ : ℝ => huberLoss δ a / δ) =ᶠ[𝓝[>] 0] fun δ => |a| - (1 / 2) * δ := by
      have hmem : Ioo (0 : ℝ) |a| ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hpos
      filter_upwards [hmem] with δ hδ
      rw [huberLoss_linear_of_lt_abs hδ.2]
      field_simp [hδ.1.ne']
    have hlim : Tendsto (fun δ : ℝ => |a| - (1 / 2) * δ) (𝓝[>] 0) (𝓝 |a|) := by
      have hcont : Continuous (fun δ : ℝ => |a| - (1 / 2) * δ) := by fun_prop
      have h0 : Tendsto (fun δ : ℝ => |a| - (1 / 2) * δ) (𝓝 0) (𝓝 (|a| - (1 / 2) * 0)) :=
        hcont.tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact hlim.congr' hEq.symm

/-! ### 2. Empirical risks, mean-unbiasedness of squared loss, and outlier sensitivity -/

/-- Empirical squared loss `(1 / m) * ∑ i, (x i - θ) ^ 2` via `Cslib.MachineLearning.empiricalRisk`.
-/
noncomputable def empiricalSquaredLoss {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (fun c s => squaredLoss (s - c)) x θ

/-- Empirical absolute loss `(1 / m) * ∑ i, |x i - θ|` via `Cslib.MachineLearning.empiricalRisk`. -/
noncomputable def empiricalAbsLoss {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (fun c s => absLoss (s - c)) x θ

/-- Empirical Huber loss `(1 / m) * ∑ i, L_δ(x i - θ)` via `Cslib.MachineLearning.empiricalRisk`. -/
noncomputable def empiricalHuberLoss (δ : ℝ) {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (fun c s => huberLoss δ (s - c)) x θ

/-- Arithmetic sample mean `(1 / m) * ∑ i, x i`. -/
noncomputable def sampleMean {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, x i) / m

/-- Explicit sum-over-`m` formula for `sampleMean`. -/
theorem sampleMean_eq_sum_div {m : ℕ} (x : Fin m → ℝ) :
    sampleMean x = (∑ i : Fin m, x i) / m := by rfl

/-- Explicit sum-over-`m` formula for `empiricalSquaredLoss`. -/
theorem empiricalSquaredLoss_eq_sum_div {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) :
    empiricalSquaredLoss x θ = (∑ i : Fin m, (x i - θ) ^ 2) / m := by
  simp [empiricalSquaredLoss, Cslib.MachineLearning.empiricalRisk_eq_sum_div, squaredLoss_apply]

/-- Explicit sum-over-`m` formula for `empiricalAbsLoss`. -/
theorem empiricalAbsLoss_eq_sum_div {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) :
    empiricalAbsLoss x θ = (∑ i : Fin m, |x i - θ|) / m := by
  simp [empiricalAbsLoss, Cslib.MachineLearning.empiricalRisk_eq_sum_div, absLoss_apply]

/-- Explicit sum-over-`m` formula for `empiricalHuberLoss`. -/
theorem empiricalHuberLoss_eq_sum_div (δ : ℝ) {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) :
    empiricalHuberLoss δ x θ = (∑ i : Fin m, huberLoss δ (x i - θ)) / m := by
  simp [empiricalHuberLoss, Cslib.MachineLearning.empiricalRisk_eq_sum_div]

/-- Exact bias-variance decomposition for empirical squared loss:
`empiricalSquaredLoss x θ = empiricalSquaredLoss x (sampleMean x) + (θ - sampleMean x) ^ 2`. -/
theorem empiricalSquaredLoss_eq_add_sq {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (θ : ℝ) :
    empiricalSquaredLoss x θ =
      empiricalSquaredLoss x (sampleMean x) + (θ - sampleMean x) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [empiricalSquaredLoss_eq_sum_div, empiricalSquaredLoss_eq_sum_div]
  set μ := sampleMean x
  have hsum_zero : ∑ i : Fin m, (x i - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ, sampleMean]
    field_simp [hmR]
    ring
  have hexpand : ∑ i : Fin m, (x i - θ) ^ 2 =
      ∑ i : Fin m, (x i - μ) ^ 2 +
        2 * (μ - θ) * (∑ i : Fin m, (x i - μ)) +
        (m : ℝ) * (θ - μ) ^ 2 := by
    have hpt : ∀ i : Fin m,
        (x i - θ) ^ 2 = (x i - μ) ^ 2 + 2 * (μ - θ) * (x i - μ) + (θ - μ) ^ 2 := by
      intro i; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexpand, hsum_zero]
  field_simp [hmR]
  ring

/-- **Mean-unbiasedness of squared loss (`main.tex:299`)**: for any nonempty finite sample `x`,
`θ` minimizes `empiricalSquaredLoss x` globally if and only if `θ = sampleMean x`. -/
theorem empiricalSquaredLoss_minimized_iff_eq_sampleMean {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) (θ : ℝ) :
    IsMinOn (empiricalSquaredLoss x) univ θ ↔ θ = sampleMean x := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : empiricalSquaredLoss x θ ≤ empiricalSquaredLoss x (sampleMean x) :=
      hmin (sampleMean x)
    rw [empiricalSquaredLoss_eq_add_sq hm x θ] at hle
    have hsq : (θ - sampleMean x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl c
    rw [empiricalSquaredLoss_eq_add_sq hm x c]
    linarith [sq_nonneg (c - sampleMean x)]

/-- **Outlier dominance of squared loss (`main.tex:299`)**: perturbing a single observation `i₀`
to `y` shifts the unique squared-loss minimizer (`sampleMean`) by `(y - x i₀) / m`. -/
theorem sampleMean_update_sub {m : ℕ} (x : Fin m → ℝ) (i₀ : Fin m) (y : ℝ) :
    sampleMean (Function.update x i₀ y) - sampleMean x = (y - x i₀) / m := by
  simp only [sampleMean, ← sub_div]
  congr 1
  have hsum : ∑ i : Fin m, Function.update x i₀ y i = (∑ i : Fin m, x i) - x i₀ + y := by
    rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ x (mem_univ i₀)]
    rw [Function.update_self]
    have hcongr : ∑ i ∈ univ.erase i₀, Function.update x i₀ y i = ∑ i ∈ univ.erase i₀, x i := by
      refine sum_congr rfl fun i hi => ?_
      exact Function.update_of_ne (mem_erase.mp hi).1 y x
    rw [hcongr]
    ring
  linarith

/-- For any bound `M : ℝ`, a single corrupted sample can push the squared-loss minimizer arbitrarily
far (by more than `M`) from the original mean (`main.tex:299`). -/
theorem squaredLoss_outlier_unbounded {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i₀ : Fin m) (M : ℝ) :
    ∃ y : ℝ, M < |sampleMean (Function.update x i₀ y) - sampleMean x| := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨x i₀ + (max M 0 + 1) * m, ?_⟩
  rw [sampleMean_update_sub]
  have hval : (x i₀ + (max M 0 + 1) * (m : ℝ) - x i₀) / (m : ℝ) = max M 0 + 1 := by
    field_simp [hmpos.ne']
    ring
  rw [hval, abs_of_pos (by linarith [le_max_right M 0])]
  linarith [le_max_left M 0]

/-! ### 3. Median-unbiasedness and outlier invariance of absolute loss (`main.tex:299`) -/

/-- `θ` is a sample median of `x : Fin m → ℝ` when at most half the samples lie strictly below `θ`
and at most half lie strictly above `θ`. -/
def IsSampleMedian {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) : Prop :=
  2 * ({i : Fin m | x i < θ} : Set (Fin m)).ncard ≤ m ∧
    2 * ({i : Fin m | θ < x i} : Set (Fin m)).ncard ≤ m

/-- Half-count characterization of `IsSampleMedian`. -/
theorem isSampleMedian_iff {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) :
    IsSampleMedian x θ ↔
      2 * ({i : Fin m | x i < θ} : Set (Fin m)).ncard ≤ m ∧
        2 * ({i : Fin m | θ < x i} : Set (Fin m)).ncard ≤ m := by rfl

private lemma card_filter_eq_ncard {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ({i : Fin m | p i} : Set (Fin m)).ncard := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

private lemma sum_ite_mem_eq_mul {m : ℕ} (A : Finset (Fin m)) (ε : ℝ) :
    ∑ i : Fin m, (if i ∈ A then -ε else ε) = ((m : ℝ) - 2 * (A.card : ℝ)) * ε := by
  classical
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hmem : Finset.univ.filter (fun i : Fin m => i ∈ A) = A := by ext i; simp
  have hnot : Finset.univ.filter (fun i : Fin m => i ∉ A) = Aᶜ := by ext i; simp
  have hle : A.card ≤ m := by simpa using Finset.card_le_univ A
  rw [hmem, hnot, card_compl, Fintype.card_fin, Nat.cast_sub hle]
  ring

/-- **Median-unbiasedness of absolute loss (`main.tex:299`)**: for any nonempty finite sample `x`,
`θ` is a global minimizer of `empiricalAbsLoss x` if and only if `θ` is a sample median of `x`. -/
theorem empiricalAbsLoss_minimized_iff_isSampleMedian {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) (θ : ℝ) :
    IsMinOn (empiricalAbsLoss x) univ θ ↔ IsSampleMedian x θ := by
  classical
  rw [isMinOn_univ_iff]
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro hmin
    constructor
    · by_contra hlt
      push Not at hlt
      rw [← card_filter_eq_ncard] at hlt
      set T := Finset.univ.filter (fun i : Fin m => x i < θ)
      have hTne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image T x hTne
      have hi₀_lt : x i₀ < θ := (mem_filter.mp hi₀).2
      set ε := (θ - x i₀) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      set c := θ - ε
      have hle : empiricalAbsLoss x θ ≤ empiricalAbsLoss x c := hmin c
      rw [empiricalAbsLoss_eq_sum_div, empiricalAbsLoss_eq_sum_div,
        div_le_div_iff_of_pos_right hmpos] at hle
      have hdiff : ∑ i : Fin m, (|x i - c| - |x i - θ|) =
          ((m : ℝ) - 2 * (T.card : ℝ)) * ε := by
        have hpt : ∀ i : Fin m,
            |x i - c| - |x i - θ| = if i ∈ T then -ε else ε := by
          intro i
          split_ifs with hi
          · have hxi : x i ≤ x i₀ := hmax i hi
            have h1 : x i - c ≤ 0 := by dsimp [c, ε]; linarith
            have h2 : x i - θ ≤ 0 := by linarith
            rw [abs_of_nonpos h1, abs_of_nonpos h2]; dsimp [c]; ring
          · have hxi : θ ≤ x i := not_lt.mp (by simpa [T] using hi)
            have h1 : 0 ≤ x i - c := by dsimp [c]; linarith
            have h2 : 0 ≤ x i - θ := by linarith
            rw [abs_of_nonneg h1, abs_of_nonneg h2]; dsimp [c]; ring
        simp_rw [hpt]
        exact sum_ite_mem_eq_mul T ε
      have hsub_nonneg : 0 ≤ ∑ i : Fin m, (|x i - c| - |x i - θ|) := by
        rw [sum_sub_distrib]; linarith
      rw [hdiff] at hsub_nonneg
      have hneg : (m : ℝ) - 2 * (T.card : ℝ) < 0 := by
        have hltR : (m : ℝ) < 2 * (T.card : ℝ) := by exact_mod_cast hlt
        linarith
      nlinarith
    · by_contra hlt
      push Not at hlt
      rw [← card_filter_eq_ncard] at hlt
      set S := Finset.univ.filter (fun i : Fin m => θ < x i)
      have hSne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨i₀, hi₀, hmin_img⟩ := exists_min_image S x hSne
      have hi₀_gt : θ < x i₀ := (mem_filter.mp hi₀).2
      set ε := (x i₀ - θ) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      set c := θ + ε
      have hle : empiricalAbsLoss x θ ≤ empiricalAbsLoss x c := hmin c
      rw [empiricalAbsLoss_eq_sum_div, empiricalAbsLoss_eq_sum_div,
        div_le_div_iff_of_pos_right hmpos] at hle
      have hdiff : ∑ i : Fin m, (|x i - c| - |x i - θ|) =
          ((m : ℝ) - 2 * (S.card : ℝ)) * ε := by
        have hpt : ∀ i : Fin m,
            |x i - c| - |x i - θ| = if i ∈ S then -ε else ε := by
          intro i
          split_ifs with hi
          · have hxi : x i₀ ≤ x i := hmin_img i hi
            have h1 : 0 ≤ x i - c := by dsimp [c, ε]; linarith
            have h2 : 0 ≤ x i - θ := by linarith
            rw [abs_of_nonneg h1, abs_of_nonneg h2]; dsimp [c]; ring
          · have hxi : x i ≤ θ := not_lt.mp (by simpa [S] using hi)
            have h1 : x i - c ≤ 0 := by dsimp [c]; linarith
            have h2 : x i - θ ≤ 0 := by linarith
            rw [abs_of_nonpos h1, abs_of_nonpos h2]; dsimp [c]; ring
        simp_rw [hpt]
        exact sum_ite_mem_eq_mul S ε
      have hsub_nonneg : 0 ≤ ∑ i : Fin m, (|x i - c| - |x i - θ|) := by
        rw [sum_sub_distrib]; linarith
      rw [hdiff] at hsub_nonneg
      have hneg : (m : ℝ) - 2 * (S.card : ℝ) < 0 := by
        have hltR : (m : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hlt
        linarith
      nlinarith
  · rintro ⟨hlo, hhi⟩ c
    rw [empiricalAbsLoss_eq_sum_div, empiricalAbsLoss_eq_sum_div,
      div_le_div_iff_of_pos_right hmpos]
    rw [← card_filter_eq_ncard] at hlo hhi
    rcases le_total θ c with hθc | hcθ
    · set S := Finset.univ.filter (fun i : Fin m => θ < x i)
      have hpt : ∀ i : Fin m,
          (if i ∈ S then -(c - θ) else (c - θ)) ≤ |x i - c| - |x i - θ| := by
        intro i
        split_ifs with hi
        · have htri : |x i - θ| ≤ |x i - c| + |c - θ| := by
            have := abs_add_le (x i - c) (c - θ)
            simpa [sub_add_sub_cancel] using this
          rw [abs_of_nonneg (sub_nonneg.mpr hθc)] at htri
          linarith
        · have hxi : x i ≤ θ := not_lt.mp (by simpa [S] using hi)
          rw [abs_of_nonpos (by linarith : x i - c ≤ 0),
            abs_of_nonpos (by linarith : x i - θ ≤ 0)]
          linarith
      have hsum := sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hpt i
      rw [sum_sub_distrib, sum_ite_mem_eq_mul] at hsum
      have hge : (0 : ℝ) ≤ ((m : ℝ) - 2 * (S.card : ℝ)) * (c - θ) := by
        have hhiR : 2 * (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhi
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hθc)
      linarith
    · set T := Finset.univ.filter (fun i : Fin m => x i < θ)
      have hpt : ∀ i : Fin m,
          (if i ∈ T then -(θ - c) else (θ - c)) ≤ |x i - c| - |x i - θ| := by
        intro i
        split_ifs with hi
        · have htri : |x i - θ| ≤ |x i - c| + |c - θ| := by
            have := abs_add_le (x i - c) (c - θ)
            simpa [sub_add_sub_cancel] using this
          rw [abs_of_nonpos (sub_nonpos.mpr hcθ)] at htri
          linarith
        · have hxi : θ ≤ x i := not_lt.mp (by simpa [T] using hi)
          rw [abs_of_nonneg (by linarith : 0 ≤ x i - c),
            abs_of_nonneg (by linarith : 0 ≤ x i - θ)]
          linarith
      have hsum := sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hpt i
      rw [sum_sub_distrib, sum_ite_mem_eq_mul] at hsum
      have hge : (0 : ℝ) ≤ ((m : ℝ) - 2 * (T.card : ℝ)) * (θ - c) := by
        have hloR : 2 * (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hcθ)
      linarith

/-- The canonical upstream `Cslib.median` (`CslibFrontier.Foundations.Data.Finset.Median`) always
satisfies `IsSampleMedian` for any finite sample `x : Fin m → ℝ`. -/
theorem cslib_median_isSampleMedian {m : ℕ} (x : Fin m → ℝ) :
    IsSampleMedian x (Cslib.median x) := by
  classical
  constructor
  · rw [← card_filter_eq_ncard]
    by_contra hlt
    push Not at hlt
    set T := univ.filter (fun i : Fin m => x i < Cslib.median x)
    have hTne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image T x hTne
    have hsub : T ⊆ univ.filter (fun j : Fin m => x j ≤ x i₀) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hmax j hj⟩
    have hcard : Fintype.card (Fin m) < 2 * (univ.filter (fun j : Fin m => x j ≤ x i₀)).card := by
      have h1 := Finset.card_le_card hsub
      rw [Fintype.card_fin]
      omega
    have hmed := Cslib.median_le hcard
    exact not_lt_of_ge hmed (mem_filter.mp hi₀).2
  · rw [← card_filter_eq_ncard]
    by_contra hlt
    push Not at hlt
    set S := univ.filter (fun i : Fin m => Cslib.median x < x i)
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image S x hSne
    have hsub : S ⊆ univ.filter (fun j : Fin m => x i₀ ≤ x j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hmin j hj⟩
    have hcard : Fintype.card (Fin m) < 2 * (univ.filter (fun j : Fin m => x i₀ ≤ x j)).card := by
      have h1 := Finset.card_le_card hsub
      rw [Fintype.card_fin]
      omega
    have hmed := Cslib.le_median hcard
    exact not_lt_of_ge hmed (mem_filter.mp hi₀).2

/-- Consequently, `Cslib.median x` globally minimizes the empirical absolute loss
`empiricalAbsLoss x` (`main.tex:299`). -/
theorem isMinOn_empiricalAbsLoss_cslib_median {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    IsMinOn (empiricalAbsLoss x) univ (Cslib.median x) :=
  (empiricalAbsLoss_minimized_iff_isSampleMedian hm x (Cslib.median x)).mpr
    (cslib_median_isSampleMedian x)

/-- **Outlier robustness of absolute loss (`main.tex:299`)**: escalating any single sample strictly
above a sample median `θ` to an arbitrarily larger value `y ≥ x i₀` leaves `θ` a sample median
(and thus still a global minimizer of `empiricalAbsLoss`). -/
theorem absLoss_outlier_invariance {m : ℕ} (x : Fin m → ℝ) {θ : ℝ} (hmed : IsSampleMedian x θ)
    {i₀ : Fin m} (hi₀ : θ < x i₀) {y : ℝ} (hy : x i₀ ≤ y) :
    IsSampleMedian (Function.update x i₀ y) θ := by
  have hlt : ({i : Fin m | Function.update x i₀ y i < θ} : Set (Fin m)) =
      {i : Fin m | x i < θ} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    by_cases h : i = i₀
    · subst h; rw [Function.update_self]
      constructor <;> intro hbad <;> linarith
    · rw [Function.update_of_ne h]
  have hgt : ({i : Fin m | θ < Function.update x i₀ y i} : Set (Fin m)) =
      {i : Fin m | θ < x i} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    by_cases h : i = i₀
    · subst h; rw [Function.update_self]
      exact ⟨fun _ => hi₀, fun _ => lt_of_lt_of_le hi₀ hy⟩
    · rw [Function.update_of_ne h]
  exact ⟨by rw [hlt]; exact hmed.1, by rw [hgt]; exact hmed.2⟩

/-! ### 4. Empirical Huber M-estimator convexity, optimality, and bounded outlier influence -/

/-- For `0 ≤ δ`, the empirical Huber risk `empiricalHuberLoss δ x` is convex on `ℝ`. -/
theorem empiricalHuberLoss_convexOn {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (x : Fin m → ℝ) :
    ConvexOn ℝ univ (empiricalHuberLoss δ x) := by
  refine Cslib.MachineLearning.convexOn_empiricalRisk convex_univ fun i => ?_
  have hconv := huberLoss_convexOn hδ
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv => ?_⟩
  have haff : x i - (u * a + v * b) = u * (x i - a) + v * (x i - b) := by
    have h1 : x i = (u + v) * x i := by rw [huv, one_mul]
    linarith
  simpa only [smul_eq_mul, haff] using hconv.2 (mem_univ (x i - a)) (mem_univ (x i - b)) hu hv huv

/-- Exact derivative of the empirical Huber risk `empiricalHuberLoss δ x` at `θ`. -/
theorem empiricalHuberLoss_hasDerivAt {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (x : Fin m → ℝ) (θ : ℝ) :
    HasDerivAt (empiricalHuberLoss δ x) (-(∑ i : Fin m, huberDeriv δ (x i - θ)) / m) θ := by
  have hfun : empiricalHuberLoss δ x = fun c => (∑ i : Fin m, huberLoss δ (x i - c)) / m :=
    funext (empiricalHuberLoss_eq_sum_div δ x)
  rw [hfun]
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun c : ℝ => huberLoss δ (x i - c)) (-huberDeriv δ (x i - θ)) θ := by
    intro i
    have h1 : HasDerivAt (fun c : ℝ => x i - c) (-1) θ := by
      simpa using (hasDerivAt_const θ (x i)).fun_sub (hasDerivAt_id θ)
    have h2 : HasDerivAt (fun c : ℝ => huberLoss δ (x i - c))
        (huberDeriv δ (x i - θ) * -1) θ :=
      HasDerivAt.comp θ (huberLoss_hasDerivAt hδ (x i - θ)) h1
    simpa [mul_neg_one] using h2
  have hsum : HasDerivAt (fun c : ℝ => ∑ i : Fin m, huberLoss δ (x i - c))
      (∑ i : Fin m, -huberDeriv δ (x i - θ)) θ :=
    HasDerivAt.fun_sum fun i _ => hterm i
  simpa [sum_neg_distrib] using hsum.div_const (m : ℝ)

/-- First-order characterization of Huber M-estimators: for `0 < m` and `0 ≤ δ`, `θ` globally
minimizes `empiricalHuberLoss δ x` iff the empirical Huber score vanishes at `θ`. -/
theorem empiricalHuberLoss_isMinOn_iff_sum_deriv_eq_zero {δ : ℝ} (hδ : 0 ≤ δ)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (θ : ℝ) :
    IsMinOn (empiricalHuberLoss δ x) univ θ ↔ ∑ i : Fin m, huberDeriv δ (x i - θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd := empiricalHuberLoss_hasDerivAt hδ x θ
  constructor
  · intro hmin
    have hloc : IsLocalMin (empiricalHuberLoss δ x) θ := hmin.isLocalMin Filter.univ_mem
    have h0 := hloc.hasDerivAt_eq_zero hd
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.resolve_right hmR
  · intro hsum
    rw [isMinOn_univ_iff]
    intro u
    have hconv := empiricalHuberLoss_convexOn hδ x
    have hd0 : HasDerivAt (empiricalHuberLoss δ x) 0 θ := by
      simpa [hsum] using hd
    rcases lt_trichotomy u θ with hlt | rfl | hgt
    · have hsl := ConvexOn.slope_le_of_hasDerivAt hconv (mem_univ u) (mem_univ θ) hlt hd0
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · exact le_rfl
    · have hsl := ConvexOn.deriv_le_slope hconv (mem_univ θ) (mem_univ u) hgt hd0.differentiableAt
      rw [hd0.deriv, slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith

/-- Existence of a global Huber M-estimator inside the sample range `[min x, max x]` for any
nonempty finite sample `x` and `0 ≤ δ`. -/
theorem exists_min_empiricalHuberLoss {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) :
    ∃ θ ∈ Icc (univ.inf' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) x)
        (univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) x),
      IsMinOn (empiricalHuberLoss δ x) univ θ := by
  have hne : (univ : Finset (Fin m)).Nonempty :=
    univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  set a := univ.inf' hne x
  set b := univ.sup' hne x
  have hab : a ≤ b := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact (inf'_le x hi₀).trans (le_sup' x hi₀)
  have hcont : Continuous (empiricalHuberLoss δ x) :=
    continuous_iff_continuousAt.mpr fun c => (empiricalHuberLoss_hasDerivAt hδ x c).continuousAt
  obtain ⟨θ, hθmem, hθmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont.continuousOn
  refine ⟨θ, hθmem, fun c _ => ?_⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hc : c ∈ Icc a b
  · exact hθmin hc
  · rcases lt_or_ge c a with hca | hac
    · have hle_a : empiricalHuberLoss δ x a ≤ empiricalHuberLoss δ x c := by
        rw [empiricalHuberLoss_eq_sum_div, empiricalHuberLoss_eq_sum_div,
          div_le_div_iff_of_pos_right hmpos]
        refine sum_le_sum fun i _ => ?_
        have hxa : a ≤ x i := inf'_le x (mem_univ i)
        exact huberLoss_mono_nonneg hδ (sub_nonneg.mpr hxa) (by linarith)
      exact (hθmin (left_mem_Icc.mpr hab)).trans hle_a
    · have hbc : b < c := by
        by_contra hle
        exact hc ⟨hac, not_lt.mp hle⟩
      have hle_b : empiricalHuberLoss δ x b ≤ empiricalHuberLoss δ x c := by
        rw [empiricalHuberLoss_eq_sum_div, empiricalHuberLoss_eq_sum_div,
          div_le_div_iff_of_pos_right hmpos]
        refine sum_le_sum fun i _ => ?_
        have hxb : x i ≤ b := le_sup' x (mem_univ i)
        rw [← huberLoss_neg δ (x i - b), ← huberLoss_neg δ (x i - c)]
        exact huberLoss_mono_nonneg hδ (by linarith) (by linarith)
      exact (hθmin (right_mem_Icc.mpr hab)).trans hle_b

/-- **Bounded influence of a single outlier on the Huber loss gradient (`main.tex:299`)**:
corrupting any single observation `x i₀` to an arbitrary outlier `y : ℝ` changes the empirical
Huber gradient at `θ` by at most `2 * δ / m`, independent of `|y|`. -/
theorem empiricalHuberLoss_deriv_single_outlier_bound {δ : ℝ} (hδ : 0 ≤ δ)
    {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i₀ : Fin m) (y θ : ℝ) :
    |deriv (empiricalHuberLoss δ (Function.update x i₀ y)) θ -
        deriv (empiricalHuberLoss δ x) θ| ≤ 2 * δ / m := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [(empiricalHuberLoss_hasDerivAt hδ (Function.update x i₀ y) θ).deriv,
    (empiricalHuberLoss_hasDerivAt hδ x θ).deriv]
  have hsum :
      ∑ i : Fin m, huberDeriv δ (Function.update x i₀ y i - θ) -
        ∑ i : Fin m, huberDeriv δ (x i - θ) =
        huberDeriv δ (y - θ) - huberDeriv δ (x i₀ - θ) := by
    rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _ (mem_univ i₀)]
    rw [Function.update_self]
    have hcongr :
        ∑ i ∈ univ.erase i₀, huberDeriv δ (Function.update x i₀ y i - θ) =
          ∑ i ∈ univ.erase i₀, huberDeriv δ (x i - θ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [hcongr]
    ring
  have hrew :
      -(∑ i : Fin m, huberDeriv δ (Function.update x i₀ y i - θ)) / m -
          (-(∑ i : Fin m, huberDeriv δ (x i - θ)) / m) =
        -(huberDeriv δ (y - θ) - huberDeriv δ (x i₀ - θ)) / m := by
    rw [← hsum]
    ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hmpos]
  refine div_le_div_of_nonneg_right ?_ hmpos.le
  calc
    |huberDeriv δ (y - θ) - huberDeriv δ (x i₀ - θ)|
        ≤ |huberDeriv δ (y - θ)| + |huberDeriv δ (x i₀ - θ)| := abs_sub _ _
    _ ≤ δ + δ := add_le_add (abs_huberDeriv_le hδ _) (abs_huberDeriv_le hδ _)
    _ = 2 * δ := by ring

end Papers.arxiv_2403_10790

end
