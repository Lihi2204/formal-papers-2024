module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_11874.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Methodology and Unified Runtime Asymptotics (§3 of `arXiv:2410.11874`)

This module formalizes Section 3 (*Methodology*) of `arXiv:2410.11874` together with the general
`M`-cell continuous and discrete worst-case and hyperbolic-model average-case complexity identities
instantiated across 1D (`M = n`), 2D (`M = n^2`), and 3D (`M = n^3`) systems:

* **§3.1 Traversal probability scalar fields and average cluster-size estimators**: full dihedral
  symmetry of `dfsScalarField2D` (`main.tex:1389–1400`), exact BFS double integral `4 / ln^2 p`
  (`main.tex:1361`), exact octant and full-plane improper double integral
  `∫_{ℝ^2} f(x, y, p) = 2 / (3 ln^2 p)` (`main.tex:1385–1458`), exact discrete double series
  `∑_{x, y ∈ ℤ} f(x, y, p) = c1Raw2D p` and its 8-octant geometric decomposition
  (`main.tex:1482–1519`), high-occupancy asymptotic equivalence
  `lim_{p → 1⁻} c1Raw2D p / c0Raw2D p = 1` (`main.tex:1541–1545`), and image-range normalization
  `c0Hat2D` and `c1Hat2D` (`main.tex:1551–1558`).
* **§3.2–3.4 Expected occupied elements and stopping-time expectation**: recurrence and closed form
  of `expectedElements`, exact Stirling second-kind first-moment agreement `Ê(i) = E(i)`
  (`main.tex:1701–1736`), explicit polynomial evaluations for iterations `i = 0, 1, ..., 10`
  (`main.tex:1705–1718`), bounds on `terminationCDF`, and the discrete stopping-time tail-sum
  expectation theorem (`main.tex:1749–1764`).
* **§3.5 Best-case complexity analysis**: recurrence closed form `q(x) = 2^x - 2` (OEIS A095121,
  `main.tex:1803`), finite-segment sum `T_best(n, λ) = n (λ + 2^(1 - λ) - 3 / 2)`
  (`main.tex:1816`), logarithmic segment thresholds and equivalence
  `lim_{n → ∞} log_2(n / 2 + 2) / log_2(n + 2) = 1` (`main.tex:1821–1832`), best-case runtime
  `T_best(n) = n (log_2 n + 2 / n - 3 / 2) = Θ(n log n)` (`main.tex:1836`), total segment
  insertions `∑_{x=1}^λ g(x) = n (1 - 2^(-λ))` giving `n - 1` at `λ = log_2 n`
  (`main.tex:1841–1847`), and best-case cluster-size profile (`main.tex:1851`).
* **General `M`-cell continuous and discrete worst-case and model average-case complexity**: exact
  closed-form integrals and finite sums for `worstCaseIterCost` and `avgCaseIterCost`, quadratic
  coupon-collector worst-case limits `T_worst(M) / M^2 → 1 / 2` and
  `T_worst(M) / (M H_M)^2 → 0`, full coupon-collector average-case limit
  `T_avg(M, M H_M) / (M H_M) → 1`, and linear-horizon average-case equivalence
  `T_avg(M_n, I_n) / I_n → 1` whenever `I_n → ∞` and `I_n = O(M_n)`.
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! ### Reusable 1D Exponential/Power Integrals and Geometric Series Helpers -/

/-- Exact improper half-line integral `∫ x in (a, ∞), p^(c x) = -p^(c a) / (c ln p)` for
`0 < p < 1` and `c > 0`. -/
theorem integral_Ioi_rpow_mul {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ p ^ (c * x)) (Set.Ioi a) ∧
      (∫ x in Set.Ioi a, p ^ (c * x)) = -(p ^ (c * a)) / (c * Real.log p) := by
  have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
  have hlog_ne : Real.log p ≠ 0 := hlog.ne
  have hden : c * Real.log p ≠ 0 := mul_ne_zero hc.ne' hlog_ne
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ p ^ (c * t) / (c * Real.log p)) (p ^ (c * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    exact ((hlin.const_rpow hp0).div_const (c * Real.log p)).congr_deriv (by field_simp)
  have hnn : ∀ x ∈ Set.Ioi a, 0 ≤ p ^ (c * x) := fun x _ ↦ Real.rpow_nonneg hp0.le _
  have hlim : Tendsto (fun t : ℝ ↦ p ^ (c * t) / (c * Real.log p)) atTop (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ ↦ p ^ (c * t)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one p (by linarith) hp1).comp
        (tendsto_id.const_mul_atTop' hc)
    simpa using hr.div_const (c * Real.log p)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim, zero_sub, neg_div]

/-- Exact full-line integral `∫ x : ℝ, p^(c |x|) = -2 / (c ln p)` for `0 < p < 1` and `c > 0`. -/
theorem integral_rpow_mul_abs {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ p ^ (c * |x|)) ∧
      (∫ x : ℝ, p ^ (c * |x|)) = -2 / (c * Real.log p) := by
  have hpos := integral_Ioi_rpow_mul hp0 hp1 hc 0
  have hcongr_pos : Set.EqOn (fun x : ℝ ↦ p ^ (c * |x|)) (fun x : ℝ ↦ p ^ (c * x)) (Set.Ioi 0) :=
    fun x hx ↦ by simp [abs_of_pos (Set.mem_Ioi.mp hx)]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ p ^ (c * |x|)) (Set.Ioi 0) :=
    hpos.1.congr_fun hcongr_pos.symm measurableSet_Ioi
  have hint_neg : IntegrableOn (fun x : ℝ ↦ p ^ (c * |x|)) (Set.Iic 0) := by
    have hm : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    have hcomp := (hm.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
      hint_pos
    rw [hpre] at hcomp
    have hiio : IntegrableOn (fun x : ℝ ↦ p ^ (c * |x|)) (Set.Iio 0) :=
      hcomp.congr_fun (fun x _ ↦ by simp [Function.comp_apply, abs_neg]) measurableSet_Iio
    exact hiio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint_all : Integrable (fun x : ℝ ↦ p ^ (c * |x|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hint_neg.union hint_pos
  refine ⟨hint_all, ?_⟩
  have hneg_eq : (∫ x in Set.Iic (0 : ℝ), p ^ (c * |x|)) =
      ∫ x in Set.Ioi (0 : ℝ), p ^ (c * |x|) := by
    simpa only [neg_zero, abs_neg, integral_Iic_eq_integral_Iio] using
      (integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ p ^ (c * |x|))).symm
  rw [← integral_add_compl measurableSet_Iic hint_all, Set.compl_Iic, hneg_eq]
  have hval : (∫ x in Set.Ioi (0 : ℝ), p ^ (c * |x|)) = -1 / (c * Real.log p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_pos, hpos.2, mul_zero, Real.rpow_zero]
  rw [hval]
  ring

/-- For any even summable function `g : ℤ → ℝ`, `∑' x : ℤ, g x = g 0 + 2 * ∑' n : ℕ, g (n + 1)`. -/
theorem tsum_int_of_even {g : ℤ → ℝ} (hg : Summable g) (heven : ∀ x : ℤ, g (-x) = g x) :
    (∑' x : ℤ, g x) = g 0 + 2 * ∑' n : ℕ, g ((n : ℤ) + 1) := by
  have hpos : Summable (fun n : ℕ ↦ g ((n : ℤ) + 1)) :=
    hg.comp_injective fun _ _ h ↦ by omega
  have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    hg.comp_injective fun _ _ h ↦ by omega
  rw [(hpos.hasSum.of_add_one_of_neg_add_one hneg.hasSum).tsum_eq]
  simp_rw [heven]
  ring

/-- Slope limit `lim_{p → 1⁻} ln(p) / (p - 1) = 1` (`main.tex:1545`). -/
theorem tendsto_log_div_sub_one_nhdsLT :
    Tendsto (fun p : ℝ ↦ Real.log p / (p - 1)) (𝓝[<] 1) (𝓝 1) := by
  have hd := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)).mono_left
    (nhdsWithin_mono 1 fun x hx ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Iio.mp hx).ne)
  have hd' : Tendsto (slope Real.log 1) (𝓝[<] 1) (𝓝 1) := by simpa only [inv_one] using hd
  exact hd'.congr fun p ↦ by simp [slope_def_field]

/-! ### §3.1 2D Traversal Scalar Fields and Cluster-Size Estimators (`main.tex:1361–1558`) -/

/-- **Dihedral Symmetries and Principal-Octant Exponent of `dfsScalarField2D`**
(`main.tex:1389–1418`): `f(x, y, p)` is invariant under `x ↦ -x`, `y ↦ -y`, and `(x, y) ↦ (y, x)`,
takes value `1` at the origin, equals `p^(3 |x|)` on the coordinate axes and `p^(4 |x|)` on the
diagonals `y = ±x`, and reduces to `p^(3 x + y)` on the octant `0 ≤ y ≤ x`. -/
theorem dfsScalarField2D_symmetries (p x y : ℝ) :
    dfsScalarField2D p (-x) y = dfsScalarField2D p x y ∧
      dfsScalarField2D p x (-y) = dfsScalarField2D p x y ∧
      dfsScalarField2D p y x = dfsScalarField2D p x y ∧
      dfsScalarField2D p 0 0 = 1 ∧
      dfsScalarField2D p x 0 = p ^ (3 * |x|) ∧
      dfsScalarField2D p x x = p ^ (4 * |x|) ∧
      (0 ≤ y → y ≤ x → dfsScalarField2D p x y = p ^ (3 * x + y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hy hyx ↦ ?_⟩
  · simp only [dfsScalarField2D_eq_rpow, abs_neg]
    congr 1
    rw [show -x + y = -(x - y) by ring, show -x - y = -(x + y) by ring, abs_neg, abs_neg]; ring
  · simp only [dfsScalarField2D_eq_rpow, abs_neg]
    congr 1
    rw [show x + -y = x - y by ring, show x - -y = x + y by ring]; ring
  · simp only [dfsScalarField2D_eq_rpow]
    congr 1
    rw [add_comm y x, abs_sub_comm y x]; ring
  · simp [dfsScalarField2D_eq_rpow]
  · simp only [dfsScalarField2D_eq_rpow, abs_zero, add_zero, sub_zero]
    congr 1; ring
  · simp only [dfsScalarField2D_eq_rpow, sub_self, abs_zero, add_zero, ← two_mul,
      abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    congr 1; ring
  · simp only [dfsScalarField2D_eq_rpow, abs_of_nonneg hy, abs_of_nonneg (hy.trans hyx),
      abs_of_nonneg (by linarith : 0 ≤ x + y), abs_of_nonneg (by linarith : 0 ≤ x - y)]
    congr 1; ring

/-- Exact double integral of the 2D BFS traversal field `∫_{ℝ^2} p^(|x| + |y|) = 4 / ln^2 p`
(`main.tex:1361`). -/
theorem integral_bfsScalarField2D {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ z : ℝ × ℝ, bfsScalarField2D p z.1 z.2) = 4 / Real.log p ^ 2 := by
  have h1 := integral_rpow_mul_abs hp0 hp1 one_pos
  simp only [one_mul] at h1
  have hprod : (fun z : ℝ × ℝ ↦ bfsScalarField2D p z.1 z.2) =
      fun z : ℝ × ℝ ↦ p ^ |z.1| * p ^ |z.2| :=
    funext fun z ↦ Real.rpow_add hp0 |z.1| |z.2|
  rw [hprod, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ p ^ |x|) (fun y : ℝ ↦ p ^ |y|), h1.2]
  ring

/-- **Continuous 2D Cluster-Size Estimator Integral** (`main.tex:1385–1458`): for `0 < p < 1`, both
`8 * ∫_{x > 0} ∫_0^x p^(3 x + y) dy dx` and the full-plane Bochner integral
`∫ z : ℝ × ℝ, dfsScalarField2D p z.1 z.2` equal `c0Raw2D p = 2 / (3 * ln^2 p)`. -/
theorem integral_dfsScalarField2D {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    8 * (∫ x in Set.Ioi (0 : ℝ), ∫ y in (0 : ℝ)..x, p ^ (3 * x + y)) = c0Raw2D p ∧
      Integrable (fun z : ℝ × ℝ ↦ dfsScalarField2D p z.1 z.2) ∧
      (∫ z : ℝ × ℝ, dfsScalarField2D p z.1 z.2) = c0Raw2D p := by
  have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
  have hlog_ne : Real.log p ≠ 0 := hlog.ne
  have hinner_oct : ∀ x : ℝ, 0 < x →
      (∫ y in (0 : ℝ)..x, p ^ (3 * x + y)) = (p ^ (4 * x) - p ^ (3 * x)) / Real.log p := by
    intro x hx
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ p ^ (3 * x + t) / Real.log p) (p ^ (3 * x + y)) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ ↦ 3 * x + t) 1 y :=
        (hasDerivAt_id y).const_add (3 * x)
      convert (hlin.const_rpow hp0).div_const (Real.log p) using 1
      field_simp
    have hci : IntervalIntegrable (fun y : ℝ ↦ p ^ (3 * x + y)) volume 0 x :=
      ((Real.continuous_const_rpow hp0.ne').comp
        (continuous_const.add continuous_id)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, add_zero,
      show 3 * x + x = 4 * x by ring, sub_div]
  have hi3 := integral_Ioi_rpow_mul hp0 hp1 (by norm_num : (0 : ℝ) < 3) 0
  have hi4 := integral_Ioi_rpow_mul hp0 hp1 (by norm_num : (0 : ℝ) < 4) 0
  simp only [mul_zero, Real.rpow_zero] at hi3 hi4
  have hoct : 8 * (∫ x in Set.Ioi (0 : ℝ), ∫ y in (0 : ℝ)..x, p ^ (3 * x + y)) = c0Raw2D p := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), ∫ y in (0 : ℝ)..x, p ^ (3 * x + y)) =
        ∫ x in Set.Ioi (0 : ℝ), (p ^ (4 * x) - p ^ (3 * x)) / Real.log p :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hinner_oct x (Set.mem_Ioi.mp hx)
    rw [hcongr, integral_div, integral_sub hi4.1 hi3.1, hi4.2, hi3.2, c0Raw2D_eq_div]; field_simp
    ring
  -- Integrability on `ℝ × ℝ` follows from comparison with `bfsScalarField2D` (`p^(|x|+|y|)`)
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ dfsScalarField2D p z.1 z.2) := by
    have h1 := (integral_rpow_mul_abs hp0 hp1 one_pos).1
    simp only [one_mul] at h1
    have hbfs : Integrable (fun z : ℝ × ℝ ↦ p ^ |z.1| * p ^ |z.2|) := h1.mul_prod h1
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ dfsScalarField2D p z.1 z.2) volume := by
      refine Continuous.aestronglyMeasurable ?_
      simp_rw [dfsScalarField2D_eq_rpow]
      fun_prop
    refine hbfs.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, dfsScalarField2D_eq_rpow, abs_of_nonneg (Real.rpow_nonneg hp0.le _),
      ← Real.rpow_add hp0]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le
      (by linarith [abs_nonneg (z.1 + z.2), abs_nonneg (z.1 - z.2)])
  refine ⟨hoct, hint_prod, ?_⟩
  -- Compute slice integral `g x = ∫ y : ℝ, dfsScalarField2D p x y` for `x > 0`
  have hslice_pos : ∀ x : ℝ, 0 < x →
      (∫ y : ℝ, dfsScalarField2D p x y) =
        2 * ((2 / 3) * p ^ (4 * x) - p ^ (3 * x)) / Real.log p := by
    intro x hx
    have hint_y : Integrable (fun y : ℝ ↦ dfsScalarField2D p x y) := by
      have h1 := (integral_rpow_mul_abs hp0 hp1 one_pos).1
      simp only [one_mul] at h1
      refine h1.mono' (by simp_rw [dfsScalarField2D_eq_rpow]; exact (by fun_prop : Continuous
        _).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, dfsScalarField2D_eq_rpow, abs_of_nonneg (Real.rpow_nonneg hp0.le _)]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le
        (by linarith [abs_nonneg x, abs_nonneg (x + y), abs_nonneg (x - y)])
    have hy_neg : (∫ y in Set.Iic (0 : ℝ), dfsScalarField2D p x y) =
        ∫ y in Set.Ioi (0 : ℝ), dfsScalarField2D p x y := by
      simpa only [neg_zero, (dfsScalarField2D_symmetries p x _).2.1] using
        (integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ ↦ dfsScalarField2D p x y)).symm
    rw [← integral_add_compl measurableSet_Iic hint_y, Set.compl_Iic, hy_neg, ← two_mul]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      hint_y.integrableOn hint_y.integrableOn]
    have hpart1 : (∫ y in Set.Ioc (0 : ℝ) x, dfsScalarField2D p x y) =
        (p ^ (4 * x) - p ^ (3 * x)) / Real.log p := by
      have hc1 : (∫ y in Set.Ioc (0 : ℝ) x, dfsScalarField2D p x y) =
          ∫ y in Set.Ioc (0 : ℝ) x, p ^ (3 * x + y) :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          (dfsScalarField2D_symmetries p x y).2.2.2.2.2.2 hy.1.le hy.2
      rw [hc1, ← intervalIntegral.integral_of_le hx.le, hinner_oct x hx]
    have hpart2 : (∫ y in Set.Ioi x, dfsScalarField2D p x y) =
        -(p ^ (4 * x)) / (3 * Real.log p) := by
      have hc2 : (∫ y in Set.Ioi x, dfsScalarField2D p x y) =
          ∫ y in Set.Ioi x, p ^ x * p ^ (3 * y) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hyx : x < y := Set.mem_Ioi.mp hy
        rw [(dfsScalarField2D_symmetries p y x).2.2.1,
          (dfsScalarField2D_symmetries p y x).2.2.2.2.2.2 hx.le hyx.le,
          add_comm, Real.rpow_add hp0]
      rw [hc2, integral_const_mul, (integral_Ioi_rpow_mul hp0 hp1 (by norm_num) x).2,
        show p ^ x * (-p ^ (3 * x) / (3 * Real.log p)) =
          -(p ^ x * p ^ (3 * x)) / (3 * Real.log p) by ring,
        ← Real.rpow_add hp0, show x + 3 * x = 4 * x by ring]
    rw [hpart1, hpart2]; field_simp
    ring
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hint_prod]
  have hint_g : Integrable (fun x : ℝ ↦ ∫ y : ℝ, dfsScalarField2D p x y) :=
    hint_prod.integral_prod_left
  have heven_g : ∀ x : ℝ, (∫ y : ℝ, dfsScalarField2D p (-x) y) =
      ∫ y : ℝ, dfsScalarField2D p x y := fun x ↦ by
    simp_rw [(dfsScalarField2D_symmetries p x _).1]
  have hx_neg : (∫ x in Set.Iic (0 : ℝ), ∫ y : ℝ, dfsScalarField2D p x y) =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y : ℝ, dfsScalarField2D p x y := by
    simpa only [neg_zero, heven_g] using
      (integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ ∫ y : ℝ, dfsScalarField2D p x y)).symm
  rw [← integral_add_compl measurableSet_Iic hint_g, Set.compl_Iic, hx_neg, ← two_mul]
  have hcongr_x : (∫ x in Set.Ioi (0 : ℝ), ∫ y : ℝ, dfsScalarField2D p x y) =
      ∫ x in Set.Ioi (0 : ℝ), (2 / Real.log p) * ((2 / 3) * p ^ (4 * x) - p ^ (3 * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hslice_pos x (Set.mem_Ioi.mp hx)]; ring
  rw [hcongr_x, integral_const_mul, integral_sub (hi4.1.const_mul _) hi3.1,
    integral_const_mul, hi4.2, hi3.2, c0Raw2D_eq_div]
  field_simp
  ring

/-- **Discrete 2D Cluster-Size Estimator Series** (`main.tex:1482–1519`): for `0 < p < 1`, both the
8-octant geometric decomposition (`main.tex:1487, 1514`) and the exact double series
`∑_{x ∈ ℤ} ∑_{y ∈ ℤ} f(x, y, p)` equal `c1Raw2D p` (`main.tex:1518`). -/
theorem tsum_dfsScalarField2D {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    8 * (∑' m : ℕ, ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y)) +
        4 * ((∑' k : ℕ, p ^ (3 * (k + 1))) + (∑' k : ℕ, p ^ (4 * (k + 1)))) + 1 =
      c1Raw2D p ∧
    (∑' x : ℤ, ∑' y : ℤ, dfsScalarField2D p (x : ℝ) (y : ℝ)) = c1Raw2D p := by
  have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hp4 : p ^ 4 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hp_ne1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have h1p3 : 1 - p ^ 3 ≠ 0 := sub_ne_zero.mpr hp3.ne'
  have h1p4 : 1 - p ^ 4 ≠ 0 := sub_ne_zero.mpr hp4.ne'
  have hden_pos : 0 < (p - 1) ^ 2 * (p ^ 2 + 1) * (p ^ 2 + p + 1) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hp_ne1) (by positivity)) (by positivity)
  have hsum3 : HasSum (fun k : ℕ ↦ p ^ (3 * (k + 1))) (p ^ 3 / (1 - p ^ 3)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity) hp3).mul_left (p ^ 3)
    exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun k ↦ by
      rw [← pow_mul, ← pow_add]; congr 1; ring
  have hsum4 : HasSum (fun k : ℕ ↦ p ^ (4 * (k + 1))) (p ^ 4 / (1 - p ^ 4)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity) hp4).mul_left (p ^ 4)
    exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun k ↦ by
      rw [← pow_mul, ← pow_add]; congr 1; ring
  have hinner_fin : ∀ m : ℕ,
      ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y) =
        (p ^ (4 * (m + 2)) - p ^ (3 * (m + 2) + 1)) / (p - 1) := by
    intro m
    have hbij : ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y) =
        p ^ (3 * (m + 2) + 1) * ∑ j ∈ range (m + 1), p ^ j := by
      rw [mul_sum]
      refine sum_bij (fun y _ ↦ y - 1) (fun y hy ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
        fun y hy ↦ ?_
      · have := mem_Icc.mp hy; exact mem_range.mpr (by omega)
      · have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
      · have := mem_Icc.mp hy; rw [← pow_add]; congr 1; omega
    rw [hbij, geom_sum_eq hp1.ne (m + 1), mul_div_assoc', mul_sub, ← pow_add, mul_one,
      show 3 * (m + 2) + 1 + (m + 1) = 4 * (m + 2) by omega]
  have hoct_has : HasSum (fun m : ℕ ↦ ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y))
      ((p ^ 8 / (1 - p ^ 4) - p ^ 7 / (1 - p ^ 3)) / (p - 1)) := by
    have hs4 : HasSum (fun m : ℕ ↦ p ^ (4 * (m + 2))) (p ^ 8 / (1 - p ^ 4)) := by
      have hg := (hasSum_geometric_of_lt_one (by positivity) hp4).mul_left (p ^ 8)
      exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun m ↦ by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    have hs3 : HasSum (fun m : ℕ ↦ p ^ (3 * (m + 2) + 1)) (p ^ 7 / (1 - p ^ 3)) := by
      have hg := (hasSum_geometric_of_lt_one (by positivity) hp3).mul_left (p ^ 7)
      exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun m ↦ by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    exact ((hs4.sub hs3).div_const (p - 1)).congr_fun fun m ↦ by rw [hinner_fin m, sub_div]
  have hoct_eq :
      8 * (∑' m : ℕ, ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y)) +
          4 * ((∑' k : ℕ, p ^ (3 * (k + 1))) + (∑' k : ℕ, p ^ (4 * (k + 1)))) + 1 =
        c1Raw2D p := by
    rw [hoct_has.tsum_eq, hsum3.tsum_eq, hsum4.tsum_eq, c1Raw2D_eq_div]
    have hf3 : 1 - p ^ 3 = -(p - 1) * (p ^ 2 + p + 1) := by ring
    have hf4 : 1 - p ^ 4 = -(p - 1) * (p + 1) * (p ^ 2 + 1) := by ring
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hp2_ne : p ^ 2 + 1 ≠ 0 := by positivity
    have hq_ne : p ^ 2 + p + 1 ≠ 0 := by positivity
    rw [hf3, hf4]; field_simp
    ring
  refine ⟨hoct_eq, ?_⟩
  -- Summability of `y ↦ f(p, x, y)` and exact formula for each `x : ℤ`
  have hsum_y : ∀ x : ℤ, Summable (fun y : ℤ ↦ dfsScalarField2D p (x : ℝ) (y : ℝ)) := by
    intro x
    have hbase : Summable (fun y : ℤ ↦ p ^ (y.natAbs : ℕ)) := by
      have hg : Summable (fun n : ℕ ↦ p ^ n) := summable_geometric_of_lt_one hp0.le hp1
      exact Summable.of_nat_of_neg (hg.congr fun n ↦ by simp) (hg.congr fun n ↦ by simp)
    refine hbase.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hp0.le _) fun y ↦ ?_
    rw [← Real.rpow_natCast, dfsScalarField2D_eq_rpow]
    have hyabs : ((y.natAbs : ℕ) : ℝ) = |(y : ℝ)| := by simp
    rw [hyabs]; exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le
      (by linarith [abs_nonneg (x : ℝ), abs_nonneg ((x : ℝ) + y), abs_nonneg ((x : ℝ) - y)])
  have hrow0 : (∑' y : ℤ, dfsScalarField2D p 0 (y : ℝ)) = 1 + 2 * (p ^ 3 / (1 - p ^ 3)) := by
    have hs0 : Summable (fun y : ℤ ↦ dfsScalarField2D p 0 (y : ℝ)) := by simpa using hsum_y 0
    rw [tsum_int_of_even hs0 fun y ↦ by
      rw [Int.cast_neg]; exact (dfsScalarField2D_symmetries p 0 (y : ℝ)).2.1]
    rw [Int.cast_zero, (dfsScalarField2D_symmetries p 0 0).2.2.2.1]
    congr 2
    rw [← hsum3.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [(dfsScalarField2D_symmetries p ((k : ℝ) + 1) 0).2.2.1,
      (dfsScalarField2D_symmetries p ((k : ℝ) + 1) 0).2.2.2.2.1,
      abs_of_nonneg (by positivity), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hrow_pos : ∀ k : ℕ,
      (∑' y : ℤ, dfsScalarField2D p (((k : ℤ) + 1 : ℤ) : ℝ) (y : ℝ)) =
        p ^ (3 * (k + 1)) + 2 * p ^ (4 * (k + 1)) +
          2 * (p ^ (4 * (k + 1)) - p ^ (3 * (k + 1) + 1)) / (p - 1) +
          2 * p ^ (4 * (k + 1) + 3) / (1 - p ^ 3) := by
    intro k
    set x : ℝ := (k : ℝ) + 1
    have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = x := by simp [x]
    rw [tsum_int_of_even (g := fun y : ℤ ↦ dfsScalarField2D p (((k : ℤ) + 1 : ℤ) : ℝ) (y : ℝ))
      (hsum_y ((k : ℤ) + 1)) fun y ↦ by
        rw [Int.cast_neg]; exact (dfsScalarField2D_symmetries p _ (y : ℝ)).2.1]
    simp only [Int.cast_zero, Int.cast_add, Int.cast_natCast, Int.cast_one]
    change dfsScalarField2D p x 0 + 2 * ∑' n : ℕ, dfsScalarField2D p x ((n : ℝ) + 1) = _
    have hx0 : dfsScalarField2D p x 0 = p ^ (3 * (k + 1)) := by
      rw [(dfsScalarField2D_symmetries p x 0).2.2.2.2.1, abs_of_pos (by positivity : 0 < x),
        ← Real.rpow_natCast]
      congr 1; simp only [x]; push_cast; ring
    have hpos_s : Summable (fun j : ℕ ↦ dfsScalarField2D p x ((j : ℝ) + 1)) := by
      have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) + 1) :=
        fun _ _ h ↦ Int.ofNat.inj (add_right_cancel h)
      have hs := (hsum_y ((k : ℤ) + 1)).comp_injective hinj
      exact hs.congr fun j ↦ by simp [Function.comp_apply, hcast]
    rw [← hpos_s.sum_add_tsum_nat_add (k + 1), sum_range_succ]
    have hdiag : dfsScalarField2D p x x = p ^ (4 * (k + 1)) := by
      rw [(dfsScalarField2D_symmetries p x x).2.2.2.2.2.1, abs_of_pos (by positivity : 0 < x),
        ← Real.rpow_natCast]
      congr 1; simp only [x]; push_cast; ring
    have hbelow : ∑ j ∈ range k, dfsScalarField2D p x ((j : ℝ) + 1) =
        (p ^ (4 * (k + 1)) - p ^ (3 * (k + 1) + 1)) / (p - 1) := by
      have hc : ∑ j ∈ range k, dfsScalarField2D p x ((j : ℝ) + 1) =
          p ^ (3 * (k + 1) + 1) * ∑ j ∈ range k, p ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : (j : ℝ) + 1 ≤ x := by
          have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
          simp only [x]; linarith
        rw [(dfsScalarField2D_symmetries p x ((j : ℝ) + 1)).2.2.2.2.2.2 (by positivity) hjk,
          ← pow_add, ← Real.rpow_natCast]
        congr 1; simp only [x]; push_cast; ring
      rw [hc, geom_sum_eq hp1.ne k, mul_div_assoc', mul_sub, ← pow_add, mul_one,
        show 3 * (k + 1) + 1 + k = 4 * (k + 1) by omega]
    have habove : (∑' r : ℕ, dfsScalarField2D p x (((r + (k + 1) : ℕ) : ℝ) + 1)) =
        p ^ (4 * (k + 1) + 3) / (1 - p ^ 3) := by
      have hs : HasSum (fun r : ℕ ↦ dfsScalarField2D p x (((r + (k + 1) : ℕ) : ℝ) + 1))
          (p ^ (4 * (k + 1) + 3) / (1 - p ^ 3)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hp3).mul_left (p ^ (4 * (k + 1) + 3))
        refine (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun r ↦ ?_
        set y : ℝ := ((r + (k + 1) : ℕ) : ℝ) + 1
        have hxy : x ≤ y := by simp only [x, y]; push_cast; linarith
        change dfsScalarField2D p x y = _
        rw [(dfsScalarField2D_symmetries p y x).2.2.1,
          (dfsScalarField2D_symmetries p y x).2.2.2.2.2.2 (by positivity) hxy,
          ← pow_mul, ← pow_add, ← Real.rpow_natCast]
        congr 1; simp only [x, y]; push_cast; ring
      exact hs.tsum_eq
    change dfsScalarField2D p x 0 + 2 * ((∑ j ∈ range k, dfsScalarField2D p x ((j : ℝ) + 1)) +
      dfsScalarField2D p x x + ∑' r : ℕ, dfsScalarField2D p x (((r + (k + 1) : ℕ) : ℝ) + 1)) = _
    rw [hx0, hbelow, hdiag, habove]; ring
  have hs_pos_x : HasSum
      (fun k : ℕ ↦ ∑' y : ℤ, dfsScalarField2D p (((k : ℤ) + 1 : ℤ) : ℝ) (y : ℝ))
      (p ^ 3 / (1 - p ^ 3) + 2 * (p ^ 4 / (1 - p ^ 4)) +
        2 * (p ^ 4 / (1 - p ^ 4) - p * (p ^ 3 / (1 - p ^ 3))) / (p - 1) +
        2 * (p ^ 3 * (p ^ 4 / (1 - p ^ 4))) / (1 - p ^ 3)) := by
    have hs3p : HasSum (fun k : ℕ ↦ p ^ (3 * (k + 1) + 1)) (p * (p ^ 3 / (1 - p ^ 3))) :=
      (hsum3.mul_left p).congr_fun fun k ↦ by rw [← pow_succ']
    have hs4p : HasSum (fun k : ℕ ↦ p ^ (4 * (k + 1) + 3)) (p ^ 3 * (p ^ 4 / (1 - p ^ 4))) := by
      refine (hsum4.mul_left (p ^ 3)).congr_fun fun k ↦ by rw [← pow_add]; congr 1; ring
    have hcomb := ((hsum3.add (hsum4.mul_left 2)).add
      (((hsum4.sub hs3p).mul_left 2).div_const (p - 1))).add
      ((hs4p.mul_left 2).div_const (1 - p ^ 3))
    exact hcomb.congr_fun fun k ↦ by
      rw [hrow_pos k, mul_sub, sub_div]
  have heven_x : ∀ x : ℤ,
      (∑' y : ℤ, dfsScalarField2D p ((-x : ℤ) : ℝ) (y : ℝ)) =
        ∑' y : ℤ, dfsScalarField2D p (x : ℝ) (y : ℝ) := fun x ↦ by
    simp_rw [Int.cast_neg, (dfsScalarField2D_symmetries p (x : ℝ) _).1]
  have hsum_x : Summable (fun x : ℤ ↦ ∑' y : ℤ, dfsScalarField2D p (x : ℝ) (y : ℝ)) := by
    have hnat : Summable (fun n : ℕ ↦ ∑' y : ℤ, dfsScalarField2D p (n : ℝ) (y : ℝ)) := by
      rw [← summable_nat_add_iff 1]; exact hs_pos_x.summable.congr fun k ↦ by simp
    have hneg : Summable (fun n : ℕ ↦ ∑' y : ℤ, dfsScalarField2D p ((-(n : ℤ) : ℤ) : ℝ) (y : ℝ)) :=
      hnat.congr fun n ↦ (heven_x (n : ℤ)).symm
    exact Summable.of_nat_of_neg hnat hneg
  rw [tsum_int_of_even hsum_x heven_x, Int.cast_zero, hrow0, hs_pos_x.tsum_eq, c1Raw2D_eq_div]
  have hf3 : 1 - p ^ 3 = -(p - 1) * (p ^ 2 + p + 1) := by ring
  have hf4 : 1 - p ^ 4 = -(p - 1) * (p + 1) * (p ^ 2 + 1) := by ring
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hp2_ne : p ^ 2 + 1 ≠ 0 := by positivity
  have hq_ne : p ^ 2 + p + 1 ≠ 0 := by positivity
  rw [hf3, hf4]
  field_simp
  ring

/-- **Asymptotic Equivalence of 2D Estimators** (`main.tex:1541–1545`):
`lim_{p → 1⁻} c1Raw2D p / c0Raw2D p = 1`. -/
theorem tendsto_c1Raw2D_div_c0Raw2D_nhdsLT :
    Tendsto (fun p : ℝ ↦ c1Raw2D p / c0Raw2D p) (𝓝[<] 1) (𝓝 1) := by
  have hrat : Tendsto
      (fun p : ℝ ↦ (3 / 2) * ((p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
        ((p ^ 2 + 1) * (p ^ 2 + p + 1))))
      (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt
        (fun p : ℝ ↦ (3 / 2) * ((p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
          ((p ^ 2 + 1) * (p ^ 2 + p + 1)))) 1 := by
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hprod : Tendsto
      (fun p : ℝ ↦ (3 / 2) * ((p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
        ((p ^ 2 + 1) * (p ^ 2 + p + 1))) * (Real.log p / (p - 1)) ^ 2)
      (𝓝[<] 1) (𝓝 1) := by
    simpa using hrat.mul (tendsto_log_div_sub_one_nhdsLT.pow 2)
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  have hp0 : 0 < p := hp.1
  have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.2.ne
  have hp2 : p ^ 2 + 1 ≠ 0 := by positivity
  have hq : p ^ 2 + p + 1 ≠ 0 := by positivity
  simp only [c1Raw2D_eq_div, c0Raw2D_eq_div]
  field_simp

/-- **Image-Range Correction Identities and High-Occupancy Limits for 2D Estimators**
(`main.tex:1551–1558`): `c0Hat2D` and `c1Hat2D` coincide with `rangeNormalize (n^2)` applied to
`c0Raw2D` and `c1Raw2D` on `(0, 1)`, stay bounded below `n^2`, and converge to `n^2` as
`p → 1⁻`. -/
theorem rangeNormalize_estimators_2D {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      rangeNormalize ((n : ℝ) ^ 2) (c0Raw2D p) = c0Hat2D n p ∧
      rangeNormalize ((n : ℝ) ^ 2) (c1Raw2D p) = c1Hat2D n p ∧
      0 < c0Hat2D n p ∧ c0Hat2D n p < (n : ℝ) ^ 2 ∧
      0 < c1Hat2D n p ∧ c1Hat2D n p < (n : ℝ) ^ 2) ∧
    Tendsto (c0Hat2D n) (𝓝[<] 1) (𝓝 ((n : ℝ) ^ 2)) ∧
    Tendsto (c1Hat2D n) (𝓝[<] 1) (𝓝 ((n : ℝ) ^ 2)) := by
  have hnp : 0 < (n : ℝ) ^ 2 := by positivity
  have hnum_pos : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      0 < p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1 := by
    intro p hp
    have : p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1 =
        (1 - p) + p ^ 2 * (1 + 2 * p + p ^ 2 * (1 - p) + p ^ 4) := by ring
    rw [this]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp0 : 0 < p := hp.1
    positivity
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · have hp0 : 0 < p := hp.1
    have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have hp1 : (p - 1) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp.2.ne)
    have hnum := hnum_pos p hp
    have hden : 0 < (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rangeNormalize_eq_mul_div, c0Raw2D_eq_div, c0Hat2D_eq_div]; field_simp; ring
    · simp only [rangeNormalize_eq_mul_div, c1Raw2D_eq_div, c1Hat2D_eq_div]
      set D : ℝ := (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2
      set P : ℝ := p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1
      have hD_eq : (p - 1) ^ 2 * (p ^ 2 + 1) * (p ^ 2 + p + 1) = D := by simp only [D]; ring
      have hD_ne : D ≠ 0 := hden.ne'
      have hP_ne : P ≠ 0 := hnum.ne'
      rw [hD_eq]; field_simp; ring
    · simp only [c0Hat2D_eq_div]; positivity
    · simp only [c0Hat2D_eq_div]; rw [div_lt_iff₀ (by positivity)]
      have : 0 < 3 * (n : ℝ) ^ 2 * Real.log p ^ 2 := by positivity
      nlinarith
    · simp only [c1Hat2D_eq_div]; positivity
    · simp only [c1Hat2D_eq_div]; rw [div_lt_iff₀ (by positivity)]
      have : 0 < (n : ℝ) ^ 2 * ((p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2) := by positivity
      nlinarith
  · have hc : ContinuousAt (c0Hat2D n) 1 := by
      rw [show c0Hat2D n = _ from funext (c0Hat2D_eq_div n)]
      refine ContinuousAt.div continuousAt_const ?_ (by simp)
      exact (continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).pow 2)).add
        continuousAt_const
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp [c0Hat2D_eq_div]
  · have hc : ContinuousAt (c1Hat2D n) 1 := by
      rw [show c1Hat2D n = _ from funext (c1Hat2D_eq_div n)]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp only [c1Hat2D_eq_div]; norm_num

/-! ### §3.2–3.3 Expected Occupied Elements and Stirling Second-Kind Moment
  (`main.tex:1598–1736`) -/

/-- **Expected Occupied Elements Recurrence and Stirling Moment Identity** (`main.tex:1600–1736`):
`expectedElements (n^2)` satisfies `E(0) = 0`, `E(i + 1) = E(i) + (1 - E(i) / n^2)`, and matches
the exact Stirling second-kind first moment `Ê(i) = ∑_{k=0}^i H(i, k) * k` for every `i : ℕ`. -/
theorem expectedElements_2D_recurrence_and_stirling {n : ℕ} (hn : 1 ≤ n) :
    expectedElements (n ^ 2) 0 = 0 ∧
      (∀ i : ℕ, expectedElements (n ^ 2) ((i + 1 : ℕ) : ℝ) =
        expectedElements (n ^ 2) (i : ℝ) + (1 - expectedElements (n ^ 2) (i : ℝ) / (n : ℝ) ^ 2)) ∧
      (∀ i : ℕ, ∑ k ∈ range (i + 1), distinctOccupancyProb (n ^ 2) i k * (k : ℝ) =
        expectedElements (n ^ 2) (i : ℝ)) := by
  have hM : 0 < n ^ 2 := by positivity
  refine ⟨UniformOccupancy.expectedDistinctCount_zero (n ^ 2), fun i ↦ ?_,
    fun i ↦ UniformOccupancy.sum_uniformDistinctProb_mul_eq_expectedDistinctCount hM i⟩
  simpa [expectedElements_eq_expectedDistinct, Nat.cast_pow] using
    UniformOccupancy.expectedDistinctCount_nat_succ hM i

/-- **Explicit Evaluations of `Ê(i) = E(i)` for `i = 0, 1, ..., 10`** (`main.tex:1705–1718,
1727–1733`). -/
theorem expectedElements_2D_evaluations {n : ℕ} (hn : 1 ≤ n) :
    let E : ℕ → ℝ := fun i ↦ expectedElements (n ^ 2) (i : ℝ)
    let x : ℝ := (n : ℝ)
    E 0 = 0 ∧
      E 1 = 1 ∧
      E 2 = 2 - 1 / x ^ 2 ∧
      E 3 = 1 / x ^ 4 - 3 / x ^ 2 + 3 ∧
      E 4 = (-6 * x ^ 4 + 4 * x ^ 2 - 1) / x ^ 6 + 4 ∧
      E 5 = (1 - 5 * (2 * x ^ 6 - 2 * x ^ 4 + x ^ 2)) / x ^ 8 + 5 ∧
      E 6 = (2 * x ^ 2 - 1) * (x ^ 4 - x ^ 2 + 1) * (3 * x ^ 4 - 3 * x ^ 2 + 1) / x ^ 10 ∧
      E 7 = (7 * (x ^ 2 - 1) * (x ^ 5 - x ^ 3 + x) ^ 2 + 1) / x ^ 12 ∧
      E 8 = (2 * x ^ 2 - 1) * (2 * x ^ 4 - 2 * x ^ 2 + 1) *
        (2 * x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2 + 1) / x ^ 14 ∧
      E 9 = (3 * x ^ 4 - 3 * x ^ 2 + 1) *
        (3 * (x ^ 10 - 3 * x ^ 8 + 6 * x ^ 6 - 7 * x ^ 4 + 5 * x ^ 2 - 2) * x ^ 2 + 1) / x ^ 16 ∧
      E 10 = (2 * x ^ 2 - 1) * (x ^ 8 - 2 * x ^ 6 + 4 * x ^ 4 - 3 * x ^ 2 + 1) *
        (5 * (x ^ 6 - 2 * x ^ 4 + 2 * x ^ 2 - 1) * x ^ 2 + 1) / x ^ 18 := by
  have hx : (n : ℝ) ≠ 0 := by positivity
  have hE : ∀ i : ℕ, expectedElements (n ^ 2) (i : ℝ) =
      (n : ℝ) ^ 2 * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ i) := fun i ↦ by
    simp [expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, Real.rpow_natCast]
  dsimp only
  simp only [hE]
  refine ⟨by ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
    by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
    by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-! ### §3.4 Percolation Stopping-Time CDF and Tail-Sum Expectation (`main.tex:1749–1764`) -/

/-- Probability bounds on `terminationCDF n m i`: `0 ≤ Pr[I_{n,m} ≤ i] ≤ 1`, with initial value
`Pr[I_{n,m} ≤ 0] = 0` for `n ≥ 1, m ≥ 1` (`main.tex:1749`). -/
theorem terminationCDF_bounds {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    terminationCDF n m 0 = 0 ∧
      ∀ i : ℕ, 0 ≤ terminationCDF n m i ∧ terminationCDF n m i ≤ 1 := by
  have hM : 0 < n * m := mul_pos hn hm
  have hp0 : terminalStateCount n m 0 = 0 := by
    classical
    simp only [terminalStateCount_eq_card, card_eq_zero, filter_eq_empty_iff,
      statesOfCard_eq_filter, mem_filter,
      mem_univ, true_and]
    rintro S hS ⟨⟨x, hx⟩, _, _, _, _⟩
    rw [hS] at hx; exact notMem_empty x hx
  have hle_choose : ∀ j, terminalStateCount n m j ≤ (n * m).choose j := fun j ↦ by
    classical
    calc ((statesOfCard n m j).filter (percolates n m)).card
        ≤ (statesOfCard n m j).card := card_filter_le _ _
      _ = (n * m).choose j := card_statesOfCard n m j
  refine ⟨by simp [terminationCDF_eq_sum, hp0], fun i ↦ ⟨?_, ?_⟩⟩
  · refine sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (UniformOccupancy.uniformDistinctProb_nonneg (n * m) i j)
  · calc terminationCDF n m i
        ≤ ∑ j ∈ range (i + 1), distinctOccupancyProb (n * m) i j := by
          refine sum_le_sum fun j _ ↦ ?_
          have hratio : (terminalStateCount n m j : ℝ) / ((n * m).choose j : ℝ) ≤ 1 := by
            by_cases hc : (n * m).choose j = 0
            · simp [hc]
            · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle_choose j)
          exact mul_le_of_le_one_left
            (UniformOccupancy.uniformDistinctProb_nonneg (n * m) i j) hratio
      _ = 1 := UniformOccupancy.sum_uniformDistinctProb hM i

/-- **Discrete Stopping-Time Tail-Sum Expectation Identity** (`main.tex:1754–1764`): for any
monotone cumulative distribution function `F : ℕ → ℝ` bounded above by `1` with summable survival
probabilities `1 - F i`,
`∑_{i=0}^∞ (F(i + 1) - F(i)) * (i + 1) = ∑_{i=0}^∞ (1 - F(i))`. -/
theorem stopping_time_expectation_eq_tsum_tail {F : ℕ → ℝ} (hmono : Monotone F)
    (hle1 : ∀ i, F i ≤ 1) (hsumm : Summable (fun i : ℕ ↦ 1 - F i)) :
    HasSum (fun i : ℕ ↦ (F (i + 1) - F i) * ((i + 1 : ℕ) : ℝ)) (∑' i : ℕ, (1 - F i)) := by
  -- Abel summation: `∑_{i=0}^{N-1} (F(i+1) - F i) (i + 1) = ∑_{i=0}^{N-1} (1 - F i) - N (1 - F N)`
  have habel : ∀ N : ℕ,
      ∑ i ∈ range N, (F (i + 1) - F i) * ((i + 1 : ℕ) : ℝ) =
        (∑ i ∈ range N, (1 - F i)) - (N : ℝ) * (1 - F N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      push_cast; ring
  -- Since `1 - F` is antitone and summable, `N * (1 - F N) ≤ 2 * ∑_{i = N/2}^{N-1} (1 - F i) → 0`
  have hrem : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - F N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcauchy := summable_iff_cauchySeq_finset.mp hsumm
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨s, hs⟩ := hcauchy (ε / 3) (by linarith)
    set M := s.sup id + 1
    refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
    have hs_sub1 : s ⊆ range (N / 2) := fun k hk ↦
      mem_range.mpr (by have : k ≤ s.sup id := le_sup (f := id) hk; omega)
    have hs_sub2 : s ⊆ range N := hs_sub1.trans (range_mono (_root_.Nat.div_le_self N 2))
    have htail_lt : |∑ i ∈ Ico (N / 2) N, (1 - F i)| < ε / 3 := by
      have hd := hs (range N) hs_sub2 (range (N / 2)) hs_sub1
      have hsplit_s := (sum_range_add_sum_Ico (fun i ↦ 1 - F i) (_root_.Nat.div_le_self N 2)).symm
      rw [Real.dist_eq, hsplit_s, add_sub_cancel_left] at hd
      exact hd
    have hcard : N ≤ 3 * (N - N / 2) := by omega
    have hbound : (N : ℝ) * (1 - F N) ≤ 3 * ∑ i ∈ Ico (N / 2) N, (1 - F i) := by
      calc (N : ℝ) * (1 - F N)
          ≤ (3 : ℝ) * (((N - N / 2 : ℕ) : ℝ) * (1 - F N)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sub_nonneg.mpr (hle1 N))
        _ = 3 * ∑ _i ∈ Ico (N / 2) N, (1 - F N) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 3 * ∑ i ∈ Ico (N / 2) N, (1 - F i) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ ?_) (by norm_num)
            exact sub_le_sub_left (hmono (mem_Ico.mp hi).2.le) 1
    have hnn : 0 ≤ (N : ℝ) * (1 - F N) :=
      mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (hle1 N))
    have hsnn : 0 ≤ ∑ i ∈ Ico (N / 2) N, (1 - F i) :=
      sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle1 i)
    rw [abs_of_nonneg hsnn] at htail_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦
    mul_nonneg (sub_nonneg.mpr (hmono (_root_.Nat.le_succ i))) (by positivity)]
  have hlim := hsumm.hasSum.tendsto_sum_nat.sub hrem
  rw [sub_zero] at hlim
  exact hlim.congr fun N ↦ (habel N).symm

/-! ### §3.5 Best-Case Time Complexity Analysis (`main.tex:1779–1852`) -/

/-- **Best-Case Segment Cluster-Size Recurrence Solution** (OEIS A095121, `main.tex:1784–1804`):
`q(x) = 2^x - 2` for every `x ≥ 2` (with `q(2) = 2`, `q(3) = 6`). -/
theorem bestCaseSegCluster_eq :
    bestCaseSegCluster 2 = 2 ∧ bestCaseSegCluster 3 = 6 ∧
      ∀ x ≥ 2, bestCaseSegCluster x = 2 ^ x - 2 := by
  refine ⟨rfl, rfl, fun x hx ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = d + 2 := ⟨x - 2, by omega⟩
  clear hx
  induction d with
  | zero => rfl
  | succ d ih =>
    change 2 * (bestCaseSegCluster (d + 2) + 1) = 2 ^ (d + 3) - 2
    have hge : 2 ≤ 2 ^ (d + 2) := le_self_pow₀ (by norm_num) (by omega)
    have hp : 2 ^ (d + 3) = 2 * 2 ^ (d + 2) := by
      rw [show d + 3 = (d + 2) + 1 by omega, pow_succ']
    rw [ih, hp]; omega

/-- **Best-Case Finite-Segment Complexity Identity** (`main.tex:1809–1817`): for every `λ ≥ 1`,
`T_best(n, λ) = n / 2 + ∑_{x=2}^λ q(x) * g(x) = n * (λ + 2^(1 - λ) - 3 / 2)`. -/
theorem bestCaseTimeSum_eq (n : ℝ) {lam : ℕ} (hlam : 1 ≤ lam) :
    bestCaseTimeSum n lam = n * ((lam : ℝ) + (2 : ℝ) ^ (1 - (lam : ℤ)) - 3 / 2) := by
  induction lam, hlam using _root_.Nat.le_induction with
  | base =>
    simp [bestCaseTimeSum_eq_add]
    ring
  | succ m hm ih =>
    have hsplit : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    simp only [bestCaseTimeSum_eq_add] at ih ⊢
    rw [hsplit, sum_insert (by simp [mem_Icc]), add_left_comm (n / 2), ih,
      bestCaseSegCluster_eq.2.2 (m + 1) (by omega),
      Nat.cast_sub (show 2 ≤ 2 ^ (m + 1) from le_self_pow₀ (by norm_num) (by omega))]
    simp only [bestCaseSegCount_eq_div, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = (1 / 2) * (2 : ℝ) ^ (1 - (m : ℤ)) := by
      rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + (1 - (m : ℤ)) by push_cast; ring,
        zpow_add₀ two_ne_zero]
      norm_num
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
      rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = (1 : ℤ) - ((m + 1 : ℕ) : ℤ) from rfl,
        zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
    have hsub : ((2 : ℝ) ^ (m + 1) - 2) * (n / (2 : ℝ) ^ (m + 1)) =
        n * (1 - 2 / (2 : ℝ) ^ (m + 1)) := by
      have hp : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      field_simp
    rw [hsub, h2, h1]
    push_cast
    ring

/-- **Best-Case Segment Threshold Inequalities** (`main.tex:1821, 1826`): for `x ≥ 2`,
`q(x) ≤ n / 2 ↔ x ≤ log_2(n / 2 + 2)` (when `n > -4`) and `q(x) ≤ n ↔ x ≤ log_2(n + 2)` (when
`n > -2`). -/
theorem bestCaseSegCluster_le_logb_iff {x : ℕ} (hx : 2 ≤ x) {n : ℝ} :
    (-4 < n → ((bestCaseSegCluster x : ℝ) ≤ n / 2 ↔ (x : ℝ) ≤ Real.logb 2 (n / 2 + 2))) ∧
      (-2 < n → ((bestCaseSegCluster x : ℝ) ≤ n ↔ (x : ℝ) ≤ Real.logb 2 (n + 2))) := by
  have hq : (bestCaseSegCluster x : ℝ) = (2 : ℝ) ^ x - 2 := by
    rw [bestCaseSegCluster_eq.2.2 x hx,
      Nat.cast_sub (show 2 ≤ 2 ^ x from le_self_pow₀ (by norm_num) (by omega))]
    push_cast; rfl
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rw [hq, sub_le_iff_le_add, Real.le_logb_iff_rpow_le one_lt_two (by linarith),
      Real.rpow_natCast]
  · rw [hq, sub_le_iff_le_add, Real.le_logb_iff_rpow_le one_lt_two (by linarith),
      Real.rpow_natCast]

/-- **Equivalence of Best-Case Segment Count Bounds** (`main.tex:1831`):
`lim_{n → ∞} log_2(n / 2 + 2) / log_2(n + 2) = 1`. -/
theorem tendsto_bestCase_logb_ratio :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) / 2 + 2) / Real.logb 2 ((n : ℝ) + 2))
      atTop (𝓝 1) := by
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hdiff : Tendsto
      (fun n : ℕ ↦ Real.log (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) *
        (Real.log ((n : ℝ) + 2))⁻¹ + 1)
      atTop (𝓝 1) := by
    have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4) / (2 * ((n : ℝ) + 2)))
        atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + 4 / (n : ℝ)) / (2 * (1 + 2 / (n : ℝ))))
          atTop (𝓝 ((1 + 0) / (2 * (1 + 0)))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).div
          (((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).const_mul
              2) (by norm_num)
      have h1' : Tendsto (fun n : ℕ ↦ (1 + 4 / (n : ℝ)) / (2 * (1 + 2 / (n : ℝ))))
          atTop (𝓝 (1 / 2)) := by convert h1 using 2; norm_num
      refine h1'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) / 2 ≠ 0)).tendsto.comp hrat
    simpa using (hl.mul hlog_inv).add tendsto_const_nhds
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hnp2 : 0 < (n : ℝ) + 2 := by positivity
  have hlog_n : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Real.logb, div_div_div_cancel_right₀ hlog2]
  have hrew : (n : ℝ) / 2 + 2 = (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) * ((n : ℝ) + 2) := by
    field_simp; ring
  rw [hrew, Real.log_mul (by positivity) hnp2.ne']
  field_simp

/-- **Best-Case Time Complexity** (`main.tex:1836–1847`):
`T_best(n) = n (log_2 n + 2 / n - 3 / 2) = Θ(n log n)` (hence `O(n log n)`), the finite segment
insertion sum satisfies `∑_{x=1}^λ g(x) = n (1 - (1 / 2)^λ)`, and evaluating at `λ = log_2 n` gives
`n (1 - (1 / 2)^(log_2 n)) = n - 1`. -/
theorem bestCase_complexity_and_segment_sum :
    (∀ n : ℝ, 0 < n →
      bestCaseTimeAsymp n = n * (Real.logb 2 n + 2 / n - 3 / 2)) ∧
    (fun n : ℕ ↦ bestCaseTimeAsymp (n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
    (∀ (n : ℝ) (lam : ℕ), ∑ x ∈ Icc 1 lam, bestCaseSegCount n x = n * (1 - (1 / 2 : ℝ) ^ lam)) ∧
    (∀ n : ℝ, 0 < n → n * (1 - (1 / 2 : ℝ) ^ Real.logb 2 n) = n - 1) := by
  have hrpow_inv : ∀ n : ℝ, 0 < n → (2 : ℝ) ^ (-Real.logb 2 n) = 1 / n := by
    intro n hn
    rw [Real.rpow_neg zero_lt_two.le, Real.rpow_logb zero_lt_two one_lt_two.ne' hn, one_div]
  have hform : ∀ n : ℝ, 0 < n →
      bestCaseTimeAsymp n = n * (Real.logb 2 n + 2 / n - 3 / 2) := fun n hn ↦ by
    simp only [bestCaseTimeAsymp_eq_mul]
    rw [show (1 : ℝ) - Real.logb 2 n = 1 + -Real.logb 2 n by ring, Real.rpow_add zero_lt_two,
      Real.rpow_one, hrpow_inv n hn, mul_one_div]
  refine ⟨hform, ⟨IsBigO.of_bound (2 / Real.log 2) ?_,
    IsBigO.of_bound (4 * Real.log 2) ?_⟩, fun n lam ↦ ?_, fun n hn ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp : 0 < (n : ℝ) := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogb_ge : 2 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hnp]; norm_num; linarith
    have hval := hform (n : ℝ) hnp
    have h2n : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hnp zero_lt_two]; linarith
    have h2p : 0 < 2 / (n : ℝ) := by positivity
    have hpos : 0 ≤ bestCaseTimeAsymp (n : ℝ) := by
      rw [hval]; exact mul_nonneg hnp.le (by linarith)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_pos (mul_pos hnp hlog_pos),
      hval]
    have hle : Real.logb 2 (n : ℝ) + 2 / (n : ℝ) - 3 / 2 ≤ 2 * Real.logb 2 (n : ℝ) := by linarith
    calc (n : ℝ) * (Real.logb 2 (n : ℝ) + 2 / (n : ℝ) - 3 / 2)
        ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.logb] using hle) hnp.le
      _ = 2 / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp : 0 < (n : ℝ) := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogb_ge : 2 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hnp]; norm_num; linarith
    have hval := hform (n : ℝ) hnp
    have h2p : 0 < 2 / (n : ℝ) := by positivity
    have hlb : (1 / 4) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 / (n : ℝ) - 3 / 2 := by
      linarith
    have hpos : 0 ≤ bestCaseTimeAsymp (n : ℝ) := by
      rw [hval]; exact mul_nonneg hnp.le (le_trans (by positivity) hlb)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hnp hlog_pos), abs_of_nonneg hpos,
      hval]
    have hmul := mul_le_mul_of_nonneg_left hlb hnp.le
    rw [Real.logb] at hmul
    have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 4 * Real.log 2)
    calc (n : ℝ) * Real.log (n : ℝ)
        = 4 * Real.log 2 * ((n : ℝ) * (1 / 4 * (Real.log (n : ℝ) / Real.log 2))) := by field_simp
      _ ≤ 4 * Real.log 2 * ((n : ℝ) * (Real.logb 2 (n : ℝ) + 2 / (n : ℝ) - 3 / 2)) := hmul'
  · induction lam with
    | zero => simp
    | succ m ih =>
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp [mem_Icc]), add_comm, ih]
      have h12 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) := pow_succ _ m
      have hb : bestCaseSegCount n (m + 1) = n * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by
        rw [bestCaseSegCount_eq_div, div_eq_mul_inv, ← inv_pow, ← one_div, h12]
      rw [hb, h12]; ring
  · have hhalf : (1 / 2 : ℝ) ^ Real.logb 2 n = 1 / n := by
      rw [one_div, Real.inv_rpow zero_lt_two.le, ← Real.rpow_neg zero_lt_two.le, hrpow_inv n hn]
    rw [hhalf]; field_simp

/-- Best-case cluster size profile `q(⌊log_2(2 n^2 / (n^2 - k))⌋)
  = 2^⌊log_2(2 n^2 / (n^2 - k))⌋ - 2`
once at least half the system is occupied (`n^2 / 2 ≤ k < n^2`, `main.tex:1851`). -/
theorem bestCase_cluster_size_profile {n : ℕ} {k : ℝ}
    (hk_lo : (n : ℝ) ^ 2 / 2 ≤ k) (hk_hi : k < (n : ℝ) ^ 2) :
    bestCaseSegCluster ⌊Real.logb 2 (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - k))⌋₊ =
      2 ^ ⌊Real.logb 2 (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - k))⌋₊ - 2 := by
  apply bestCaseSegCluster_eq.2.2
  have hsub : 0 < (n : ℝ) ^ 2 - k := sub_pos.mpr hk_hi
  have hge4 : (4 : ℝ) ≤ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - k) := by
    rw [le_div_iff₀ hsub]; linarith
  have hlog_ge : (2 : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - k)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; exact hge4
  exact Nat.le_floor hlog_ge

/-! ### Unified `M`-Cell Worst-Case and Model Average-Case Complexity Theorems -/

/-- **General `M`-Cell Continuous and Discrete Worst-Case Closed Forms**
(`main.tex:2015–2078, 3136–3191, 3757–3804`): for every system of `M ≥ 2` cells,
`∫_0^I worstCaseIterCost M t dt = worstCaseClosedInt M I` and
`∑_{i=0}^L worstCaseIterCost M i = worstCaseClosedDisc M L`. -/
theorem worstCase_closed_forms {M : ℕ} (hM : 2 ≤ M) :
    (∀ I : ℝ, (∫ t in (0 : ℝ)..I, worstCaseIterCost M t) = worstCaseClosedInt M I) ∧
      (∀ L : ℕ, worstCaseDiscSum M L = worstCaseClosedDisc M (L : ℝ)) := by
  set q : ℝ := 1 - 1 / (M : ℝ)
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_pos : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one hM_pos]; linarith
  have hq_lt1 : q < 1 := by simp only [q]; linarith [show 0 < 1 / (M : ℝ) by positivity]
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq_pos hq_lt1).ne
  have hiter : ∀ t : ℝ, worstCaseIterCost M t = (M : ℝ) * (q ^ t - (q ^ 2) ^ t) := by
    intro t
    simp only [worstCaseIterCost_eq_mul, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, q]
    rw [mul_div_cancel_left₀ _ hM_pos.ne', sub_sub_cancel, ← Real.rpow_natCast q 2,
      ← Real.rpow_mul hq_pos.le, show (2 : ℕ) * t = t + t by push_cast; ring,
      Real.rpow_add hq_pos]
    ring
  refine ⟨fun I ↦ ?_, fun L ↦ ?_⟩
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) I,
        HasDerivAt (fun x : ℝ ↦ -(M : ℝ) * (q ^ x - 1) ^ 2 / (2 * Real.log q))
          (worstCaseIterCost M t) t := by
      intro t _
      have hq_d : HasDerivAt (fun x : ℝ ↦ q ^ x - 1) (q ^ t * Real.log q) t :=
        (((hasDerivAt_id' t).const_rpow hq_pos).sub_const 1).congr_deriv (by ring)
      have hd := ((hq_d.pow 2).const_mul (-(M : ℝ))).div_const (2 * Real.log q)
      convert hd using 1
      rw [hiter t, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq_pos.le,
        show (2 : ℕ) * t = t + t by push_cast; ring, Real.rpow_add hq_pos]
      field_simp; ring
    have hci : IntervalIntegrable (worstCaseIterCost M) volume 0 I := by
      have hc : Continuous (worstCaseIterCost M) := by
        rw [show worstCaseIterCost M = _ from funext hiter]
        exact continuous_const.mul ((Real.continuous_const_rpow hq_pos.ne').sub
          (Real.continuous_const_rpow (pow_pos hq_pos 2).ne'))
      exact hc.intervalIntegrable 0 I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
    simp [worstCaseClosedInt_eq_div, q]
  · induction L with
    | zero => simp [worstCaseDiscSum_eq_sum, worstCaseIterCost_eq_mul, worstCaseClosedDisc_eq_div,
      expectedElements_eq_expectedDistinct,
        UniformOccupancy.expectedDistinctCount_eq_mul_one_sub]
    | succ k ih =>
      rw [worstCaseDiscSum_eq_sum, sum_range_succ, ← worstCaseDiscSum_eq_sum, ih, hiter ((k +
        1 : ℕ) : ℝ)]
      simp only [worstCaseClosedDisc_eq_div, show 1 - 1 / (M : ℝ) = q from rfl, Real.rpow_natCast]
      have h2M : 2 * (M : ℝ) - 1 ≠ 0 := by linarith
      set p : ℝ := q ^ k
      have hqk1 : q ^ (k + 1) = p * q := pow_succ q k
      have hq2k : (q ^ 2) ^ (k + 1) = p ^ 2 * q ^ 2 := by rw [pow_right_comm, hqk1, mul_pow]
      have hqM : q * (M : ℝ) = (M : ℝ) - 1 := by simp only [q]; field_simp
      have hpq : p * q = p * ((M : ℝ) - 1) / (M : ℝ) :=
        (eq_div_iff hM_pos.ne').mpr (by rw [← hqM]; ring)
      have hpq2 : p ^ 2 * q ^ 2 = p ^ 2 * ((M : ℝ) - 1) ^ 2 / (M : ℝ) ^ 2 :=
        (eq_div_iff (pow_ne_zero 2 hM_pos.ne')).mpr (by rw [← hqM]; ring)
      rw [hqk1, hq2k, eq_div_iff h2M, add_mul, div_mul_cancel₀ _ h2M, hpq, hpq2]
      field_simp; ring

/-- **General `M`-Cell Worst-Case Coupon-Collector Asymptotics**
(`main.tex:2058–2128, 3172–3226, 3787–3829`): as `M → ∞`, at the full coupon-collector horizon
`I(M) = M H_M`, both the continuous and discrete worst-case runtimes satisfy
`T_worst(M) / M^2 → 1 / 2` (so `T_worst(M) = Θ(M^2)`) and `T_worst(M) / (M H_M)^2 → 0`. -/
theorem worstCase_couponCollector_limits :
    Tendsto (fun M : ℕ ↦ worstCaseClosedInt M (fullExpectedIters M) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun M : ℕ ↦ worstCaseClosedInt M (fullExpectedIters M) / (fullExpectedIters M) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ ↦ worstCaseClosedDisc M (fullExpectedIters M) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun M : ℕ ↦ worstCaseClosedDisc M (fullExpectedIters M) / (fullExpectedIters M) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ ↦ worstCaseDiscSum M ⌊fullExpectedIters M⌋₊ / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hpow0 : Tendsto (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) ^ fullExpectedIters M) atTop (𝓝 0) := by
    have hm := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
    have hdiv := hm.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hne : (M : ℝ) ≠ 0 := by positivity
    simp [fullExpectedIters_eq_coupon, mul_div_cancel_left₀ _ hne]
  have hmlog : Tendsto (fun M : ℕ ↦ -(M : ℝ) * Real.log (1 - 1 / (M : ℝ))) atTop (𝓝 1) := by
    have harg : Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) atTop (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      have h1m : Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine ⟨h1m, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with M hM
      exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hne : (M : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp; ring
  have hint_half : Tendsto (fun M : ℕ ↦ worstCaseClosedInt M (fullExpectedIters M) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    have hq : Tendsto
        (fun M : ℕ ↦ ((1 - 1 / (M : ℝ)) ^ fullExpectedIters M - 1) ^ 2 /
          (2 * (-(M : ℝ) * Real.log (1 - 1 / (M : ℝ)))))
        atTop (𝓝 (((0 : ℝ) - 1) ^ 2 / (2 * 1))) :=
      ((hpow0.sub tendsto_const_nhds).pow 2).div (hmlog.const_mul 2) (by norm_num)
    have hq' : Tendsto
        (fun M : ℕ ↦ ((1 - 1 / (M : ℝ)) ^ fullExpectedIters M - 1) ^ 2 /
          (2 * (-(M : ℝ) * Real.log (1 - 1 / (M : ℝ)))))
        atTop (𝓝 (1 / 2)) := by convert hq using 2; norm_num
    refine hq'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hne : (M : ℝ) ≠ 0 := by linarith
    have hlog : Real.log (1 - 1 / (M : ℝ)) ≠ 0 :=
      (Real.log_neg (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
        (sub_lt_self 1 (by positivity))).ne
    simp only [worstCaseClosedInt_eq_div]; field_simp
  have hharm_inv : Tendsto (fun M : ℕ ↦ ((harmonic M : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_mono (fun M ↦ log_add_one_le_harmonic M)
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))))
  have hint_zero : Tendsto
      (fun M : ℕ ↦ worstCaseClosedInt M (fullExpectedIters M) / (fullExpectedIters M) ^ 2)
      atTop (𝓝 0) := by
    have h0 := hint_half.mul hharm_inv; rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M _
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic,
      mul_pow]; ring
  have hdisc_gen : ∀ g : ℕ → ℝ,
      Tendsto (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) ^ g M) atTop (𝓝 0) →
      Tendsto (fun M : ℕ ↦ worstCaseClosedDisc M (g M) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    intro g hg
    have h1m : Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have h2m : Tendsto (fun M : ℕ ↦ 2 - 1 / (M : ℝ)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hcomb : Tendsto
        (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) * ((1 - 1 / (M : ℝ)) ^ g M - 1) *
          ((1 - 1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ^ g M - 1) / (2 - 1 / (M : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      convert ((h1m.mul (hg.sub tendsto_const_nhds)).mul
        ((h1m.mul hg).sub tendsto_const_nhds)).div h2m two_ne_zero using 2
      norm_num
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hne : (M : ℝ) ≠ 0 := by linarith
    have h2ne : 2 * (M : ℝ) - 1 ≠ 0 := by linarith
    simp only [worstCaseClosedDisc_eq_div]; field_simp
  have hdisc_half := hdisc_gen fullExpectedIters hpow0
  have hdisc_zero : Tendsto
      (fun M : ℕ ↦ worstCaseClosedDisc M (fullExpectedIters M) / (fullExpectedIters M) ^ 2)
      atTop (𝓝 0) := by
    have h0 := hdisc_half.mul hharm_inv; rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M _
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic,
      mul_pow]; ring
  have hfloor_pow0 : Tendsto
      (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) ^ (⌊fullExpectedIters M⌋₊ : ℝ)) atTop (𝓝 0) := by
    have h2pow : Tendsto (fun M : ℕ ↦ 2 * (1 - 1 / (M : ℝ)) ^ fullExpectedIters M)
        atTop (𝓝 0) := by simpa using hpow0.const_mul 2
    refine squeeze_zero' ?_ ?_ h2pow
    · filter_upwards [eventually_ge_atTop 2] with M hM
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact Real.rpow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))) _
    · filter_upwards [eventually_ge_atTop 2] with M hM
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      set q : ℝ := 1 - 1 / (M : ℝ)
      have hq_pos : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hq_ge : (1 : ℝ) / 2 ≤ q := by
        simp only [q]
        rw [le_sub_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          div_le_div_iff₀ (by linarith) zero_lt_two]
        linarith
      have hq_lt1 : q < 1 := sub_lt_self 1 (by positivity)
      have hgt : fullExpectedIters M - 1 ≤ (⌊fullExpectedIters M⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (fullExpectedIters M)]
      calc q ^ (⌊fullExpectedIters M⌋₊ : ℝ)
          ≤ q ^ (fullExpectedIters M - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hgt
        _ = q⁻¹ * q ^ fullExpectedIters M := by
            rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg_one, mul_comm]
        _ ≤ 2 * q ^ fullExpectedIters M :=
            mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hq_pos).mpr (by linarith))
              (Real.rpow_nonneg hq_pos.le _)
  have hsum_half : Tendsto
      (fun M : ℕ ↦ worstCaseDiscSum M ⌊fullExpectedIters M⌋₊ / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    refine (hdisc_gen (fun M ↦ (⌊fullExpectedIters M⌋₊ : ℝ)) hfloor_pow0).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    rw [(worstCase_closed_forms hM).2]
  exact ⟨hint_half, hint_zero, hdisc_half, hdisc_zero, hsum_half⟩

/-- **General `M`-Cell Model Average-Case Closed-Form Integral and Discrete Sandwich**
(`main.tex:2136–2222, 3253, 3853–3870`): for `M ≥ 2`, `∫_0^I avgCaseIterCost M t =
avgCaseClosedInt M I`, and for every `L : ℕ`,
`avgCaseClosedInt M (L + 1) ≤ avgCaseDiscSum M L ≤ 1 + avgCaseClosedInt M L`. -/
theorem avgCase_integral_and_disc_bounds {M : ℕ} (hM : 2 ≤ M) :
    (∀ I : ℝ, (∫ t in (0 : ℝ)..I, avgCaseIterCost M t) = avgCaseClosedInt M I) ∧
      (∀ L : ℕ, avgCaseClosedInt M ((L + 1 : ℕ) : ℝ) ≤ avgCaseDiscSum M L ∧
        avgCaseDiscSum M L ≤ 1 + avgCaseClosedInt M (L : ℝ)) := by
  set q : ℝ := 1 - 1 / (M : ℝ)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hq_pos : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one hM_pos]; linarith
  have hq_lt1 : q < 1 := sub_lt_self 1 (by positivity)
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq_pos hq_lt1).ne
  have hiter : ∀ t : ℝ, avgCaseIterCost M t = (M : ℝ) * q ^ t / ((M : ℝ) * q ^ t + 1) := by
    intro t
    simp only [avgCaseIterCost_eq_mul, modelCluster_eq_div, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, q]
    rw [mul_div_cancel_left₀ _ hM_pos.ne', sub_sub_cancel]
    have : (M : ℝ) - (M : ℝ) * (1 - q ^ t) + 1 = (M : ℝ) * q ^ t + 1 := by ring
    rw [this]; ring
  have hanti : Antitone (avgCaseIterCost M) := by
    intro a b hab
    rw [hiter a, hiter b]
    have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq_pos a
    have hqb : 0 < q ^ b := Real.rpow_pos_of_pos hq_pos b
    have hle : q ^ b ≤ q ^ a := Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hci_all : ∀ a b : ℝ, IntervalIntegrable (avgCaseIterCost M) volume a b := fun a b ↦ by
    have hc : Continuous (avgCaseIterCost M) := by
      rw [show avgCaseIterCost M = _ from funext hiter]
      exact Continuous.div (continuous_const.mul (Real.continuous_const_rpow hq_pos.ne'))
        ((continuous_const.mul (Real.continuous_const_rpow hq_pos.ne')).add continuous_const)
        fun t ↦ by have := Real.rpow_pos_of_pos hq_pos t; positivity
    exact hc.intervalIntegrable a b
  have hint : ∀ I : ℝ, (∫ t in (0 : ℝ)..I, avgCaseIterCost M t) = avgCaseClosedInt M I := by
    intro I
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) I,
        HasDerivAt (fun x : ℝ ↦ Real.log ((M : ℝ) * q ^ x + 1) / Real.log q)
          (avgCaseIterCost M t) t := by
      intro t _
      have hg : HasDerivAt (fun x : ℝ ↦ (M : ℝ) * q ^ x + 1)
          ((M : ℝ) * (q ^ t * Real.log q)) t :=
        ((((hasDerivAt_id' t).const_rpow hq_pos).const_mul (M : ℝ)).add_const 1).congr_deriv
          (by ring)
      have hpos_g : (M : ℝ) * q ^ t + 1 ≠ 0 := by
        have := Real.rpow_pos_of_pos hq_pos t; positivity
      exact ((hg.log hpos_g).div_const (Real.log q)).congr_deriv (by rw [hiter t]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hci_all 0 I)]
    simp [avgCaseClosedInt_eq_div, q, sub_div]
  have hadj_sum : ∀ N : ℕ, (∫ t in (0 : ℝ)..(N : ℝ), avgCaseIterCost M t) =
      ∑ k ∈ range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), avgCaseIterCost M t := fun N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
        (hci_all 0 (k : ℝ)) (hci_all (k : ℝ) ((k + 1 : ℕ) : ℝ))]
  refine ⟨hint, fun L ↦ ⟨?_, ?_⟩⟩
  · rw [← hint, hadj_sum (L + 1), avgCaseDiscSum_eq_sum]
    refine sum_le_sum fun k _ ↦ ?_
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast _root_.Nat.le_succ k
    calc (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), avgCaseIterCost M t)
        ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), avgCaseIterCost M (k : ℝ) :=
          intervalIntegral.integral_mono_on hk_le (hci_all _ _) intervalIntegrable_const
            fun t ht ↦ hanti ht.1
      _ = avgCaseIterCost M (k : ℝ) := by simp [Nat.cast_add, Nat.cast_one]
  · rw [← hint, hadj_sum L, avgCaseDiscSum_eq_sum, sum_range_succ', Nat.cast_zero,
      add_comm _ (avgCaseIterCost M 0)]
    have h0 : avgCaseIterCost M 0 ≤ 1 := by
      rw [hiter 0, Real.rpow_zero, mul_one]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    refine add_le_add h0 (sum_le_sum fun k _ ↦ ?_)
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast _root_.Nat.le_succ k
    calc avgCaseIterCost M ((k + 1 : ℕ) : ℝ)
        = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), avgCaseIterCost M ((k + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
      _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), avgCaseIterCost M t :=
          intervalIntegral.integral_mono_on hk_le intervalIntegrable_const (hci_all _ _)
            fun t ht ↦ hanti ht.2

/-- **General `M`-Cell Model Average-Case Coupon-Collector Limit** (`main.tex:2168–2222`):
`lim_{M → ∞} T_avg(M, M H_M) / (M H_M) = 1` for both the continuous integral and the discrete sum
up to `⌊M H_M⌋`. -/
theorem avgCase_couponCollector_limits :
    Tendsto (fun M : ℕ ↦ avgCaseClosedInt M (fullExpectedIters M) / fullExpectedIters M)
      atTop (𝓝 1) ∧
    Tendsto (fun M : ℕ ↦ avgCaseDiscSum M ⌊fullExpectedIters M⌋₊ / fullExpectedIters M)
      atTop (𝓝 1) := by
  have hterm1 : Tendsto
      (fun M : ℕ ↦ Real.log ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ fullExpectedIters M + 1))
      atTop (𝓝 (Real.log (Real.exp (-Real.eulerMascheroniConstant) + 1))) := by
    have hm := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime.add
      (tendsto_const_nhds (x := (1 : ℝ)))
    exact (Real.continuousAt_log (by positivity)).tendsto.comp hm
  have hmlog : Tendsto (fun M : ℕ ↦ -(M : ℝ) * Real.log (1 - 1 / (M : ℝ))) atTop (𝓝 1) := by
    have harg : Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) atTop (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      have h1m : Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine ⟨h1m, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with M hM
      exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hne : (M : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]; field_simp; ring
  have hharm_pos : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < (harmonic M : ℝ) := fun M hM ↦
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega)))
      (log_add_one_le_harmonic M)
  have hharm_atTop : Tendsto (fun M : ℕ ↦ (harmonic M : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ log_add_one_le_harmonic M)
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hlog_div_harm : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / (harmonic M : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ ↦ 1 - 1 / (harmonic M : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hharm_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with M hM
      have hh_pos : 0 < (harmonic M : ℝ) := hharm_pos M (by omega)
      have hub : (harmonic M : ℝ) ≤ 1 + Real.log ((M : ℝ) + 1) :=
        (harmonic_le_one_add_log M).trans
          (add_le_add_right (Real.log_le_log (by positivity) (by linarith)) 1)
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', sub_div' hh_pos.ne', one_mul,
        div_le_div_iff_of_pos_right hh_pos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with M hM
      exact (div_le_one (hharm_pos M hM)).mpr (by simpa using log_add_one_le_harmonic M)
  have hint_lim : Tendsto
      (fun M : ℕ ↦ avgCaseClosedInt M (fullExpectedIters M) / fullExpectedIters M)
      atTop (𝓝 1) := by
    have hnum : Tendsto
        (fun M : ℕ ↦ (Real.log ((M : ℝ) + 1) -
          Real.log ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ fullExpectedIters M + 1)) / (harmonic M : ℝ))
        atTop (𝓝 1) := by
      simpa [sub_div] using hlog_div_harm.sub (hterm1.div_atTop hharm_atTop)
    have hq := hnum.div hmlog one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hne : (M : ℝ) ≠ 0 := by linarith
    have hh_ne : (harmonic M : ℝ) ≠ 0 := (hharm_pos M (by omega)).ne'
    have hlog : Real.log (1 - 1 / (M : ℝ)) ≠ 0 :=
      (Real.log_neg (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
        (sub_lt_self 1 (by positivity))).ne
    simp only [avgCaseClosedInt_eq_div, fullExpectedIters_eq_coupon,
      UniformOccupancy.couponCollectorTime_eq_mul_harmonic,
      Pi.div_apply]
    generalize hq_eq : 1 - 1 / (M : ℝ) = q at hlog ⊢
    field_simp; ring
  refine ⟨hint_lim, ?_⟩
  -- Discrete sum differs from `avgCaseClosedInt M (fullExpectedIters M)` by at most `2`
  have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
    Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm_atTop
  have hiter_f : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, avgCaseIterCost m t =
      (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t / ((m : ℝ) * (1 - 1 / (m : ℝ)) ^ t + 1) := fun m hm t ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [avgCaseIterCost_eq_mul, modelCluster_eq_div, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub]
    rw [mul_div_cancel_left₀ _ (by linarith : (m : ℝ) ≠ 0), sub_sub_cancel]
    have hd : (m : ℝ) - (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ t) + 1 =
        (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t + 1 := by ring
    rw [hd]; ring
  have hcont_f : ∀ m : ℕ, 2 ≤ m → Continuous (avgCaseIterCost m) := fun m hm ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hq : 0 < 1 - 1 / (m : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [show avgCaseIterCost m = _ from funext (hiter_f m hm)]
    exact Continuous.div (continuous_const.mul (Real.continuous_const_rpow hq.ne'))
      ((continuous_const.mul (Real.continuous_const_rpow hq.ne')).add continuous_const)
      fun t ↦ by have := Real.rpow_pos_of_pos hq t; positivity
  have hnn_f : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ avgCaseIterCost m t := fun m hm t ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hq : 0 < 1 - 1 / (m : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [hiter_f m hm t]; have := Real.rpow_pos_of_pos hq t; positivity
  have hlo : Tendsto (fun M : ℕ ↦ avgCaseClosedInt M (fullExpectedIters M) / fullExpectedIters M -
      1 / fullExpectedIters M) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      hint_lim.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hfull_atTop)
  have hhi : Tendsto (fun M : ℕ ↦ avgCaseClosedInt M (fullExpectedIters M) / fullExpectedIters M +
      1 / fullExpectedIters M) atTop (𝓝 1) := by
    simpa only [add_zero] using
      hint_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hfull_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with M hM
    have hI_pos : 0 < fullExpectedIters M := mul_pos (by positivity) (hharm_pos M (by omega))
    have hb := (avgCase_integral_and_disc_bounds hM).2 ⌊fullExpectedIters M⌋₊
    have hle : fullExpectedIters M ≤ ((⌊fullExpectedIters M⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have hmono : avgCaseClosedInt M (fullExpectedIters M) ≤
        avgCaseClosedInt M ((⌊fullExpectedIters M⌋₊ + 1 : ℕ) : ℝ) := by
      have hi1 := (avgCase_integral_and_disc_bounds hM).1 (fullExpectedIters M)
      have hi2 := (avgCase_integral_and_disc_bounds hM).1 ((⌊fullExpectedIters M⌋₊ + 1 : ℕ) : ℝ)
      rw [← hi1, ← hi2, ← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_f M hM).intervalIntegrable 0 (fullExpectedIters M))
        ((hcont_f M hM).intervalIntegrable (fullExpectedIters M)
          ((⌊fullExpectedIters M⌋₊ + 1 : ℕ) : ℝ))]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hle fun t _ ↦ hnn_f M hM t]
    rw [← sub_div, div_le_div_iff_of_pos_right hI_pos]; linarith [hb.1]
  · filter_upwards [eventually_ge_atTop 2] with M hM
    have hI_pos : 0 < fullExpectedIters M := mul_pos (by positivity) (hharm_pos M (by omega))
    have hb := (avgCase_integral_and_disc_bounds hM).2 ⌊fullExpectedIters M⌋₊
    have hle : (⌊fullExpectedIters M⌋₊ : ℝ) ≤ fullExpectedIters M := Nat.floor_le hI_pos.le
    have hmono : avgCaseClosedInt M (⌊fullExpectedIters M⌋₊ : ℝ) ≤
        avgCaseClosedInt M (fullExpectedIters M) := by
      have hi1 := (avgCase_integral_and_disc_bounds hM).1 (⌊fullExpectedIters M⌋₊ : ℝ)
      have hi2 := (avgCase_integral_and_disc_bounds hM).1 (fullExpectedIters M)
      rw [← hi1, ← hi2, ← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_f M hM).intervalIntegrable 0 (⌊fullExpectedIters M⌋₊ : ℝ))
        ((hcont_f M hM).intervalIntegrable (⌊fullExpectedIters M⌋₊ : ℝ) (fullExpectedIters M))]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hle fun t _ ↦ hnn_f M hM t]
    rw [← add_div, div_le_div_iff_of_pos_right hI_pos]; linarith [hb.2]

/-- **General Linear-Horizon Average-Case Equivalence** (`main.tex:3270–3535, 3869–4004`): for any
system-size sequence `M : ℕ → ℕ` with `M n → ∞` and any horizon `I : ℕ → ℝ` with `I n → ∞` and
`I = O(M)`, both `avgCaseClosedInt (M n) (I n) / I n → 1` and
`avgCaseDiscSum (M n) ⌊I n⌋₊ / I n → 1` (hence `T_avg(n) = Θ(I(n))`). -/
theorem avgCase_linear_horizon_limits {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {I : ℕ → ℝ} (hI : Tendsto I atTop atTop) (hbigO : I =O[atTop] fun n ↦ (M n : ℝ)) :
    Tendsto (fun n : ℕ ↦ avgCaseClosedInt (M n) (I n) / I n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ avgCaseDiscSum (M n) ⌊I n⌋₊ / I n) atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := hbigO.exists_pos
  rw [isBigOWith_iff] at hC_ev
  -- For `M ≥ 2` and `0 ≤ t ≤ C M`, `(1 - 1/M)^t ≥ exp(-2 C)` since `log(1 - 1/M) ≥ -2/M`!
  have hlog_lb : ∀ m : ℕ, 2 ≤ m → -2 / (m : ℝ) ≤ Real.log (1 - 1 / (m : ℝ)) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    set x : ℝ := 1 / (m : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx_half : x ≤ 1 / 2 := by
      simp only [x]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    -- `1 / (1 - x) = 1 + x / (1 - x) ≤ 1 + 2 x ≤ exp(2 x)`, so `-log(1 - x) ≤ 2 x`
    have hinv : 1 / (1 - x) ≤ Real.exp (2 * x) := by
      have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact h1.trans (Real.add_one_le_exp (2 * x) |> fun h ↦ by linarith)
    have h1x : 0 < 1 - x := by linarith
    have hl := Real.log_le_log (by positivity) hinv
    rw [one_div, Real.log_inv, Real.log_exp] at hl
    simp only [x] at hl
    linarith [show -2 / (m : ℝ) = -(2 * (1 / (m : ℝ))) by ring]
  have hiter_bounds : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ C * (m : ℝ) →
      (m : ℝ) * Real.exp (-2 * C) / ((m : ℝ) * Real.exp (-2 * C) + 1) ≤ avgCaseIterCost m t ∧
        avgCaseIterCost m t ≤ 1 := by
    intro m hm t ht0 htC
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    set q : ℝ := 1 - 1 / (m : ℝ)
    have hq_pos : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hqt_lb : Real.exp (-2 * C) ≤ q ^ t := by
      rw [Real.rpow_def_of_pos hq_pos, Real.exp_le_exp]
      have hl := hlog_lb m hm
      have h1 : (-2 / (m : ℝ)) * t ≤ Real.log q * t := mul_le_mul_of_nonneg_right hl ht0
      have h2 : -2 * C ≤ (-2 / (m : ℝ)) * t := by
        have htm : t / (m : ℝ) ≤ C := (div_le_iff₀ (by linarith)).mpr htC
        have heq : (-2 / (m : ℝ)) * t = -2 * (t / (m : ℝ)) := by ring
        linarith
      linarith
    have hf : avgCaseIterCost m t = (m : ℝ) * q ^ t / ((m : ℝ) * q ^ t + 1) := by
      simp only [avgCaseIterCost_eq_mul, modelCluster_eq_div, expectedElements_eq_expectedDistinct,
        UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, q]
      rw [mul_div_cancel_left₀ _ (by linarith : (m : ℝ) ≠ 0), sub_sub_cancel]
      have hd : (m : ℝ) - (m : ℝ) * (1 - q ^ t) + 1 = (m : ℝ) * q ^ t + 1 := by ring
      rw [hd]; ring
    rw [hf]
    have hqp : 0 < q ^ t := Real.rpow_pos_of_pos hq_pos t
    have hep : 0 < Real.exp (-2 * C) := Real.exp_pos _
    refine ⟨?_, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hci_m : ∀ (m : ℕ), 2 ≤ m → ∀ b : ℝ, IntervalIntegrable (avgCaseIterCost m) volume 0 b :=
    fun m hm b ↦ by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hq : 0 < 1 - 1 / (m : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hf : avgCaseIterCost m = fun t ↦
          (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t / ((m : ℝ) * (1 - 1 / (m : ℝ)) ^ t + 1) := by
        ext t
        simp only [avgCaseIterCost_eq_mul, modelCluster_eq_div,
          expectedElements_eq_expectedDistinct,
          UniformOccupancy.expectedDistinctCount_eq_mul_one_sub]
        rw [mul_div_cancel_left₀ _ (by linarith : (m : ℝ) ≠ 0), sub_sub_cancel]
        have hd : (m : ℝ) - (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ t) + 1 =
            (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t + 1 := by ring
        rw [hd]; ring
      rw [hf]
      exact (Continuous.div (continuous_const.mul (Real.continuous_const_rpow hq.ne'))
        ((continuous_const.mul (Real.continuous_const_rpow hq.ne')).add continuous_const)
        fun t ↦ by
          change (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t + 1 ≠ 0
          linarith [mul_pos (show (0 : ℝ) < m by linarith)
            (Real.rpow_pos_of_pos hq t)]).intervalIntegrable 0 b
  have hep : 0 < Real.exp (-2 * C) := Real.exp_pos _
  have hlo_lim : Tendsto
      (fun n : ℕ ↦ (M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1))
      atTop (𝓝 1) := by
    have hMr : Tendsto (fun n : ℕ ↦ (M n : ℝ) * Real.exp (-2 * C)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hM).atTop_mul_const hep
    have h1 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((M n : ℝ) * Real.exp (-2 * C)))⁻¹)
        atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hMr)).inv₀ (by norm_num)
    refine h1.congr' ?_
    filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hn
    have hne : (M n : ℝ) * Real.exp (-2 * C) ≠ 0 := by positivity
    field_simp
  have hint_lim : Tendsto (fun n : ℕ ↦ avgCaseClosedInt (M n) (I n) / I n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hM.eventually (eventually_ge_atTop 2),
        hI.eventually (eventually_gt_atTop 0), hC_ev] with n hm hi hC
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
        abs_of_nonneg (Nat.cast_nonneg _)] at hC
      rw [← (avgCase_integral_and_disc_bounds hm).1, le_div_iff₀ hi]
      calc (M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1) * I n
          = ∫ _t in (0 : ℝ)..I n,
              (M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in (0 : ℝ)..I n, avgCaseIterCost (M n) t :=
            intervalIntegral.integral_mono_on hi.le intervalIntegrable_const (hci_m (M n) hm (I n))
              fun t ht ↦ (hiter_bounds (M n) hm t ht.1 (ht.2.trans hC)).1
    · filter_upwards [hM.eventually (eventually_ge_atTop 2),
        hI.eventually (eventually_gt_atTop 0), hC_ev] with n hm hi hC
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
        abs_of_nonneg (Nat.cast_nonneg _)] at hC
      rw [← (avgCase_integral_and_disc_bounds hm).1, div_le_one hi]
      calc (∫ t in (0 : ℝ)..I n, avgCaseIterCost (M n) t)
          ≤ ∫ _t in (0 : ℝ)..I n, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hi.le (hci_m (M n) hm (I n)) intervalIntegrable_const
              fun t ht ↦ (hiter_bounds (M n) hm t ht.1 (ht.2.trans hC)).2
        _ = I n := by simp
  refine ⟨hint_lim, ?_⟩
  have hup_disc : Tendsto (fun n : ℕ ↦ 1 + 1 / I n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hI)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_disc ?_ ?_
  · filter_upwards [hM.eventually (eventually_ge_atTop 2),
      hI.eventually (eventually_gt_atTop 1), hC_ev] with n hm hi hC
    have hi0 : 0 < I n := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi0,
      abs_of_nonneg (Nat.cast_nonneg _)] at hC
    rw [le_div_iff₀ hi0, avgCaseDiscSum_eq_sum]
    have hcard : I n ≤ ((⌊I n⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
    calc (M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1) * I n
        ≤ ((⌊I n⌋₊ + 1 : ℕ) : ℝ) *
            ((M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _i ∈ range (⌊I n⌋₊ + 1),
            (M n : ℝ) * Real.exp (-2 * C) / ((M n : ℝ) * Real.exp (-2 * C) + 1) := by simp
      _ ≤ ∑ i ∈ range (⌊I n⌋₊ + 1), avgCaseIterCost (M n) (i : ℝ) := by
          refine sum_le_sum fun i hi_r ↦ ?_
          have hif : i ≤ ⌊I n⌋₊ := _root_.Nat.lt_succ_iff.mp (mem_range.mp hi_r)
          have hle_I : (i : ℝ) ≤ I n := (Nat.cast_le.mpr hif).trans (Nat.floor_le hi0.le)
          exact (hiter_bounds (M n) hm (i : ℝ) (Nat.cast_nonneg i) (hle_I.trans hC)).1
  · filter_upwards [hM.eventually (eventually_ge_atTop 2),
      hI.eventually (eventually_gt_atTop 1), hC_ev] with n hm hi hC
    have hi0 : 0 < I n := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi0,
      abs_of_nonneg (Nat.cast_nonneg _)] at hC
    rw [div_le_iff₀ hi0, add_mul, one_mul, div_mul_cancel₀ _ hi0.ne', avgCaseDiscSum_eq_sum]
    calc ∑ i ∈ range (⌊I n⌋₊ + 1), avgCaseIterCost (M n) (i : ℝ)
        ≤ ∑ _i ∈ range (⌊I n⌋₊ + 1), (1 : ℝ) := sum_le_sum fun i hi_r ↦ by
          have hif : i ≤ ⌊I n⌋₊ := _root_.Nat.lt_succ_iff.mp (mem_range.mp hi_r)
          have hle_I : (i : ℝ) ≤ I n := (Nat.cast_le.mpr hif).trans (Nat.floor_le hi0.le)
          exact (hiter_bounds (M n) hm (i : ℝ) (Nat.cast_nonneg i) (hle_I.trans hC)).2
      _ = (⌊I n⌋₊ : ℝ) + 1 := by simp
      _ ≤ I n + 1 := by linarith [Nat.floor_le hi0.le]

end Papers.arxiv_2410_11874
