module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Regularized Mellin Integrals and Kernel Bounds for $\zeta_H(s, a, b)$

Formalizes the upper Mellin tail $G_a(x)$, regularized constant $c(a) = -\psi(a) - \gamma$,
Bernoulli generating-kernel remainder estimates on $(0, 1]$, holomorphy of the `(0, 1)` and
`(1, ∞)` regularized Mellin integrals for `zetaH3With`, and the right half-plane Mellin
representation of `zetaH3With` from `C_H_Zeta.tex` (§1, §6).

## Main declarations

- `upperMellinTail_eq_exp_mul_hurwitzLerchPhi`, `tailConst_one`,
  `tailConst_eq_neg_digamma_sub_eulerMascheroni`: Hurwitz–Lerch representation of $G_a(x)$ and
  $c(a) = -\psi(a) - \gamma$.
- `exists_abs_exp_div_sub_kernelSingularPoly_le`,
  `exists_abs_upperMellinTail_sub_tailSingularPoly_le`,
  `exists_abs_kernel_mul_tail_sub_poly_le`: Bernoulli generating kernel bounds on $(0, 1]$.
- `integrableOn_zetaH3_Ioo`, `analyticOnNhd_zetaH3_Ioo_integral`, `integrableOn_zetaH3_Ioi`,
  `differentiable_zetaH3_Ioi_integral`, `zetaH3With_eq_gamma_inv_integral`: holomorphy and
  Mellin integral representation of `zetaH3With` on $\mathrm{Re}(s) > 1$.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Elementary Helpers, `upperMellinTail`, and `tailConst` -/

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

private lemma hasSum_geometric_exp_neg_real {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ) * t)) ((1 - Real.exp (-t))⁻¹) := by
  refine (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma integrableOn_exp_neg_mul_Ioi {r x : ℝ} (hr : 0 < r) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-r * w)) (Set.Ioi x) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) x).congr_fun
    (fun _ _ ↦ rfl) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {r x : ℝ} (hr : 0 < r) :
    ∫ w in Set.Ioi x, Real.exp (-r * w) = Real.exp (-r * x) / r := by
  simpa [neg_div_neg_eq] using integral_exp_mul_Ioi (neg_lt_zero.mpr hr) x

/-- Evaluation of `realBernoulliEval 0 u`. -/
lemma realBernoulliEval_zero (u : ℝ) : realBernoulliEval 0 u = 1 := by
  simp [realBernoulliEval_def]

/-- Evaluation of `realBernoulliEval 1 u`. -/
lemma realBernoulliEval_one (u : ℝ) : realBernoulliEval 1 u = u - 1 / 2 := by
  rw [realBernoulliEval_def, Polynomial.bernoulli_one]; simp

private lemma realBernoulliEval_eq_aeval_complex (n : ℕ) (u : ℝ) :
    (realBernoulliEval n u : ℂ) = Polynomial.aeval (u : ℂ) (Polynomial.bernoulli n) := by
  rw [realBernoulliEval_def, Polynomial.eval_map_algebraMap, ← bernoulliFun_eq_aeval,
    ofReal_bernoulliFun_eq_aeval]

/-- Evaluation of `realBernoulliEval` at a rational cast. -/
lemma realBernoulliEval_ratCast (n : ℕ) (q : ℚ) :
    realBernoulliEval n (q : ℝ) = (((Polynomial.bernoulli n).eval q : ℚ) : ℝ) := by
  rw [realBernoulliEval_def, Polynomial.eval_map_algebraMap,
    show (q : ℝ) = algebraMap ℚ ℝ q from rfl,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

private lemma abs_log_le_inv_mul_rpow_neg {x δ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hδ : 0 < δ) :
    |Real.log x| ≤ δ⁻¹ * x ^ (-δ) := by
  rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1), ← Real.log_inv]
  have h1 : δ * Real.log x⁻¹ ≤ x⁻¹ ^ δ := by
    rw [← Real.log_rpow (inv_pos.mpr hx0)]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx0) δ)).trans
      (sub_le_self _ zero_le_one)
  rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le] at h1
  calc Real.log x⁻¹ = δ⁻¹ * (δ * Real.log x⁻¹) := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * x ^ (-δ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private lemma integrableOn_rpow_mul_abs_log_pow_Ioo {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * |Real.log x| ^ k) (Set.Ioo 0 1) := by
  let δ : ℝ := σ / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hkδ : (k : ℝ) * δ < σ := by
    have h1 : (k : ℝ) < 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (k : ℝ) * δ = σ * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by dsimp [δ]; ring
      _ < σ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr h1) hσ
      _ = σ := mul_one σ
  have hrpow :
      IntegrableOn (fun x : ℝ ↦ (δ⁻¹ ^ k) * x ^ (σ - (k : ℝ) * δ - 1)) (Set.Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
  refine hrpow.mono' (ContinuousOn.aestronglyMeasurable (fun x hx ↦
    ((Real.continuousAt_rpow_const x (σ - 1) (Or.inl hx.1.ne')).mul
      (((Real.continuousAt_log hx.1.ne').abs).pow k)).continuousWithinAt) measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Set.Ioo 0 1)
  have hlog := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_inv_mul_rpow_neg hx.1 hx.2.le hδ) k
  have hpow : x ^ (σ - 1) * (x ^ (-δ)) ^ k = x ^ (σ - (k : ℝ) * δ - 1) := by
    rw [← Real.rpow_natCast (x ^ (-δ)) k, ← Real.rpow_mul hx.1.le, ← Real.rpow_add hx.1]
    congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (pow_nonneg (abs_nonneg _) _))]
  calc x ^ (σ - 1) * |Real.log x| ^ k
      ≤ x ^ (σ - 1) * (δ⁻¹ ^ k * (x ^ (-δ)) ^ k) := by
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx.1.le _)
    _ = (δ⁻¹ ^ k) * x ^ (σ - (k : ℝ) * δ - 1) := by rw [← hpow]; ring

private lemma integrableOn_rpow_mul_one_add_abs_log_Ioo {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * (1 + |Real.log x|)) (Set.Ioo 0 1) :=
  ((integrableOn_rpow_mul_abs_log_pow_Ioo hσ 0).add
    (integrableOn_rpow_mul_abs_log_pow_Ioo hσ 1)).congr_fun
    (fun x _ ↦ by simp [mul_add]) measurableSet_Ioo

/-- Integrability of `w ↦ exp (-a * w) / (1 - exp (-w))` on `(x, ∞)` for `a, x > 0`. -/
theorem integrableOn_upperMellinTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-a * w) / (1 - Real.exp (-w))) (Set.Ioi x) := by
  refine ((integrableOn_exp_neg_mul_Ioi (x := x) ha).const_mul
    (1 - Real.exp (-x))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : x < w)
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le
    (one_sub_exp_neg_pos (hx.trans hw)).le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (one_sub_exp_neg_pos hx)
    (by linarith [Real.exp_le_exp.mpr (by linarith : -w ≤ -x)])) (Real.exp_pos _).le

/-- Nonnegativity of `upperMellinTail a x` for `x > 0`. -/
theorem upperMellinTail_nonneg {a x : ℝ} (hx : 0 < x) : 0 ≤ upperMellinTail a x := by
  rw [upperMellinTail_def]
  exact setIntegral_nonneg measurableSet_Ioi fun w hw ↦
    div_nonneg (Real.exp_pos _).le (one_sub_exp_neg_pos (hx.trans hw)).le

/-- Exponential decay bound on `upperMellinTail a x` for `a > 0` and `x > 0`. -/
theorem upperMellinTail_le_exp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    upperMellinTail a x ≤ (1 - Real.exp (-x))⁻¹ * a⁻¹ * Real.exp (-a * x) := by
  rw [upperMellinTail_def]
  calc ∫ w in Set.Ioi x, Real.exp (-a * w) / (1 - Real.exp (-w))
      ≤ ∫ w in Set.Ioi x, (1 - Real.exp (-x))⁻¹ * Real.exp (-a * w) := by
        refine setIntegral_mono_on (integrableOn_upperMellinTail ha hx)
          ((integrableOn_exp_neg_mul_Ioi ha).const_mul _) measurableSet_Ioi
          fun w (hw : x < w) ↦ ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (one_sub_exp_neg_pos hx)
          (by linarith [Real.exp_le_exp.mpr (by linarith : -w ≤ -x)])) (Real.exp_pos _).le
    _ = (1 - Real.exp (-x))⁻¹ * a⁻¹ * Real.exp (-a * x) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi ha]; ring

/-- Series expansion $G_a(x) = \sum_{n=0}^\infty \frac{e^{-(n + a) x}}{n + a}$ for $a, x > 0$. -/
theorem hasSum_upperMellinTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a))
      (upperMellinTail a x) := by
  let g : ℕ → ℝ → ℝ := fun n w ↦ Real.exp (-((n : ℝ) + a) * w)
  have hpoint (w : ℝ) (hw : w ∈ Set.Ioi x) :
      ENNReal.ofReal (Real.exp (-a * w) / (1 - Real.exp (-w))) =
        ∑' n : ℕ, ENNReal.ofReal (g n w) := by
    have hs := ((hasSum_geometric_exp_neg_real (hx.trans hw)).mul_left
      (Real.exp (-a * w))).congr_fun (g := fun n ↦ g n w) fun n ↦ by
      dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
    rw [← div_eq_mul_inv] at hs
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hs.summable]
  have hterm (n : ℕ) : ∫⁻ w in Set.Ioi x, ENNReal.ofReal (g n w) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a)) := by
    have hna : 0 < (n : ℝ) + a := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hna)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ (Real.exp_pos _).le),
      integral_exp_neg_mul_Ioi hna]
  have hsumm : Summable fun n : ℕ ↦ Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr hx))).mul_left (Real.exp (-a * x) * a⁻¹)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    calc Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a)
        = (Real.exp (-a * x) * Real.exp ((n : ℝ) * -x)) * ((n : ℝ) + a)⁻¹ := by
          rw [div_eq_mul_inv, ← Real.exp_add]; congr 2; ring
      _ = Real.exp (-a * x) * ((n : ℝ) + a)⁻¹ * Real.exp (-x) ^ n := by
          rw [Real.exp_nat_mul, mul_right_comm]
      _ ≤ (Real.exp (-a * x) * a⁻¹) * Real.exp (-x) ^ n := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlint : ∫⁻ w in Set.Ioi x, ENNReal.ofReal (Real.exp (-a * w) / (1 - Real.exp (-w))) =
      ENNReal.ofReal (∑' n : ℕ, Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hpoint, lintegral_tsum fun n ↦
      (by fun_prop : Measurable fun w ↦ ENNReal.ofReal (g n w)).aemeasurable]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
  have heq : ENNReal.ofReal (upperMellinTail a x) =
      ENNReal.ofReal (∑' n : ℕ, Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a)) := by
    rw [upperMellinTail_def, integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem
      measurableSet_Ioi).mono fun w hw ↦ div_nonneg (Real.exp_pos _).le
      (one_sub_exp_neg_pos (hx.trans hw)).le) (Measurable.aestronglyMeasurable (by fun_prop)),
      ENNReal.ofReal_toReal (by rw [hlint]; exact ENNReal.ofReal_lt_top.ne), hlint]
  rw [ENNReal.ofReal_eq_ofReal_iff (upperMellinTail_nonneg hx)
    (tsum_nonneg fun _ ↦ by positivity)] at heq
  exact heq ▸ hsumm.hasSum

/-- Relation between `upperMellinTail` and `Complex.hurwitzLerchPhi` for $a, x > 0$:
$$G_a(x) = e^{-a x} \Phi(e^{-x}, 1; a).$$ -/
theorem upperMellinTail_eq_exp_mul_hurwitzLerchPhi {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (upperMellinTail a x : ℂ) = Complex.exp (-(a : ℂ) * x) *
      Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ) := by
  have he_norm : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hne : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one he_norm 1 hne,
    hurwitzLerchZeta_of_forall_add_ne_zero _ _ hne]
  have hsum_c :
      HasSum (fun n : ℕ ↦ ((Real.exp (-((n : ℝ) + a) * x) / ((n : ℝ) + a) : ℝ) : ℂ))
        (upperMellinTail a x : ℂ) := Complex.ofRealCLM.hasSum (hasSum_upperMellinTail ha hx)
  refine hsum_c.unique (((summable_hurwitzLerchTerm_of_norm_lt_one he_norm 1
      hne).hasSum.mul_left _).congr_fun fun n ↦ ?_)
  rw [Complex.cpow_one, ← Complex.exp_nat_mul, mul_div_assoc', ← Complex.exp_add]
  push_cast [Complex.ofReal_exp]; congr 2; ring

private lemma hasDerivAt_upperMellinTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (upperMellinTail a) (-(Real.exp (-a * x) / (1 - Real.exp (-x)))) x := by
  let f : ℝ → ℝ := fun w ↦ Real.exp (-a * w) / (1 - Real.exp (-w))
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun w (hw : 0 < w) ↦
    ((continuousAt_id.const_mul (-a)).rexp.div
      (continuousAt_const.sub continuousAt_id.neg.rexp)
      (one_sub_exp_neg_pos hw).ne').continuousWithinAt
  let c : ℝ := x / 2
  have hc : 0 < c := half_pos hx
  have hsplit : ∀ y ∈ Set.Ioi c,
      upperMellinTail a y = upperMellinTail a c - ∫ w in c..y, f w := fun y (hy : c < y) ↦ by
    have hic : IntegrableOn f (Set.Ioc c y) :=
      (hf_cont.mono fun w (hw : w ∈ Set.Icc c y) ↦ hc.trans_le hw.1).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hsu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hic
      (integrableOn_upperMellinTail ha (hc.trans hy))
    rw [Set.Ioc_union_Ioi_eq_Ioi hy.le, ← intervalIntegral.integral_of_le hy.le] at hsu
    rw [upperMellinTail_def, upperMellinTail_def]; change _ = _ - ∫ w in c..y, f w
    dsimp only [f] at hsu ⊢; linarith [hsu]
  have hint_c : IntervalIntegrable f volume c x :=
    (hf_cont.mono fun w hw ↦ Set.mem_Ioi.mpr (by
      rcases Set.mem_uIcc.mp hw with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)).intervalIntegrable
  exact ((intervalIntegral.integral_hasDerivAt_right hint_c
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((hf_cont x hx).continuousAt (isOpen_Ioi.mem_nhds hx))).const_sub _).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (half_lt_self hx)) fun y hy ↦ hsplit y hy)

/-- Continuity of `upperMellinTail a` on `(0, ∞)` for `a > 0`. -/
theorem continuousOn_upperMellinTail {a : ℝ} (ha : 0 < a) :
    ContinuousOn (upperMellinTail a) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_upperMellinTail ha hx).continuousAt.continuousWithinAt

/-- Bernoulli remainder bound on `(0, 1]` for the Bose–Einstein exponential kernel:
$\bigl|e^{u x}/(1 - e^{-x}) - P_{u,M}(x)\bigr| \le C x^M$ on $x \in (0, 1]$. -/
theorem exists_abs_exp_div_sub_kernelSingularPoly_le (u : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |Real.exp (u * x) / (1 - Real.exp (-x)) - kernelSingularPoly u M x| ≤ C * x ^ M := by
  obtain ⟨B, hBpos, hB⟩ := Bernoulli.exists_norm_aeval_bernoulli_div_factorial_le_of_norm_le
    ‖(u : ℂ) + 1‖ two_pos (by linarith [Real.pi_gt_three])
  refine ⟨2 * B / 2 ^ (M + 1), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
  have hnorm_x : ‖(x : ℂ)‖ < 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; linarith [Real.pi_gt_three]
  have hgen : ((Real.exp (u * x) / (1 - Real.exp (-x)) : ℝ) : ℂ) =
      (x : ℂ)⁻¹ * Bernoulli.bernoulliGenKernel ((u : ℂ) + 1) (x : ℂ) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have he1 : Real.exp x - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hx0.ne']
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ hx_ne]
    have hmul : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp : Real.exp ((u + 1) * x) = Real.exp (u * x) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have hreal : Real.exp (u * x) / (1 - Real.exp (-x)) =
        x⁻¹ * (x * Real.exp ((u + 1) * x) / (Real.exp x - 1)) := by
      rw [← mul_div_mul_left _ _ (Real.exp_pos x).ne', hmul, mul_comm (Real.exp x), ← hexp]
      field_simp [hx0.ne', he1]
    exact_mod_cast hreal
  have htail := (hasSum_nat_add_iff' (M + 1)).mpr
    (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial ((u : ℂ) + 1) hnorm_x)
  have hpoly : (kernelSingularPoly u M x : ℂ) =
      (x : ℂ)⁻¹ * ∑ n ∈ Finset.range (M + 1),
        Polynomial.aeval ((u : ℂ) + 1) (Polynomial.bernoulli n) * (x : ℂ) ^ n /
          (n.factorial : ℂ) := by
    rw [kernelSingularPoly_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      realBernoulliEval_eq_aeval_complex, Complex.ofReal_zpow,
      show ((n : ℤ) - 1 : ℤ) = (-1 : ℤ) + (n : ℤ) by ring,
      zpow_add₀ (Complex.ofReal_ne_zero.mpr hx0.ne'), zpow_neg_one, zpow_natCast]
    push_cast; ring
  have hdiff : ((Real.exp (u * x) / (1 - Real.exp (-x)) - kernelSingularPoly u M x : ℝ) : ℂ) =
      (x : ℂ)⁻¹ * ∑' k : ℕ,
        Polynomial.aeval ((u : ℂ) + 1) (Polynomial.bernoulli (k + (M + 1))) *
          (x : ℂ) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℂ) := by
    rw [Complex.ofReal_sub, hgen, hpoly, ← mul_sub, ← htail.tsum_eq]
  have hsumm_maj : Summable (fun k : ℕ ↦ (B / 2 ^ (M + 1)) * x ^ (M + 1) * (x / 2) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hbound_term : ∀ k : ℕ,
      ‖Polynomial.aeval ((u : ℂ) + 1) (Polynomial.bernoulli (k + (M + 1))) *
        (x : ℂ) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℂ)‖ ≤
        (B / 2 ^ (M + 1)) * x ^ (M + 1) * (x / 2) ^ k := fun k ↦ by
    have hk := hB ((u : ℂ) + 1) le_rfl (k + (M + 1))
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx0.le]
    calc _ ≤ (B / 2 ^ (k + (M + 1))) * x ^ (k + (M + 1)) := by gcongr
      _ = (B / 2 ^ (M + 1)) * x ^ (M + 1) * (x / 2) ^ k := by rw [pow_add, pow_add, div_pow]; ring
  have hsumm_tail := Summable.of_norm_bounded hsumm_maj hbound_term
  have hnorm_tail : ‖∑' k : ℕ,
      Polynomial.aeval ((u : ℂ) + 1) (Polynomial.bernoulli (k + (M + 1))) *
        (x : ℂ) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℂ)‖ ≤
      (2 * B / 2 ^ (M + 1)) * x ^ (M + 1) := by
    calc ‖∑' k : ℕ, _‖
        ≤ ∑' k : ℕ, ‖Polynomial.aeval ((u : ℂ) + 1) (Polynomial.bernoulli (k + (M + 1))) *
            (x : ℂ) ^ (k + (M + 1)) / ((k + (M + 1)).factorial : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsumm_tail.norm
      _ ≤ ∑' k : ℕ, (B / 2 ^ (M + 1)) * x ^ (M + 1) * (x / 2) ^ k :=
          hsumm_tail.norm.tsum_le_tsum hbound_term hsumm_maj
      _ = (B / 2 ^ (M + 1)) * x ^ (M + 1) * (1 - x / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
      _ ≤ (B / 2 ^ (M + 1)) * x ^ (M + 1) * 2 := by
          gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      _ = (2 * B / 2 ^ (M + 1)) * x ^ (M + 1) := by ring
  calc |Real.exp (u * x) / (1 - Real.exp (-x)) - kernelSingularPoly u M x|
      = ‖((Real.exp (u * x) / (1 - Real.exp (-x)) - kernelSingularPoly u M x : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = x⁻¹ * ‖∑' k : ℕ, _‖ := by
        rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    _ ≤ x⁻¹ * ((2 * B / 2 ^ (M + 1)) * x ^ (M + 1)) := by gcongr
    _ = (2 * B / 2 ^ (M + 1)) * x ^ M := by rw [pow_succ' x M]; field_simp [hx0.ne']

private lemma integrableOn_tailConst_kernel (a : ℝ) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹) (Set.Ioc 0 1) := by
  obtain ⟨C, _, hC⟩ := exists_abs_exp_div_sub_kernelSingularPoly_le (-a) 0
  refine (integrableOn_const (C := C) (hs := by simp)).mono'
    (ContinuousOn.aestronglyMeasurable (fun w (hw : w ∈ Set.Ioc 0 1) ↦
      (((continuousAt_id.const_mul (-a)).rexp.div
        (continuousAt_const.sub continuousAt_id.neg.rexp)
        (one_sub_exp_neg_pos hw.1).ne').sub
        (continuousAt_id.inv₀ hw.1.ne')).continuousWithinAt) measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  have hpoly0 : kernelSingularPoly (-a) 0 w = w⁻¹ := by
    simp [kernelSingularPoly_def, realBernoulliEval_zero]
  simpa [hpoly0, Real.norm_eq_abs] using hC w hw

/-- Evaluation of the base constant `tailConst 1 = 0`. -/
theorem tailConst_one : tailConst 1 = 0 := by
  let f₁ : ℝ → ℝ := fun w ↦ Real.log (1 - Real.exp (-w))
  have h1_deriv : ∀ w ∈ Set.Ici (1 : ℝ),
      HasDerivAt f₁ (Real.exp (-1 * w) / (1 - Real.exp (-w))) w := fun w hw ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-w)) w := by
      simpa using ((hasDerivAt_id w).neg.exp).const_sub 1
    simpa [f₁, neg_one_mul] using hd.log (one_sub_exp_neg_pos (zero_lt_one.trans_le hw)).ne'
  have h1_top : Tendsto f₁ atTop (𝓝 0) := by
    have ht1 : Tendsto (fun w : ℝ ↦ 1 - Real.exp (-w)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    simpa [f₁, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ht1
  have hIoi : upperMellinTail 1 1 = -Real.log (1 - Real.exp (-1)) := by
    rw [upperMellinTail_def, integral_Ioi_of_hasDerivAt_of_tendsto' h1_deriv
      (integrableOn_upperMellinTail zero_lt_one zero_lt_one) h1_top]; simp [f₁]
  let f₂ : ℝ → ℝ := fun w ↦ Real.log ((1 - Real.exp (-w)) / w)
  have h2_deriv : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f₂ (Real.exp (-1 * w) / (1 - Real.exp (-w)) - w⁻¹) w := fun w hw ↦ by
    have h1e := one_sub_exp_neg_pos hw.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-w)) w := by
      simpa using ((hasDerivAt_id w).neg.exp).const_sub 1
    refine ((hd1.div (hasDerivAt_id' w) hw.1.ne').log (div_pos h1e hw.1).ne').congr_deriv ?_
    simp only [Pi.div_apply, neg_one_mul]; field_simp [hw.1.ne', h1e.ne']
  have h2_bot : Tendsto f₂ (𝓝[>] 0) (𝓝 0) := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    have hslope : Tendsto (fun w : ℝ ↦ (1 - Real.exp (-w)) / w) (𝓝[>] 0) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono 0 fun _ (hw : _ ∈ Set.Ioi 0) ↦ hw.ne')).congr
        fun _ ↦ by simp [slope_def_field]
    simpa [f₂, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hslope
  have h2_top : Tendsto f₂ (𝓝[<] 1) (𝓝 (Real.log (1 - Real.exp (-1)))) := by
    have hc : ContinuousAt f₂ 1 :=
      (((continuousAt_const.sub continuousAt_id.neg.rexp).div continuousAt_id one_ne_zero).log
        (div_pos (one_sub_exp_neg_pos zero_lt_one) zero_lt_one).ne')
    simpa [f₂] using hc.continuousWithinAt.tendsto
  have hIoc : ∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-1 * w) / (1 - Real.exp (-w)) - w⁻¹) =
      Real.log (1 - Real.exp (-1)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one h2_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_tailConst_kernel 1)) h2_bot h2_top
  rw [tailConst_def, hIoi, hIoc]; ring

/-- Closed-form evaluation $c(a) = -\psi(a) - \gamma$ for all $a > 0$. -/
theorem tailConst_eq_neg_digamma_sub_eulerMascheroni {a : ℝ} (ha : 0 < a) :
    tailConst a = -Real.digamma a - Real.eulerMascheroniConstant := by
  have hint_full : IntegrableOn
      (fun w : ℝ ↦ (Real.exp (-a * w) - Real.exp (-1 * w)) / (1 - Real.exp (-w)))
      (Set.Ioi 0) :=
    (Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi ha zero_lt_one).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hoi : upperMellinTail a 1 - upperMellinTail 1 1 =
      ∫ w in Set.Ioi (1 : ℝ), (Real.exp (-a * w) - Real.exp (-1 * w)) / (1 - Real.exp (-w)) := by
    rw [upperMellinTail_def, upperMellinTail_def,
      ← integral_sub (integrableOn_upperMellinTail ha zero_lt_one)
        (integrableOn_upperMellinTail zero_lt_one zero_lt_one)]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  have hoc :
      (∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)) -
        (∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-1 * w) / (1 - Real.exp (-w)) - w⁻¹)) =
        ∫ w in Set.Ioc (0 : ℝ) 1,
          (Real.exp (-a * w) - Real.exp (-1 * w)) / (1 - Real.exp (-w)) := by
    rw [← integral_sub (integrableOn_tailConst_kernel a) (integrableOn_tailConst_kernel 1)]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ by ring
  have hfull : tailConst a - tailConst 1 =
      ∫ w in Set.Ioi (0 : ℝ), (Real.exp (-a * w) - Real.exp (-1 * w)) / (1 - Real.exp (-w)) := by
    rw [tailConst_def, tailConst_def, show (upperMellinTail a 1 +
        ∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)) -
        (upperMellinTail 1 1 +
          ∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-1 * w) / (1 - Real.exp (-w)) - w⁻¹)) =
        (upperMellinTail a 1 - upperMellinTail 1 1) +
        ((∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)) -
          (∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-1 * w) / (1 - Real.exp (-w)) - w⁻¹))) by ring,
      hoi, hoc, add_comm, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Set.Ioc_subset_Ioi_self)
        (hint_full.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [tailConst_one, sub_zero, show (∫ w in Set.Ioi (0 : ℝ),
      (Real.exp (-a * w) - Real.exp (-1 * w)) / (1 - Real.exp (-w))) =
      Real.digamma 1 - Real.digamma a by
        simpa [neg_one_mul] using (Real.digamma_sub_digamma_eq_integral ha zero_lt_one).symm,
    Real.digamma_one] at hfull
  linarith

/-- Complex cast of `tailConst a`: `(tailConst a : ℂ) = -Complex.digamma a - γ`. -/
theorem ofReal_tailConst {a : ℝ} (ha : 0 < a) :
    (tailConst a : ℂ) = -Complex.digamma (a : ℂ) - (Real.eulerMascheroniConstant : ℂ) := by
  rw [tailConst_eq_neg_digamma_sub_eulerMascheroni ha]
  push_cast [← Complex.digamma_ofReal]; rfl

/-- Relation `(tailConst a : ℂ) = stieltjesConst 0 a - γ` for `a > 0`. -/
theorem tailConst_eq_stieltjesConst_sub {a : ℝ} (ha : 0 < a) :
    (tailConst a : ℂ) = stieltjesConst 0 a - (Real.eulerMascheroniConstant : ℂ) := by
  rw [ofReal_tailConst ha, stieltjesConst_zero_eq_neg_digamma ha]

/-! ### 2. `tailSingularPoly` Remainder Bounds and Regularized Integral Holomorphy -/

/-- Remainder bound on `(0, 1]` for `upperMellinTail a x - tailSingularPoly a M x`:
$\bigl|G_a(x) - Q_{a,M}(x)\bigr| \le C x^{M + 1}$ on $x \in (0, 1]$. -/
theorem exists_abs_upperMellinTail_sub_tailSingularPoly_le {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |upperMellinTail a x - tailSingularPoly a M x| ≤ C * x ^ (M + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_exp_div_sub_kernelSingularPoly_le (-a) M
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
  have hK_split : upperMellinTail a x = (-Real.log x + tailConst a) -
      ∫ w in Set.Ioc (0 : ℝ) x, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹) := by
    have hsplit_oi : upperMellinTail a x - upperMellinTail a 1 =
        ∫ w in Set.Ioc x 1, Real.exp (-a * w) / (1 - Real.exp (-w)) := by
      have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_upperMellinTail ha hx0).mono_set fun _ hw ↦ hw.1)
        (integrableOn_upperMellinTail ha zero_lt_one)
      rw [Set.Ioc_union_Ioi_eq_Ioi hx1] at hu
      rw [upperMellinTail_def, upperMellinTail_def]; linarith
    have hlog_int : ∫ w in Set.Ioc x 1, w⁻¹ = -Real.log x := by
      rw [← intervalIntegral.integral_of_le hx1, integral_inv_of_pos hx0 zero_lt_one,
        one_div, Real.log_inv]
    have hkern_int := integrableOn_tailConst_kernel a
    have hsplit_oc :
        (∫ w in Set.Ioc (0 : ℝ) 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)) -
          (∫ w in Set.Ioc (0 : ℝ) x, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹)) =
          ∫ w in Set.Ioc x 1, (Real.exp (-a * w) / (1 - Real.exp (-w)) - w⁻¹) := by
      have hu := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hkern_int.mono_set (Set.Ioc_subset_Ioc_right hx1))
        (hkern_int.mono_set (Set.Ioc_subset_Ioc_left hx0.le))
      rw [Set.Ioc_union_Ioc_eq_Ioc hx0.le hx1] at hu; linarith
    have hi1 := (integrableOn_upperMellinTail ha hx0).mono_set
      fun _ (hw : _ ∈ Set.Ioc x 1) ↦ hw.1
    have hi2 : IntegrableOn (fun w : ℝ ↦ w⁻¹) (Set.Ioc x 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mp
        ((continuousOn_inv₀.mono fun w hw ↦ Set.mem_compl_singleton_iff.mpr (by
          rcases Set.mem_uIcc.mp hw with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)).intervalIntegrable)
    rw [tailConst_def]; linarith [hsplit_oi, hlog_int, hsplit_oc, integral_sub hi1 hi2]
  have hint_j : ∀ j ∈ Finset.Ico 1 (M + 1), IntegrableOn
      (fun w : ℝ ↦ realBernoulliEval j (1 - a) / (j.factorial : ℝ) * w ^ ((j : ℤ) - 1))
      (Set.Ioc 0 x) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    exact ((by fun_prop : Continuous fun w : ℝ ↦
        realBernoulliEval j (1 - a) / (j.factorial : ℝ) * w ^ (j - 1)).integrableOn_Ioc).congr_fun
      (fun w _ ↦ by rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast])
      measurableSet_Ioc
  have hsplit_poly : ∀ w ∈ Set.Ioc (0 : ℝ) x,
      kernelSingularPoly (-a) M w - w⁻¹ = ∑ j ∈ Finset.Ico 1 (M + 1),
        realBernoulliEval j (1 - a) / (j.factorial : ℝ) * w ^ ((j : ℤ) - 1) := fun w _ ↦ by
    rw [kernelSingularPoly_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp only [CharP.cast_eq_zero, zero_sub, zpow_neg_one, realBernoulliEval_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [show -a + 1 = 1 - a by ring]; ring
  have hpoly_int :
      ∑ j ∈ Finset.Ico 1 (M + 1), realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * x ^ j =
        ∫ w in Set.Ioc (0 : ℝ) x, (kernelSingularPoly (-a) M w - w⁻¹) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplit_poly,
      MeasureTheory.integral_finsetSum (Finset.Ico 1 (M + 1)) hint_j]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hcongr : ∫ w in Set.Ioc (0 : ℝ) x,
          realBernoulliEval j (1 - a) / (j.factorial : ℝ) * w ^ ((j : ℤ) - 1) =
        realBernoulliEval j (1 - a) / (j.factorial : ℝ) * ∫ w in (0 : ℝ)..x, w ^ (j - 1) := by
      rw [intervalIntegral.integral_of_le hx0.le, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ by
        rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hcongr, integral_pow, zero_pow (Nat.sub_add_cancel hj1 ▸ Nat.succ_ne_zero (j - 1)),
      sub_zero, Nat.sub_add_cancel hj1]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast Nat.sub_add_cancel hj1]
    field_simp [hj_ne]
  have hi_k := (integrableOn_tailConst_kernel a).mono_set (Set.Ioc_subset_Ioc_right hx1)
  have hi_p : IntegrableOn (fun w : ℝ ↦ kernelSingularPoly (-a) M w - w⁻¹) (Set.Ioc 0 x) :=
    MeasureTheory.IntegrableOn.congr_fun
      (MeasureTheory.integrable_finsetSum (Finset.Ico 1 (M + 1)) hint_j)
      (fun w hw ↦ (hsplit_poly w hw).symm) measurableSet_Ioc
  have hsub_eq : upperMellinTail a x - tailSingularPoly a M x = -∫ w in Set.Ioc (0 : ℝ) x,
      (Real.exp (-a * w) / (1 - Real.exp (-w)) - kernelSingularPoly (-a) M w) := by
    rw [tailSingularPoly_def, hK_split, hpoly_int, sub_sub_sub_comm, sub_self, zero_sub,
      ← integral_sub hi_k hi_p]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ by ring
  have hint_diff : IntegrableOn
      (fun w : ℝ ↦ Real.exp (-a * w) / (1 - Real.exp (-w)) - kernelSingularPoly (-a) M w)
      (Set.Ioc 0 x) :=
    (hi_k.sub hi_p).congr_fun (fun w _ ↦ by simp only [Pi.sub_apply, neg_mul]; ring)
      measurableSet_Ioc
  calc |upperMellinTail a x - tailSingularPoly a M x|
      = ‖∫ w in Set.Ioc (0 : ℝ) x,
          (Real.exp (-a * w) / (1 - Real.exp (-w)) - kernelSingularPoly (-a) M w)‖ := by
        rw [hsub_eq, abs_neg, Real.norm_eq_abs]
    _ ≤ ∫ w in Set.Ioc (0 : ℝ) x,
          ‖Real.exp (-a * w) / (1 - Real.exp (-w)) - kernelSingularPoly (-a) M w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in Set.Ioc (0 : ℝ) x, C * w ^ M := by
        refine setIntegral_mono_on hint_diff.norm
          ((continuous_const.mul (continuous_pow M)).integrableOn_Ioc) measurableSet_Ioc
          fun w hw ↦ ?_
        simpa [Real.norm_eq_abs] using hC w ⟨hw.1, hw.2.trans hx1⟩
    _ = C * x ^ (M + 1) / (M + 1) := by
        rw [← intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_const_mul,
          integral_pow, zero_pow (Nat.succ_ne_zero M), sub_zero]; ring
    _ ≤ C * x ^ (M + 1) := div_le_self (mul_nonneg hC0 (pow_nonneg hx0.le _))
        (by linarith [Nat.cast_nonneg (α := ℝ) M])

private lemma abs_tailSingularPoly_le (a : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |tailSingularPoly a M x| ≤ C * (1 + |Real.log x|) := by
  let S : ℝ := ∑ j ∈ Finset.Ico 1 (M + 1), |realBernoulliEval j (1 - a)| / ((j.factorial : ℝ) * j)
  refine ⟨1 + |tailConst a| + S, by positivity, fun x hx ↦ ?_⟩
  rw [tailSingularPoly_def]
  have h1 : |-Real.log x + tailConst a| ≤ (1 + |tailConst a|) * (1 + |Real.log x|) := by
    calc |-Real.log x + tailConst a| ≤ |Real.log x| + |tailConst a| := by
          simpa [abs_neg] using abs_add_le (-Real.log x) (tailConst a)
      _ ≤ (1 + |Real.log x|) + |tailConst a| * (1 + |Real.log x|) := by
          nlinarith [abs_nonneg (tailConst a), abs_nonneg (Real.log x)]
      _ = (1 + |tailConst a|) * (1 + |Real.log x|) := by ring
  have h2 : |∑ j ∈ Finset.Ico 1 (M + 1),
        realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * x ^ j| ≤
      S * (1 + |Real.log x|) := by
    calc |∑ j ∈ Finset.Ico 1 (M + 1), _|
        ≤ ∑ j ∈ Finset.Ico 1 (M + 1),
            |realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * x ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ S := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ) * j),
            abs_pow, abs_of_pos hx.1]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1.le hx.2)
      _ ≤ S * (1 + |Real.log x|) :=
          le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log x)])
  exact (abs_sub _ _).trans (by linarith)

private lemma mul_abs_kernelSingularPoly_le (u : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, x * |kernelSingularPoly u M x| ≤ C := by
  let C : ℝ := ∑ n ∈ Finset.range (M + 1), |realBernoulliEval n (u + 1)| / (n.factorial : ℝ)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ by positivity, fun x hx ↦ ?_⟩
  rw [kernelSingularPoly_def]
  calc x * |∑ n ∈ Finset.range (M + 1), _|
      ≤ x * ∑ n ∈ Finset.range (M + 1),
          |realBernoulliEval n (u + 1) / (n.factorial : ℝ) * x ^ ((n : ℤ) - 1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hx.1.le
    _ = ∑ n ∈ Finset.range (M + 1),
          (|realBernoulliEval n (u + 1)| / (n.factorial : ℝ)) * x ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [abs_mul, abs_div, Nat.abs_cast, abs_zpow, abs_of_pos hx.1,
          show (n : ℤ) - 1 = (-1 : ℤ) + (n : ℤ) by ring,
          zpow_add₀ hx.1.ne', zpow_neg_one, zpow_natCast]
        have hx_ne : x ≠ 0 := hx.1.ne'; field_simp [hx_ne]
    _ ≤ C := Finset.sum_le_sum fun n _ ↦
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1.le hx.2)

/-- Product remainder bound on `(0, 1]` for `zetaH3With`:
$\bigl|e^{(a-b)x}/(1 - e^{-x}) G_a(x) - P_{a-b,M}(x) Q_{a,M}(x)\bigr|
  \le C x^M (1 + |\log x|)$. -/
theorem exists_abs_kernel_mul_tail_sub_poly_le {a b : ℝ} (ha : 0 < a) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
          kernelSingularPoly (a - b) M x * tailSingularPoly a M x| ≤
        C * x ^ M * (1 + |Real.log x|) := by
  obtain ⟨C₁, hC₁, hK⟩ := exists_abs_exp_div_sub_kernelSingularPoly_le (a - b) M
  obtain ⟨C₂, hC₂, hP⟩ := mul_abs_kernelSingularPoly_le (a - b) M
  obtain ⟨C₃, hC₃, hG⟩ := exists_abs_upperMellinTail_sub_tailSingularPoly_le ha M
  obtain ⟨C₄, _, hQ⟩ := abs_tailSingularPoly_le a M
  refine ⟨C₁ * (C₃ + C₄) + C₂ * C₃, by positivity, fun x hx ↦ ?_⟩
  have hG_bound : |upperMellinTail a x| ≤ (C₃ + C₄) * (1 + |Real.log x|) := by
    have hxpow : x ^ (M + 1) ≤ 1 + |Real.log x| :=
      (pow_le_one₀ hx.1.le hx.2).trans (by linarith [abs_nonneg (Real.log x)])
    calc |upperMellinTail a x|
        ≤ |upperMellinTail a x - tailSingularPoly a M x| + |tailSingularPoly a M x| := by
          simpa [sub_add_cancel] using abs_add_le (upperMellinTail a x - tailSingularPoly a M x)
            (tailSingularPoly a M x)
      _ ≤ (C₃ + C₄) * (1 + |Real.log x|) := by
          linarith [hG x hx, hQ x hx, mul_le_mul_of_nonneg_left hxpow hC₃]
  have h1 : |(Real.exp ((a - b) * x) / (1 - Real.exp (-x)) - kernelSingularPoly (a - b) M x) *
        upperMellinTail a x| ≤ C₁ * (C₃ + C₄) * x ^ M * (1 + |Real.log x|) := by
    rw [abs_mul]
    calc _ ≤ (C₁ * x ^ M) * ((C₃ + C₄) * (1 + |Real.log x|)) :=
          mul_le_mul (hK x hx) hG_bound (abs_nonneg _) (mul_nonneg hC₁ (pow_nonneg hx.1.le _))
      _ = C₁ * (C₃ + C₄) * x ^ M * (1 + |Real.log x|) := by ring
  have h2 : |kernelSingularPoly (a - b) M x * (upperMellinTail a x - tailSingularPoly a M x)| ≤
      C₂ * C₃ * x ^ M * (1 + |Real.log x|) := by
    rw [abs_mul]
    calc |kernelSingularPoly (a - b) M x| * |upperMellinTail a x - tailSingularPoly a M x|
        ≤ (x * |kernelSingularPoly (a - b) M x|) * C₃ * x ^ M := by
          calc _ ≤ |kernelSingularPoly (a - b) M x| * (C₃ * x ^ (M + 1)) :=
                mul_le_mul_of_nonneg_left (hG x hx) (abs_nonneg _)
            _ = _ := by rw [pow_succ]; ring
      _ ≤ C₂ * C₃ * x ^ M * (1 + |Real.log x|) := by
          have hle : (x * |kernelSingularPoly (a - b) M x|) * C₃ * x ^ M ≤ C₂ * C₃ * x ^ M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP x hx) hC₃)
              (pow_nonneg hx.1.le _)
          exact hle.trans (le_mul_of_one_le_right
            (mul_nonneg (mul_nonneg hC₂ hC₃) (pow_nonneg hx.1.le _))
            (by linarith [abs_nonneg (Real.log x)]))
  have hid :
      Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
          kernelSingularPoly (a - b) M x * tailSingularPoly a M x =
        (Real.exp ((a - b) * x) / (1 - Real.exp (-x)) - kernelSingularPoly (a - b) M x) *
            upperMellinTail a x +
          kernelSingularPoly (a - b) M x * (upperMellinTail a x - tailSingularPoly a M x) := by
    ring
  rw [hid]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma continuousAt_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t by
      ext t; exact Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_poly_Ioo (a b : ℝ) (M : ℕ) :
    ContinuousOn (fun x : ℝ ↦ kernelSingularPoly (a - b) M x * tailSingularPoly a M x)
      (Set.Ioo 0 1) := by
  intro x hx
  have h3 : ContinuousAt (kernelSingularPoly (a - b) M) x := by
    rw [show kernelSingularPoly (a - b) M = fun t : ℝ ↦ ∑ n ∈ Finset.range (M + 1),
        realBernoulliEval n (a - b + 1) / (n.factorial : ℝ) * t ^ ((n : ℤ) - 1) from
      funext fun t ↦ kernelSingularPoly_def _ _ _]
    exact continuousAt_fun_sum _ fun n _ ↦
      continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl hx.1.ne'))
  have h4 : ContinuousAt (tailSingularPoly a M) x := by
    rw [show tailSingularPoly a M = fun t : ℝ ↦ (-Real.log t + tailConst a) -
        ∑ j ∈ Finset.Ico 1 (M + 1),
          realBernoulliEval j (1 - a) / ((j.factorial : ℝ) * j) * t ^ j from
      funext fun t ↦ tailSingularPoly_def _ _ _]
    exact ((Real.continuousAt_log hx.1.ne').neg.add continuousAt_const).sub
      (continuousAt_fun_sum _ fun j _ ↦ continuousAt_const.mul (continuousAt_id.pow j))
  exact (h3.mul h4).continuousWithinAt

private lemma continuousOn_zetaH3_kern_Ioo {a b : ℝ} (ha : 0 < a) (M : ℕ) :
    ContinuousOn (fun x : ℝ ↦
      Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
        kernelSingularPoly (a - b) M x * tailSingularPoly a M x) (Set.Ioo 0 1) := by
  intro x hx
  have h1 : ContinuousAt (fun t : ℝ ↦ Real.exp ((a - b) * t) / (1 - Real.exp (-t))) x :=
    (continuousAt_id.const_mul (a - b)).rexp.div (continuousAt_const.sub continuousAt_id.neg.rexp)
      (one_sub_exp_neg_pos hx.1).ne'
  have h2 := (continuousOn_upperMellinTail ha x hx.1).continuousAt (isOpen_Ioi.mem_nhds hx.1)
  exact ((h1.mul h2).continuousWithinAt).sub (continuousOn_poly_Ioo a b M x hx)

/-- Integrability of the `(0, 1)` regularized Mellin integrand of `zetaH3With` for `a > 0` and
`-(M : ℝ) < s.re`. -/
theorem integrableOn_zetaH3_Ioo {a b : ℝ} (ha : 0 < a) (M : ℕ) {s : ℂ}
    (hs : -(M : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
        kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) (Set.Ioo 0 1) := by
  obtain ⟨C, _, hC⟩ := exists_abs_kernel_mul_tail_sub_poly_le (b := b) ha M
  refine ((integrableOn_rpow_mul_one_add_abs_log_Ioo (σ := s.re + (M : ℝ))
    (by linarith)).const_mul C).mono'
    (ContinuousOn.aestronglyMeasurable (fun x hx ↦ ((Complex.continuousAt_ofReal_cpow_const x
      (s - 1) (Or.inr hx.1.ne')).mul (Complex.continuous_ofReal.continuousAt.comp
        ((continuousOn_zetaH3_kern_Ioo ha M x hx).continuousAt
          (isOpen_Ioo.mem_nhds hx)))).continuousWithinAt) measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Set.Ioo 0 1)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
    Complex.sub_re, Complex.one_re]
  have hpow : x ^ (s.re - 1) * x ^ M = x ^ (s.re + (M : ℝ) - 1) := by
    rw [← Real.rpow_natCast x M, ← Real.rpow_add hx.1]; congr 1; ring
  calc x ^ (s.re - 1) * |_ - _|
      ≤ x ^ (s.re - 1) * (C * x ^ M * (1 + |Real.log x|)) :=
        mul_le_mul_of_nonneg_left (hC x ⟨hx.1, hx.2.le⟩) (Real.rpow_nonneg hx.1.le _)
    _ = C * (x ^ (s.re + (M : ℝ) - 1) * (1 + |Real.log x|)) := by rw [← hpow]; ring

private lemma differentiableOn_cpow_real_integral {S : Set ℝ} (hS : MeasurableSet S)
    {K : ℝ → ℝ} (hK_cont : ContinuousOn K S) (hS0 : ∀ x ∈ S, 0 < x) {U : Set ℂ}
    (h_int : ∀ s ∈ U, Integrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (K x : ℂ)) (volume.restrict S))
    (h_dom : ∀ s₀ ∈ U, ∃ V ∈ 𝓝 s₀, ∃ dom : ℝ → ℝ, Integrable dom (volume.restrict S) ∧
      ∀ᵐ x : ℝ ∂volume.restrict S, ∀ s ∈ V,
        ‖(x : ℂ) ^ (s - 1) * (Real.log x : ℂ) * (K x : ℂ)‖ ≤ dom x) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x in S, (x : ℂ) ^ (s - 1) * (K x : ℂ)) U := by
  intro s₀ hs₀
  obtain ⟨V, hV, dom, hdom_int, h_bound⟩ := h_dom s₀ hs₀
  let F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (s - 1) * (K x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) * (K x : ℂ)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict S) :=
    Eventually.of_forall fun s ↦ ContinuousOn.aestronglyMeasurable (fun x hx ↦
      ((Complex.continuousAt_ofReal_cpow_const x (s - 1)
        (Or.inr (hS0 x hx).ne')).continuousWithinAt.mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hK_cont x hx)))) hS
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict S) :=
    ContinuousOn.aestronglyMeasurable (fun x hx ↦
      (((Complex.continuousAt_ofReal_cpow_const x (s₀ - 1)
          (Or.inr (hS0 x hx).ne')).continuousWithinAt.mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (Real.continuousAt_log (hS0 x hx).ne').continuousWithinAt)).mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hK_cont x hx)))) hS
  have h_diff : ∀ᵐ x ∂volume.restrict S, ∀ s ∈ V, HasDerivAt (fun w : ℂ ↦ F w x) (F' s x) s := by
    filter_upwards [ae_restrict_mem hS] with x hx s _
    have hx0 := hS0 x hx
    have hlog : (x : ℂ).log = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have hd : HasDerivAt (fun w : ℂ ↦ (x : ℂ) ^ (w - 1))
        ((x : ℂ) ^ (s - 1) * (Real.log x : ℂ)) s := by
      simpa [hlog] using ((hasDerivAt_id s).sub_const 1).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    exact hd.mul_const (K x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV hF_meas (h_int s₀ hs₀) hF'_meas
    h_bound hdom_int h_diff).2.differentiableAt.differentiableWithinAt

/-- Analyticity on `{s : ℂ | -(M : ℝ) < s.re}` of the `(0, 1)` regularized Mellin integral. -/
theorem analyticOnNhd_zetaH3_Ioo_integral {a b : ℝ} (ha : 0 < a) (M : ℕ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      (x : ℂ) ^ (s - 1) * ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
        kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ))
      {s : ℂ | -(M : ℝ) < s.re} := by
  obtain ⟨C, _, hC⟩ := exists_abs_kernel_mul_tail_sub_poly_le (b := b) ha M
  refine DifferentiableOn.analyticOnNhd (differentiableOn_cpow_real_integral measurableSet_Ioo
    (continuousOn_zetaH3_kern_Ioo ha M) (fun _ hx ↦ hx.1)
    (fun s hs ↦ integrableOn_zetaH3_Ioo ha M hs)
    fun s₀ (hs₀ : -(M : ℝ) < s₀.re) ↦ ?_) (isOpen_lt continuous_const Complex.continuous_re)
  let σ₁ : ℝ := (s₀.re - (M : ℝ)) / 2
  have hσ₁ : 0 < σ₁ + (M : ℝ) := by dsimp [σ₁]; linarith
  refine ⟨{s : ℂ | σ₁ < s.re},
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [σ₁]; linarith),
    fun x ↦ C * (x ^ (σ₁ + (M : ℝ) - 1) * |Real.log x|) +
      C * (x ^ (σ₁ + (M : ℝ) - 1) * |Real.log x| ^ 2), ?_, ?_⟩
  · refine MeasureTheory.IntegrableOn.congr_fun
      (((integrableOn_rpow_mul_abs_log_pow_Ioo hσ₁ 1).const_mul C).add
        ((integrableOn_rpow_mul_abs_log_pow_Ioo hσ₁ 2).const_mul C))
      (fun _ _ ↦ by simp [pow_one]) measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Set.Ioo 0 1) s
        (hs : σ₁ < s.re)
    have hx_le : x ^ (s.re - 1) ≤ x ^ (σ₁ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
    have hpow : x ^ (σ₁ - 1) * x ^ M = x ^ (σ₁ + (M : ℝ) - 1) := by
      rw [← Real.rpow_natCast x M, ← Real.rpow_add hx.1]; congr 1; ring
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.sub_re, Complex.one_re]
    calc x ^ (s.re - 1) * |Real.log x| * |_ - _|
        ≤ x ^ (σ₁ - 1) * |Real.log x| * (C * x ^ M * (1 + |Real.log x|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hx_le (abs_nonneg _))
            (hC x ⟨hx.1, hx.2.le⟩) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) (abs_nonneg _))
      _ = C * ((x ^ (σ₁ - 1) * x ^ M) * |Real.log x|) +
            C * ((x ^ (σ₁ - 1) * x ^ M) * |Real.log x| ^ 2) := by ring
      _ = _ := by rw [hpow]

private lemma Ioi_kernel_bound {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioi (1 : ℝ),
      |Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x| ≤
        C * Real.exp (-b * x) := by
  let η : ℝ := 1 - Real.exp (-1)
  have hη : 0 < η := one_sub_exp_neg_pos zero_lt_one
  refine ⟨η⁻¹ ^ 2 * a⁻¹, by positivity, fun x (hx : 1 < x) ↦ ?_⟩
  have hinv : (1 - Real.exp (-x))⁻¹ ≤ η⁻¹ :=
    inv_anti₀ hη (by linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ -1)])
  have hG : upperMellinTail a x ≤ η⁻¹ * a⁻¹ * Real.exp (-a * x) :=
    (upperMellinTail_le_exp ha (zero_lt_one.trans hx)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (inv_pos.mpr ha).le)
        (Real.exp_pos _).le)
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le
    (one_sub_exp_neg_pos (zero_lt_one.trans hx)).le)
    (upperMellinTail_nonneg (zero_lt_one.trans hx))), div_eq_mul_inv]
  calc Real.exp ((a - b) * x) * (1 - Real.exp (-x))⁻¹ * upperMellinTail a x
      ≤ Real.exp ((a - b) * x) * η⁻¹ * (η⁻¹ * a⁻¹ * Real.exp (-a * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le) hG
          (upperMellinTail_nonneg (zero_lt_one.trans hx)) (by positivity)
    _ = η⁻¹ ^ 2 * a⁻¹ * (Real.exp ((a - b) * x) * Real.exp (-a * x)) := by ring
    _ = η⁻¹ ^ 2 * a⁻¹ * Real.exp (-b * x) := by rw [← Real.exp_add]; congr 2; ring

/-- Integrability of the `(1, ∞)` Mellin integrand of `zetaH3With` for `a > 0`, `b > 0`, and all
`s : ℂ`. -/
theorem integrableOn_zetaH3_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ))
      (Set.Ioi 1) := by
  obtain ⟨C, _, hC⟩ := Ioi_kernel_bound (b := b) ha
  let σ : ℝ := max 1 (s.re + 1)
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < σ) hb).mono_set
    (Set.Ioi_subset_Ioi zero_le_one) |>.const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    have hx0 := zero_lt_one.trans hx
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.exp ((a - b) * t) / (1 - Real.exp (-t))) x :=
      (continuousAt_id.const_mul (a - b)).rexp.div
        (continuousAt_const.sub continuousAt_id.neg.rexp) (one_sub_exp_neg_pos hx0).ne'
    have h2 := (continuousOn_upperMellinTail ha x hx0).continuousAt (isOpen_Ioi.mem_nhds hx0)
    exact ((Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx0.ne')).mul
      (Complex.continuous_ofReal.continuousAt.comp (h1.mul h2))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hpow : x ^ (s.re - 1) ≤ x ^ (σ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [le_max_right 1 (s.re + 1)])
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx), Complex.norm_real,
      Real.norm_eq_abs, Complex.sub_re, Complex.one_re]
    calc x ^ (s.re - 1) * |_ / _ * _| ≤ x ^ (σ - 1) * (C * Real.exp (-b * x)) :=
          mul_le_mul hpow (hC x hx) (abs_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
      _ = C * (x ^ (σ - 1) * Real.exp (-(b * x))) := by rw [neg_mul]; ring

/-- Entireness on `ℂ` of the `(1, ∞)` Mellin integral of `zetaH3With` for `a > 0` and `b > 0`. -/
theorem differentiable_zetaH3_Ioi_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ x in Set.Ioi (1 : ℝ),
      (x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ)) := by
  obtain ⟨C, _, hC⟩ := Ioi_kernel_bound (b := b) ha
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp ((a - b) * x) / (1 - Real.exp (-x)) *
      upperMellinTail a x) (Set.Ioi 1) := fun x (hx : 1 < x) ↦ by
    have hx0 := zero_lt_one.trans hx
    exact (((continuousAt_id.const_mul (a - b)).rexp.div
      (continuousAt_const.sub continuousAt_id.neg.rexp) (one_sub_exp_neg_pos hx0).ne').mul
      ((continuousOn_upperMellinTail ha x hx0).continuousAt
        (isOpen_Ioi.mem_nhds hx0))).continuousWithinAt
  rw [← differentiableOn_univ]
  refine differentiableOn_cpow_real_integral measurableSet_Ioi hcont
    (fun _ hx ↦ zero_lt_one.trans hx) (fun s _ ↦ integrableOn_zetaH3_Ioi ha hb s) fun s₀ _ ↦ ?_
  let σ₂ : ℝ := max 1 (s₀.re + 1)
  refine ⟨{s : ℂ | s.re < σ₂}, (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    (by dsimp [σ₂]; linarith [le_max_right (1 : ℝ) (s₀.re + 1)]),
    fun x ↦ C * (x ^ ((σ₂ + 1) - 1) * Real.exp (-(b * x))),
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by dsimp [σ₂]; positivity) hb).mono_set
      (Set.Ioi_subset_Ioi zero_le_one) |>.const_mul C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x) s (hs : s.re < σ₂)
  have hx0 := zero_lt_one.trans hx
  have hpow : x ^ (s.re - 1) ≤ x ^ (σ₂ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hlog : |Real.log x| ≤ x := by
    rw [abs_of_pos (Real.log_pos hx)]
    exact (Real.log_le_sub_one_of_pos hx0).trans (sub_le_self _ zero_le_one)
  have hxmul : x ^ (σ₂ - 1) * x = x ^ ((σ₂ + 1) - 1) := by
    rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, Complex.one_re]
  calc x ^ (s.re - 1) * |Real.log x| * |_ / _ * _|
      ≤ (x ^ (σ₂ - 1) * x) * (C * Real.exp (-b * x)) :=
        mul_le_mul (mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hx0.le _))
          (hC x hx) (abs_nonneg _) (by positivity)
    _ = C * (x ^ ((σ₂ + 1) - 1) * Real.exp (-(b * x))) := by rw [hxmul, neg_mul]; ring

/-! ### 3. `M`-Independence, Mellin Representations, and Dirichlet Series -/

/-- Openness of the complement of any subset of $\{1 - k : k \in \mathbb{N}\}$. -/
lemma isOpen_compl_of_subset_one_sub_nat {S : Set ℂ}
    (hS : S ⊆ {s : ℂ | ∃ k : ℕ, s = 1 - (k : ℂ)}) : IsOpen Sᶜ := by
  rw [Metric.isOpen_iff]; intro z hz
  by_cases hzk : ∃ k₀ : ℕ, z = 1 - (k₀ : ℂ)
  · obtain ⟨k₀, rfl⟩ := hzk
    refine ⟨1, one_pos, fun w hw hwS ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hS hwS
    have hne : k ≠ k₀ := fun heq ↦ hz (by simpa [heq] using hwS)
    have hdist : ‖(1 - (k₀ : ℂ)) - (1 - (k : ℂ))‖ = |(k : ℝ) - (k₀ : ℝ)| := by
      rw [show (1 - (k₀ : ℂ)) - (1 - (k : ℂ)) = (((k : ℝ) - (k₀ : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hge1 : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith [neg_le_abs ((k : ℝ) - (k₀ : ℝ))]
      · have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        linarith [le_abs_self ((k : ℝ) - (k₀ : ℝ))]
    have : ‖(1 - (k : ℂ)) - (1 - (k₀ : ℂ))‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [norm_sub_rev, hdist] at this; linarith
  · let N : ℕ := ⌈‖z‖⌉₊ + 3
    have hN : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let r : ℝ := min (1 / 2) ((Finset.range N).inf' hN fun k : ℕ ↦ ‖z - (1 - (k : ℂ))‖)
    have hr : 0 < r := lt_min (by norm_num) ((Finset.lt_inf'_iff hN).mpr fun k _ ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hzk ⟨k, heq⟩))
    refine ⟨r, hr, fun w hw hwS ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hS hwS
    have hw_dist : ‖(1 - (k : ℂ)) - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hnorm_w : ‖1 - (k : ℂ)‖ ≤ ‖z‖ + 1 / 2 := by
      have := norm_add_le ((1 - (k : ℂ)) - z) z
      rw [sub_add_cancel] at this; linarith [hw_dist.trans_le (min_le_left _ _)]
    have hk_le : (k : ℝ) ≤ ‖z‖ + 3 / 2 := by
      have hre : (k : ℝ) - 1 ≤ ‖1 - (k : ℂ)‖ := by
        simpa [Complex.sub_re] using
          (neg_le_abs ((1 : ℝ) - k)).trans (Complex.abs_re_le_norm (1 - (k : ℂ)))
      linarith
    have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by
      have hceil : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil ‖z‖
      exact_mod_cast (by dsimp [N]; push_cast; linarith : (k : ℝ) < (N : ℝ)))
    have hr_le : r ≤ ‖z - (1 - (k : ℂ))‖ := (min_le_right _ _).trans (Finset.inf'_le _ hkN)
    rw [norm_sub_rev] at hw_dist; linarith

private lemma joinedIn_segment {U : Set ℂ} {z w : ℂ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * z + (t : ℝ) * w ∈ U) :
    JoinedIn U z w :=
  ⟨⟨⟨fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * z + (t : ℝ) * w, by fun_prop⟩,
    by simp, by simp⟩, fun t ↦ h t t.2⟩

/-- Preconnectedness of $\{\mathrm{Re}(s) > \alpha\} \setminus S$ for $S \subseteq \{1 - k\}$. -/
lemma isPreconnected_re_gt_sdiff_of_subset_one_sub_nat (α : ℝ) {S : Set ℂ}
    (hS : S ⊆ {s : ℂ | ∃ k : ℕ, s = 1 - (k : ℂ)}) :
    IsPreconnected ({s : ℂ | α < s.re} \ S) := by
  let U : Set ℂ := {s : ℂ | α < s.re} \ S
  let p : ℂ := ((max (α + 1) 2 : ℝ) : ℂ) + Complex.I
  have hp_re : α < p.re := by simp [p]
  have hnotS_im : ∀ {w : ℂ}, w.im ≠ 0 → w ∉ S := fun him hwS ↦ by
    obtain ⟨k, hk⟩ := hS hwS; exact him (by simp [hk])
  have hnotS_re : ∀ {w : ℂ}, 1 < w.re → w ∉ S := fun hre hwS ↦ by
    obtain ⟨k, hk⟩ := hS hwS
    have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hseg_re : ∀ {z w : ℂ}, α < z.re → α < w.re → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      α < (((1 - t : ℝ) : ℂ) * z + (t : ℝ) * w).re := fun hz hw t ht ↦ by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hz
    · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith
  have hpos_p : ∀ {z : ℂ}, α < z.re → 0 < z.im → JoinedIn U z p := fun {z} hzre hzim ↦
    joinedIn_segment fun t ht ↦ ⟨hseg_re hzre hp_re t ht, hnotS_im (by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, p, Complex.I_im]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hzim.ne'
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith)⟩
  refine (IsPathConnected.isConnected ⟨p, ?_, fun z hz ↦ ?_⟩).2
  · exact ⟨hp_re, hnotS_im (by simp [p])⟩
  rcases lt_trichotomy z.im 0 with hneg | him0 | hpos
  · let q : ℂ := ((max (α + 1) 2 : ℝ) : ℂ) - Complex.I
    have hq_re : α < q.re := by simp [q]
    have hzq : JoinedIn U z q := joinedIn_segment fun t ht ↦
      ⟨hseg_re hz.1 hq_re t ht, hnotS_im (by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, q, Complex.sub_im, Complex.I_im]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hneg.ne
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith)⟩
    have hqp : JoinedIn U q p := joinedIn_segment fun t ht ↦
      ⟨hseg_re hq_re hp_re t ht, hnotS_re (by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, q, p, Complex.sub_re, Complex.I_re, add_zero]
        have : 2 ≤ max (α + 1) 2 := le_max_right _ _; linarith)⟩
    exact (hzq.trans hqp).symm
  · have hzI : JoinedIn U z (z + Complex.I) := joinedIn_segment fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · convert hz; simp
      · refine ⟨hseg_re hz.1 (by simpa using hz.1) t ht, hnotS_im ?_⟩
        simp [him0]; linarith
    exact (hzI.trans (hpos_p (by simpa using hz.1) (by simp [him0]))).symm
  · exact (hpos_p hz.1 hpos).symm

private lemma integral_Ioo_cpow_eq_inv {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (z - 1) = z⁻¹ := by
  have hm := (hasMellin_one_Ioc hz).2
  rw [mellin] at hm
  simp_rw [← Set.indicator_smul, smul_eq_mul, mul_one,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, one_div] at hm
  rwa [← integral_Ioc_eq_integral_Ioo]

private lemma integral_Ioo_cpow_mul_neg_log {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (z - 1) * (-(Real.log x : ℂ)) = (z ^ 2)⁻¹ := by
  let f : ℝ → ℂ := (Set.Ioc 0 1).indicator (fun _ ↦ (1 : ℂ))
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    exact (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Set.Ioc 0 1) volume).mono_measure
      Measure.restrict_le_self
  have hf_top : f =O[atTop] (· ^ (-(z.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 1] with t (ht : 1 < t)
    have hmem : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 ht
    simp [f, hmem]
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [f, neg_zero, Real.rpow_zero, norm_one, mul_one]
    by_cases h : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [h]
  have hd := (mellin_hasDerivAt_of_isBigO_rpow hf_int.locallyIntegrableOn hf_top
    (by linarith) hf_bot hz).2
  have hev : mellin f =ᶠ[𝓝 z] fun w : ℂ ↦ w⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    simpa [f, one_div] using (hasMellin_one_Ioc hw).2
  have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z :=
    (hasDerivAt_inv (fun h ↦ by simp [h] at hz)).congr_deriv (by ring)
  have heq : mellin (fun t ↦ Real.log t • f t) z = -(z ^ 2)⁻¹ :=
    ((hd.congr_of_eventuallyEq hev.symm).deriv.symm).trans hinv.deriv
  have hint : -(mellin (fun t ↦ Real.log t • f t) z) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (z - 1) * (-(Real.log x : ℂ)) := by
    rw [mellin, ← integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • (Real.log t • f t) =
        ∫ t in Set.Ioi (0 : ℝ),
          (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
      · simp [f, ht, Complex.real_smul]
      · simp [f, ht]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  rw [heq, neg_neg] at hint; exact hint.symm

private lemma integral_Ioo_kernelPoly_mul_tailPoly {a b : ℝ} (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) *
      ((kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ) =
      zetaH3RationalPart M a b s := by
  let term : ℕ → ℝ → ℂ := fun n x ↦
    ((realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)) *
      ((x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (-(Real.log x : ℂ)) +
        (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (tailConst a : ℂ) -
        ∑ j ∈ Finset.Ico 1 (M + 1),
          (x : ℂ) ^ (s + (n : ℂ) + (j : ℂ) - 1 - 1) *
            ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))))
  have hi1 (n : ℕ) : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (-(Real.log x : ℂ))) (Set.Ioo 0 1) := by
    refine (integrableOn_rpow_mul_abs_log_pow_Ioo (σ := (s + (n : ℂ) - 1).re)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]) 1).mono'
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        ((Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).mul
          (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log hx.1.ne')).neg).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  have hi2 (n : ℕ) : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (tailConst a : ℂ)) (Set.Ioo 0 1) := by
    refine ((integrableOn_rpow_mul_abs_log_pow_Ioo (σ := (s + (n : ℂ) - 1).re)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]) 0).const_mul |(tailConst a)|).mono'
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        ((Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).mul
          continuousAt_const).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, mul_comm]
  have hij (n j : ℕ) : IntegrableOn (fun x : ℝ ↦
      (x : ℂ) ^ (s + (n : ℂ) + (j : ℂ) - 1 - 1) *
        ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ)))) (Set.Ioo 0 1) := by
    refine ((integrableOn_rpow_mul_abs_log_pow_Ioo (σ := (s + (n : ℂ) + (j : ℂ) - 1).re)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]) 0).const_mul
      ‖(realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))‖).mono'
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        ((Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).mul
          continuousAt_const).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, mul_comm]
  have hi_term : ∀ n ∈ Finset.range (M + 1), IntegrableOn (term n) (Set.Ioo 0 1) := fun n _ ↦
    (((hi1 n).add (hi2 n)).sub
      (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hij n j)).const_mul _
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) *
        ((kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range (M + 1), term n x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x (hx : x ∈ Set.Ioo 0 1) ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    rw [Complex.ofReal_mul, kernelSingularPoly_def, tailSingularPoly_def,
      show a - b + 1 = 1 + a - b by ring]
    push_cast; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hxn : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((n : ℤ) - 1) = (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) := by
      rw [← Complex.cpow_intCast (x : ℂ) ((n : ℤ) - 1), ← Complex.cpow_add _ _ hx_ne]
      congr 1; push_cast; ring
    have hpow_j : ∀ j : ℕ, (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (x : ℂ) ^ j =
        (x : ℂ) ^ (s + (n : ℂ) + (j : ℂ) - 1 - 1) := fun j ↦ by
      rw [← Complex.cpow_natCast (x : ℂ) j, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
    dsimp only [term]
    rw [mul_left_comm ((x : ℂ) ^ (s - 1)), mul_assoc ((realBernoulliEval n (1 + a - b) : ℂ) / _),
      ← mul_assoc ((x : ℂ) ^ ((n : ℤ) - 1)), mul_comm ((x : ℂ) ^ ((n : ℤ) - 1)), hxn]
    simp_rw [mul_sub, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hpow_j j]; ring
  rw [hcongr, MeasureTheory.integral_finsetSum _ hi_term, zetaH3RationalPart_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsn : 0 < (s + (n : ℂ) - 1).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h12 : Integrable (fun x : ℝ ↦
      (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (-(Real.log x : ℂ)) +
        (x : ℂ) ^ (s + (n : ℂ) - 1 - 1) * (tailConst a : ℂ)) (volume.restrict (Set.Ioo 0 1)) :=
    (hi1 n).add (hi2 n)
  have h3 : Integrable (fun x : ℝ ↦ ∑ j ∈ Finset.Ico 1 (M + 1),
      (x : ℂ) ^ (s + (n : ℂ) + (j : ℂ) - 1 - 1) *
        ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))))
      (volume.restrict (Set.Ioo 0 1)) := by
    simpa using MeasureTheory.integrable_finsetSum _ fun j _ ↦ hij n j
  dsimp only [term]
  rw [integral_const_mul, integral_sub h12 h3, integral_add (hi1 n) (hi2 n),
    integral_Ioo_cpow_mul_neg_log hsn, integral_mul_const, integral_Ioo_cpow_eq_inv hsn,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ hij n j]
  congr 1; congr 1
  · rw [mul_comm _ (tailConst a : ℂ), div_eq_mul_inv]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsnj : 0 < (s + (n : ℂ) + (j : ℂ) - 1).re := by
      simp; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
    rw [integral_mul_const, integral_Ioo_cpow_eq_inv hsnj, mul_comm, ← div_eq_mul_inv]

/-- Mellin integral representation of `zetaH3With M s a b` on $\mathrm{Re}(s) > 1$. -/
theorem zetaH3With_eq_gamma_inv_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    zetaH3With M s a b =
      (Complex.Gamma s)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ) := by
  have hi_oo := integrableOn_zetaH3_Ioo (b := b) ha M (by linarith : -(M : ℝ) < s.re)
  have hi_oi := integrableOn_zetaH3_Ioi ha hb s
  have hi_poly : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) (Set.Ioo 0 1) := by
    obtain ⟨C₂, hC₂, hP⟩ := mul_abs_kernelSingularPoly_le (a - b) M
    obtain ⟨C₄, _, hQ⟩ := abs_tailSingularPoly_le a M
    refine ((integrableOn_rpow_mul_one_add_abs_log_Ioo (σ := s.re - 1)
      (by linarith)).const_mul (C₂ * C₄)).mono'
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦ ((Complex.continuousAt_ofReal_cpow_const x
        (s - 1) (Or.inr hx.1.ne')).mul (Complex.continuous_ofReal.continuousAt.comp
          ((continuousOn_poly_Ioo a b M x hx).continuousAt
            (isOpen_Ioo.mem_nhds hx)))).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Set.Ioo 0 1)
    have hpow : x ^ (s.re - 1) = x ^ (s.re - 1 - 1) * x := by
      conv_lhs => rw [show s.re - 1 = (s.re - 1 - 1) + 1 by ring, Real.rpow_add hx.1,
        Real.rpow_one]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re, abs_mul]
    calc x ^ (s.re - 1) * (|kernelSingularPoly (a - b) M x| * |tailSingularPoly a M x|)
        = x ^ (s.re - 1 - 1) * (x * |kernelSingularPoly (a - b) M x|) *
            |tailSingularPoly a M x| := by
          rw [hpow]; ring
      _ ≤ x ^ (s.re - 1 - 1) * C₂ * (C₄ * (1 + |Real.log x|)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hP x ⟨hx.1, hx.2.le⟩)
            (Real.rpow_nonneg hx.1.le _)) (hQ x ⟨hx.1, hx.2.le⟩) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) hC₂)
      _ = (C₂ * C₄) * (x ^ (s.re - 1 - 1) * (1 + |Real.log x|)) := by ring
  rw [zetaH3With_eq_of_re_pos M (zero_lt_one.trans hs),
    ← integral_Ioo_kernelPoly_mul_tailPoly (b := b) M hs,
    add_assoc, add_comm (∫ x in Set.Ioi (1 : ℝ), _), ← add_assoc, ← integral_add hi_oo hi_poly]
  have h01 : ∫ x in Set.Ioo (0 : ℝ) 1, ((x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
          kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ) +
        (x : ℂ) ^ (s - 1) * ((kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) =
      ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ) := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      rw [← mul_add, ← Complex.ofReal_add, sub_add_cancel]
  have hi_oc : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ))
      (Set.Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact MeasureTheory.IntegrableOn.congr_fun (hi_oo.add hi_poly)
      (fun x _ ↦ by simp only [Pi.add_apply, ← mul_add, ← Complex.ofReal_add, sub_add_cancel])
      measurableSet_Ioo
  rw [h01, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi_oc hi_oi,
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one]


end Papers.arxiv_2403_07123
