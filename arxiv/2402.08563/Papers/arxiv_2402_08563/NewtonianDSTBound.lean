module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_08563.GreensDistribution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Newtonian Potential DST Variance Bounds for Theorem 3 (`thm:dst_u_var`)

This module formalizes the Newtonian-potential DST Fubini identity, piecewise-constant white-noise
DST variance bound, and unconditional logarithmic integration bound for Theorem 3 (`thm:dst_u_var`,
`eq:dst_u_var`, `colt2024-sample.tex:167–176`, and Appendix C `colt2024-sample.tex:518–576`) of
`arXiv:2402.08563v2` under standard Lean axioms, rigorously bypassing the singular bound
$|\psi| \le \frac{\ln 2}{4\pi}$ in Appendix C line 560:

* `Papers.arxiv_2402_08563.eigenfunctionNewtonianPotential`: the Newtonian potential
  $N_{n,m}(x', y') = \iint_\Omega \psi(q - (x', y')) u_{n,m}(q)\,dq$.
* `Papers.arxiv_2402_08563.abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div`,
  `abs_eigenfunctionNewtonianPotential_le_dstVarianceFactor`: direct logarithmic integration bound
  $|N_{n,m}(q)| \le \frac{\ln 2 + 4}{4\pi} \le \frac{1}{|\lambda_{n,m}|} + \ln 2 \max(n, m)$.
* `Papers.arxiv_2402_08563.thm_dst_u_var_unconditional`,
  `thm_dst_u_var_hasLaw_unconditional`: unconditional variance bound for
  `eigenfunctionNewtonianPotential`.
* `Papers.arxiv_2402_08563.dst2D_newtonianPotential`, `piecewiseWhiteNoise`,
  `thm_dst_u_var_newtonian_piecewiseWhiteNoise_hasLaw`,
  `thm_dst_u_var_newtonian_piecewiseWhiteNoise`: Newtonian-potential DST Fubini identity and
  $M \times M$ piecewise-constant white-noise DST variance bound.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Interval NNReal

/-! ### 1. Unconditional direct bound on the eigenfunction Newtonian potential -/

/-- The Newtonian potential of the $(n, m)$-th Dirichlet eigenfunction on $\Omega = [0, 1]^2$:
$N_{n,m}(x', y') =
  \int_0^1 \int_0^1 \psi((x, y) - (x', y')) \sin(n\pi x)\sin(m\pi y) \, dy \, dx$. -/
noncomputable def eigenfunctionNewtonianPotential (n m : ℕ) (q : ℝ × ℝ) : ℝ :=
  newtonianPotential (eigenfunction2D n m) q

theorem eigenfunctionNewtonianPotential_def (n m : ℕ) (q : ℝ × ℝ) :
    eigenfunctionNewtonianPotential n m q = newtonianPotential (eigenfunction2D n m) q := by rfl

/-- Elementary lower bound $a \ln a \ge -1/2$ for all $a \ge 0$. -/
theorem mul_log_ge_neg_half {a : ℝ} (ha0 : 0 ≤ a) : -(1 / 2 : ℝ) ≤ a * Real.log a := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp
  · have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * a))
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero ha_pos.ne', ← one_div] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hid : a * (1 / (2 * a) - 1) = 1 / 2 - a := by field_simp [ha_pos.ne']
    rw [hid] at hmul
    linarith [mul_le_mul_of_nonneg_left hlog2 ha_pos.le]

/-- For any $a \in [0, 1]$, $\int_0^1 (-\ln |x - a|) \, dx \le 2$. -/
theorem integral_neg_log_sub_le_two {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ x in (0 : ℝ)..1, -Real.log (x - a)) ≤ 2 := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right Real.log a,
    integral_log, zero_sub, Real.log_neg_eq_log]
  linarith [mul_log_ge_neg_half (by linarith : 0 ≤ 1 - a), mul_log_ge_neg_half ha0]

/-- Lower bound $\ln 2 \ge 1/2$. -/
theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

private theorem abs_greensFunction2D_sub_le {p q : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (hpq : p.1 ≠ q.1) :
    |greensFunction2D (p.1 - q.1, p.2 - q.2)| ≤
      (Real.log 2 - 2 * Real.log (p.1 - q.1)) / (4 * Real.pi) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hsq_pos : 0 < (p.1 - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hpq)
  have hsum_pos : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by positivity
  have hsq_le_one : (p.1 - q.1) ^ 2 ≤ 1 := by
    rw [mem_unitSquare_iff] at hp hq; nlinarith [hq.1.1, hq.1.2, hp.1.1, hp.1.2]
  have hlog_sq_nonpos : Real.log ((p.1 - q.1) ^ 2) ≤ 0 :=
    Real.log_one ▸ Real.log_le_log hsq_pos hsq_le_one
  have h1 := Real.log_le_log hsq_pos (by linarith [sq_nonneg (p.2 - q.2)] :
    (p.1 - q.1) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  rw [Real.log_pow] at hlog_sq_nonpos h1; norm_num at hlog_sq_nonpos h1
  have habs_log : |Real.log ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)| ≤
      Real.log 2 - 2 * Real.log (p.1 - q.1) :=
    abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
      by linarith [Real.log_le_log hsum_pos (dist_sq_le_two_on_unitSquare hq hp)]⟩
  rw [greensFunction2D_eq_log_sq_div_four_pi, abs_div, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right habs_log hpi.le

private theorem intervalIntegrable_logSubBound {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x ↦ (Real.log 2 - 2 * Real.log (x - a)) / (4 * Real.pi)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, (Real.log 2 - 2 * Real.log (x - a)) / (4 * Real.pi)) ≤
        (Real.log 2 + 4) / (4 * Real.pi) := by
  have hlog_int : IntervalIntegrable (fun x ↦ Real.log (x - a)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := -a) (b := 1 - a)).comp_sub_right a
  refine ⟨(intervalIntegrable_const.sub (hlog_int.const_mul 2)).div_const (4 * Real.pi), ?_⟩
  have hrew : (fun x ↦ (Real.log 2 - 2 * Real.log (x - a)) / (4 * Real.pi)) =
      fun x ↦ (1 / (4 * Real.pi)) * (Real.log 2 + 2 * -Real.log (x - a)) :=
    funext fun x ↦ by ring
  have hadd : (∫ x in (0 : ℝ)..1, Real.log 2 + 2 * -Real.log (x - a)) =
      (∫ _ in (0 : ℝ)..1, Real.log 2) + ∫ x in (0 : ℝ)..1, 2 * -Real.log (x - a) :=
    intervalIntegral.integral_add intervalIntegrable_const (hlog_int.neg.const_mul 2)
  rw [hrew, intervalIntegral.integral_const_mul, hadd, intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  have hle2 := integral_neg_log_sub_le_two ha.1 ha.2
  have hpi_pos : 0 < 4 * Real.pi := by positivity
  calc 1 / (4 * Real.pi) * (Real.log 2 + 2 * (∫ x in (0 : ℝ)..1, -Real.log (x - a)))
      ≤ 1 / (4 * Real.pi) * (Real.log 2 + 2 * 2) := by gcongr
    _ = (Real.log 2 + 4) / (4 * Real.pi) := by ring

/-- Integrable 1D envelope for the integrand of `eigenfunctionNewtonianPotential`. -/
theorem abs_greensFunction2D_mul_eigenfunction2D_le (n m : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxq : x ≠ q.1) :
    |greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)| ≤
      (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) := by
  rw [abs_mul]
  have hg := abs_greensFunction2D_sub_le ((mem_unitSquare_iff (p := (x, y))).mpr ⟨hx, hy⟩) hq hxq
  exact (mul_le_mul_of_nonneg_left (abs_eigenfunction2D_le_one n m (x, y)) (abs_nonneg _)).trans
    ((mul_one _).trans_le hg)

/-- Inner $y$-integral bound for `eigenfunctionNewtonianPotential`. -/
theorem abs_inner_eigenfunctionNewtonianPotential_le (n m : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxq : x ≠ q.1) :
    |∫ y in (0 : ℝ)..1, greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)| ≤
      (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) := by
  have hcont : Continuous (fun y : ℝ ↦
      greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)) := by
    have hfun : (fun y : ℝ ↦
        greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)) =
        fun y : ℝ ↦ (Real.log ((x - q.1) ^ 2 + (y - q.2) ^ 2) / (4 * Real.pi)) *
          (Real.sin ((n : ℝ) * Real.pi * x) * Real.sin ((m : ℝ) * Real.pi * y)) :=
      funext fun y ↦ by rw [greensFunction2D_eq_log_sq_div_four_pi, eigenfunction2D_def]
    rw [hfun]
    refine Continuous.mul (Continuous.div_const (Continuous.log (by fun_prop) fun y ↦ ?_) _)
      (by fun_prop)
    have : 0 < (x - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxq); positivity
  calc |∫ y in (0 : ℝ)..1, greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)|
      ≤ ∫ y in (0 : ℝ)..1,
          |greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (0 : ℝ)..1, (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont.abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun y hy ↦
            abs_greensFunction2D_mul_eigenfunction2D_le n m hq hx hy hxq
    _ = (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) := by simp

private theorem aestronglyMeasurable_inner_eigenfunctionNewtonianPotential (n m : ℕ)
    (q : ℝ × ℝ) (u v : ℝ) : AEStronglyMeasurable
      (fun x : ℝ ↦
        ∫ y in (0 : ℝ)..1, greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y))
      (volume.restrict (uIoc u v)) := by
  have hmeas_prod : Measurable
      (fun p : ℝ × ℝ ↦ greensFunction2D (p.1 - q.1, p.2 - q.2) * eigenfunction2D n m p) := by
    have hfun : (fun p : ℝ × ℝ ↦
          greensFunction2D (p.1 - q.1, p.2 - q.2) * eigenfunction2D n m p) =
        fun p : ℝ × ℝ ↦ (Real.log ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (4 * Real.pi)) *
          (Real.sin ((n : ℝ) * Real.pi * p.1) * Real.sin ((m : ℝ) * Real.pi * p.2)) :=
      funext fun p ↦ by rw [greensFunction2D_eq_log_sq_div_four_pi, eigenfunction2D_def]
    rw [hfun]; fun_prop
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact MeasureTheory.AEStronglyMeasurable.integral_prod_right' hmeas_prod.aestronglyMeasurable

private theorem intervalIntegrable_inner_eigenfunctionNewtonianPotential (n m : ℕ)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : IntervalIntegrable
      (fun x : ℝ ↦
        ∫ y in (0 : ℝ)..1, greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y))
      volume 0 1 := by
  refine (intervalIntegrable_logSubBound (mem_unitSquare_iff.mp hq).1).1.mono_fun'
    (aestronglyMeasurable_inner_eigenfunctionNewtonianPotential n m q 0 1) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine (by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ q.1).mono fun x hxq hxIoc ↦ ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxIoc
  rw [Real.norm_eq_abs]
  exact abs_inner_eigenfunctionNewtonianPotential_le n m hq (Ioc_subset_Icc_self hxIoc) hxq

/-- Direct unconditional bound $|N_{n,m}(q)| \le \frac{\ln 2 + 4}{4\pi}$ on $\Omega = [0, 1]^2$. -/
theorem abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div (n m : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    |eigenfunctionNewtonianPotential n m q| ≤ (Real.log 2 + 4) / (4 * Real.pi) := by
  rw [eigenfunctionNewtonianPotential_def, newtonianPotential_def]
  let F : ℝ → ℝ := fun x ↦
    ∫ y in (0 : ℝ)..1, greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y)
  have hB := intervalIntegrable_logSubBound (mem_unitSquare_iff.mp hq).1
  have hF_int := intervalIntegrable_inner_eigenfunctionNewtonianPotential n m hq
  have hae : (fun x ↦ |F x|) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact (by rw [ae_iff]; simp : ∀ᵐ x ∂volume, x ≠ q.1).mono fun x hxq hxIcc ↦
      abs_inner_eigenfunctionNewtonianPotential_le n m hq hxIcc hxq
  calc |∫ x in (0 : ℝ)..1, F x|
      ≤ ∫ x in (0 : ℝ)..1, |F x| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ x in (0 : ℝ)..1, (Real.log 2 - 2 * Real.log (x - q.1)) / (4 * Real.pi) :=
        intervalIntegral.integral_mono_ae_restrict (by norm_num) hF_int.abs hB.1 hae
    _ ≤ (Real.log 2 + 4) / (4 * Real.pi) := hB.2

theorem log_two_add_four_div_four_pi_le_log_two :
    (Real.log 2 + 4) / (4 * Real.pi) ≤ Real.log 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < 4 * Real.pi := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  rw [div_le_iff₀ hpi_pos]; nlinarith

/-- Unconditional pointwise bound on `eigenfunctionNewtonianPotential n m` on $[0, 1]^2$. -/
theorem abs_eigenfunctionNewtonianPotential_le_dstVarianceFactor {n m : ℕ}
    (h : 0 < n ∨ 0 < m) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    |eigenfunctionNewtonianPotential n m q| ≤ dstVarianceFactor n m ∧
      (eigenfunctionNewtonianPotential n m q) ^ 2 ≤ dstVarianceCoeff n m := by
  have hmax : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by
    exact_mod_cast (by rcases h with hn | hm <;> omega : 1 ≤ max n m)
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfirst_nonneg : 0 ≤ 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by positivity
  have habs : |eigenfunctionNewtonianPotential n m q| ≤ dstVarianceFactor n m := by
    calc |eigenfunctionNewtonianPotential n m q|
        ≤ (Real.log 2 + 4) / (4 * Real.pi) :=
          abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div n m hq
      _ ≤ Real.log 2 := log_two_add_four_div_four_pi_le_log_two
      _ ≤ Real.log 2 * ((max n m : ℕ) : ℝ) := by nlinarith
      _ ≤ dstVarianceFactor n m := by rw [dstVarianceFactor_def]; linarith
  refine ⟨habs, ?_⟩
  rw [dstVarianceCoeff_eq_sq_dstVarianceFactor, ← sq_abs (eigenfunctionNewtonianPotential n m q)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private theorem stronglyMeasurable_eigenfunctionNewtonianPotential (n m : ℕ) :
    StronglyMeasurable (eigenfunctionNewtonianPotential n m) := by
  have hprod : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
      greensFunction2D (z.1.2 - z.1.1.1, z.2 - z.1.1.2) *
        eigenfunction2D n m (z.1.2, z.2)) := by
    have hfun : (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
          greensFunction2D (z.1.2 - z.1.1.1, z.2 - z.1.1.2) *
            eigenfunction2D n m (z.1.2, z.2)) =
        fun z ↦ (Real.log ((z.1.2 - z.1.1.1) ^ 2 + (z.2 - z.1.1.2) ^ 2) / (4 * Real.pi)) *
          (Real.sin ((n : ℝ) * Real.pi * z.1.2) * Real.sin ((m : ℝ) * Real.pi * z.2)) := by
      ext z; rw [greensFunction2D_eq_log_sq_div_four_pi, eigenfunction2D_def]
    rw [hfun]; fun_prop
  have hinner : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦
      ∫ y in (0 : ℝ)..1,
        greensFunction2D (p.2 - p.1.1, y - p.1.2) * eigenfunction2D n m (p.2, y)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.StronglyMeasurable.integral_prod_right' hprod.stronglyMeasurable
  have heq : eigenfunctionNewtonianPotential n m = fun q : ℝ × ℝ ↦
      ∫ x, (∫ y in (0 : ℝ)..1,
        greensFunction2D (x - q.1, y - q.2) * eigenfunction2D n m (x, y))
        ∂(volume.restrict (Ioc 0 1)) := funext fun q ↦ by
    rw [eigenfunctionNewtonianPotential_def, newtonianPotential_def,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [heq]
  exact MeasureTheory.StronglyMeasurable.integral_prod_right' hinner

private lemma newtonian_bound_nonneg : 0 ≤ (Real.log 2 + 4) / (4 * Real.pi) :=
  div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by positivity)

private lemma intervalIntegrable_of_bound_Icc {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : StronglyMeasurable f) (hbd : ∀ x ∈ Icc a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    rw [uIoc_of_le hab] at hx; exact hbd x (Ioc_subset_Icc_self hx)

private theorem intervalIntegrable_newtonian_y {c d x' : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d)
    (hd1 : d ≤ 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (n m : ℕ) :
    IntervalIntegrable (fun y' ↦ eigenfunctionNewtonianPotential n m (x', y')) volume c d ∧
      IntervalIntegrable (fun y' ↦ (eigenfunctionNewtonianPotential n m (x', y')) ^ 2)
        volume c d := by
  let B₀ := (Real.log 2 + 4) / (4 * Real.pi)
  have hsm : StronglyMeasurable (fun y' : ℝ ↦ eigenfunctionNewtonianPotential n m (x', y')) :=
    (stronglyMeasurable_eigenfunctionNewtonianPotential n m).comp_measurable
      (measurable_const.prodMk (measurable_id : Measurable fun y' : ℝ ↦ y'))
  have hbd : ∀ y' ∈ Icc c d, |eigenfunctionNewtonianPotential n m (x', y')| ≤ B₀ :=
    fun y' hy' ↦ abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div n m
      (mem_unitSquare_iff.mpr ⟨mem_Icc.mp hx', ⟨le_trans hc0 hy'.1, le_trans hy'.2 hd1⟩⟩)
  exact ⟨intervalIntegrable_of_bound_Icc hcd hsm fun y' hy' ↦ by
      rw [Real.norm_eq_abs]; exact hbd y' hy',
    intervalIntegrable_of_bound_Icc hcd (hsm.pow 2) fun y' hy' ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd y' hy') 2⟩

private theorem intervalIntegrable_newtonian_outer {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) (n m : ℕ) :
    let F := fun x' ↦ ∫ y' in c..d, eigenfunctionNewtonianPotential n m (x', y')
    let G := fun x' ↦ ∫ y' in c..d, (eigenfunctionNewtonianPotential n m (x', y')) ^ 2
    IntervalIntegrable F volume a b ∧ IntervalIntegrable (fun x' ↦ (F x') ^ 2) volume a b ∧
      IntervalIntegrable G volume a b ∧
      (∀ x' ∈ Icc a b, |F x'| ≤ (d - c) * ((Real.log 2 + 4) / (4 * Real.pi)) ∧
        0 ≤ G x' ∧ G x' ≤ (d - c) * ((Real.log 2 + 4) / (4 * Real.pi)) ^ 2) := by
  let φ := eigenfunctionNewtonianPotential n m
  let B₀ := (Real.log 2 + 4) / (4 * Real.pi)
  let F : ℝ → ℝ := fun x' ↦ ∫ y' in c..d, φ (x', y')
  let G : ℝ → ℝ := fun x' ↦ ∫ y' in c..d, (φ (x', y')) ^ 2
  have hF_sm : StronglyMeasurable F := by
    simp_rw [show F = fun x' ↦ ∫ y', φ (x', y') ∂(volume.restrict (Ioc c d)) from
      funext fun _ ↦ intervalIntegral.integral_of_le hcd]
    exact (stronglyMeasurable_eigenfunctionNewtonianPotential n m).integral_prod_right'
  have hG_sm : StronglyMeasurable G := by
    simp_rw [show G = fun x' ↦ ∫ y', (φ (x', y')) ^ 2 ∂(volume.restrict (Ioc c d)) from
      funext fun _ ↦ intervalIntegral.integral_of_le hcd]
    exact ((stronglyMeasurable_eigenfunctionNewtonianPotential n m).pow 2).integral_prod_right'
  have hbd : ∀ x' ∈ Icc a b, |F x'| ≤ (d - c) * B₀ ∧ 0 ≤ G x' ∧ G x' ≤ (d - c) * B₀ ^ 2 := by
    intro x' hx'
    have hx01 : x' ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha0 hx'.1, le_trans hx'.2 hb1⟩
    have hy := intervalIntegrable_newtonian_y hc0 hcd hd1 hx01 n m
    refine ⟨?_, intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _, ?_⟩
    · calc |F x'| ≤ ∫ y' in c..d, |φ (x', y')| := intervalIntegral.abs_integral_le_integral_abs hcd
        _ ≤ ∫ _ in c..d, B₀ := intervalIntegral.integral_mono_on hcd hy.1.abs
              intervalIntegrable_const fun y' hy' ↦
                abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div n m
                  (mem_unitSquare_iff.mpr ⟨mem_Icc.mp hx01,
                    ⟨le_trans hc0 hy'.1, le_trans hy'.2 hd1⟩⟩)
        _ = (d - c) * B₀ := by simp [intervalIntegral.integral_const, smul_eq_mul]
    · calc G x' ≤ ∫ _ in c..d, B₀ ^ 2 := intervalIntegral.integral_mono_on hcd hy.2
              intervalIntegrable_const fun y' hy' ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div n m
                    (mem_unitSquare_iff.mpr ⟨mem_Icc.mp hx01,
                      ⟨le_trans hc0 hy'.1, le_trans hy'.2 hd1⟩⟩)) 2
        _ = (d - c) * B₀ ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨intervalIntegrable_of_bound_Icc hab hF_sm fun x' hx' ↦ by
      rw [Real.norm_eq_abs]; exact (hbd x' hx').1,
    intervalIntegrable_of_bound_Icc hab (hF_sm.pow 2) fun x' hx' ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd x' hx').1 2,
    intervalIntegrable_of_bound_Icc hab hG_sm fun x' hx' ↦ by
      rw [Real.norm_of_nonneg (hbd x' hx').2.1]; exact (hbd x' hx').2.2, hbd⟩

/-- Unconditional Newtonian-potential variance bound for Theorem 3 (`thm:dst_u_var`), rigorously
bypassing the singular bound $|\psi| \le \frac{\ln 2}{4\pi}$ in Appendix C line 560. -/
theorem thm_dst_u_var_unconditional {n m : ℕ} (h : 0 < n ∨ 0 < m) (σ_f : ℝ) :
    σ_f ^ 2 *
        (∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
          (eigenfunctionNewtonianPotential n m (x', y')) ^ 2) ≤
      dstVarianceCoeff n m * σ_f ^ 2 := by
  let G : ℝ → ℝ := fun x' ↦ ∫ y' in (0 : ℝ)..1, (eigenfunctionNewtonianPotential n m (x', y')) ^ 2
  have hout := intervalIntegrable_newtonian_outer (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) le_rfl
    le_rfl (by norm_num) le_rfl n m
  have hinner : ∀ x' ∈ Icc (0 : ℝ) 1, G x' ≤ dstVarianceCoeff n m := fun x' hx' ↦ by
    calc G x' ≤ ∫ _ in (0 : ℝ)..1, dstVarianceCoeff n m :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_newtonian_y le_rfl (by norm_num) le_rfl hx' n m).2
            intervalIntegrable_const fun y' hy' ↦
              (abs_eigenfunctionNewtonianPotential_le_dstVarianceFactor
                h (mem_unitSquare_iff.mpr ⟨mem_Icc.mp hx', mem_Icc.mp hy'⟩)).2
      _ = dstVarianceCoeff n m := by simp
  have houter : (∫ x' in (0 : ℝ)..1, G x') ≤ dstVarianceCoeff n m := by
    calc (∫ x' in (0 : ℝ)..1, G x') ≤ ∫ _ in (0 : ℝ)..1, dstVarianceCoeff n m :=
          intervalIntegral.integral_mono_on (by norm_num) hout.2.2.1 intervalIntegrable_const hinner
      _ = dstVarianceCoeff n m := by simp
  calc σ_f ^ 2 * (∫ x' in (0 : ℝ)..1, G x') ≤ σ_f ^ 2 * dstVarianceCoeff n m :=
        mul_le_mul_of_nonneg_left houter (sq_nonneg σ_f)
    _ = dstVarianceCoeff n m * σ_f ^ 2 := mul_comm _ _

/-- Random-variable formulation of `thm_dst_u_var_unconditional`. -/
theorem thm_dst_u_var_hasLaw_unconditional {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {n m : ℕ} (h : 0 < n ∨ 0 < m) (u₀_nm σ_f : ℝ) {u_nm : Ω_P → ℝ}
    (hu_nm : HasLaw u_nm
      (gaussianReal u₀_nm
        ⟨σ_f ^ 2 *
          (∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
            (eigenfunctionNewtonianPotential n m (x', y')) ^ 2),
          mul_nonneg (sq_nonneg σ_f)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
              intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)⟩) P) :
    variance u_nm P ≤ dstVarianceCoeff n m * σ_f ^ 2 := by
  rw [(variance_id_map hu_nm.aemeasurable).symm.trans
    ((congrArg (variance id) hu_nm.map_eq).trans variance_id_gaussianReal)]
  exact thm_dst_u_var_unconditional h σ_f

/-! ### 2. Newtonian-potential DST Fubini identity and piecewise-constant white-noise DST bounds -/

private theorem integrable_greensMul_of_bdd {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    {h : ℝ × ℝ → ℝ} (hh_meas : AEStronglyMeasurable h
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))))
    {M : ℝ} (hM0 : 0 ≤ M) (hh_bdd : ∀ q ∈ unitSquare, |h q| ≤ M) :
    Integrable (fun q ↦ greensFunction2D (q.1 - p.1, q.2 - p.2) * h q)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) ∧
      (∫ q, ‖greensFunction2D (q.1 - p.1, q.2 - p.2) * h q‖
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) ≤
        M * ((Real.log 2 + 4) / (4 * Real.pi)) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμ₁_real : μ₁.real Set.univ = 1 := by simp [μ₁, Measure.real, Real.volume_Ioc]
  have hker : Measurable (fun q : ℝ × ℝ ↦ greensFunction2D (q.1 - p.1, q.2 - p.2)) := by
    rw [show (fun q : ℝ × ℝ ↦ greensFunction2D (q.1 - p.1, q.2 - p.2)) =
      fun q ↦ Real.log ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / (4 * Real.pi) from
      funext fun q ↦ greensFunction2D_eq_log_sq_div_four_pi _]
    fun_prop
  have hF_asm := hker.aestronglyMeasurable.mul hh_meas
  let B : ℝ → ℝ := fun x' ↦ (Real.log 2 - 2 * Real.log (x' - p.1)) / (4 * Real.pi)
  have hB := intervalIntegrable_logSubBound (mem_unitSquare_iff.mp hp).1
  have hslice : ∀ᵐ x' ∂μ₁,
      Integrable (fun y' ↦ greensFunction2D (x' - p.1, y' - p.2) * h (x', y')) μ₁ ∧
      (∫ y', ‖greensFunction2D (x' - p.1, y' - p.2) * h (x', y')‖ ∂μ₁) ≤ M * B x' := by
    filter_upwards [hF_asm.prodMk_left, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume p.1)] with x' hsm hx' hxp
    have hbd : ∀ᵐ y' ∂μ₁, ‖greensFunction2D (x' - p.1, y' - p.2) * h (x', y')‖ ≤ M * B x' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y' hy'
      have hq : (x', y') ∈ unitSquare :=
        mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx', Ioc_subset_Icc_self hy'⟩
      have hg := abs_greensFunction2D_sub_le hq hp hxp
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul hg (hh_bdd _ hq) (abs_nonneg _) (le_trans (abs_nonneg _) hg)
    have hint := Integrable.of_bound hsm (M * B x') hbd
    exact ⟨hint, (integral_mono_ae hint.norm (integrable_const _) hbd).trans_eq
      (by simp)⟩
  have hB_int : Integrable (fun x' ↦ M * B x') μ₁ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hB.1).const_mul M
  have houter_int : Integrable (fun x' ↦
      ∫ y', ‖greensFunction2D (x' - p.1, y' - p.2) * h (x', y')‖ ∂μ₁) μ₁ :=
    MeasureTheory.Integrable.mono' hB_int hF_asm.norm.integral_prod_right'
      (hslice.mono fun _ hx ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hx.2)
  have hF_int := (integrable_prod_iff hF_asm).mpr ⟨hslice.mono fun _ hx ↦ hx.1, houter_int⟩
  refine ⟨hF_int, ?_⟩
  rw [MeasureTheory.integral_prod (fun q ↦ ‖greensFunction2D (q.1 - p.1, q.2 - p.2) * h q‖)
    hF_int.norm]
  calc (∫ x', ∫ y', ‖greensFunction2D (x' - p.1, y' - p.2) * h (x', y')‖ ∂μ₁ ∂μ₁)
      ≤ ∫ x', M * B x' ∂μ₁ := integral_mono_ae houter_int hB_int (hslice.mono fun _ hx ↦ hx.2)
    _ = M * ∫ x' in (0 : ℝ)..1, B x' := by
        rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ ≤ M * ((Real.log 2 + 4) / (4 * Real.pi)) := mul_le_mul_of_nonneg_left hB.2 hM0

private theorem newtonianPotential_fubini_aux {g : ℝ × ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∃ M : ℝ, ∀ p ∈ unitSquare, |g p| ≤ M) (n m : ℕ) :
    dst2D (newtonianPotential g) n m =
      ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
        eigenfunctionNewtonianPotential n m (x', y') * g (x', y') ∧
    Integrable (fun p ↦ newtonianPotential g p * eigenfunction2D n m p)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  rcases hg_bdd with ⟨M, hM⟩
  let M₀ : ℝ := max M 0
  let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hμ₂_eq : μ₂ = volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    dsimp [μ₂, μ₁]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    rw [hμ₂_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hg_meas₂ : AEStronglyMeasurable g μ₂ := hμ₂_eq ▸ hg_meas.restrict
  have hinner_g (p : ℝ × ℝ) (hp : p ∈ unitSquare) := integrable_greensMul_of_bdd hp hg_meas₂
    (le_max_right M 0) fun q hq ↦ (hM q hq).trans (le_max_left M 0)
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    greensFunction2D (pq.2.1 - pq.1.1, pq.2.2 - pq.1.2) * g pq.2 * eigenfunction2D n m pq.1
  have hker : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      greensFunction2D (pq.2.1 - pq.1.1, pq.2.2 - pq.1.2)) := by
    rw [show (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
        greensFunction2D (pq.2.1 - pq.1.1, pq.2.2 - pq.1.2)) =
      fun pq ↦ Real.log ((pq.2.1 - pq.1.1) ^ 2 + (pq.2.2 - pq.1.2) ^ 2) / (4 * Real.pi) from
      funext fun pq ↦ greensFunction2D_eq_log_sq_div_four_pi _]
    fun_prop
  have hG_asm : AEStronglyMeasurable G (μ₂.prod μ₂) :=
    (hker.aestronglyMeasurable.mul
      (hg_meas₂.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      ((contDiff_eigenfunction2D n m).continuous.comp continuous_fst).aestronglyMeasurable
  have hmem₂ : ∀ᵐ p ∂μ₂, p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
    hμ₂_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hsub_sq : ∀ {p : ℝ × ℝ}, p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 → p ∈ unitSquare :=
    fun hp ↦ mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hG_int : Integrable G (μ₂.prod μ₂) := by
    refine (integrable_prod_iff hG_asm).mpr ⟨hmem₂.mono fun p hp ↦ ?_, ?_⟩
    · simpa only [G] using (hinner_g p (hsub_sq hp)).1.mul_const (eigenfunction2D n m p)
    · refine Integrable.of_bound hG_asm.norm.integral_prod_right'
        (M₀ * ((Real.log 2 + 4) / (4 * Real.pi))) (hmem₂.mono fun p hp ↦ ?_)
      have hnorm_eq : (fun q ↦ ‖G (p, q)‖) =
          fun q ↦ ‖greensFunction2D (q.1 - p.1, q.2 - p.2) * g q‖ * |eigenfunction2D n m p| :=
        funext fun q ↦ by simp only [G, norm_mul, Real.norm_eq_abs]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq, integral_mul_const]
      simpa [mul_one] using mul_le_mul (hinner_g p (hsub_sq hp)).2
        (abs_eigenfunction2D_le_one n m p) (abs_nonneg _)
        (mul_nonneg (le_max_right M 0) newtonian_bound_nonneg)
  have hL_ae : (fun p ↦ ∫ q, G (p, q) ∂μ₂) =ᵐ[μ₂]
      fun p ↦ newtonianPotential g p * eigenfunction2D n m p := by
    refine hmem₂.mono fun p hp ↦ ?_
    simp only [G, integral_mul_const, newtonianPotential_def]
    rw [MeasureTheory.integral_prod _ (hinner_g p (hsub_sq hp)).1]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hL_int : Integrable (fun p ↦ newtonianPotential g p * eigenfunction2D n m p) μ₂ :=
    hG_int.integral_prod_left.congr hL_ae
  have hR_ae : (fun q ↦ ∫ p, G (p, q) ∂μ₂) =ᵐ[μ₂]
      fun q ↦ eigenfunctionNewtonianPotential n m q * g q := by
    refine hmem₂.mono fun q hq ↦ ?_
    have hφ_int := integrable_greensMul_of_bdd (hsub_sq hq)
      (contDiff_eigenfunction2D n m).continuous.aestronglyMeasurable zero_le_one
      (fun p _ ↦ abs_eigenfunction2D_le_one n m p)
    have hGq : (fun p ↦ G (p, q)) =
        fun p ↦ (greensFunction2D (p.1 - q.1, p.2 - q.2) * eigenfunction2D n m p) * g q :=
      funext fun p ↦ by dsimp only [G]; rw [greensFunction2D_sub_comm]; ring
    dsimp only
    rw [hGq, integral_mul_const, eigenfunctionNewtonianPotential_def, newtonianPotential_def]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← MeasureTheory.integral_prod _ hφ_int.1]
  have hR_int : Integrable (fun q ↦ eigenfunctionNewtonianPotential n m q * g q) μ₂ :=
    hG_int.integral_prod_right.congr hR_ae
  refine ⟨?_, hL_int⟩
  rw [dst2D_def]; simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_prod _ hL_int, ← integral_congr_ae hL_ae,
    MeasureTheory.integral_integral_swap hG_int, integral_congr_ae hR_ae,
    MeasureTheory.integral_prod _ hR_int]

/-- Fubini identity for the 2D DST of a Newtonian potential: for any measurable `g` bounded on
$[0, 1]^2$,
$\overline{N[g]}^{(n,m)} = \int_0^1 \int_0^1 N_{n,m}(x', y') g(x', y') \, dy' \, dx'$. -/
theorem dst2D_newtonianPotential {g : ℝ × ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∃ M : ℝ, ∀ p ∈ unitSquare, |g p| ≤ M) (n m : ℕ) :
    dst2D (newtonianPotential g) n m =
      ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
        eigenfunctionNewtonianPotential n m (x', y') * g (x', y') :=
  (newtonianPotential_fubini_aux hg_meas hg_bdd n m).1

/-- Piecewise-constant $M \times M$ white-noise forcing field on $\Omega = [0, 1]^2$. -/
noncomputable def piecewiseWhiteNoise (M : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    (M : ℝ) * ξ (i, j) *
      (Set.Ico ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
      (Set.Ico ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.2

theorem piecewiseWhiteNoise_def (M : ℕ) (ξ : ℕ × ℕ → ℝ) (p : ℝ × ℝ) :
    piecewiseWhiteNoise M ξ p =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (M : ℝ) * ξ (i, j) *
          (Set.Ico ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (Set.Ico ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
  rfl

private lemma measurable_piecewiseWhiteNoise (M : ℕ) (ξ : ℕ × ℕ → ℝ) :
    Measurable (piecewiseWhiteNoise M ξ) := by
  rw [show piecewiseWhiteNoise M ξ = _ from funext (piecewiseWhiteNoise_def M ξ)]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hx : Measurable (fun p : ℝ × ℝ ↦
      (Set.Ico ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
    (measurable_const.indicator measurableSet_Ico).comp measurable_fst
  have hy : Measurable (fun p : ℝ × ℝ ↦
      (Set.Ico ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
    (measurable_const.indicator measurableSet_Ico).comp measurable_snd
  exact (measurable_const.mul hx).mul hy

private lemma abs_piecewiseWhiteNoise_le (M : ℕ) (ξ : ℕ × ℕ → ℝ) :
    ∃ B : ℝ, ∀ p : ℝ × ℝ, |piecewiseWhiteNoise M ξ p| ≤ B := by
  refine ⟨∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, |(M : ℝ) * ξ (i, j)|, fun p ↦ ?_⟩
  rw [piecewiseWhiteNoise_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have h1 : ∀ a b t : ℝ, |(Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) t| ≤ 1 := fun a b t ↦ by
    by_cases ht : t ∈ Set.Ico a b <;> simp [ht]
  rw [abs_mul, abs_mul]
  have ha := h1 ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M) p.1
  have hb := h1 ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) p.2
  calc |(M : ℝ) * ξ (i, j)| *
          |(Set.Ico ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.1| *
          |(Set.Ico ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) p.2|
      ≤ |(M : ℝ) * ξ (i, j)| * 1 * 1 := by gcongr
    _ = |(M : ℝ) * ξ (i, j)| := by ring

private lemma integral_Ioc_indicator_Ico {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (∫ t, (Ico a b).indicator (fun _ ↦ (1 : ℝ)) t * f t
      ∂(volume.restrict (Ioc (0 : ℝ) 1))) = ∫ t in a..b, f t := by
  have hfn : (fun t ↦ (Ico a b).indicator (fun _ ↦ (1 : ℝ)) t * f t) = (Ico a b).indicator f :=
    funext fun t ↦ by by_cases ht : t ∈ Ico a b <;> simp [ht]
  rw [hfn, MeasureTheory.setIntegral_indicator measurableSet_Ico]
  have hset : Ioc (0 : ℝ) 1 ∩ Ico a b =ᵐ[volume] Ioc a b := by
    have h3 := ae_eq_set_inter (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))
      (Ico_ae_eq_Icc (μ := volume) (a := a) (b := b))
    rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha0 hb1)] at h3
    exact h3.trans Ioc_ae_eq_Icc.symm
  rw [MeasureTheory.setIntegral_congr_set hset, intervalIntegral.integral_of_le hab]

private theorem sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let I := ∫ t in a..b, f t; let J := ∫ t in a..b, (f t) ^ 2; let c := I / (b - a)
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab fun x _ ↦ sq_nonneg (f x - c)
    have hexp : (∫ t in a..b, (f t - c) ^ 2) = J - 2 * c * I + (b - a) * c ^ 2 := by
      rw [show (fun t ↦ (f t - c) ^ 2) = fun t ↦ ((f t) ^ 2 - 2 * c * f t) + c ^ 2 from
          funext fun t ↦ by ring,
        intervalIntegral.integral_add (hf2.sub (hf.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf.const_mul (2 * c)),
          intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hid : J - 2 * c * I + (b - a) * c ^ 2 = J - I ^ 2 / (b - a) := by
      dsimp only [c]; field_simp [hba.ne']; ring
    rw [hexp, hid] at hnonneg
    exact ((div_le_iff₀ hba).mp (by linarith)).trans_eq (mul_comm _ _)

private lemma cell_bounds {M k : ℕ} (hM : 1 ≤ M) (hk : k ∈ Finset.range M) :
    0 ≤ (k : ℝ) / M ∧ (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M ∧
      ((k + 1 : ℕ) : ℝ) / M ≤ 1 ∧ ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M = 1 / M := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_pos.le,
    (div_le_one hM_pos).mpr (by exact_mod_cast Finset.mem_range.mp hk), ?_⟩
  push_cast; field_simp [hM_pos.ne']; ring

private theorem dst2D_add_newtonianPotential_piecewiseWhiteNoise {u₀ f₀ : ℝ × ℝ → ℝ}
    (hu₀ : IsPoissonSolution u₀ f₀) {M n m : ℕ} (hM : 1 ≤ M) (ξ : ℕ × ℕ → ℝ) :
    dst2D (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M ξ) p) n m =
      dst2D u₀ n m + ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
            eigenfunctionNewtonianPotential n m (x', y')) * ξ (i, j) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hμ₂_eq : μ₂ = volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    dsimp [μ₂, μ₁]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    rw [hμ₂_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  rcases abs_piecewiseWhiteNoise_le M ξ with ⟨B, hB⟩
  have hfub := newtonianPotential_fubini_aux
    (measurable_piecewiseWhiteNoise M ξ).aestronglyMeasurable ⟨B, fun p _ ↦ hB p⟩ n m
  have hu_int : Integrable (fun p ↦ u₀ p * eigenfunction2D n m p) μ₂ := by
    have hcont : ContinuousOn (fun p ↦ u₀ p * eigenfunction2D n m p) unitSquare :=
      (isPoissonSolution_iff.mp hu₀).1.mul (contDiff_eigenfunction2D n m).continuous.continuousOn
    rw [hμ₂_eq]
    exact (hcont.integrableOn_compact isCompact_unitSquare).mono_set
      (by rw [unitSquare_def]; exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hadd_eq : dst2D (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M ξ) p) n m =
      dst2D u₀ n m + dst2D (newtonianPotential (piecewiseWhiteNoise M ξ)) n m := by
    rw [dst2D_def, dst2D_def, dst2D_def]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), add_mul]
    rw [← MeasureTheory.integral_prod (fun p ↦ u₀ p * eigenfunction2D n m p) hu_int,
      ← MeasureTheory.integral_prod
        (fun p ↦ newtonianPotential (piecewiseWhiteNoise M ξ) p * eigenfunction2D n m p) hfub.2,
      ← MeasureTheory.integral_add hu_int hfub.2,
      ← MeasureTheory.integral_prod
        (fun p ↦ u₀ p * eigenfunction2D n m p +
          newtonianPotential (piecewiseWhiteNoise M ξ) p * eigenfunction2D n m p)
        (hu_int.add hfub.2)]
  rw [hadd_eq, hfub.1]; congr 1
  let φ := eigenfunctionNewtonianPotential n m
  let χ : ℕ → ℝ → ℝ := fun k t ↦
    (Set.Ico ((k : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M)).indicator (fun _ ↦ (1 : ℝ)) t
  have hterm_int : ∀ i j : ℕ, Integrable (fun q ↦ φ q * (χ i q.1 * χ j q.2)) μ₂ := fun i j ↦ by
    have hbd : ∀ᵐ q ∂μ₂, ‖φ q * (χ i q.1 * χ j q.2)‖ ≤ (Real.log 2 + 4) / (4 * Real.pi) := by
      refine (hμ₂_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
        fun q hq ↦ ?_
      have hχ : ∀ a b t : ℝ, |(Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) t| ≤ 1 := fun a b t ↦ by
        by_cases ht : t ∈ Set.Ico a b <;> simp [ht]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |φ q| * (|χ i q.1| * |χ j q.2|) ≤ ((Real.log 2 + 4) / (4 * Real.pi)) * (1 * 1) := by
            gcongr
            · exact abs_eigenfunctionNewtonianPotential_le_log_two_add_four_div n m
                (mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩)
            · exact hχ _ _ _
            · exact hχ _ _ _
        _ = (Real.log 2 + 4) / (4 * Real.pi) := by ring
    have hx_meas : Measurable (fun q : ℝ × ℝ ↦ χ i q.1) :=
      (measurable_const.indicator measurableSet_Ico).comp measurable_fst
    have hy_meas : Measurable (fun q : ℝ × ℝ ↦ χ j q.2) :=
      (measurable_const.indicator measurableSet_Ico).comp measurable_snd
    refine Integrable.of_bound
      ((stronglyMeasurable_eigenfunctionNewtonianPotential n m).aestronglyMeasurable.mul
        (hx_meas.mul hy_meas).aestronglyMeasurable)
      ((Real.log 2 + 4) / (4 * Real.pi)) hbd
  have hexpand : (fun q ↦ φ q * piecewiseWhiteNoise M ξ q) =
      fun q ↦ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((M : ℝ) * ξ (i, j)) * (φ q * (χ i q.1 * χ j q.2)) := by
    ext q; rw [piecewiseWhiteNoise_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [χ]; ring
  have hprod_int : Integrable (fun q ↦ φ q * piecewiseWhiteNoise M ξ q) μ₂ := by
    rw [hexpand]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hterm_int i j).const_mul _
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_prod (fun q ↦ φ q * piecewiseWhiteNoise M ξ q) hprod_int, hexpand,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hterm_int i j).const_mul _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hterm_int i j).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_prod (fun q ↦ φ q * (χ i q.1 * χ j q.2)) (hterm_int i j)]
  have hi_bd := cell_bounds hM hi; have hj_bd := cell_bounds hM hj
  have houter_ae : (fun x' ↦ ∫ y', φ (x', y') * (χ i x' * χ j y') ∂μ₁) =ᵐ[μ₁]
      fun x' ↦ χ i x' * ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y') := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x' _ ↦ ?_
    dsimp only
    rw [show (fun y' ↦ φ (x', y') * (χ i x' * χ j y')) =
      fun y' ↦ χ i x' * (χ j y' * φ (x', y')) from funext fun _ ↦ by ring, integral_const_mul,
      integral_Ioc_indicator_Ico hj_bd.1 hj_bd.2.1 hj_bd.2.2.1]
  rw [integral_congr_ae houter_ae, integral_Ioc_indicator_Ico hi_bd.1 hi_bd.2.1 hi_bd.2.2.1]; ring

/-- Gaussian conditional law for Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`) under $M \times M$
piecewise-constant white-noise forcing `piecewiseWhiteNoise M ξ` via the Newtonian potential. -/
theorem thm_dst_u_var_newtonian_piecewiseWhiteNoise_hasLaw
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    {M n m : ℕ} (hM : 1 ≤ M) (σ_f : ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ Finset.range M ×ˢ Finset.range M,
      HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    HasLaw
      (fun ω ↦ dst2D (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M (fun k ↦ ξ k ω)) p)
        n m)
      (gaussianReal (dst2D u₀ n m)
        ⟨σ_f ^ 2 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
              eigenfunctionNewtonianPotential n m (x', y')) ^ 2, by positivity⟩) P := by
  let a : ℕ × ℕ → ℝ := fun k ↦ (M : ℝ) * ∫ x' in ((k.1 : ℝ) / M)..(((k.1 + 1 : ℕ) : ℝ) / M),
    ∫ y' in ((k.2 : ℝ) / M)..(((k.2 + 1 : ℕ) : ℝ) / M),
      eigenfunctionNewtonianPotential n m (x', y')
  have heq : (fun ω ↦ dst2D
      (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M (fun k ↦ ξ k ω)) p) n m) =
      fun ω ↦ dst2D u₀ n m + ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, a (i, j) * ξ (i, j) ω :=
    funext fun ω ↦ dst2D_add_newtonianPotential_piecewiseWhiteNoise hu₀ hM _
  have hbase := hasLaw_const_add_doubleSum_sq_gaussianReal
    (Finset.range M) (Finset.range M) (dst2D u₀ n m) a σ_f hindep hξ
  convert (heq ▸ hbase) using 2

/-- Newtonian-potential DST variance bound for Theorem 3 (`thm:dst_u_var`, `eq:dst_u_var`) under
$M \times M$ piecewise-constant white-noise forcing:
$\mathrm{Var}[\overline{\mathbf{u}}^{(n,m)} \mid f_0] \le
  \sigma_f^2 \iint_\Omega N_{n,m}(x', y')^2 \, dx' \, dy' \le \overline{\mathbf{K}}^{(n,m)}
  \sigma_f^2$. -/
theorem thm_dst_u_var_newtonian_piecewiseWhiteNoise
    {Ω_P : Type*} [MeasurableSpace Ω_P] {P : Measure Ω_P}
    {u₀ f₀ : ℝ × ℝ → ℝ} (hu₀ : IsPoissonSolution u₀ f₀)
    {M n m : ℕ} (hM : 1 ≤ M) (h : 0 < n ∨ 0 < m) (σ_f : ℝ) {ξ : ℕ × ℕ → Ω_P → ℝ}
    (hindep : iIndepFun ξ P)
    (hξ : ∀ k ∈ Finset.range M ×ˢ Finset.range M,
      HasLaw (ξ k) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg _⟩) P) :
    variance (fun ω ↦ dst2D
      (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M (fun k ↦ ξ k ω)) p) n m) P ≤
      σ_f ^ 2 * ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
        (eigenfunctionNewtonianPotential n m (x', y')) ^ 2 ∧
      variance (fun ω ↦ dst2D
        (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M (fun k ↦ ξ k ω)) p) n m) P ≤
        dstVarianceCoeff n m * σ_f ^ 2 := by
  have hvar := (variance_id_map
    (thm_dst_u_var_newtonian_piecewiseWhiteNoise_hasLaw (n := n) (m := m)
      hu₀ hM σ_f hindep hξ).aemeasurable).symm.trans
    ((congrArg (variance id)
      (thm_dst_u_var_newtonian_piecewiseWhiteNoise_hasLaw (n := n) (m := m)
        hu₀ hM σ_f hindep hξ).map_eq).trans variance_id_gaussianReal)
  have hM_ne : (M : ℝ) ≠ 0 := (by exact_mod_cast hM : (0 : ℝ) < M).ne'
  let φ := eigenfunctionNewtonianPotential n m
  have hcs_cell : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
      ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
        ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2 ≤
        ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2 := by
    intro i hi j hj
    have hi_bd := cell_bounds hM hi; have hj_bd := cell_bounds hM hj
    have hout := intervalIntegrable_newtonian_outer hi_bd.1 hi_bd.2.1 hi_bd.2.2.1
      hj_bd.1 hj_bd.2.1 hj_bd.2.2.1 n m
    have hcs_x := sq_intervalIntegral_le hi_bd.2.1 hout.1 hout.2.1
    rw [hi_bd.2.2.2] at hcs_x
    have hcs_y : (∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
        (∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2) ≤
        (1 / (M : ℝ)) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hi_bd.2.1 hout.2.1 (hout.2.2.1.const_mul _)
        fun x' hx' ↦ ?_
      have hsub := intervalIntegrable_newtonian_y hj_bd.1 hj_bd.2.1 hj_bd.2.2.1
        ⟨le_trans hi_bd.1 hx'.1, le_trans hx'.2 hi_bd.2.2.1⟩ n m
      have hsq := sq_intervalIntegral_le hj_bd.2.1 hsub.1 hsub.2
      rw [hj_bd.2.2.2] at hsq
      exact hsq
    calc ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2
        = (M : ℝ) ^ 2 * (∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2 := by ring
      _ ≤ (M : ℝ) ^ 2 * ((1 / (M : ℝ)) * ((1 / (M : ℝ)) *
            ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
              ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2)) := by
          gcongr; exact hcs_x.trans (mul_le_mul_of_nonneg_left hcs_y (by positivity))
      _ = ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2 := by
          field_simp [hM_ne]
  have hstep1 : ∀ i ∈ Finset.range M,
      (∑ j ∈ Finset.range M,
        ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2) ≤
        ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := fun i hi ↦ by
    have hi_bd := cell_bounds hM hi
    calc _ ≤ ∑ j ∈ Finset.range M, ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ hcs_cell i hi j hj
      _ = ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∑ j ∈ Finset.range M,
              ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (φ (x', y')) ^ 2 :=
          (intervalIntegral.integral_finsetSum fun j hj ↦
            have hj_bd := cell_bounds hM hj
            (intervalIntegrable_newtonian_outer hi_bd.1 hi_bd.2.1 hi_bd.2.2.1
              hj_bd.1 hj_bd.2.1 hj_bd.2.2.1 n m).2.2.1).symm
      _ = ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := by
          refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
          rw [Set.uIcc_of_le hi_bd.2.1] at hx'
          have hx01 : x' ∈ Icc (0 : ℝ) 1 := ⟨le_trans hi_bd.1 hx'.1, le_trans hx'.2 hi_bd.2.2.1⟩
          simpa [Nat.cast_zero, zero_div, div_self hM_ne] using
            intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / M) (n := M)
              (f := fun y' ↦ (φ (x', y')) ^ 2) (μ := volume) fun k hk ↦
                (intervalIntegrable_newtonian_y (cell_bounds hM (Finset.mem_range.mpr hk)).1
                  (cell_bounds hM (Finset.mem_range.mpr hk)).2.1
                  (cell_bounds hM (Finset.mem_range.mpr hk)).2.2.1 hx01 n m).2
  have hsum_cells :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((M : ℝ) * ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
          ∫ y' in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), φ (x', y')) ^ 2) ≤
        ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := by
    have hout_all := intervalIntegrable_newtonian_outer (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
      le_rfl le_rfl (by norm_num) le_rfl n m
    calc _ ≤ ∑ i ∈ Finset.range M, ∫ x' in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M),
            ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := Finset.sum_le_sum hstep1
      _ = ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := by
          simpa [Nat.cast_zero, zero_div, div_self hM_ne] using
            intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / M)
              (n := M) (f := fun x' ↦ ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2) (μ := volume)
              fun k hk ↦ hout_all.2.2.1.mono_set (by
                have hk_bd := cell_bounds hM (Finset.mem_range.mpr hk)
                rw [Set.uIcc_of_le hk_bd.2.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
                exact Icc_subset_Icc hk_bd.1 hk_bd.2.2.1)
  have hbound1 : variance (fun ω ↦ dst2D
      (fun p ↦ u₀ p + newtonianPotential (piecewiseWhiteNoise M (fun k ↦ ξ k ω)) p) n m) P ≤
      σ_f ^ 2 * ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, (φ (x', y')) ^ 2 := by
    rw [hvar]; exact mul_le_mul_of_nonneg_left hsum_cells (sq_nonneg σ_f)
  exact ⟨hbound1, hbound1.trans (thm_dst_u_var_unconditional h σ_f)⟩

end Papers.arxiv_2402_08563
