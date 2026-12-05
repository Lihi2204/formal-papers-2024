module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import PaperLib.Analysis.CompletelyMonotone.StieltjesClosure
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compiled Errata Counterexamples and Sharp Repairs

Formal counterexamples and sharp mathematical repairs for the six compiled discrepancies in
Angelani–De Gregorio–Garra (`arXiv:2410.10608v1`):

1. Strict `>` instead of non-strict `≥` in the derivative definitions of completely monotone and
   Bernstein functions (Section 3), refuted by $s^0 = 1$ and $s^1 = s$.
2. Total Lévy-measure bound printed as $\int_{(0,\infty)} (1 \wedge t)\,\mu(\mathrm{d}t) < 1$
   instead of $< \infty$ (Section 3), refuted by the complete Bernstein function $f(s) = 2\sqrt{s}$
   whose Lévy measure has $\int_{(0,\infty)} (1 \wedge t)\,\mu(\mathrm{d}t) = 4/\sqrt{\pi} > 1$.
3. Zero initial condition $P(x, 0) = 0$ instead of $P(x, 0) = \delta(x)$ in the single-parameter
   fractional telegraph Cauchy problem (Section 3, Remark 2), which forces $\hat{\tilde{P}} = 0$.
4. Diffusivity coefficient $v^2$ instead of $v^{2/3}$ in the $\frac{2}{3}$-order space-fractional
   diffusion equation matched to $\hat{P}_1(k, t) = \mathrm{e}^{-|vk|^{2/3} t}$ (Section 4.2).
5. Omitted spatial gradient $\partial_x$ on $-k(1 + \tau_T \partial_t) T(x, t)$ in the generalized
   Cattaneo law (Section 4.2), which produces a first-order spatial term $\partial_x T$ instead of
   the diffusive $\partial_x^2 T$ upon elimination of the heat flux $q$.
6. Stable-subordinator exponent mismatch in Section 3, Remark 1
   (`erratum_remark1_stable_exponent_ne`, item 3 in `README.md`), where
   $z(s) = s^{(\eta+\epsilon)/2}$ gives a distinct Laplace–Fourier
   symbol from $s^{\eta+\epsilon}$ at $\alpha = 0, \eta = \epsilon = 1/4, v = k = 1, s = 4$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_10608

/-! ### Erratum 1: Non-Strict Derivative Inequalities for CM and Bernstein Functions -/

/-- Counterexample to the strict derivative inequalities in Section 3: $f(s) = s^0 = 1$ and
$g(s) = s^1 = s$ are Bernstein functions (`0 ≤ λ ≤ 1`), and $f$ is completely monotone, yet
$(-1)^{1 - 1} f^{(1)}(1) = 0$ and $(-1)^{2 - 1} g^{(2)}(1) = 0$. -/
theorem erratum_strict_cm_bf_counterexample :
    TauCeti.IsCompletelyMonotone (fun _ : ℝ ↦ (1 : ℝ)) ∧
    TauCeti.IsBernsteinFunction (fun _ : ℝ ↦ (1 : ℝ)) ∧
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s) ∧
    (-1 : ℝ) ^ (1 - 1) * iteratedDeriv 1 (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 ∧
    (-1 : ℝ) ^ (2 - 1) * iteratedDeriv 2 (fun s : ℝ ↦ s) 1 = 0 := by
  refine ⟨TauCeti.isCompletelyMonotone_const zero_le_one,
    TauCeti.isBernsteinFunction_const zero_le_one,
    TauCeti.isBernsteinFunction_id, ?_, ?_⟩
  · simp [iteratedDeriv_one]
  · rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hd : deriv (fun s : ℝ ↦ s) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id'
    simp [hd]

/-- Sharp repair for the completely monotone derivative condition: every completely monotone
function $f$ satisfies $(-1)^n f^{(n)}(s) \ge 0$ for all $n \ge 0$ and $s > 0$. -/
theorem erratum_strict_cm_repair {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotone f) (n : ℕ)
    {s : ℝ} (hs : 0 < s) : 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f s :=
  hf.neg_one_pow_mul_iteratedDeriv_nonneg n hs

/-- Sharp repair for the Bernstein function derivative condition: every Bernstein function $f$
satisfies $(-1)^{n - 1} f^{(n)}(s) \ge 0$ for all $n \ge 1$ and $s > 0$. -/
theorem erratum_strict_cm_bf_repair {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 ≤ (-1 : ℝ) ^ (n - 1) * iteratedDeriv n f s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Nat.add_sub_cancel, iteratedDeriv_succ']
  exact ((TauCeti.isBernsteinFunction_iff.mp hf).2.2.2).neg_one_pow_mul_iteratedDeriv_nonneg m hs

/-! ### Erratum 2: Finite (Not `< 1`) Lévy-Khintchine Integrability Weight -/

private lemma integrableOn_min_one_halfPowerLevyDensity :
    IntegrableOn (fun t : ℝ ↦ min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2)))
      (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 : ℝ) / 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1.const_mul _
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [min_eq_right ht.2]
    have hp : t * t ^ (-(3 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1]
      congr 1; norm_num
    calc (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 : ℝ) / 2)
        = (Real.sqrt Real.pi)⁻¹ * (t * t ^ (-(3 : ℝ) / 2)) := by rw [hp]
      _ = t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2)) := by ring
  · have h2 : IntegrableOn (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).const_mul _
    refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [min_eq_left (mem_Ioi.mp ht).le, one_mul]

private lemma integral_min_one_halfPowerLevyDensity :
    (∫ t in Ioi (0 : ℝ), min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
      4 / Real.sqrt Real.pi := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint := integrableOn_min_one_halfPowerLevyDensity
  rw [hsplit] at hint
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have h_eq : (∫ t in Ioi (0 : ℝ), min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
      ∫ t in Ioc 0 1 ∪ Ioi 1,
        min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2)) := by
    rw [← hsplit]
  rw [h_eq, setIntegral_union hdisj measurableSet_Ioi hint.left_of_union hint.right_of_union]
  have hleft :
      (∫ t in Ioc (0 : ℝ) 1, min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
      2 / Real.sqrt Real.pi := by
    have hcongr :
        (∫ t in Ioc (0 : ℝ) 1, min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
        ∫ t in Ioc (0 : ℝ) 1, (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 : ℝ) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [min_eq_right ht.2]
      have hp : t * t ^ (-(3 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]
        congr 1; norm_num
      calc t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))
          = (Real.sqrt Real.pi)⁻¹ * (t * t ^ (-(3 : ℝ) / 2)) := by ring
        _ = (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 : ℝ) / 2) := by rw [hp]
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2))]
    norm_num [div_eq_mul_inv, mul_comm]
  have hright :
      (∫ t in Ioi (1 : ℝ), min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
      2 / Real.sqrt Real.pi := by
    have hcongr :
        (∫ t in Ioi (1 : ℝ), min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
        ∫ t in Ioi (1 : ℝ), (Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [min_eq_left (mem_Ioi.mp ht).le, one_mul]
    rw [hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one]
    norm_num [div_eq_mul_inv, mul_comm]
  rw [hleft, hright]
  ring

private lemma integrableOn_rpow_neg_half_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1.mono' ?_ ?_
    · exact ((ContinuousOn.rpow_const (s := Ioc 0 1) continuousOn_id fun t ht ↦
        Or.inl (mem_Ioc.mp ht).1.ne').mul
        (Continuous.rexp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).mono' ?_ ?_
    · exact ((ContinuousOn.rpow_const (s := Ioi 1) continuousOn_id fun t ht ↦
        Or.inl (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne').mul
        (Continuous.rexp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.exp_nonneg _))]
      exact mul_le_of_le_one_left (Real.exp_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num))

private lemma integral_rpow_neg_half_mul_exp {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t)) =
      Real.sqrt Real.pi / Real.sqrt s := by
  have hG : Real.Gamma (1 / 2) = ∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num, mul_comm]
  have hm := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u)) 0 hs
  rw [mul_zero, smul_eq_mul] at hm
  have hpow : (∫ t in Ioi (0 : ℝ), (s * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(s * t))) =
      s ^ (-(1 : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le]
    ring
  rw [Real.Gamma_one_half_eq] at hG
  rw [hm, ← hG] at hpow
  have hmul_s : Real.sqrt Real.pi =
      (s * s ^ (-(1 : ℝ) / 2)) * ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t) := by
    calc Real.sqrt Real.pi = s * (s⁻¹ * Real.sqrt Real.pi) := by field_simp [hs.ne']
      _ = s * (s ^ (-(1 : ℝ) / 2) *
            ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t)) := by rw [hpow]
      _ = (s * s ^ (-(1 : ℝ) / 2)) *
            ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t) := by ring
  have hsr : s * s ^ (-(1 : ℝ) / 2) = Real.sqrt s := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1; norm_num
  rw [hsr] at hmul_s
  exact (eq_div_iff (Real.sqrt_pos.mpr hs).ne').mpr (by linarith [hmul_s])

private lemma integral_one_sub_exp_mul_halfPowerLevyDensity {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-s * t)) * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
      2 * Real.sqrt s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · let F : ℝ → ℝ := fun t ↦
      if t ≤ 0 then 0 else -2 * t ^ (-(1 : ℝ) / 2) * (1 - Real.exp (-s * t))
    let F' : ℝ → ℝ := fun t ↦ (1 - Real.exp (-s * t)) * t ^ (-(3 : ℝ) / 2) -
      2 * s * (t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t))
    have hF_pos : ∀ {t : ℝ}, 0 < t → F t = -2 * t ^ (-(1 : ℝ) / 2) * (1 - Real.exp (-s * t)) :=
      fun ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hd1 : HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 : ℝ) / 2))
          (-2 * ((-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul (-2)
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-s * x))
          (0 - Real.exp (-s * t) * (-s * 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).const_mul (-s)).exp)
      have hmul : HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 : ℝ) / 2) * (1 - Real.exp (-s * x)))
          (F' t) t := by
        refine (hd1.mul hd2).congr_deriv ?_
        dsimp only [F']
        have hp : t ^ (-(1 : ℝ) / 2 - 1) = t ^ (-(3 : ℝ) / 2) := by congr 1; norm_num
        rw [hp]; ring
      exact hmul.congr_of_eventuallyEq
        ((eventually_gt_nhds ht0).mono fun y hy ↦ hF_pos hy)
    have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (g := fun t : ℝ ↦ 2 * s * t ^ ((1 : ℝ) / 2)) ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact norm_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [hF_pos ht]
        have h1 : 0 ≤ 1 - Real.exp (-s * t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have h2 : 1 - Real.exp (-s * t) ≤ s * t := by
          linarith [Real.add_one_le_exp (-s * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_nonneg h1]
        have hp : t ^ (-(1 : ℝ) / 2) * t = t ^ ((1 : ℝ) / 2) := by
          conv_lhs => arg 2; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht]
          congr 1; norm_num
        calc 2 * t ^ (-(1 : ℝ) / 2) * (1 - Real.exp (-s * t))
            ≤ 2 * t ^ (-(1 : ℝ) / 2) * (s * t) := by gcongr
          _ = 2 * s * (t ^ (-(1 : ℝ) / 2) * t) := by ring
          _ = 2 * s * t ^ ((1 : ℝ) / 2) := by rw [hp]
      · have hc : ContinuousWithinAt (fun t : ℝ ↦ 2 * s * t ^ ((1 : ℝ) / 2)) (Ioi 0) 0 :=
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦
            Or.inr (by norm_num))).continuousWithinAt
        simpa [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using hc
    have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
      have hF0 : F 0 = 0 := by dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      rw [ContinuousWithinAt, ← Ioi_union_left, nhdsWithin_union, tendsto_sup]
      exact ⟨by rw [hF0]; exact hlim0, by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds F 0⟩
    have hlimTop : Tendsto F atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (g := fun t : ℝ ↦ 2 * t ^ (-(1 : ℝ) / 2)) ?_ ?_ ?_
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hF_pos ht]
        have h1 : 0 ≤ 1 - Real.exp (-s * t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have h2 : 1 - Real.exp (-s * t) ≤ 1 := by linarith [Real.exp_pos (-s * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_nonneg h1]
        nlinarith [Real.rpow_pos_of_pos ht (-(1 : ℝ) / 2)]
      · have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
        simpa [neg_div] using hlim
    have hdom :
        IntegrableOn (fun t : ℝ ↦ 2 * s * (t ^ (-(1 : ℝ) / 2) * Real.exp (-s * t))) (Ioi 0) :=
      (integrableOn_rpow_neg_half_mul_exp hs_pos).const_mul (2 * s)
    have hint1 :
        IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-s * t)) * t ^ (-(3 : ℝ) / 2)) (Ioi 0) := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).1.const_mul s).mono' ?_ ?_
        · exact ((Continuous.sub continuous_const
            (Continuous.rexp (continuous_const.mul continuous_id))).continuousOn.mul
            (ContinuousOn.rpow_const (s := Ioc 0 1) continuousOn_id fun t ht ↦
              Or.inl (mem_Ioc.mp ht).1.ne')).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have h1 : 0 ≤ 1 - Real.exp (-s * t) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
          have h2 : 1 - Real.exp (-s * t) ≤ s * t := by linarith [Real.add_one_le_exp (-s * t)]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht.1.le _))]
          have hp : t * t ^ (-(3 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) := by
            conv_lhs => arg 1; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht.1]
            congr 1; norm_num
          calc (1 - Real.exp (-s * t)) * t ^ (-(3 : ℝ) / 2)
              ≤ (s * t) * t ^ (-(3 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht.1.le _)
            _ = s * (t * t ^ (-(3 : ℝ) / 2)) := by ring
            _ = s * t ^ (-(1 : ℝ) / 2) := by rw [hp]
      · refine (integrableOn_Ioi_rpow_of_lt
          (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).mono' ?_ ?_
        · exact ((Continuous.sub continuous_const
            (Continuous.rexp (continuous_const.mul continuous_id))).continuousOn.mul
            (ContinuousOn.rpow_const (s := Ioi 1) continuousOn_id fun t ht ↦
              Or.inl (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne')).aestronglyMeasurable
            measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one (mem_Ioi.mp ht)
          have h1 : 0 ≤ 1 - Real.exp (-s * t) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
          have h2 : 1 - Real.exp (-s * t) ≤ 1 := by linarith [Real.exp_pos (-s * t)]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht0.le _))]
          nlinarith [Real.rpow_pos_of_pos ht0 (-(3 : ℝ) / 2)]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv (hint1.sub hdom) hlimTop
    have hF0 : F 0 = 0 := by dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    rw [hF0, sub_zero, integral_sub hint1 hdom, sub_eq_zero, integral_const_mul,
      integral_rpow_neg_half_mul_exp hs_pos] at hftc
    have hcongr : (∫ t in Ioi (0 : ℝ),
          (1 - Real.exp (-s * t)) * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) =
        (Real.sqrt Real.pi)⁻¹ *
          ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-s * t)) * t ^ (-(3 : ℝ) / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hcongr, hftc]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    calc (Real.sqrt Real.pi)⁻¹ * (2 * s * (Real.sqrt Real.pi / Real.sqrt s))
        = (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) * (2 * (s / Real.sqrt s)) := by ring
      _ = 1 * (2 * ((Real.sqrt s * Real.sqrt s) / Real.sqrt s)) := by
          rw [mul_inv_cancel₀ hpi, hsq]
      _ = 2 * Real.sqrt s := by field_simp [hsrt]

/-- Counterexample to the Lévy-measure bound `< 1` at `GFKE_chaos.tex:366`: the complete Bernstein
function $f(s) = 2\sqrt{s}$ has Lévy density $m(t) = (\sqrt{\pi}\, t^{3/2})^{-1}$, which satisfies
$\int_{(0,\infty)} (1 - \mathrm{e}^{-st}) m(t)\,\mathrm{d}t = 2\sqrt{s}$ for all $s \ge 0$, yet
$\int_{(0,\infty)} (1 \wedge t) m(t)\,\mathrm{d}t = 4/\sqrt{\pi} > 1$. -/
theorem erratum_levy_measure_mass_counterexample :
    TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ 2 * Real.sqrt s) ∧
    (∀ s : ℝ, 0 ≤ s →
      (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-s * t)) *
        ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2))) = 2 * Real.sqrt s) ∧
    1 < ∫ t in Ioi (0 : ℝ), min (1 : ℝ) t * ((Real.sqrt Real.pi)⁻¹ * t ^ (-(3 : ℝ) / 2)) := by
  have hcbf : TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ 2 * Real.sqrt s) := by
    have h1 : TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2)) :=
      CompletelyMonotone.isCompleteBernsteinFunction_rpow (by norm_num) (by norm_num)
    refine (h1.smul (r := 2) zero_le_two).congr fun s _ ↦ ?_
    simp [Real.sqrt_eq_rpow]
  refine ⟨hcbf, fun s hs ↦ integral_one_sub_exp_mul_halfPowerLevyDensity hs, ?_⟩
  rw [integral_min_one_halfPowerLevyDensity]
  have hpi_lt : Real.sqrt Real.pi < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt Real.pi_nonneg (by linarith [Real.pi_lt_four])
  rw [one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
  linarith

/-- Sharp repair for the Bernstein Lévy-measure integrability condition: a Bernstein Lévy
measure $\mu$ on $[0, \infty)$ satisfies $\mu(\{0\}) = 0$ and
$\int (1 \wedge x)\,\mu(\mathrm{d}x) < \infty$, not $< 1$. -/
theorem erratum_levy_measure_mass_repair {μ : Measure NNReal}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) :
    μ {0} = 0 ∧ Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) μ :=
  TauCeti.isBernsteinLevyMeasure_iff.mp hμ

/-! ### Erratum 3: Nonzero Initial Condition $P(x, 0) = \delta(x)$ in Remark 2 -/

/-- Counterexample to the zero initial conditions $P(x, 0) = 0, \partial_t P|_{t=0} = 0$ in
Remark 2: under homogeneous initial data, the Caputo Laplace–Fourier equation
$(s^{2\eta} + \alpha s^\eta + v^2 k^2) \hat{\tilde{P}} = 0$ forces $\hat{\tilde{P}} = 0$, whereas
`pHatTilde v α η η k s` is strictly positive for all $s > 0, \alpha > 0$. -/
theorem erratum_cte_zero_ic_counterexample {v α η k s PhatTilde : ℝ}
    (hs : 0 < s) (hα : 0 < α)
    (heq : (s ^ (2 * η) + α * s ^ η + v ^ 2 * k ^ 2) * PhatTilde = 0) :
    PhatTilde = 0 ∧ PhatTilde ≠ pHatTilde v α η η k s := by
  have _hs2 : 0 < s ^ (2 * η) := Real.rpow_pos_of_pos hs _
  have _hs1 : 0 < s ^ η := Real.rpow_pos_of_pos hs _
  have hden : 0 < s ^ (2 * η) + α * s ^ η + v ^ 2 * k ^ 2 := by positivity
  have hP0 : PhatTilde = 0 := (mul_eq_zero.mp heq).resolve_left hden.ne'
  refine ⟨hP0, ?_⟩
  rw [hP0]
  change 0 ≠ (s ^ (η - 1) * (s ^ η + α)) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2)
  have hnum : 0 < s ^ (η - 1) * (s ^ η + α) :=
    mul_pos (Real.rpow_pos_of_pos hs _) (by positivity)
  have hden2 : 0 < s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2 := by positivity
  exact (div_pos hnum hden2).ne

/-- Sharp repair for Remark 2: with initial condition $P(x, 0) = \delta(x)$
($\hat{P}(k, 0) = 1$) and $\partial_t P(x, 0) = 0$, the Caputo Laplace–Fourier equation uniquely
yields `pHatTilde v α η η k s`. -/
theorem erratum_cte_ic_repair {v α η k s PhatTilde : ℝ} (hs : 0 < s) (hα : 0 < α) :
    (s ^ (2 * η) * PhatTilde - s ^ (2 * η - 1)) + α * (s ^ η * PhatTilde - s ^ (η - 1)) =
      -(v ^ 2 * k ^ 2) * PhatTilde ↔ PhatTilde = pHatTilde v α η η k s := by
  have _hs_eta : 0 < s ^ η := Real.rpow_pos_of_pos hs η
  have _hs_eta_sub : 0 < s ^ (η - 1) := Real.rpow_pos_of_pos hs (η - 1)
  have h2eta : s ^ (2 * η) = s ^ η * s ^ η := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have h2eta_sub : s ^ (2 * η - 1) = s ^ η * s ^ (η - 1) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hden : 0 < s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2 := by positivity
  have hp_eq : pHatTilde v α η η k s =
      (s ^ (η - 1) * (s ^ η + α)) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2) := rfl
  rw [hp_eq, h2eta, h2eta_sub]
  constructor
  · intro h
    have _h1 : (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2) * PhatTilde = s ^ (η - 1) * (s ^ η + α) := by
      linear_combination h
    exact eq_div_of_mul_eq hden.ne' (by linarith)
  · rintro rfl
    have hmul : ((s ^ (η - 1) * (s ^ η + α)) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2)) *
        (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2) = s ^ (η - 1) * (s ^ η + α) :=
      div_mul_cancel₀ _ hden.ne'
    linear_combination hmul

/-! ### Erratum 4: Diffusivity Coefficient $v^{2/3}$ Instead of $v^2$ in Equation `(3pf)` -/

/-- Counterexample to the diffusivity coefficient $v^2$ in Equation `(3pf)` (`GFKE_chaos.tex:592`):
$\hat{P}_1(k, t) = \mathrm{e}^{-|vk|^{2/3} t}$ satisfies
$\partial_t \hat{P}_1(k, t) = -v^{2/3} |k|^{2/3} \hat{P}_1(k, t)$, which differs from
$-v^2 |k|^{2/3} \hat{P}_1(k, t)$ whenever $v > 0$, $v \neq 1$, and $k \neq 0$ (witnessed explicitly
at $v = 8, k = 1, t = 0$, where $-4 \neq -64$). -/
theorem erratum_fractional_diffusion_coeff_counterexample :
    (∀ {v k t : ℝ}, 0 ≤ v →
      deriv (pHat1Time v k) t = -(v ^ ((2 : ℝ) / 3) * |k| ^ ((2 : ℝ) / 3)) * pHat1Time v k t) ∧
    deriv (pHat1Time 8 1) 0 ≠ -(8 ^ 2 * |(1 : ℝ)| ^ ((2 : ℝ) / 3)) * pHat1Time 8 1 0 := by
  have hderiv : ∀ {v k t : ℝ}, 0 ≤ v →
      deriv (pHat1Time v k) t = -(v ^ ((2 : ℝ) / 3) * |k| ^ ((2 : ℝ) / 3)) * pHat1Time v k t := by
    intro v k t hv
    have hd : HasDerivAt (pHat1Time v k)
        (-(|v * k| ^ ((2 : ℝ) / 3)) * pHat1Time v k t) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -(|v * k| ^ ((2 : ℝ) / 3) * u))
          (-(|v * k| ^ ((2 : ℝ) / 3) * 1)) t :=
        ((hasDerivAt_id t).const_mul (|v * k| ^ ((2 : ℝ) / 3))).neg
      refine hlin.exp.congr_deriv ?_
      have hp_eq : pHat1Time v k t = Real.exp (-(|v * k| ^ ((2 : ℝ) / 3) * t)) := rfl
      rw [hp_eq]
      ring
    rw [hd.deriv, abs_mul, abs_of_nonneg hv, Real.mul_rpow hv (abs_nonneg k)]
  refine ⟨fun hv ↦ hderiv hv, ?_⟩
  rw [hderiv (by norm_num : (0 : ℝ) ≤ 8)]
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hp0 : pHat1Time 8 1 0 = 1 := by
    change Real.exp (-(|(8 : ℝ) * 1| ^ ((2 : ℝ) / 3) * 0)) = 1
    rw [mul_zero, neg_zero, Real.exp_zero]
  rw [h8, hp0, abs_one, Real.one_rpow]
  norm_num

/-! ### Erratum 5: Missing Spatial Gradient $\partial_x$ in the Generalized Cattaneo Law `(ca)` -/

private lemma deriv_deriv_swap_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (x₀ t₀ : ℝ) :
    deriv (fun t ↦ deriv (fun x ↦ F (x, t)) x₀) t₀ =
      deriv (fun x ↦ deriv (fun t ↦ F (x, t)) t₀) x₀ := by
  have h1 : ∀ t : ℝ, deriv (fun x ↦ F (x, t)) x₀ = fderiv ℝ F (x₀, t) (1, 0) := fun t ↦ by
    have hd : HasDerivAt (fun x ↦ F (x, t)) (fderiv ℝ F (x₀, t) (1, 0)) x₀ := by
      have hp : HasDerivAt (fun x : ℝ ↦ (x, t)) (1, 0) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t)
      exact (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x₀ hp
    exact hd.deriv
  have h2 : ∀ x : ℝ, deriv (fun t ↦ F (x, t)) t₀ = fderiv ℝ F (x, t₀) (0, 1) := fun x ↦ by
    have hd : HasDerivAt (fun t ↦ F (x, t)) (fderiv ℝ F (x, t₀) (0, 1)) t₀ := by
      have hp : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) t₀ :=
        (hasDerivAt_const t₀ x).prodMk (hasDerivAt_id t₀)
      exact (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t₀ hp
    exact hd.deriv
  simp_rw [h1, h2]
  have hf2 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hd_t : HasDerivAt (fun t ↦ fderiv ℝ F (x₀, t) (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (x₀, t₀) (0, 1)) (1, 0)) t₀ := by
    have hp : HasDerivAt (fun t : ℝ ↦ (x₀, t)) (0, 1) t₀ :=
      (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
    have hcomp :=
      (hf2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t₀ hp
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt t₀ hcomp
  have hd_x : HasDerivAt (fun x ↦ fderiv ℝ F (x, t₀) (0, 1))
      ((fderiv ℝ (fderiv ℝ F) (x₀, t₀) (1, 0)) (0, 1)) x₀ := by
    have hp : HasDerivAt (fun x : ℝ ↦ (x, t₀)) (1, 0) x₀ :=
      (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t₀)
    have hcomp :=
      (hf2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x₀ hp
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x₀ hcomp
  rw [hd_t.deriv, hd_x.deriv]
  exact ((hF.contDiffAt (x := (x₀, t₀))).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Counterexample to Equation `(ca)` (`GFKE_chaos.tex:598`) as written without $\partial_x$ on
$-k(1 + \tau_T \partial_t) T(x, t)$: eliminating $q$ with $\rho c \partial_t T = -\partial_x q$
produces the first-order spatial operator $k(\partial_x T + \tau_T \partial_t \partial_x T)$
instead of the diffusive second-order operator
$k(\partial_x^2 T + \tau_T \partial_t \partial_x^2 T)$, witnessed by
$T(x, t) = \mathrm{e}^{2x + 4t}$, $q(x, t) = -2 \mathrm{e}^{2x + 4t}$ ($\tau_q = \tau_T = 0$,
$\rho = c = 1$, $k = 2$). -/
theorem erratum_generalized_cattaneo_missing_grad_counterexample :
    (∀ {T q : ℝ → ℝ → ℝ} {ρ c k τ_q τ_T : ℝ},
      ContDiff ℝ 3 (Function.uncurry T) →
      ContDiff ℝ 3 (Function.uncurry q) →
      (∀ x t, q x t + τ_q * deriv (q x) t + (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q x) t =
        -k * (T x t + τ_T * deriv (T x) t)) →
      (∀ x t, ρ * c * deriv (T x) t = -deriv (fun y ↦ q y t) x) →
      ∀ x t,
        ρ * c * (deriv (T x) t + τ_q * iteratedDeriv 2 (T x) t +
          (1 / 2) * τ_q ^ 2 * iteratedDeriv 3 (T x) t) =
        k * (deriv (fun y ↦ T y t) x + τ_T * deriv (fun s ↦ deriv (fun y ↦ T y s) x) t)) ∧
    (let T : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (2 * x + 4 * t)
     let q : ℝ → ℝ → ℝ := fun x t ↦ -2 * Real.exp (2 * x + 4 * t)
     (∀ x t, q x t + 0 * deriv (q x) t + (1 / 2) * 0 ^ 2 * iteratedDeriv 2 (q x) t =
       -2 * (T x t + 0 * deriv (T x) t)) ∧
     (∀ x t, 1 * 1 * deriv (T x) t = -deriv (fun y ↦ q y t) x) ∧
     deriv (fun y ↦ T y 0) 0 ≠ iteratedDeriv 2 (fun y ↦ T y 0) 0) := by
  refine ⟨?_, ?_⟩
  · intro T q ρ c k τ_q τ_T hT hq hcat henergy x t
    have hT2 : ContDiff ℝ 2 (Function.uncurry T) := hT.of_le (by norm_num)
    have hq2 : ContDiff ℝ 2 (Function.uncurry q) := hq.of_le (by norm_num)
    have hT_t_cont : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (T p.1) p.2) := by
      have hfd : (fun p : ℝ × ℝ ↦ deriv (T p.1) p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry T) p (0, 1) := by
        ext ⟨y, s⟩
        have hd : HasDerivAt (T y) (fderiv ℝ (Function.uncurry T) (y, s) (0, 1)) s := by
          have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
            (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
          exact (hT.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
        exact hd.deriv
      rw [hfd]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
        (hT.fderiv_right (m := 2) (by norm_num))
    have hq_t_cont : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (q p.1) p.2) := by
      have hfd : (fun p : ℝ × ℝ ↦ deriv (q p.1) p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry q) p (0, 1) := by
        ext ⟨y, s⟩
        have hd : HasDerivAt (q y) (fderiv ℝ (Function.uncurry q) (y, s) (0, 1)) s := by
          have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
            (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
          exact (hq.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
        exact hd.deriv
      rw [hfd]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
        (hq.fderiv_right (m := 2) (by norm_num))
    have h_dx_cat : deriv (fun y ↦ q y t + τ_q * deriv (q y) t +
        (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q y) t) x =
        deriv (fun y ↦ -k * (T y t + τ_T * deriv (T y) t)) x :=
      congrArg (fun g : ℝ → ℝ ↦ deriv g x) (funext fun y ↦ hcat y t)
    have hq_diff0 : Differentiable ℝ (fun y ↦ q y t) :=
      (hq2.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const t))
    have hq_diff1 : Differentiable ℝ (fun y ↦ deriv (q y) t) :=
      (hq_t_cont.differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const t))
    have hq_diff2 : Differentiable ℝ (fun y ↦ iteratedDeriv 2 (q y) t) := by
      have heq : (fun y ↦ iteratedDeriv 2 (q y) t) = fun y ↦ deriv (fun s ↦ deriv (q y) s) t := by
        ext y; rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq]
      have hfd : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (q p.1) s) p.2) =
          fun p ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (q r.1) r.2) p (0, 1) := by
        ext ⟨y, s⟩
        have hd : HasDerivAt (fun u ↦ deriv (q y) u)
            (fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (q r.1) r.2) (y, s) (0, 1)) s := by
          have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
            (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
          have hfd_at :=
            (hq_t_cont.differentiable (by norm_num)).differentiableAt (x := (y, s)) |>.hasFDerivAt
          exact hfd_at.comp_hasDerivAt s hp
        exact hd.deriv
      have hc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (q p.1) s) p.2) := by
        rw [hfd]
        exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
          (hq_t_cont.fderiv_right (m := 1) (by norm_num))
      exact (hc1.differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const t))
    have hT_diff0 : Differentiable ℝ (fun y ↦ T y t) :=
      (hT2.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const t))
    have hT_diff1 : Differentiable ℝ (fun y ↦ deriv (T y) t) :=
      (hT_t_cont.differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const t))
    have h_lhs : deriv (fun y ↦ q y t + τ_q * deriv (q y) t +
          (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q y) t) x =
        deriv (fun y ↦ q y t) x + τ_q * deriv (fun y ↦ deriv (q y) t) x +
          (1 / 2) * τ_q ^ 2 * deriv (fun y ↦ iteratedDeriv 2 (q y) t) x := by
      have hd := (((hq_diff0 x).hasDerivAt.add ((hq_diff1 x).hasDerivAt.const_mul τ_q)).add
        ((hq_diff2 x).hasDerivAt.const_mul ((1 / 2) * τ_q ^ 2)))
      change HasDerivAt (fun y ↦ q y t + τ_q * deriv (q y) t +
        (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q y) t) _ x at hd
      rw [hd.deriv]
    have h_rhs : deriv (fun y ↦ -k * (T y t + τ_T * deriv (T y) t)) x =
        -k * (deriv (fun y ↦ T y t) x + τ_T * deriv (fun y ↦ deriv (T y) t) x) := by
      have hd :=
        ((hT_diff0 x).hasDerivAt.add ((hT_diff1 x).hasDerivAt.const_mul τ_T)).const_mul (-k)
      change HasDerivAt (fun y ↦ -k * (T y t + τ_T * deriv (T y) t)) _ x at hd
      rw [hd.deriv]
    rw [h_lhs, h_rhs] at h_dx_cat
    have hswap_q1 : deriv (fun y ↦ deriv (q y) t) x = deriv (fun s ↦ deriv (fun y ↦ q y s) x) t :=
      (deriv_deriv_swap_of_contDiff hq2 x t).symm
    have hswap_q2 : deriv (fun y ↦ iteratedDeriv 2 (q y) t) x =
        iteratedDeriv 2 (fun s ↦ deriv (fun y ↦ q y s) x) t := by
      have heq : (fun y ↦ iteratedDeriv 2 (q y) t) = fun y ↦ deriv (fun s ↦ deriv (q y) s) t := by
        ext y; rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq, ← deriv_deriv_swap_of_contDiff hq_t_cont x t, iteratedDeriv_succ', iteratedDeriv_one]
      congr 1; ext s
      exact (deriv_deriv_swap_of_contDiff hq2 x s).symm
    have hswap_T1 : deriv (fun y ↦ deriv (T y) t) x = deriv (fun s ↦ deriv (fun y ↦ T y s) x) t :=
      (deriv_deriv_swap_of_contDiff hT2 x t).symm
    have he1 : deriv (fun s ↦ deriv (fun y ↦ q y s) x) t = -(ρ * c) * iteratedDeriv 2 (T x) t := by
      have hcongr := congrArg (fun g : ℝ → ℝ ↦ deriv g t)
        (funext fun s ↦ show deriv (fun y ↦ q y s) x = -(ρ * c) * deriv (T x) s by
          linarith [henergy x s])
      have hdT : Differentiable ℝ (deriv (T x)) :=
        ((hT_t_cont.differentiable (by norm_num)).comp
          ((differentiable_const x).prodMk differentiable_id))
      rw [hcongr, deriv_const_mul (-(ρ * c)) hdT.differentiableAt,
        iteratedDeriv_succ', iteratedDeriv_one]
    have he2 : iteratedDeriv 2 (fun s ↦ deriv (fun y ↦ q y s) x) t =
        -(ρ * c) * iteratedDeriv 3 (T x) t := by
      have hcongr := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 2 g t)
        (funext fun s ↦ show deriv (fun y ↦ q y s) x = -(ρ * c) * deriv (T x) s by
          linarith [henergy x s])
      have h3 : iteratedDeriv 3 (T x) t = iteratedDeriv 2 (deriv (T x)) t := by
        rw [iteratedDeriv_succ']
      rw [hcongr, iteratedDeriv_const_mul_field, h3]
    have he0 : deriv (fun y ↦ q y t) x = -(ρ * c) * deriv (T x) t := by
      linarith [henergy x t]
    rw [hswap_q1, hswap_q2, hswap_T1, he0, he1, he2] at h_dx_cat
    linear_combination -h_dx_cat
  · have hdx : ∀ t : ℝ, deriv (fun y : ℝ ↦ Real.exp (2 * y + 4 * t)) =
        fun y : ℝ ↦ 2 * Real.exp (2 * y + 4 * t) := fun t ↦ funext fun y ↦ by
      have hd := (((hasDerivAt_id y).const_mul 2).add_const (4 * t)).exp
      change HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y + 4 * t))
        (Real.exp (2 * y + 4 * t) * (2 * 1)) y at hd
      rw [hd.deriv]; ring
    have hdt : ∀ x : ℝ, deriv (fun s : ℝ ↦ Real.exp (2 * x + 4 * s)) =
        fun s : ℝ ↦ 4 * Real.exp (2 * x + 4 * s) := fun x ↦ funext fun s ↦ by
      have hd := (((hasDerivAt_id s).const_mul 4).const_add (2 * x)).exp
      change HasDerivAt (fun s : ℝ ↦ Real.exp (2 * x + 4 * s))
        (Real.exp (2 * x + 4 * s) * (4 * 1)) s at hd
      rw [hd.deriv]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro x t; ring
    · intro x t
      have hq_dx : deriv (fun y : ℝ ↦ -2 * Real.exp (2 * y + 4 * t)) x =
          -2 * deriv (fun y : ℝ ↦ Real.exp (2 * y + 4 * t)) x :=
        deriv_const_mul (-2)
          ((Real.differentiable_exp.comp ((differentiable_id.const_mul 2).add_const (4 * t))) x)
      rw [hdt x, hq_dx, hdx t]
      ring
    · have hf : DifferentiableAt ℝ (fun y : ℝ ↦ Real.exp (2 * y + 4 * 0)) 0 :=
        (Real.differentiable_exp.comp ((differentiable_id.const_mul 2).add_const (4 * 0))) 0
      rw [iteratedDeriv_succ', iteratedDeriv_one, hdx 0, deriv_const_mul 2 hf, hdx 0]
      norm_num

/-! ### Remark 1 Advisory Witness: Stable-Subordinator Exponent Comparison -/

/-- Witness to the exponent discrepancy in Remark 1 (`GFKE_chaos.tex:445-446`): at $\alpha = 0$,
$\eta = \epsilon = 1/4$, $v = k = 1$, and $s = 4$, subordinating Brownian motion by the inverse of
the $((\eta + \epsilon)/2)$-stable subordinator with Laplace exponent $z(s) = s^{1/4}$ yields
`pHatTilde 1 0 (1 / 4) 0 1 4`, which differs from the time-fractional diffusion symbol
`pHatTilde 1 0 (1 / 4) (1 / 4) 1 4` corresponding to exponent $s^{\eta + \epsilon} = s^{1/2}$. -/
theorem erratum_remark1_stable_exponent_ne :
    pHatTilde 1 0 (1 / 4) 0 1 4 ≠ pHatTilde 1 0 (1 / 4) (1 / 4) 1 4 := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have _h4q_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h4pos _
  have h4q_sq : (4 : ℝ) ^ ((1 : ℝ) / 4) * (4 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [← Real.rpow_add h4pos, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, h4half]
  have h4m34 : (4 : ℝ) ^ ((1 : ℝ) / 4 - 1) = (4 : ℝ) ^ ((1 : ℝ) / 4) / 4 := by
    rw [Real.rpow_sub h4pos, Real.rpow_one]
  have hlhs : pHatTilde 1 0 (1 / 4) 0 1 4 =
      ((4 : ℝ) ^ ((1 : ℝ) / 4) / 4) / ((4 : ℝ) ^ ((1 : ℝ) / 4) + 1) := by
    change ((4 : ℝ) ^ ((1 : ℝ) / 4 - 1) * ((4 : ℝ) ^ (0 : ℝ) + 0)) /
        ((4 : ℝ) ^ ((1 : ℝ) / 4) * ((4 : ℝ) ^ (0 : ℝ) + 0) + 1 ^ 2 * 1 ^ 2) =
      ((4 : ℝ) ^ ((1 : ℝ) / 4) / 4) / ((4 : ℝ) ^ ((1 : ℝ) / 4) + 1)
    rw [h4m34, Real.rpow_zero]
    ring
  have hrhs : pHatTilde 1 0 (1 / 4) (1 / 4) 1 4 = 1 / 6 := by
    change ((4 : ℝ) ^ ((1 : ℝ) / 4 - 1) * ((4 : ℝ) ^ ((1 : ℝ) / 4) + 0)) /
        ((4 : ℝ) ^ ((1 : ℝ) / 4) * ((4 : ℝ) ^ ((1 : ℝ) / 4) + 0) + 1 ^ 2 * 1 ^ 2) = 1 / 6
    rw [h4m34, add_zero, div_mul_eq_mul_div, h4q_sq]
    norm_num
  rw [hlhs, hrhs]
  intro heq
  have hden : (4 : ℝ) ^ ((1 : ℝ) / 4) + 1 ≠ 0 := by positivity
  have hcross : (4 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    have hmul := (div_eq_div_iff hden (by norm_num : (6 : ℝ) ≠ 0)).mp heq
    linarith
  rw [hcross] at h4q_sq
  norm_num at h4q_sq

end Papers.arxiv_2410_10608
