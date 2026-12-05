module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.OneSidedAdaptiveEv1

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4 (Part 2c): Lemma 18 (`lem:final-lemma-sim`) and $b = 1$ Counterexample

This module proves `counterexample_final_lemma_sim_b_eq_one`, `final_lemma_sim_two_point`, and
`final_lemma_sim_b_zero` (`one-sided-adaptive-2.tex:786-842`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Lemma 18 (`lem:final-lemma-sim`,
  `one-sided-adaptive-2.tex:786-842`) & Lemma 16 (`lem:ev3`) -/

/-- **Case-1 counterexample for literal $b = 1$ conditioning in Lemma 18 (`lem:final-lemma-sim`,
`one-sided-adaptive-2.tex:786-792`)**:
for $y_A = 0$ and $x_A = e_0$ ($\|x_A - y_A\| = 1 \le 1000 \sqrt{q} n^{1/4}$), the event
$|\langle v, x_A \rangle| > \sqrt{n}/2$ ($b = 1$) has positive Gaussian measure, whereas
$|\langle v, y_A \rangle| = 0 \le \sqrt{n}/2$ holds deterministically, so the conditional
disagreement probability equals $1$ (not $O(\sqrt{q} \log n / n^{1/4})$). -/
theorem counterexample_final_lemma_sim_b_eq_one {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ (xA yA : Euc n), ‖xA‖ ≤ √(2 * (n : ℝ)) ∧ ‖yA‖ ≤ √(2 * (n : ℝ)) ∧
      ‖xA - yA‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      0 < (gaussianMeasure n).real {v | √(n : ℝ) / 2 < |⟪v, xA⟫|} ∧
      (gaussianMeasure n).real
          {v | ¬ (√(n : ℝ) / 2 < |⟪v, yA⟫|) ∧ √(n : ℝ) / 2 < |⟪v, xA⟫|} /
        (gaussianMeasure n).real {v | √(n : ℝ) / 2 < |⟪v, xA⟫|} = 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  let xA : Euc n := EuclideanSpace.single i0 1
  have hpos : 0 < (gaussianMeasure n).real {v | √(n : ℝ) / 2 < |⟪v, xA⟫|} := by
    have hu : ‖xA‖ = 1 := by simp [xA]
    have hsub : (fun v : Euc n ↦ ⟪xA, v⟫) ⁻¹' Ioi (√(n : ℝ) / 2) ⊆
        {v | √(n : ℝ) / 2 < |⟪v, xA⟫|} := fun v hv ↦ by
      change √(n : ℝ) / 2 < ⟪xA, v⟫ at hv
      change √(n : ℝ) / 2 < |⟪v, xA⟫|
      rw [real_inner_comm]; exact hv.trans_le (le_abs_self _)
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ⟪xA, v⟫) = gaussianReal 0 1 := by
      rw [gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner,
        show ‖xA‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hu])]
    rw [← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hlaw, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    linarith [cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (√(n : ℝ) / 2)]
  refine ⟨xA, 0, ?_, by simp, ?_, hpos, ?_⟩
  · have : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
    simpa [xA] using Real.one_le_sqrt.2 this
  · have h1 : (1 : ℝ) ≤ √(q : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hq)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have : ‖xA - (0 : Euc n)‖ = 1 := by simp [xA]
    rw [this]; nlinarith
  · have heq : {v : Euc n | ¬ (√(n : ℝ) / 2 < |⟪v, (0 : Euc n)⟫|) ∧ √(n : ℝ) / 2 < |⟪v, xA⟫|} =
        {v | √(n : ℝ) / 2 < |⟪v, xA⟫|} := by
      ext v; simp [show ¬ (√(n : ℝ) / 2 < 0) from not_lt.2 (by positivity)]
    rw [heq]
    exact div_self hpos.ne'

/-- **Unconditional two-point Gaussian crossing bound (`one-sided-adaptive-2.tex:802-823`)**:
for any $n \ge 16$, $q \ge 1$, and any vectors $x_A, y_A \in \mathbb{R}^n$ with
$\|y_A - x_A\| \le 1000 \sqrt{q} n^{1/4}$,
$\Pr_{v \sim N(0, I_n)}[\mathbf{1}[|\langle v, y_A \rangle| > \sqrt{n}/2] \ne
\mathbf{1}[|\langle v, x_A \rangle| > \sqrt{n}/2]] \le 40000 \frac{\sqrt{q} \ln n}{n^{1/4}}$. -/
theorem final_lemma_sim_two_point {n q : ℕ} (hn : 16 ≤ n) (hq : 1 ≤ q) {xA yA : Euc n}
    (hdist : ‖yA - xA‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :
    (gaussianMeasure n).real
      {v : Euc n | decide (√(n : ℝ) / 2 < |⟪v, yA⟫|) ≠ decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)} ≤
      40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 hq
  have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hln_gt2 : 2 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have he1 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 < 16 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 2.72 * 2.72 :=
          mul_lt_mul'' (by linarith) (by linarith) (Real.exp_pos 1).le (Real.exp_pos 1).le
        _ < 16 := by norm_num
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsln_pos : 0 < √(Real.log (n : ℝ)) := Real.sqrt_pos.2 (by linarith)
  set γ : ℝ := 2000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * √(Real.log (n : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hsn_eq : √(n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  -- If `γ ≥ √n / 4`, then `40000 √q ln n / n^{1/4} ≥ 1 ≥ prob`!
  rcases le_or_gt (√(n : ℝ) / 4) γ with hγ_big | hγ_small
  · refine measureReal_le_one.trans ?_
    rw [one_le_div hn14_pos]
    have hsln_le : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by linarith, by nlinarith⟩
    have h1 : √(n : ℝ) / 4 ≤ 2000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
      hγ_big.trans (mul_le_mul_of_nonneg_left hsln_le (by positivity))
    rw [hsn_eq] at h1
    have h2 : (n : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ 2000 * √(q : ℝ) * Real.log (n : ℝ) :=
      le_of_mul_le_mul_right (by linarith : ((n : ℝ) ^ (1 / 4 : ℝ) / 4) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (2000 * √(q : ℝ) * Real.log (n : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) hn14_pos
    linarith
  -- Decompose crossing into `|⟪v, yA - xA⟫| > γ` OR `|⟪v, xA⟫| ∈ [√n / 2 - γ, √n / 2 + γ]`
  let E_diff : Set (Euc n) := {v | γ < |⟪v, yA - xA⟫|}
  let E_band : Set (Euc n) := {v | √(n : ℝ) / 2 - γ ≤ |⟪v, xA⟫| ∧ |⟪v, xA⟫| ≤ √(n : ℝ) / 2 + γ}
  have hsub : {v : Euc n |
      decide (√(n : ℝ) / 2 < |⟪v, yA⟫|) ≠ decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)} ⊆
      E_diff ∪ E_band := fun v hv ↦ by
    by_contra hno
    rw [mem_union, not_or] at hno
    have hd_le : |⟪v, yA - xA⟫| ≤ γ := not_lt.1 hno.1
    have htri1 : |⟪v, yA⟫| ≤ |⟪v, xA⟫| + |⟪v, yA - xA⟫| := by
      have : ⟪v, yA⟫ = ⟪v, xA⟫ + ⟪v, yA - xA⟫ := by rw [← inner_add_right]; simp
      rw [this]; exact abs_add_le _ _
    have htri2 : |⟪v, xA⟫| ≤ |⟪v, yA⟫| + |⟪v, yA - xA⟫| := by
      have : ⟪v, xA⟫ = ⟪v, yA⟫ - ⟪v, yA - xA⟫ := by rw [← inner_sub_right]; simp
      rw [this]; exact abs_sub _ _
    dsimp [E_band] at hno
    by_cases hx : √(n : ℝ) / 2 < |⟪v, xA⟫|
    · have hx_far : √(n : ℝ) / 2 + γ < |⟪v, xA⟫| := by
        by_contra hle; exact hno.2 ⟨by linarith, not_lt.1 hle⟩
      have hy : √(n : ℝ) / 2 < |⟪v, yA⟫| := by linarith
      exact hv (by simp [hx, hy])
    · have hx_far : |⟪v, xA⟫| < √(n : ℝ) / 2 - γ := by
        by_contra hge; exact hno.2 ⟨not_lt.1 hge, by linarith [not_lt.1 hx]⟩
      have hy : ¬ (√(n : ℝ) / 2 < |⟪v, yA⟫|) := by linarith
      exact hv (by simp [hx, hy])
  -- Helper: standard Gaussian two-sided tail `Pr[|Z| > t] ≤ 2 * exp(-t^2 / 2)` for `t ≥ 1`
  have hstd_abs_tail : ∀ t : ℝ, 1 ≤ t →
      (gaussianReal 0 1).real {z : ℝ | t < |z|} ≤ 2 * Real.exp (-t ^ 2 / 2) := fun t ht ↦ by
    have h1 : {z : ℝ | t < |z|} ⊆ Ioi t ∪ Iio (-t) := fun z hz ↦ by
      rcases lt_abs.1 (show t < |z| from hz) with h | h
      · exact Or.inl h
      · exact Or.inr (show z < -t by linarith)
    have hup : (gaussianReal 0 1).real (Ioi t) ≤ Real.exp (-t ^ 2 / 2) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
      have hm := gaussian_tail_le_mills (r := t) (by linarith)
      have hpi : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      have hc1 : (√(2 * π))⁻¹ * (1 / t) ≤ 1 :=
        (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hpi)).trans
          (div_le_one_of_le₀ ht (by positivity))
      exact hm.trans (by simpa using mul_le_mul_of_nonneg_right hc1 (Real.exp_pos _).le)
    have hlo : (gaussianReal 0 1).real (Iio (-t)) ≤ Real.exp (-t ^ 2 / 2) := by
      have hpre : Iio (-t) = Neg.neg ⁻¹' Ioi t := by ext z; simp
      rw [hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi, gaussianReal_zero_map_neg]
      exact hup
    calc (gaussianReal 0 1).real {z : ℝ | t < |z|}
        ≤ (gaussianReal 0 1).real (Ioi t) + (gaussianReal 0 1).real (Iio (-t)) :=
          (measureReal_mono h1).trans (measureReal_union_le _ _)
      _ ≤ 2 * Real.exp (-t ^ 2 / 2) := by linarith
  -- Bound 1: `P(E_diff) ≤ 2 / n^2 ≤ 2 * √q * ln n / n^{1/4}`
  have hP_diff : (gaussianMeasure n).real E_diff ≤
      2 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    set d := yA - xA
    rcases eq_or_ne d 0 with hd0 | hd_ne
    · have hemp : E_diff = ∅ := by ext v; simp [E_diff, d, hd0, hγ_pos.not_gt]
      rw [hemp, measureReal_empty]; positivity
    have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
    let ud : Euc n := ‖d‖⁻¹ • d
    have hud : ‖ud‖ = 1 := by simp [ud, norm_smul, hnd.ne']
    have hsub_d : E_diff ⊆ (fun v : Euc n ↦ ⟪ud,
      v⟫) ⁻¹' {z : ℝ | 2 * √(Real.log (n : ℝ)) < |z|} := by
      intro v hv
      change γ < |⟪v, d⟫| at hv
      have heq : ⟪v, d⟫ = ‖d‖ * ⟪ud, v⟫ := by
        dsimp only [ud]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hnd.ne', one_mul, real_inner_comm]
      rw [heq, abs_mul, abs_of_pos hnd] at hv
      have h1 : 2 * √(Real.log (n : ℝ)) * ‖d‖ ≤ γ := by
        dsimp [γ]
        have := mul_le_mul_of_nonneg_right hdist (by positivity : 0 ≤ 2 * √(Real.log (n : ℝ)))
        linarith
      exact lt_of_mul_lt_mul_left (show ‖d‖ * (2 * √(Real.log (n : ℝ))) < ‖d‖ * |⟪ud, v⟫| by
        linarith) hnd.le
    have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ⟪ud, v⟫) = gaussianReal 0 1 := by
      rw [gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner,
        show ‖ud‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hud])]
    have ht_ge1 : 1 ≤ 2 * √(Real.log (n : ℝ)) := by
      have : 1 ≤ √(Real.log (n : ℝ)) := Real.one_le_sqrt.2 (by linarith)
      linarith
    refine (measureReal_mono hsub_d).trans ?_
    rw [← map_measureReal_apply (by fun_prop)
      (measurableSet_lt measurable_const continuous_abs.measurable),
      hlaw]
    refine (hstd_abs_tail _ ht_ge1).trans ?_
    have hexp_eq : Real.exp (-(2 * √(Real.log (n : ℝ))) ^ 2 / 2) = 1 / (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), show -(2 ^ 2 * Real.log (n : ℝ)) / 2 =
        -(2 : ℕ) * Real.log (n : ℝ) by push_cast; ring, neg_mul, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hn_pos, one_div]
    rw [hexp_eq]
    -- `2 / n^2 ≤ 2 / n^{1/4} ≤ 2 * √q * ln n / n^{1/4}`
    have hn2_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = (n : ℝ) ^ 2 := by norm_num
    have hq1_r : 1 ≤ √(q : ℝ) * Real.log (n : ℝ) := by
      have : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hq)
      nlinarith
    calc 2 * (1 / (n : ℝ) ^ 2) = 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := div_le_div_of_nonneg_left two_pos.le hn14_pos hn2_ge
      _ ≤ 2 * (√(q : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn14_pos.le
      _ = _ := by ring
  -- Bound 2: `P(E_band) ≤ 32000 * √q * ln n / n^{1/4}` via threshold `τ₀ = √n / (8 √(ln n))`
  have hP_band : (gaussianMeasure n).real E_band ≤
      32000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rcases eq_or_ne xA 0 with hx0 | hx_ne
    · have hemp : E_band = ∅ := by
        ext v; simp only [E_band, hx0, inner_zero_right, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and_or, not_le]
        exact Or.inl (by linarith)
      rw [hemp, measureReal_empty]; positivity
    set σ := ‖xA‖
    have hσ_pos : 0 < σ := norm_pos_iff.2 hx_ne
    let ux : Euc n := σ⁻¹ • xA
    have hux : ‖ux‖ = 1 := by simp [ux, σ, norm_smul, hσ_pos.ne']
    have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ⟪ux, v⟫) = gaussianReal 0 1 := by
      rw [gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner,
        show ‖ux‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hux])]
    set τ₀ : ℝ := √(n : ℝ) / (8 * √(Real.log (n : ℝ)))
    have hτ₀_pos : 0 < τ₀ := by positivity
    rcases le_or_gt σ τ₀ with hσ_small | hσ_large
    · -- Small `σ`: `|⟪ux, v⟫| ≥ (√n / 4) / σ ≥ 2 √(ln n)`
      have hsub_s : E_band ⊆ (fun v : Euc n ↦ ⟪ux, v⟫) ⁻¹'
          {z : ℝ | 2 * √(Real.log (n : ℝ)) < |z|} := fun v hv ↦ by
        have heq : ⟪v, xA⟫ = σ * ⟪ux, v⟫ := by
          dsimp only [ux]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul,
            real_inner_comm]
        have h1 : √(n : ℝ) / 4 < |⟪v, xA⟫| := by linarith [hv.1]
        rw [heq, abs_mul, abs_of_pos hσ_pos] at h1
        have h2 : 2 * √(Real.log (n : ℝ)) * σ ≤ √(n : ℝ) / 4 := by
          calc 2 * √(Real.log (n : ℝ)) * σ ≤ 2 * √(Real.log (n : ℝ)) * τ₀ :=
                mul_le_mul_of_nonneg_left hσ_small (by positivity)
            _ = √(n : ℝ) / 4 := by dsimp [τ₀]; field_simp; ring
        exact lt_of_mul_lt_mul_left (show σ * (2 * √(Real.log (n : ℝ))) < σ * |⟪ux, v⟫| by
          linarith) hσ_pos.le
      refine (measureReal_mono hsub_s).trans ?_
      rw [← map_measureReal_apply (by fun_prop)
        (measurableSet_lt measurable_const continuous_abs.measurable),
        hlaw]
      have ht_ge1 : 1 ≤ 2 * √(Real.log (n : ℝ)) := by
        have : 1 ≤ √(Real.log (n : ℝ)) := Real.one_le_sqrt.2 (by linarith)
        linarith
      refine (hstd_abs_tail _ ht_ge1).trans ?_
      have hexp_eq : Real.exp (-(2 * √(Real.log (n : ℝ))) ^ 2 / 2) = 1 / (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), show -(2 ^ 2 * Real.log (n : ℝ)) / 2 =
          -(2 : ℕ) * Real.log (n : ℝ) by push_cast; ring, neg_mul, Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log hn_pos, one_div]
      rw [hexp_eq]
      have hn2_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
          _ = (n : ℝ) ^ 2 := by norm_num
      have hq1_r : 1 ≤ √(q : ℝ) * Real.log (n : ℝ) := by
        have : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hq)
        nlinarith
      calc 2 * (1 / (n : ℝ) ^ 2) ≤ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_left two_pos.le hn14_pos hn2_ge
        _ ≤ 32000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn14_pos.le
    · -- Large `σ > τ₀`: anti-concentration on `Icc a (a + w) ∪ Icc (-(a + w)) (-a)`
      set a := (√(n : ℝ) / 2 - γ) / σ
      set w := 2 * γ / σ
      have ha_pos : 0 < a := div_pos (by linarith) hσ_pos
      have hw_pos : 0 < w := by positivity
      have hsub_b : E_band ⊆ (fun v : Euc n ↦ ⟪ux, v⟫) ⁻¹'
          (Icc a (a + w) ∪ Icc (-(a + w)) (-a)) := fun v hv ↦ by
        have heq : ⟪v, xA⟫ = σ * ⟪ux, v⟫ := by
          dsimp only [ux]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul,
            real_inner_comm]
        have h1 : a ≤ |⟪ux, v⟫| := by
          dsimp [a]
          rw [div_le_iff₀ hσ_pos, mul_comm, ← abs_of_pos hσ_pos, ← abs_mul, ← heq]
          exact hv.1
        have h2 : |⟪ux, v⟫| ≤ a + w := by
          have haw : a + w = (√(n : ℝ) / 2 + γ) / σ := by dsimp [a, w]; ring
          rw [haw, le_div_iff₀ hσ_pos, mul_comm, ← abs_of_pos hσ_pos, ← abs_mul, ← heq]
          exact hv.2
        rcases le_or_gt 0 ⟪ux, v⟫ with hz | hz
        · rw [abs_of_nonneg hz] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        · rw [abs_of_neg hz] at h1 h2
          exact Or.inr ⟨by linarith, by linarith⟩
      have hIcc_le : ∀ c : ℝ, (gaussianReal 0 1).real (Icc c (c + w)) ≤ w / 2 := fun c ↦ by
        have hvol := gaussianReal_le_ofReal_mul_volume 0 one_ne_zero (Icc c (c + w))
        rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)] at hvol
        have htr := ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
        have hpi : (2 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
          simp only [NNReal.coe_one, mul_one]
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith [Real.pi_gt_three]
        exact htr.trans (by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hpi) hw_pos.le)
      refine (measureReal_mono hsub_b).trans ?_
      rw [← map_measureReal_apply (by fun_prop) (measurableSet_Icc.union measurableSet_Icc), hlaw]
      have h2 : -(a + w) + w = -a := by ring
      have hub_u : (gaussianReal 0 1).real (Icc a (a + w) ∪ Icc (-(a + w)) (-a)) ≤ w := by
        calc (gaussianReal 0 1).real (Icc a (a + w) ∪ Icc (-(a + w)) (-a))
            ≤ (gaussianReal 0 1).real (Icc a (a + w)) +
                (gaussianReal 0 1).real (Icc (-(a + w)) (-(a + w) + w)) := by
              rw [h2]; exact measureReal_union_le _ _
          _ ≤ w / 2 + w / 2 := add_le_add (hIcc_le a) (hIcc_le (-(a + w)))
          _ = w := by ring
      refine hub_u.trans ?_
      have hw_ub : w ≤ 2 * γ / τ₀ :=
        div_le_div_of_nonneg_left (by positivity) hτ₀_pos hσ_large.le
      have hval : 2 * γ / τ₀ = 32000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp [γ, τ₀]
        rw [hsn_eq]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
        ring
      linarith
  calc (gaussianMeasure n).real
        {v : Euc n | decide (√(n : ℝ) / 2 < |⟪v, yA⟫|) ≠ decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)}
      ≤ (gaussianMeasure n).real (E_diff ∪ E_band) := measureReal_mono hsub
    _ ≤ (gaussianMeasure n).real E_diff + (gaussianMeasure n).real E_band :=
        measureReal_union_le _ _
    _ ≤ 2 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) +
          32000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
        add_le_add hP_diff hP_band
    _ ≤ 40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.sqrt_nonneg (q : ℝ), hln_gt2]) hn14_pos.le

/-- **Lemma 18 (`lem:final-lemma-sim`, `one-sided-adaptive-2.tex:786-842`, $b = 0$ case)**:
when $b = \mathrm{false}$ ($b = 0$), $X \subseteq \mathrm{Ball}(\sqrt{2n})$ is nonempty of size
$\le q$, and all $x \in X$ and $y$ lie within action-projection distance $1000 \sqrt{q} n^{1/4}$
of $x^* \in X$, the conditional probability that $|\langle v, y_A \rangle| > \sqrt{n}/2$ given
$\forall x \in X, |\langle v, x_A \rangle| \le \sqrt{n}/2$ is $O(\sqrt{q} \log n / n^{1/4})$. -/
theorem final_lemma_sim_b_zero {n q : ℕ} (hn : 16 ≤ n) (hq : 1 ≤ q)
    (hq_small : 40000 * (q : ℝ) * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 36)
    {U : OrthogonalGroup (2 * n)} {X : Finset (Euc (2 * n))} {xStar y : Euc (2 * n)}
    (hxStar : xStar ∈ X) (hXcard : X.card ≤ q) (hxStar_norm : ‖xStar‖ ≤ √(2 * (n : ℝ)))
    (hXdist : ∀ x ∈ X,
      ‖projAction U x - projAction U xStar‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
    (hydist : ‖projAction U y - projAction U xStar‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :
    let Cond : Set (Euc n) := {v | ∀ x ∈ X, |⟪v, projAction U x⟫| ≤ √(n : ℝ) / 2}
    0 < (gaussianMeasure n).real Cond ∧
      (gaussianMeasure n).real {v | √(n : ℝ) / 2 < |⟪v, projAction U y⟫| ∧ v ∈ Cond} /
        (gaussianMeasure n).real Cond ≤
        1440000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro Cond
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: `Pr[|⟪v, xStar_A⟫| ≤ √n / 2] ≥ 1 / 18`
  set xA := projAction U xStar
  have hxA_norm : ‖xA‖ ≤ √(2 * (n : ℝ)) := (norm_projAction_le U xStar).trans hxStar_norm
  have hp_star : (1 / 18 : ℝ) ≤ (gaussianMeasure n).real {v | |⟪v, xA⟫| ≤ √(n : ℝ) / 2} := by
    rcases eq_or_ne xA 0 with hx0 | hx_ne
    · have huniv : {v : Euc n | |⟪v, xA⟫| ≤ √(n : ℝ) / 2} = univ := by
        ext v; simp only [hx0, inner_zero_right, abs_zero, mem_ofPred_eq, mem_univ, iff_true]
        positivity
      rw [huniv, probReal_univ]; norm_num
    have hnx : 0 < ‖xA‖ := norm_pos_iff.2 hx_ne
    let ux : Euc n := ‖xA‖⁻¹ • xA
    have hux : ‖ux‖ = 1 := by simp [ux, norm_smul, hnx.ne']
    have hsub : (fun v : Euc n ↦ ⟪ux, v⟫) ⁻¹' Icc (-1 / 6 : ℝ) (1 / 6) ⊆
        {v | |⟪v, xA⟫| ≤ √(n : ℝ) / 2} := fun v hv ↦ by
      have heq : ⟪v, xA⟫ = ‖xA‖ * ⟪ux, v⟫ := by
        dsimp only [ux]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul, real_inner_comm]
      change |⟪v, xA⟫| ≤ √(n : ℝ) / 2
      rw [heq, abs_mul, abs_of_pos hnx]
      have habs : |⟪ux, v⟫| ≤ 1 / 6 := abs_le.2 (by simpa [neg_div] using hv)
      have h2 : √(2 * (n : ℝ)) ≤ 2 * √(n : ℝ) := by
        rw [Real.sqrt_mul two_pos.le]
        have : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      calc ‖xA‖ * |⟪ux, v⟫| ≤ (2 * √(n : ℝ)) * (1 / 6) :=
            mul_le_mul (hxA_norm.trans h2) habs (abs_nonneg _) (by positivity)
        _ ≤ √(n : ℝ) / 2 := by linarith [Real.sqrt_nonneg (n : ℝ)]
    refine le_trans ?_ (measureReal_mono hsub)
    have hlaw : (gaussianMeasure n).map (fun v : Euc n ↦ ⟪ux, v⟫) = gaussianReal 0 1 := by
      rw [gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner,
        show ‖ux‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hux])]
    rw [← map_measureReal_apply (by fun_prop) measurableSet_Icc, hlaw, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]
    have hpdf_lb : ∀ z ∈ Icc (-1 / 6 : ℝ) (1 / 6), (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 z := by
      intro z hz
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hpi : √(2 * π) ≤ 3 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith [Real.pi_lt_four]
      have hz2 : -z ^ 2 / 2 ≥ -1 / 2 := by
        have : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
        linarith
      have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
        refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-z ^ 2 / 2) := by
        calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          _ ≤ (Real.exp (1 / 2))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp_half_le
          _ = Real.exp (-1 / 2) := by rw [← Real.exp_neg]; ring_nf
          _ ≤ Real.exp (-z ^ 2 / 2) := Real.exp_le_exp.2 hz2
      have hinv_ge : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hpi
      nlinarith
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf_lb
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hmono
    linarith
  -- Step 2: Subtract union over `x ∈ X` of two-point crossing probabilities
  have hCond_lb : (1 / 36 : ℝ) ≤ (gaussianMeasure n).real Cond := by
    let CrossX : Set (Euc n) :=
      ⋃ x ∈ X, {v | decide (√(n : ℝ) / 2 < |⟪v, projAction U x⟫|) ≠
        decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)}
    have hcov : {v : Euc n | |⟪v, xA⟫| ≤ √(n : ℝ) / 2} ⊆ Cond ∪ CrossX := fun v hv ↦ by
      by_cases hC : v ∈ Cond
      · exact Or.inl hC
      · right
        simp only [Cond, mem_ofPred_eq, not_forall, not_le] at hC
        obtain ⟨x, hxX, hgt⟩ := hC
        refine mem_biUnion hxX ?_
        have h1 : ¬ (√(n : ℝ) / 2 < |⟪v, xA⟫|) := not_lt.2 hv
        simp [hgt, h1]
    have hCross_ub : (gaussianMeasure n).real CrossX ≤ 1 / 36 := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hterm : ∀ x ∈ X, (gaussianMeasure n).real
          {v | decide (√(n : ℝ) / 2 < |⟪v, projAction U x⟫|) ≠
            decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)} ≤
          40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
        fun x hx ↦ final_lemma_sim_two_point hn hq (hXdist x hx)
      calc ∑ x ∈ X, _
          ≤ ∑ _ ∈ X, 40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (X.card : ℝ) * (40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
            simp [nsmul_eq_mul]
        _ ≤ (q : ℝ) * (40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hXcard)
              (div_nonneg (mul_nonneg (by positivity)
                (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
                (by positivity))
        _ = 40000 * (q : ℝ) * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ 1 / 36 := hq_small
    have hun := (hp_star.trans (measureReal_mono hcov)).trans (measureReal_union_le _ _)
    linarith
  refine ⟨by linarith, ?_⟩
  have hnum_sub : {v : Euc n | √(n : ℝ) / 2 < |⟪v, projAction U y⟫| ∧ v ∈ Cond} ⊆
      {v : Euc n | decide (√(n : ℝ) / 2 < |⟪v, projAction U y⟫|) ≠
        decide (√(n : ℝ) / 2 < |⟪v, xA⟫|)} := fun v ⟨hy, hC⟩ ↦ by
    have hx : ¬ (√(n : ℝ) / 2 < |⟪v, xA⟫|) := not_lt.2 (hC xStar hxStar)
    simp [hy, hx]
  have hnum_ub := (measureReal_mono hnum_sub).trans (final_lemma_sim_two_point hn hq hydist)
  calc (gaussianMeasure n).real {v | √(n : ℝ) / 2 < |⟪v, projAction U y⟫| ∧ v ∈ Cond} /
        (gaussianMeasure n).real Cond
      ≤ (40000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) / (1 / 36) :=
        div_le_div₀ (div_nonneg (mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity))
          hnum_ub (by norm_num) hCond_lb
    _ = 1440000 * √(q : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by ring

end Papers.arxiv_2410_17958

