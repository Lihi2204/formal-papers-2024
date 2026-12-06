module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.IntegralExtremals
public import Papers.arxiv_2402_16062.PointwiseEstimate

import Papers.arxiv_2402_16062.HypergeometricMeans
import Papers.arxiv_2402_16062.KernelPDE
import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples to Discrepancies in `arXiv:2402.16062`

This module formalizes compiling genuine-carrier counterexamples under standard Lean axioms for
all six mathematical discrepancies identified in David Kalaj, *Sharp pointwise estimate of
$\alpha$-harmonic functions* (`arXiv:2402.16062`):

1. **Strict pointwise inequalities** (Theorem 1.1, `L222` and `L275`): the strict $L^\infty$
   bound fails for $f^\ast \equiv 0$ and for $\alpha = 0, f^\ast \equiv 1$, and the strict
   finite-$p$ inequality printed on `L275` fails at $z = 0, p = q = 2, f^\ast \equiv 1$.
2. **Angular extremal sign reversal for negative exponents** (Lemma 2.1,
   `L294–323`): for every $q > 0$, $m < 0$, and $r \in (0, 1)$, `weightedCosIntegral` satisfies
   $H(\pi / 2) < H(0)$, reversing the printed claim for $m \le 1$.
3. **Radial-angular extremal sign reversal and boundary divergence** (Lemma 2.2,
   `L326–346`): for $k = 2$ and $m = -1/4 \in (-1/2, 0)$, $B(1, \pi/2) < B(1, 0)$ and hence
   $B(1, \pi/2) < B(r, 0)$ for interior radii $r \in (0, 1)$; at $m = -1/2$ and $k = 0$, the
   boundary integral $B(1, \pi/2)$ diverges.
4. **Missing $1/q$ outer exponent in the gradient bound** (Theorem 1.2, eqs. `(2.5)` `\label{Cap}`
   and `(2.6)` `\label{cap}`, `L351–359`): the literal printed constant `paperGradBoundC` fails
   asymptotic sharpness at $\alpha = 0, p = 2, r = 0$ and violates the printed inequality `(1.5)`
   at $\alpha = -999/1000, p = 30/29, z = 0$.
5. **Sign error for $\alpha \in (-1, 0)$ in the gradient estimate** (Theorem 1.2, `L350–359`):
   the pointwise inequality on `L350` fails at $\alpha = -1/2, q = 2, r = 1/2, \eta = b = 0$,
   and the printed constant `paperGradBoundC (-1/2) (4/3) (1/2)` is strictly negative, refuting
   the printed inequality `(1.5)` for $f^\ast \equiv 1$.
6. **Modulus instead of gradient in the $2$- and $4$-harmonic $L^\infty$ bounds** (Section 3
   Theorem, `L389–393`): replacing $|Df(z)|$ by $|f(z)|$ yields strictly non-sharp inequalities
   at $z = 0$ for every nonzero $f^\ast \in L^\infty(\mathbb{T})$.

## Main declarations

* `Papers.arxiv_2402_16062.erratum_one_linfty_strict_zero`,
  `Papers.arxiv_2402_16062.erratum_one_linfty_strict_alpha_zero`,
  `Papers.arxiv_2402_16062.erratum_one_prima_strict_refuted`.
* `Papers.arxiv_2402_16062.erratum_marte_neg_m_general`,
  `Papers.arxiv_2402_16062.erratum_marte_neg_m`,
  `Papers.arxiv_2402_16062.erratum_marte_neg_quarter`.
* `Papers.arxiv_2402_16062.erratum_bele_neg_quarter_boundary`,
  `Papers.arxiv_2402_16062.erratum_bele_neg_quarter_interior`,
  `Papers.arxiv_2402_16062.erratum_bele_divergent_neg_half`.
* `Papers.arxiv_2402_16062.paperGradP`, `Papers.arxiv_2402_16062.paperGradQ`,
  `Papers.arxiv_2402_16062.paperGradU`, `Papers.arxiv_2402_16062.paperGradV`,
  `Papers.arxiv_2402_16062.paperGradBoundC`,
  `Papers.arxiv_2402_16062.erratum_due_missing_rpow_asymptotic_sharpness`,
  `Papers.arxiv_2402_16062.erratum_due_missing_rpow_bound_fails`.
* `Papers.arxiv_2402_16062.erratum_due_neg_alpha_pointwise`,
  `Papers.arxiv_2402_16062.erratum_due_neg_alpha_negative_bound`,
  `Papers.arxiv_2402_16062.erratum_due_neg_alpha_bound_fails`.
* `Papers.arxiv_2402_16062.erratum_sec3_four_modulus_not_sharp`,
  `Papers.arxiv_2402_16062.erratum_sec3_two_modulus_not_sharp`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Theorem 1.1 (`\label{one}`, `L222`, `L275`): Section 1 of this module.
  - Lemma 2.1 (`\label{marte}`, `L294–323`): Section 2 of this module.
  - Lemma 2.2 (`\label{bele}`, `L326–346`): Section 3 of this module.
  - Theorem 1.2 (`\label{due}`, `L350–359`): Sections 4 and 5.
  - Section 3 Theorem (`L389–393`): Section 6 of this module.

## Formalization Notes

Every theorem in this module is a compiling counterexample to a printed claim in
`main.tex` (`arXiv:2402.16062`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Strict Pointwise Inequalities Fail -/

section StrictPointwiseRefutations

/-- The strict $L^\infty$ inequality $|P_\alpha[f^\ast](z)| < \|f^\ast\|_\infty$ fails for the
zero boundary function $f^\ast \equiv 0$, where both sides vanish. -/
theorem erratum_one_linfty_strict_zero (α : ℝ) (z : ℂ) :
    ¬ (‖alphaPoissonIntegral α (0 : ℂ → ℂ) z‖ < circleLpNorm ⊤ (0 : ℂ → ℂ)) := by
  simp

/-- The strict $L^\infty$ inequality $|P_0[f^\ast](z)| < \|f^\ast\|_\infty$ fails at
$\alpha = 0$ for $f^\ast \equiv 1$ at every $z \in \mathbb{D}$, where both sides equal $1$. -/
theorem erratum_one_linfty_strict_alpha_zero {z : ℂ} (hz : z ∈ openUnitDisk) :
    ¬ (‖alphaPoissonIntegral 0 (fun _ : ℂ ↦ (1 : ℂ)) z‖ <
      circleLpNorm ⊤ (fun _ : ℂ ↦ (1 : ℂ))) := by
  have hB : pointBoundB 0 1 ‖z‖ = 1 := by
    rw [pointBoundB_one_right, alphaPoissonNormConst_zero, one_mul]
    simp only [zero_div, Real.rpow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ (by positivity)
  rw [alphaPoissonIntegral_const_one (by norm_num : (-1 : ℝ) < 0) hz, hB,
    circleLpNorm_const ENNReal.top_ne_zero 1]
  simp

/-- The strict finite-$p$ pointwise inequality fails at $z = 0$, $p = q = 2$, and
$f^\ast \equiv 1$ for every $\alpha > -1$, since both sides equal $c_\alpha$. -/
theorem erratum_one_prima_strict_refuted {α : ℝ} (hα : -1 < α) :
    ¬ (‖alphaPoissonIntegral α (fun _ : ℂ ↦ (1 : ℂ)) 0‖ <
      pointBoundB α 2 0 / (1 - ‖(0 : ℂ)‖ ^ 2) ^ ((1 : ℝ) / 2) *
        circleLpNorm (ENNReal.ofReal 2) (fun _ : ℂ ↦ (1 : ℂ))) := by
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by simp [mem_openUnitDisk_iff]
  have hconst_ne : ENNReal.ofReal (2 : ℝ) ≠ 0 := by simp
  rw [alphaPoissonIntegral_const_one hα hz0, norm_zero, pointBoundB_zero, pointBoundB_zero,
    circleLpNorm_const hconst_ne 1, Complex.norm_real,
    Real.norm_of_nonneg (alphaPoissonNormConst_pos hα).le]
  simp

end StrictPointwiseRefutations

/-! ### 2. Angular Extremal Sign Reversal for Negative Exponents -/

section AngularExtremalRefutations

private lemma poisson_sin_sub_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.sin x := by
  nlinarith [Real.sin_le_one x]

private lemma poisson_sin_add_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.sin x := by
  nlinarith [Real.neg_one_le_sin x]

private lemma abs_sin_sub_le_abs_sin_add_of_Icc {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (π / 2)) (hy : y ∈ Icc (0 : ℝ) (π / 2)) :
    |Real.sin (y - x)| ≤ |Real.sin (y + x)| := by
  have hpi := Real.pi_pos
  have hdiff : Real.sin (y + x) ^ 2 - Real.sin (y - x) ^ 2 =
      4 * Real.sin y * Real.cos y * Real.sin x * Real.cos x := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
  have hcy : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2⟩
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  exact sq_le_sq.mp (by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hsy hcy) hsx) hcx])

private lemma abs_sin_sub_lt_abs_sin_add_of_Ioo {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (π / 2)) (hy : y ∈ Ioo (0 : ℝ) (π / 2)) :
    |Real.sin (y - x)| < |Real.sin (y + x)| := by
  have hpi := Real.pi_pos
  have hdiff : Real.sin (y + x) ^ 2 - Real.sin (y - x) ^ 2 =
      4 * Real.sin y * Real.cos y * Real.sin x * Real.cos x := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], hy.2⟩
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hprod : 0 < 4 * Real.sin y * Real.cos y * Real.sin x * Real.cos x := by positivity
  exact sq_lt_sq.mp (by linarith)

/-- For every $q > 0$, $m < 0$, and $r \in (0, 1)$, `weightedCosIntegral` is strictly smaller at
$\pi / 2$ than at $0$, because its folded derivative is strictly negative on $(0, \pi / 2)$. -/
theorem erratum_marte_neg_m_general {q m r : ℝ} (hq : 0 < q) (hm : m < 0)
    (hr0 : 0 < r) (hr1 : r < 1) :
    weightedCosIntegral q m r (π / 2) < weightedCosIntegral q m r 0 := by
  have hpi := Real.pi_pos
  have hanti : StrictAntiOn (weightedCosIntegral q m r) (Icc 0 (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (π / 2)) ?_ ?_
    · exact Continuous.continuousOn (Differentiable.continuous fun y ↦
        (hasDerivAt_weightedCosIntegral m hq.le hr0.le hr1 y).differentiableAt)
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_weightedCosIntegral m hq.le hr0.le hr1 y).deriv]
      refine mul_neg_of_neg_of_pos (by nlinarith) ?_
      let g : ℝ → ℝ := fun x ↦
        (|Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q) *
          ((1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
            (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1)) * Real.cos x
      have hg_cont : Continuous g := by
        have h1 : Continuous fun x : ℝ ↦ |Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q :=
          ((continuous_abs.comp (Real.continuous_sin.comp
              (continuous_const.add continuous_id))).rpow_const fun _ ↦ Or.inr hq.le).sub
            ((continuous_abs.comp (Real.continuous_sin.comp
              (continuous_const.sub continuous_id))).rpow_const fun _ ↦ Or.inr hq.le)
        have h2 : Continuous fun x : ℝ ↦
            (1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
              (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1) :=
          ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).rpow_const
              fun x ↦ Or.inl (poisson_sin_sub_pos hr0.le hr1 x).ne').sub
            ((continuous_const.add (continuous_const.mul Real.continuous_sin)).rpow_const
              fun x ↦ Or.inl (poisson_sin_add_pos hr0.le hr1 x).ne')
        exact (h1.mul h2).mul Real.continuous_cos
      have hg_nonneg : ∀ x ∈ Ioc (0 : ℝ) (π / 2), 0 ≤ g x := by
        intro x hx
        have hx' : x ∈ Icc (0 : ℝ) (π / 2) := Ioc_subset_Icc_self hx
        have hsin_x : 0 ≤ Real.sin x :=
          Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [hx'.2])
        have hcos_x : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1], hx'.2⟩
        have hA : 0 ≤ |Real.sin (y + x)| ^ q - |Real.sin (y - x)| ^ q :=
          sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _)
            (abs_sin_sub_le_abs_sin_add_of_Icc hx' ⟨hy.1.le, hy.2.le⟩) hq.le)
        have hB : 0 ≤ (1 + r ^ 2 - 2 * r * Real.sin x) ^ (m - 1) -
            (1 + r ^ 2 + 2 * r * Real.sin x) ^ (m - 1) :=
          sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
            (poisson_sin_sub_pos hr0.le hr1 x) (by nlinarith) (by linarith))
        exact mul_nonneg (mul_nonneg hA hB) hcos_x
      have hg_pos : 0 < g (π / 4) := by
        have hpi4 : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by positivity, by linarith⟩
        have hsin_p : 0 < Real.sin (π / 4) :=
          Real.sin_pos_of_pos_of_lt_pi hpi4.1 (by linarith [hpi4.2])
        have hcos_p : 0 < Real.cos (π / 4) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hpi4.1], hpi4.2⟩
        have hA : 0 < |Real.sin (y + π / 4)| ^ q - |Real.sin (y - π / 4)| ^ q :=
          sub_pos.mpr (Real.rpow_lt_rpow (abs_nonneg _)
            (abs_sin_sub_lt_abs_sin_add_of_Ioo hpi4 hy) hq)
        have hB : 0 < (1 + r ^ 2 - 2 * r * Real.sin (π / 4)) ^ (m - 1) -
            (1 + r ^ 2 + 2 * r * Real.sin (π / 4)) ^ (m - 1) := by
          have ha := poisson_sin_sub_pos hr0.le hr1 (π / 4)
          have hb := poisson_sin_add_pos hr0.le hr1 (π / 4)
          have hpow : (1 + r ^ 2 - 2 * r * Real.sin (π / 4)) ^ (1 - m) <
              (1 + r ^ 2 + 2 * r * Real.sin (π / 4)) ^ (1 - m) :=
            Real.rpow_lt_rpow ha.le (by nlinarith) (by linarith)
          have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos ha _) hpow
          have heq1 : (1 + r ^ 2 - 2 * r * Real.sin (π / 4)) ^ (m - 1) =
              ((1 + r ^ 2 - 2 * r * Real.sin (π / 4)) ^ (1 - m))⁻¹ := by
            rw [show m - 1 = -(1 - m) by ring, Real.rpow_neg ha.le]
          have heq2 : (1 + r ^ 2 + 2 * r * Real.sin (π / 4)) ^ (m - 1) =
              ((1 + r ^ 2 + 2 * r * Real.sin (π / 4)) ^ (1 - m))⁻¹ := by
            rw [show m - 1 = -(1 - m) by ring, Real.rpow_neg hb.le]
          linarith
        exact mul_pos (mul_pos hA hB) hcos_p
      exact intervalIntegral.integral_pos (by positivity) hg_cont.continuousOn hg_nonneg
        ⟨π / 4, ⟨by positivity, by linarith⟩, hg_pos⟩
  exact hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)

/-- Explicit counterexample at $q = 2$, $m = -1$, $r = 1/2$ showing that $H(\pi / 2) < H(0)$. -/
theorem erratum_marte_neg_m :
    weightedCosIntegral 2 (-1) (1 / 2) (π / 2) < weightedCosIntegral 2 (-1) (1 / 2) 0 :=
  erratum_marte_neg_m_general (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit counterexample at $q = 2$, $m = -1/4 \in (-1/2, 0)$, $r = 1/2$ showing that
$H(\pi / 2) < H(0)$. -/
theorem erratum_marte_neg_quarter :
    weightedCosIntegral 2 (-1 / 4) (1 / 2) (π / 2) <
      weightedCosIntegral 2 (-1 / 4) (1 / 2) 0 :=
  erratum_marte_neg_m_general (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AngularExtremalRefutations

/-! ### 3. Radial-Angular Extremal Sign Reversal and Boundary Divergence -/

section RadialAngularRefutations

private lemma two_add_two_cos_rpow_neg_quarter {b : ℝ} (hb : b ∈ Icc (-π) π) :
    (2 + 2 * Real.cos b) ^ (-1 / 4 : ℝ) =
      (4 : ℝ) ^ (-1 / 4 : ℝ) * (Real.cos (b / 2)) ^ (-1 / 2 : ℝ) := by
  have hhalf : 2 + 2 * Real.cos b = 4 * Real.cos (b / 2) ^ 2 := by
    have hc := Real.cos_two_mul (b / 2)
    rw [show 2 * (b / 2) = b by ring] at hc
    linarith
  have hcos_nn : 0 ≤ Real.cos (b / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [hhalf, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _),
    ← Real.rpow_two, ← Real.rpow_mul hcos_nn]
  norm_num

private lemma intervalIntegrable_two_add_two_cos_neg_quarter :
    IntervalIntegrable (fun b : ℝ ↦ (2 + 2 * Real.cos b) ^ (-1 / 4 : ℝ)) volume (-π) π := by
  have hpi := Real.pi_pos
  have hcos : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (-1 / 2 : ℝ)) volume
      (-π / 2) (π / 2) :=
    Real.intervalIntegrable_cos_rpow (by norm_num : (-1 : ℝ) < -1 / 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hcomp := hcos.comp_mul_left (c := (1 / 2 : ℝ))
  rw [show (-π / 2) / (1 / 2 : ℝ) = -π by ring, show (π / 2) / (1 / 2 : ℝ) = π by ring] at hcomp
  have hscaled : IntervalIntegrable
      (fun b : ℝ ↦ (4 : ℝ) ^ (-1 / 4 : ℝ) * (Real.cos (b / 2)) ^ (-1 / 2 : ℝ)) volume (-π) π := by
    simpa [div_eq_mul_inv, mul_comm] using hcomp.const_mul ((4 : ℝ) ^ (-1 / 4 : ℝ))
  refine hscaled.congr fun b hb' ↦ ?_
  rw [uIoc_of_le (by linarith)] at hb'
  exact (two_add_two_cos_rpow_neg_quarter ⟨hb'.1.le, hb'.2⟩).symm

/-- At $k = 2$, $m = -1/4 \in (-1/2, 0)$, and $r = 1$, exact Beta-function evaluation gives
$B(1, 0) - B(1, \pi/2) = \frac{10}{21} 4^{-1/4} B(1/4, 1/2) > 0$, so
$B(1, \pi/2) < B(1, 0)$. -/
theorem erratum_bele_neg_quarter_boundary :
    weightedCosIntegralB 2 (-1 / 4) 1 (π / 2) < weightedCosIntegralB 2 (-1 / 4) 1 0 := by
  have hpi := Real.pi_pos
  have hbase := intervalIntegrable_two_add_two_cos_neg_quarter
  have hbase1 : IntervalIntegrable
      (fun b : ℝ ↦ (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^ (-1 / 4 : ℝ)) volume (-π) π := by
    refine hbase.congr fun b _ ↦ ?_
    congr 1; ring
  have hf0 : IntervalIntegrable
      (fun b : ℝ ↦ |Real.cos (b - 0)| ^ (2 : ℝ) * (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^
        (-1 / 4 : ℝ)) volume (-π) π :=
    hbase1.continuousOn_mul (((continuous_abs.comp (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousOn)
  have hf1 : IntervalIntegrable
      (fun b : ℝ ↦ |Real.cos (b - π / 2)| ^ (2 : ℝ) * (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^
        (-1 / 4 : ℝ)) volume (-π) π :=
    hbase1.continuousOn_mul (((continuous_abs.comp (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousOn)
  suffices hdiff : 0 < weightedCosIntegralB 2 (-1 / 4) 1 0 -
      weightedCosIntegralB 2 (-1 / 4) 1 (π / 2) by linarith
  rw [weightedCosIntegralB_def, weightedCosIntegralB_def, ← intervalIntegral.integral_sub hf0 hf1]
  have hstep1 :
      ∫ b in (-π)..π,
        (|Real.cos (b - 0)| ^ (2 : ℝ) * (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^ (-1 / 4 : ℝ) -
          |Real.cos (b - π / 2)| ^ (2 : ℝ) *
            (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^ (-1 / 4 : ℝ)) =
      (4 : ℝ) ^ (-1 / 4 : ℝ) *
        ∫ b in (-π)..π, Real.cos (2 * b) * (Real.cos (b / 2)) ^ (-1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun b hb ↦ ?_
    rw [uIcc_of_le (by linarith)] at hb
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b = 2 + 2 * Real.cos b by ring,
      two_add_two_cos_rpow_neg_quarter hb, sub_zero, Real.cos_sub_pi_div_two,
      Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, Real.cos_two_mul']
    ring
  rw [hstep1]
  have hstep2 :
      ∫ b in (-π)..π, Real.cos (2 * b) * (Real.cos (b / 2)) ^ (-1 / 2 : ℝ) =
        4 * ∫ u in (0 : ℝ)..(π / 2), Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun b : ℝ ↦ Real.cos (2 * b) * (Real.cos (b / 2)) ^ (-1 / 2 : ℝ))
      (a := -π / 2) (b := π / 2) (by norm_num : (2 : ℝ) ≠ 0)
    rw [show (2 : ℝ) * (-π / 2) = -π by ring, show (2 : ℝ) * (π / 2) = π by ring,
      smul_eq_mul] at hsub
    have hcongr : ∫ u in (-π / 2)..(π / 2),
        Real.cos (2 * (2 * u)) * (Real.cos (2 * u / 2)) ^ (-1 / 2 : ℝ) =
        ∫ u in (-π / 2)..(π / 2), Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [show 2 * (2 * u) = 4 * u by ring, show 2 * u / 2 = u by ring]
    rw [hcongr] at hsub
    have hcos_pos : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (-1 / 2 : ℝ))
        volume 0 (π / 2) :=
      Real.intervalIntegrable_cos_rpow (by norm_num) ⟨by linarith, by positivity⟩
        ⟨by linarith, le_rfl⟩
    have hcos_neg : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (-1 / 2 : ℝ))
        volume (-π / 2) 0 :=
      Real.intervalIntegrable_cos_rpow (by norm_num) ⟨by linarith, by linarith⟩
        ⟨by linarith, by positivity⟩
    have hi_pos : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ)) volume 0 (π / 2) :=
      hcos_pos.continuousOn_mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn
    have hi_neg : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ)) volume (-π / 2) 0 :=
      hcos_neg.continuousOn_mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn
    have heven : ∫ u in (-π / 2)..0, Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) =
        ∫ u in (0 : ℝ)..(π / 2), Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) := by
      have hc := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ)) (a := (0 : ℝ)) (b := π / 2)
      simp only [neg_zero, mul_neg, Real.cos_neg] at hc
      rw [show -π / 2 = -(π / 2) by ring, ← hc]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos
    linarith
  rw [hstep2]
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  have hi7 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (7 / 2 : ℝ)) volume 0 (π / 2) :=
    Real.intervalIntegrable_cos_rpow (by norm_num) ⟨by linarith, hpi2⟩ ⟨by linarith, le_rfl⟩
  have hi3 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (3 / 2 : ℝ)) volume 0 (π / 2) :=
    Real.intervalIntegrable_cos_rpow (by norm_num) ⟨by linarith, hpi2⟩ ⟨by linarith, le_rfl⟩
  have hi0 : IntervalIntegrable (fun u : ℝ ↦ (Real.cos u) ^ (-1 / 2 : ℝ)) volume 0 (π / 2) :=
    Real.intervalIntegrable_cos_rpow (by norm_num) ⟨by linarith, hpi2⟩ ⟨by linarith, le_rfl⟩
  have hdecomp :
      ∫ u in (0 : ℝ)..(π / 2), Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) =
        8 * (∫ u in (0 : ℝ)..(π / 2), (Real.cos u) ^ (7 / 2 : ℝ)) -
          8 * (∫ u in (0 : ℝ)..(π / 2), (Real.cos u) ^ (3 / 2 : ℝ)) +
          ∫ u in (0 : ℝ)..(π / 2), (Real.cos u) ^ (-1 / 2 : ℝ) := by
    have hcongr :
        ∫ u in (0 : ℝ)..(π / 2), Real.cos (4 * u) * (Real.cos u) ^ (-1 / 2 : ℝ) =
          ∫ u in (0 : ℝ)..(π / 2),
            (8 * (Real.cos u) ^ (7 / 2 : ℝ) - 8 * (Real.cos u) ^ (3 / 2 : ℝ) +
              (Real.cos u) ^ (-1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hpi2] at hu
      have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
      have hcos4 : Real.cos (4 * u) = 8 * Real.cos u ^ 4 - 8 * Real.cos u ^ 2 + 1 := by
        have h1 : Real.cos (4 * u) = 2 * Real.cos (2 * u) ^ 2 - 1 := by
          rw [show 4 * u = 2 * (2 * u) by ring, Real.cos_two_mul]
        rw [h1, Real.cos_two_mul u]; ring
      rw [hcos4]
      rcases hcos_nn.eq_or_lt with hzero | hpos
      · rw [← hzero]; norm_num
      · have h7 : Real.cos u ^ (4 : ℕ) * Real.cos u ^ (-1 / 2 : ℝ) =
            Real.cos u ^ (7 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
        have h3 : Real.cos u ^ (2 : ℕ) * Real.cos u ^ (-1 / 2 : ℝ) =
            Real.cos u ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
        linear_combination 8 * h7 - 8 * h3
    rw [hcongr, intervalIntegral.integral_add ((hi7.const_mul 8).sub (hi3.const_mul 8)) hi0,
      intervalIntegral.integral_sub (hi7.const_mul 8) (hi3.const_mul 8),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hdecomp,
    Real.integral_cos_rpow_zero_pi_div_two (by norm_num : (-1 : ℝ) < 7 / 2),
    Real.integral_cos_rpow_zero_pi_div_two (by norm_num : (-1 : ℝ) < 3 / 2),
    Real.integral_cos_rpow_zero_pi_div_two (by norm_num : (-1 : ℝ) < -1 / 2)]
  have hG34 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hbeta3 : ProbabilityTheory.beta ((3 / 2 + 1) / 2) (1 / 2) =
      (1 / 3 : ℝ) * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2) := by
    simp only [ProbabilityTheory.beta]
    rw [show (3 / 2 + 1 : ℝ) / 2 + 1 / 2 = (3 / 4 : ℝ) + 1 by norm_num,
      show (3 / 2 + 1 : ℝ) / 2 = (1 / 4 : ℝ) + 1 by norm_num,
      show (-1 / 2 + 1 : ℝ) / 2 + 1 / 2 = 3 / 4 by norm_num,
      show (-1 / 2 + 1 : ℝ) / 2 = 1 / 4 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]
    field_simp [hG34]
  have hbeta7 : ProbabilityTheory.beta ((7 / 2 + 1) / 2) (1 / 2) =
      (5 / 21 : ℝ) * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2) := by
    simp only [ProbabilityTheory.beta]
    rw [show (7 / 2 + 1 : ℝ) / 2 + 1 / 2 = (7 / 4 : ℝ) + 1 by norm_num,
      show (7 / 2 + 1 : ℝ) / 2 = (5 / 4 : ℝ) + 1 by norm_num,
      show (-1 / 2 + 1 : ℝ) / 2 + 1 / 2 = 3 / 4 by norm_num,
      show (-1 / 2 + 1 : ℝ) / 2 = 1 / 4 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      show (7 / 4 : ℝ) = (3 / 4 : ℝ) + 1 by norm_num,
      show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]
    field_simp [hG34]; ring
  rw [hbeta7, hbeta3]
  have hbeta0_pos : 0 < ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2) := by
    rw [ProbabilityTheory.beta]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  have h4pos : 0 < (4 : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hcomb :
      8 * (1 / 2 * ((5 / 21 : ℝ) * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2))) -
        8 * (1 / 2 * ((1 / 3 : ℝ) * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2))) +
        1 / 2 * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2) =
      (5 / 42 : ℝ) * ProbabilityTheory.beta ((-1 / 2 + 1) / 2) (1 / 2) := by ring
  rw [hcomb]
  positivity

/-- By continuity of `weightedCosIntegral` as $r \to 1^-$, the strict boundary reversal
$B(1, \pi/2) < B(1, 0)$ persists at interior radii $r \in (0, 1)$, directly refuting
$B(r, x) \le B(1, \pi/2)$ for $k = 2$ and $m = -1/4$. -/
theorem erratum_bele_neg_quarter_interior :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      weightedCosIntegralB 2 (-1 / 4) 1 (π / 2) < weightedCosIntegralB 2 (-1 / 4) r 0 := by
  have hlim : Tendsto (fun r : ℝ ↦ weightedCosIntegral 2 (-1 / 4) r 0) (𝓝[<] 1)
      (𝓝 (weightedCosIntegral 2 (-1 / 4) 1 0)) :=
    tendsto_weightedCosIntegral_one (by norm_num) (by norm_num) 0
  have hstrict : weightedCosIntegral 2 (-1 / 4) 1 (π / 2) <
      weightedCosIntegral 2 (-1 / 4) 1 0 := by
    simpa only [weightedCosIntegralB_eq_weightedCosIntegral] using
      erratum_bele_neg_quarter_boundary
  have hev := hlim.eventually (Ioi_mem_nhds hstrict)
  have hmem : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr_mem, hr_lt⟩ := (hmem.and hev).exists
  exact ⟨r, hr_mem, by simpa only [weightedCosIntegralB_eq_weightedCosIntegral] using hr_lt⟩

/-- At $m = -1/2$ and $k = 0$, the boundary integrand $(2 + 2 \cos b)^{-1/2}$ is not integrable
on $[-\pi, \pi]$, because $(2 + 2 \cos(\pi - t))^{-1/2} \ge t^{-1}$ on $(0, \pi]$. -/
theorem erratum_bele_divergent_neg_half :
    ¬ IntervalIntegrable (fun b : ℝ ↦ (2 + 2 * Real.cos b) ^ (-1 / 2 : ℝ)) volume (-π) π := by
  intro hint
  have hpi := Real.pi_pos
  have h0pi : IntervalIntegrable (fun b : ℝ ↦ (2 + 2 * Real.cos b) ^ (-1 / 2 : ℝ))
      volume 0 π := by
    refine hint.mono_set ?_
    rw [uIcc_of_le hpi.le, uIcc_of_le (by linarith)]
    intro b hb
    exact ⟨by linarith [hb.1], hb.2⟩
  have hsub : IntervalIntegrable (fun t : ℝ ↦ (2 + 2 * Real.cos (π - t)) ^ (-1 / 2 : ℝ))
      volume 0 π := by
    have hc := h0pi.comp_sub_left π
    simpa [sub_zero, sub_self] using hc.symm
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le] at hsub ⊢
    refine hsub.mono' measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
    have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
    have htrig : 2 + 2 * Real.cos (π - t) = 4 * Real.sin (t / 2) ^ 2 := by
      rw [Real.cos_pi_sub]
      have hc := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hpos_base : 0 < 2 + 2 * Real.cos (π - t) := by rw [htrig]; positivity
    have hpow : (t ^ 2) ^ (-1 / 2 : ℝ) ≤ (2 + 2 * Real.cos (π - t)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hpos_base (by rw [htrig]; nlinarith) (by norm_num)
    have ht_inv : (t ^ 2) ^ (-1 / 2 : ℝ) = t⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht_pos.le,
        show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), ← ht_inv]
    exact hpow
  have hnot : ¬ IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 π := by
    rw [intervalIntegrable_inv_iff]
    rintro (heq | hmem)
    · exact Real.pi_ne_zero heq.symm
    · exact hmem (by rw [uIcc_of_le hpi.le]; exact ⟨le_rfl, hpi.le⟩)
  exact hnot hinv_int

end RadialAngularRefutations

/-! ### 4. Printed Gradient Bound: Missing $1/q$ Exponent -/

section PrintedGradientBound

/-- Literal printed factor $P(\alpha, r) = q (2(1 + \alpha))^{q - 1} \alpha r$. -/
def paperGradP (α q r : ℝ) : ℝ :=
  q * (2 * (1 + α)) ^ (q - 1) * α * r

/-- Definitional expansion of `paperGradP`. -/
theorem paperGradP_def (α q r : ℝ) :
    paperGradP α q r = q * (2 * (1 + α)) ^ (q - 1) * α * r := by rfl

/-- Literal printed factor $Q(\alpha) = (2 + \alpha)^q$. -/
def paperGradQ (α q : ℝ) : ℝ :=
  (2 + α) ^ q

/-- Definitional expansion of `paperGradQ`. -/
theorem paperGradQ_def (α q : ℝ) :
    paperGradQ α q = (2 + α) ^ q := by rfl

/-- Literal printed factor $U_p = 2^{-1 + (2 + \alpha) q} \sqrt{\pi}
\Gamma(-1/2 + q + \alpha q / 2) / \Gamma(q + \alpha q / 2)$. -/
def paperGradU (α q : ℝ) : ℝ :=
  2 ^ (-1 + (2 + α) * q) * Real.sqrt π * Real.Gamma (-1 / 2 + q + α * q / 2) /
    Real.Gamma (q + α * q / 2)

/-- Definitional expansion of `paperGradU`. -/
theorem paperGradU_def (α q : ℝ) :
    paperGradU α q =
      2 ^ (-1 + (2 + α) * q) * Real.sqrt π * Real.Gamma (-1 / 2 + q + α * q / 2) /
        Real.Gamma (q + α * q / 2) := by rfl

/-- Literal printed angular extremal factor $V_{p, \alpha}(r)$ using the printed case split
at $m = q + \alpha q / 2 - 1 \le 1$ versus $m > 1$. -/
def paperGradV (α q r : ℝ) : ℝ :=
  let m := q + α * q / 2 - 1
  if m ≤ 1 then weightedCosIntegral q m r (π / 2) else weightedCosIntegral q m r 0

/-- Definitional expansion of `paperGradV`. -/
theorem paperGradV_def (α q r : ℝ) :
    paperGradV α q r =
      let m := q + α * q / 2 - 1
      if m ≤ 1 then weightedCosIntegral q m r (π / 2) else weightedCosIntegral q m r 0 := by rfl

/-- Literal printed radial gradient bound $C_{p, \alpha}(r)$, missing the outer $1/q$ power on
the parenthesized integral sum. -/
def paperGradBoundC (α p r : ℝ) : ℝ :=
  let q := p / (p - 1)
  alphaPoissonNormConst α / (2 * π) ^ (1 - 1 / p) *
    (paperGradP α q r * paperGradU α q + paperGradQ α q * paperGradV α q r)

/-- Definitional expansion of `paperGradBoundC`. -/
theorem paperGradBoundC_def (α p r : ℝ) :
    paperGradBoundC α p r =
      let q := p / (p - 1)
      alphaPoissonNormConst α / (2 * π) ^ (1 - 1 / p) *
        (paperGradP α q r * paperGradU α q + paperGradQ α q * paperGradV α q r) := by rfl

private def wallisRatio : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * wallisRatio n

private lemma gamma_half_add_div_gamma_add_one (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) / (Real.sqrt π * Real.Gamma ((n : ℝ) + 1)) = wallisRatio n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, mul_one, Real.Gamma_one_half_eq,
      wallisRatio]
    exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'
  | succ n ih =>
    have hsqrt_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hGn_ne : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h1 : ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
    rw [h1, h2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      wallisRatio, ← ih]
    field_simp [hsqrt_ne, hGn_ne]

private lemma integral_cos_even_pow (k : ℕ) :
    ∫ s in (0 : ℝ)..(2 * π), Real.cos s ^ (2 * k) = 2 * π * wallisRatio k := by
  rw [integral_cos_pow_zero_two_pi (2 * k), (even_two_mul k).neg_one_pow]
  have h1 : (1 + ((2 * k : ℕ) : ℝ)) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have h2 : (2 + ((2 * k : ℕ) : ℝ)) / 2 = (k : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, ← gamma_half_add_div_gamma_add_one k]
  have hsqrt_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_ne : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hsqrt_ne, hG_ne]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private lemma integral_abs_cos_30_eq :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| ^ (30 : ℝ) = 9694845 / 67108864 := by
  rw [integral_abs_cos_rpow_zero_two_pi (by norm_num : (-1 : ℝ) < 30)]
  rw [show (1 + (30 : ℝ)) / 2 = ((15 : ℕ) : ℝ) + 1 / 2 by norm_num,
    show (2 + (30 : ℝ)) / 2 = ((15 : ℕ) : ℝ) + 1 by norm_num,
    gamma_half_add_div_gamma_add_one 15]
  norm_num [wallisRatio]

private lemma unitCircleParam_re (t : ℝ) : (unitCircleParam t).re = Real.cos t := by
  rw [unitCircleParam_def, mul_comm]
  exact Complex.exp_ofReal_mul_I_re t

private lemma memLp_of_continuousOn_unitCircleSet {g : ℂ → ℂ}
    (hg : ContinuousOn g unitCircleSet) (p : ℝ≥0∞) :
    MemLp g p unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hmeas : AEStronglyMeasurable g unitCircleMeasure := by
    rw [aestronglyMeasurable_unitCircleMeasure_iff]
    exact (hg.comp_continuous continuous_unitCircleParam
      unitCircleParam_mem_unitCircleSet).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hg
  exact (memLp_top_of_bound hmeas C
    (ae_mem_unitCircleSet.mono fun ζ hζ ↦ hC ζ hζ)).mono_exponent le_top

/-- At $\alpha = 0$, $p = 2$, and $r = 0$, the literal printed gradient bound evaluates to
$2\sqrt{2\pi}$, whereas the sharp harmonic origin constant is $\sqrt{2}$. -/
theorem erratum_due_missing_rpow_asymptotic_sharpness :
    paperGradBoundC 0 2 0 = 2 * Real.sqrt (2 * π) ∧ 2 * Real.sqrt (2 * π) ≠ Real.sqrt 2 := by
  have hV : weightedCosIntegral 2 1 0 (π / 2) = π := by
    rw [weightedCosIntegral_def]
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * π),
          |Real.cos x| ^ (2 : ℝ) * (1 + (0 : ℝ) ^ 2 + 2 * 0 * Real.cos (x - π / 2)) ^ (1 : ℝ) =
          ∫ x in (0 : ℝ)..(2 * π), Real.cos x ^ (2 * 1) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [Real.rpow_two, sq_abs]; norm_num
    rw [hcongr, integral_cos_even_pow 1]
    norm_num [wallisRatio]
    ring
  have heval : paperGradBoundC 0 2 0 = 2 * Real.sqrt (2 * π) := by
    rw [paperGradBoundC_def]
    dsimp only
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, paperGradP_def, paperGradQ_def, paperGradV_def]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (2 : ℝ) + 0 * 2 / 2 - 1 ≤ 1) h,
      show (2 : ℝ) + 0 * 2 / 2 - 1 = 1 by norm_num, hV, alphaPoissonNormConst_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc (1 : ℝ) / Real.sqrt (2 * π) *
          (2 * (2 * (1 + 0)) ^ ((2 : ℝ) - 1) * 0 * 0 * paperGradU 0 2 + (2 + 0) ^ (2 : ℝ) * π)
        = (4 * π) / Real.sqrt (2 * π) := by rw [Real.rpow_two]; ring
      _ = 2 * (Real.sqrt (2 * π) * Real.sqrt (2 * π)) / Real.sqrt (2 * π) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
      _ = 2 * Real.sqrt (2 * π) := by field_simp [hne]
  refine ⟨heval, fun heq ↦ ?_⟩
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  linarith [Real.pi_gt_three]

/-- At $\alpha = -999/1000$, $p = 30/29$ ($q = 30$), and $z = 0$, the literal printed gradient
bound (missing the outer $1/q$ power) is strictly smaller than $\|Df(0)\|$ for the normalized
boundary function $f^\ast(\zeta) = c\,\mathrm{Re}(\zeta)\,|\mathrm{Re}(\zeta)|^{28}$ in
$L^{30/29}(\mathbb{T})$. -/
theorem erratum_due_missing_rpow_bound_fails :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal (30 / 29 : ℝ)) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal (30 / 29 : ℝ)) f = 1 ∧
      paperGradBoundC (-999 / 1000) (30 / 29) 0 /
        (1 - ‖(0 : ℂ)‖ ^ 2) ^ (1 + 1 / (30 / 29 : ℝ)) *
          circleLpNorm (ENNReal.ofReal (30 / 29 : ℝ)) f <
        ‖fderiv ℝ (alphaPoissonIntegral (-999 / 1000) f) 0‖ := by
  set α : ℝ := -999 / 1000
  set p : ℝ := 30 / 29
  set I30 : ℝ := 9694845 / 67108864
  have hI30_pos : 0 < I30 := by positivity
  set c : ℝ := I30 ^ (-(29 / 30 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hI30_pos _
  let f : ℂ → ℂ := fun ζ ↦ ((c * (ζ.re * |ζ.re| ^ (28 : ℕ)) : ℝ) : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_re.mul
      ((continuous_abs.comp Complex.continuous_re).pow 28)))
  have hf_mem : MemLp f (ENNReal.ofReal p) unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet hf_cont.continuousOn _
  have hf_int : Integrable f unitCircleMeasure :=
    memLp_one_iff_integrable.mp (memLp_of_continuousOn_unitCircleSet hf_cont.continuousOn 1)
  have hnorm_f : ∀ t : ℝ, ‖f (unitCircleParam t)‖ ^ p = c ^ p * |Real.cos t| ^ (30 : ℝ) := by
    intro t
    have hnorm : ‖f (unitCircleParam t)‖ = c * |Real.cos t| ^ (29 : ℕ) := by
      simp only [f, unitCircleParam_re, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hc_pos, abs_pow, abs_abs]
      ring
    rw [hnorm, Real.mul_rpow hc_pos.le (pow_nonneg (abs_nonneg _) 29),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      show ((29 : ℕ) : ℝ) * p = 30 by dsimp only [p]; norm_num]
  have hf_lp : circleLpNorm (ENNReal.ofReal p) f = 1 := by
    rw [circleLpNorm_eq_intervalIntegral (by positivity : (0 : ℝ) < p) hf_mem]
    simp_rw [hnorm_f]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc,
      integral_abs_cos_30_eq]
    have hprod : c ^ p * I30 = 1 := by
      dsimp only [c, p]
      rw [← Real.rpow_mul hI30_pos.le, show -(29 / 30 : ℝ) * (30 / 29 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, inv_mul_cancel₀ hI30_pos.ne']
    rw [hprod, Real.one_rpow]
  refine ⟨f, hf_mem, hf_lp, ?_⟩
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by simp [mem_openUnitDisk_iff]
  have hdir : fderiv ℝ (alphaPoissonIntegral α f) 0 1 =
      ((alphaPoissonNormConst α * (2 + α) * I30 ^ (1 / 30 : ℝ) : ℝ) : ℂ) := by
    rw [fderiv_alphaPoissonIntegral_apply α hf_int hz0 (1 : ℂ)]
    have hae : (fun ζ ↦
        ((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) 0 *
          star (1 : ℂ)).re : ℂ) * f ζ) =ᵐ[unitCircleMeasure]
        fun ζ ↦ (((alphaPoissonNormConst α * (2 + α) * c) * |ζ.re| ^ (30 : ℕ) : ℝ) : ℂ) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      rw [two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz0 hζ]
      have hker :
          ((alphaPoissonNormConst α * (1 - ‖(0 : ℂ)‖ ^ 2) ^ α : ℝ) : ℂ) *
              (((2 * (1 + α) : ℝ) : ℂ) * 0 - ζ * ((2 + α + α * ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ)) /
              (((‖1 - 0 * star ζ‖ ^ (α + 2) : ℝ) : ℂ) * (star (0 : ℂ) * ζ - 1)) =
            ((alphaPoissonNormConst α * (2 + α) : ℝ) : ℂ) * ζ := by
        simp only [norm_zero, zero_pow two_ne_zero, sub_zero, Real.one_rpow, mul_one, mul_zero,
          zero_mul, zero_sub, add_zero, norm_one, star_zero, Complex.ofReal_one, one_mul,
          div_neg, div_one]
        push_cast; ring
      rw [hker, star_one, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp only [f]
      rw [← Complex.ofReal_mul]
      congr 1
      have hsq : ζ.re * ζ.re = |ζ.re| ^ (2 : ℕ) := by rw [sq_abs]; ring
      calc alphaPoissonNormConst α * (2 + α) * ζ.re * (c * (ζ.re * |ζ.re| ^ (28 : ℕ)))
          = alphaPoissonNormConst α * (2 + α) * c * ((ζ.re * ζ.re) * |ζ.re| ^ (28 : ℕ)) := by
            ring
        _ = alphaPoissonNormConst α * (2 + α) * c * |ζ.re| ^ (30 : ℕ) := by rw [hsq]; ring
    rw [integral_congr_ae hae, integral_unitCircleMeasure_eq]
    have hcongr :
        ∫ t in (0 : ℝ)..(2 * π),
          (((alphaPoissonNormConst α * (2 + α) * c) *
            |(unitCircleParam t).re| ^ (30 : ℕ) : ℝ) : ℂ) =
        (((alphaPoissonNormConst α * (2 + α) * c) *
          ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| ^ (30 : ℝ) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [unitCircleParam_re, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hcongr, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    have hmul : (2 * π)⁻¹ * (alphaPoissonNormConst α * (2 + α) * c *
        ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| ^ (30 : ℝ)) =
        alphaPoissonNormConst α * (2 + α) * (c *
          ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| ^ (30 : ℝ))) := by ring
    rw [hmul, integral_abs_cos_30_eq]
    have hcI : c * I30 = I30 ^ (1 / 30 : ℝ) := by
      dsimp only [c]
      calc I30 ^ (-(29 / 30 : ℝ)) * I30
          = I30 ^ (-(29 / 30 : ℝ)) * I30 ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = I30 ^ (-(29 / 30 : ℝ) + 1) := (Real.rpow_add hI30_pos _ _).symm
        _ = I30 ^ (1 / 30 : ℝ) := by norm_num
    rw [hcI]
  have hcα_pos : 0 < alphaPoissonNormConst α :=
    alphaPoissonNormConst_pos (by dsimp only [α]; norm_num)
  have h2α_pos : 0 < 2 + α := by dsimp only [α]; norm_num
  have hderiv_ge : alphaPoissonNormConst α * (2 + α) * I30 ^ (1 / 30 : ℝ) ≤
      ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ := by
    have hle := (fderiv ℝ (alphaPoissonIntegral α f) 0).le_opNorm (1 : ℂ)
    rw [norm_one, mul_one, hdir, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  have hbound_eq :
      paperGradBoundC α p 0 / (1 - ‖(0 : ℂ)‖ ^ 2) ^ (1 + 1 / p) * 1 =
        alphaPoissonNormConst α * (2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ (30 : ℝ) * I30 := by
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, Real.one_rpow, div_one, mul_one]
    rw [paperGradBoundC_def]
    dsimp only
    rw [show p / (p - 1) = 30 by dsimp only [p]; norm_num,
      show 1 - 1 / p = 1 / 30 by dsimp only [p]; norm_num,
      paperGradP_def, paperGradQ_def, paperGradV_def]
    dsimp only
    have hm_gt : ¬ ((30 : ℝ) + α * 30 / 2 - 1 ≤ 1) := by dsimp only [α]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_gt, mul_zero, zero_mul, zero_add]
    have hW : weightedCosIntegral 30 (30 + α * 30 / 2 - 1) 0 0 = 2 * π * I30 := by
      rw [weightedCosIntegral_def]
      have hcongr :
          ∫ x in (0 : ℝ)..(2 * π),
            |Real.cos x| ^ (30 : ℝ) *
              (1 + (0 : ℝ) ^ 2 + 2 * 0 * Real.cos (x - 0)) ^ (30 + α * 30 / 2 - 1) =
            ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ (30 : ℝ) :=
        intervalIntegral.integral_congr fun x _ ↦ by norm_num
      rw [hcongr]
      have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
      calc ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ (30 : ℝ)
          = (2 * π) * ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| ^ (30 : ℝ)) := by
            field_simp [h2pi_ne]
        _ = 2 * π * I30 := by rw [integral_abs_cos_30_eq]
    rw [hW]
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    have h2pi_div : (2 * π) / (2 * π) ^ (1 / 30 : ℝ) = (2 * π) ^ (29 / 30 : ℝ) := by
      calc (2 * π) / (2 * π) ^ (1 / 30 : ℝ)
          = (2 * π) ^ (1 : ℝ) * (2 * π) ^ (-(1 / 30 : ℝ)) := by
            rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg h2pi_pos.le]
        _ = (2 * π) ^ ((1 : ℝ) + -(1 / 30 : ℝ)) := (Real.rpow_add h2pi_pos _ _).symm
        _ = (2 * π) ^ (29 / 30 : ℝ) := by norm_num
    calc alphaPoissonNormConst α / (2 * π) ^ (1 / 30 : ℝ) * ((2 + α) ^ (30 : ℝ) * (2 * π * I30))
        = alphaPoissonNormConst α * ((2 * π) / (2 * π) ^ (1 / 30 : ℝ)) *
            (2 + α) ^ (30 : ℝ) * I30 := by ring
      _ = alphaPoissonNormConst α * (2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ (30 : ℝ) * I30 := by
          rw [h2pi_div]
  rw [hf_lp, hbound_eq]
  refine lt_of_lt_of_le ?_ hderiv_ge
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hpow30 : (2 + α) ^ (30 : ℕ) < 104 / 100 := by
    rw [show 2 + α = 1001 / 1000 by dsimp only [α]; norm_num,
      show (1001 / 1000 : ℝ) ^ (30 : ℕ) = ((1001 / 1000 : ℝ) ^ (5 : ℕ)) ^ (6 : ℕ) by ring]
    calc ((1001 / 1000 : ℝ) ^ (5 : ℕ)) ^ (6 : ℕ)
        < (1006 / 1000 : ℝ) ^ (6 : ℕ) :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
      _ < 104 / 100 := by norm_num
  have hprod_lt_one : 2 * π * (2 + α) ^ (30 : ℝ) * I30 < 1 := by
    have hpi : 2 * π < 63 / 10 := by linarith [Real.pi_lt_d2]
    have h30_rpow : (2 + α) ^ (30 : ℝ) < 104 / 100 := by simpa [Real.rpow_natCast] using hpow30
    have h1 := mul_lt_mul'' hpi h30_rpow h2pi_pos.le (Real.rpow_nonneg h2α_pos.le _)
    have h2 := mul_lt_mul_of_pos_right h1 hI30_pos
    exact lt_trans h2 (by dsimp only [I30]; norm_num)
  have hrpow_lt : (2 * π * (2 + α) ^ (30 : ℝ) * I30) ^ (29 / 30 : ℝ) < 1 := by
    calc (2 * π * (2 + α) ^ (30 : ℝ) * I30) ^ (29 / 30 : ℝ)
        < (1 : ℝ) ^ (29 / 30 : ℝ) := Real.rpow_lt_rpow (by positivity) hprod_lt_one (by norm_num)
      _ = 1 := Real.one_rpow _
  have hfactor :
      (2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ (30 : ℝ) * I30 =
        (2 + α) * I30 ^ (1 / 30 : ℝ) * (2 * π * (2 + α) ^ (30 : ℝ) * I30) ^ (29 / 30 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hI30_pos.le,
      Real.mul_rpow h2pi_pos.le (Real.rpow_nonneg h2α_pos.le _),
      ← Real.rpow_mul h2α_pos.le]
    have hα_split : (2 + α) * (2 + α) ^ ((30 : ℝ) * (29 / 30 : ℝ)) = (2 + α) ^ (30 : ℝ) := by
      calc (2 + α) * (2 + α) ^ ((30 : ℝ) * (29 / 30 : ℝ))
          = (2 + α) ^ (1 : ℝ) * (2 + α) ^ (29 : ℝ) := by rw [Real.rpow_one]; norm_num
        _ = (2 + α) ^ ((1 : ℝ) + 29) := (Real.rpow_add h2α_pos _ _).symm
        _ = (2 + α) ^ (30 : ℝ) := by norm_num
    have hI_split : I30 ^ (1 / 30 : ℝ) * I30 ^ (29 / 30 : ℝ) = I30 := by
      rw [← Real.rpow_add hI30_pos]; norm_num
    calc (2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ (30 : ℝ) * I30
        = (2 * π) ^ (29 / 30 : ℝ) * ((2 + α) * (2 + α) ^ ((30 : ℝ) * (29 / 30 : ℝ))) *
            (I30 ^ (1 / 30 : ℝ) * I30 ^ (29 / 30 : ℝ)) := by rw [hα_split, hI_split]
      _ = (2 + α) * I30 ^ (1 / 30 : ℝ) *
            ((2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ ((30 : ℝ) * (29 / 30 : ℝ)) *
              I30 ^ (29 / 30 : ℝ)) := by ring
  calc alphaPoissonNormConst α * (2 * π) ^ (29 / 30 : ℝ) * (2 + α) ^ (30 : ℝ) * I30
      = (alphaPoissonNormConst α * (2 + α) * I30 ^ (1 / 30 : ℝ)) *
          (2 * π * (2 + α) ^ (30 : ℝ) * I30) ^ (29 / 30 : ℝ) := by
        linear_combination alphaPoissonNormConst α * hfactor
    _ < (alphaPoissonNormConst α * (2 + α) * I30 ^ (1 / 30 : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left hrpow_lt (by positivity)
    _ = alphaPoissonNormConst α * (2 + α) * I30 ^ (1 / 30 : ℝ) := mul_one _

end PrintedGradientBound

/-! ### 5. Sign Error for Negative $\alpha \in (-1, 0)$ in the Gradient Estimate -/

section NegativeAlphaSignErrors

/-- The printed pointwise mean-value bound fails for negative $\alpha \in (-1, 0)$: at
$\alpha = -1/2$, $q = 2$, $r = 1/2$, $\eta = 0$, $b = 0$, the printed right-hand side equals
$7/4 = 28/16$ while the left-hand side equals $49/16$. -/
theorem erratum_due_neg_alpha_pointwise :
    (2 + (-1 / 2 : ℝ)) ^ (2 : ℝ) * |Real.cos (0 + 0)| ^ (2 : ℝ) +
      2 * (2 * (1 + (-1 / 2 : ℝ))) ^ ((2 : ℝ) - 1) * (-1 / 2 : ℝ) * (1 / 2 : ℝ) <
      |(-1 / 2 : ℝ) * (1 / 2 : ℝ) * Real.cos 0 - (2 + (-1 / 2 : ℝ)) * Real.cos (0 + 0)| ^
        (2 : ℝ) := by
  rw [add_zero, Real.cos_zero, Real.rpow_two, Real.rpow_two, Real.rpow_two]
  norm_num

/-- At $\alpha = -1/2$, $p = 4/3$ ($q = 4$), and $r = 1/2$, the literal printed gradient bound
evaluates to a strictly negative multiple of $(-2973 / 1024)\pi$. -/
theorem erratum_due_neg_alpha_negative_bound :
    paperGradBoundC (-1 / 2) (4 / 3) (1 / 2) < 0 := by
  rw [paperGradBoundC_def]
  dsimp only
  rw [show (4 / 3 : ℝ) / (4 / 3 - 1) = 4 by norm_num]
  have hpref : 0 < alphaPoissonNormConst (-1 / 2) / (2 * π) ^ (1 - 1 / (4 / 3 : ℝ)) :=
    div_pos (alphaPoissonNormConst_pos (by norm_num)) (Real.rpow_pos_of_pos (by positivity) _)
  refine mul_neg_of_pos_of_neg hpref ?_
  have hP : paperGradP (-1 / 2) 4 (1 / 2) = -1 := by rw [paperGradP_def]; norm_num
  have hU : paperGradU (-1 / 2) 4 = 12 * π := by
    rw [paperGradU_def]
    have h2pow : (2 : ℝ) ^ (-1 + (2 + (-1 / 2 : ℝ)) * 4) = 32 := by
      rw [show (-1 : ℝ) + (2 + -1 / 2) * 4 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hG52 : Real.Gamma (-1 / 2 + 4 + (-1 / 2 : ℝ) * 4 / 2) = (3 / 4 : ℝ) * Real.sqrt π := by
      rw [show (-1 / 2 : ℝ) + 4 + -1 / 2 * 4 / 2 = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hG3 : Real.Gamma (4 + (-1 / 2 : ℝ) * 4 / 2) = 2 := by
      rw [show (4 : ℝ) + -1 / 2 * 4 / 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h2pow, hG52, hG3]
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  have hQ : paperGradQ (-1 / 2) 4 = 81 / 16 := by
    rw [paperGradQ_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hV : paperGradV (-1 / 2) 4 (1 / 2) = 115 / 64 * π := by
    rw [paperGradV_def]
    dsimp only
    have hm_gt : ¬ ((4 : ℝ) + -1 / 2 * 4 / 2 - 1 ≤ 1) := by norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_gt,
      show (4 : ℝ) + -1 / 2 * 4 / 2 - 1 = 2 by norm_num, weightedCosIntegral_def]
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * π),
          |Real.cos x| ^ (4 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos (x - 0)) ^
            (2 : ℝ) =
        ∫ x in (0 : ℝ)..(2 * π),
          ((25 / 16 : ℝ) * Real.cos x ^ (2 * 2) + (5 / 2 : ℝ) * Real.cos x ^ 5 +
            Real.cos x ^ (2 * 3)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have h4 : |Real.cos x| ^ (4 : ℝ) = Real.cos x ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          (show Even 4 by decide).pow_abs]
      rw [h4, sub_zero, Real.rpow_two]; ring
    rw [hcongr]
    have hi4 : IntervalIntegrable (fun x : ℝ ↦ (25 / 16 : ℝ) * Real.cos x ^ (2 * 2))
        volume 0 (2 * π) :=
      (continuous_const.mul (Real.continuous_cos.pow 4)).intervalIntegrable _ _
    have hi5 : IntervalIntegrable (fun x : ℝ ↦ (5 / 2 : ℝ) * Real.cos x ^ 5) volume 0 (2 * π) :=
      (continuous_const.mul (Real.continuous_cos.pow 5)).intervalIntegrable _ _
    have hi6 : IntervalIntegrable (fun x : ℝ ↦ Real.cos x ^ (2 * 3)) volume 0 (2 * π) :=
      (Real.continuous_cos.pow 6).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi4.add hi5) hi6, intervalIntegral.integral_add hi4 hi5,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_even_pow 2, integral_cos_pow_zero_two_pi 5, integral_cos_even_pow 3]
    norm_num [wallisRatio]
    ring
  rw [hP, hU, hQ, hV]
  linarith [Real.pi_pos]

/-- Since `paperGradBoundC (-1 / 2) (4 / 3) (1 / 2) < 0`, the printed gradient inequality fails
immediately for $f^\ast \equiv 1$ at $z = 1 / 2 \in \mathbb{D}$. -/
theorem erratum_due_neg_alpha_bound_fails :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal (4 / 3 : ℝ)) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal (4 / 3 : ℝ)) f = 1 ∧
      paperGradBoundC (-1 / 2) (4 / 3) ‖((1 / 2 : ℝ) : ℂ)‖ /
        (1 - ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2) ^ (1 + 1 / (4 / 3 : ℝ)) *
          circleLpNorm (ENNReal.ofReal (4 / 3 : ℝ)) f <
        ‖fderiv ℝ (alphaPoissonIntegral (-1 / 2) f) ((1 / 2 : ℝ) : ℂ)‖ := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  refine ⟨fun _ ↦ 1, memLp_const 1, ?_, ?_⟩
  · rw [circleLpNorm_const (by simp), norm_one]
  · rw [circleLpNorm_const (by simp), norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hden : 0 < (1 - (1 / 2 : ℝ) ^ 2) ^ (1 + 1 / (4 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_lt_of_le (div_neg_of_neg_of_pos erratum_due_neg_alpha_negative_bound hden)
      (norm_nonneg _)

end NegativeAlphaSignErrors

/-! ### 6. Non-Sharpness of the Printed $2$- and $4$-Harmonic Modulus Bounds -/

section Sec3ModulusNotSharp

/-- For every nonzero $f^\ast \in L^\infty(\mathbb{T})$, $|P_4[f^\ast](0)| \le \frac{1}{6}
\|f^\ast\|_\infty < \frac{2}{\pi} \|f^\ast\|_\infty$, so the printed $4$-harmonic modulus bound
at $z = 0$ is strictly non-sharp. -/
theorem erratum_sec3_four_modulus_not_sharp :
    ∀ f : ℂ → ℂ, MemLp f ⊤ unitCircleMeasure → 0 < circleLpNorm ⊤ f →
      ‖alphaPoissonIntegral 4 f 0‖ <
        (6 + 20 * ‖(0 : ℂ)‖ ^ 2 + 6 * ‖(0 : ℂ)‖ ^ 4) / (3 * π * (1 - ‖(0 : ℂ)‖ ^ 2)) *
          circleLpNorm ⊤ f := by
  intro f hf hf0
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by simp [mem_openUnitDisk_iff]
  have hle := theorem_one_prima_top (by norm_num : (-1 : ℝ) < 4) hf hz0
  rw [norm_zero, pointBoundB_zero, alphaPoissonNormConst_four] at hle
  have hcoeff : (1 / 6 : ℝ) < (6 + 20 * ‖(0 : ℂ)‖ ^ 2 + 6 * ‖(0 : ℂ)‖ ^ 4) /
      (3 * π * (1 - ‖(0 : ℂ)‖ ^ 2)) := by
    simp only [norm_zero, zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero,
      sub_zero, mul_one]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_four]
  exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hcoeff hf0)

/-- For every nonzero $f^\ast \in L^\infty(\mathbb{T})$, $|P_2[f^\ast](0)| \le \frac{1}{2}
\|f^\ast\|_\infty < \frac{4}{\pi} \|f^\ast\|_\infty$, so the printed $2$-harmonic modulus bound
at $z = 0$ is strictly non-sharp. -/
theorem erratum_sec3_two_modulus_not_sharp :
    ∀ f : ℂ → ℂ, MemLp f ⊤ unitCircleMeasure → 0 < circleLpNorm ⊤ f →
      ‖alphaPoissonIntegral 2 f 0‖ <
        4 * (1 + ‖(0 : ℂ)‖ ^ 2) / (π * (1 - ‖(0 : ℂ)‖ ^ 2)) * circleLpNorm ⊤ f := by
  intro f hf hf0
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by simp [mem_openUnitDisk_iff]
  have hle := theorem_one_prima_top (by norm_num : (-1 : ℝ) < 2) hf hz0
  rw [norm_zero, pointBoundB_zero, alphaPoissonNormConst_two] at hle
  have hcoeff : (1 / 2 : ℝ) < 4 * (1 + ‖(0 : ℂ)‖ ^ 2) / (π * (1 - ‖(0 : ℂ)‖ ^ 2)) := by
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, mul_one, sub_zero]
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hcoeff hf0)

end Sec3ModulusNotSharp

end Papers.arxiv_2402_16062
