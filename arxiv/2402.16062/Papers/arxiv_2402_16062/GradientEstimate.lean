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

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.KernelPDE
public import Papers.arxiv_2402_16062.HypergeometricMeans
public import Papers.arxiv_2402_16062.MobiusChange
public import Papers.arxiv_2402_16062.IntegralExtremals

import PaperLib.Analysis.SpecialFunctions.CosinePower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gradient Estimates for $\alpha$-Harmonic Functions (Theorem 1.2)

Pointwise Fréchet-differential bounds, sharp origin estimates, and asymptotic sharpness as
$\alpha \to 0$ for $\alpha$-harmonic functions represented as $\alpha$-Poisson integrals
$P_\alpha[f^\ast](z)$ with boundary data $f^\ast \in L^p(\mathbb{T})$ ($1 \le p \le \infty$) for
David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic functions* (`arXiv:2402.16062`),
proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16062.gradP`, `Papers.arxiv_2402_16062.gradQ`,
  `Papers.arxiv_2402_16062.gradU`, `Papers.arxiv_2402_16062.gradV`,
  `Papers.arxiv_2402_16062.gradBoundC`, `Papers.arxiv_2402_16062.gradBoundConst`,
  `Papers.arxiv_2402_16062.gradBoundCOne`, `Papers.arxiv_2402_16062.gradBoundConstOne`:
  radial and global gradient bound functions for $1 < p \le \infty$ and $p = 1$.
* `Papers.arxiv_2402_16062.gradBoundC_le_gradBoundConst`,
  `Papers.arxiv_2402_16062.gradBoundCOne_le_gradBoundConstOne`,
  `Papers.arxiv_2402_16062.integral_deriv_moment_le`:
  monotonicity to the boundary $r = 1$ and the MVT-plus-extremal moment inequality.
* `Papers.arxiv_2402_16062.theorem_due_prima`, `Papers.arxiv_2402_16062.theorem_due_seconda`,
  `Papers.arxiv_2402_16062.theorem_due_prima_top`,
  `Papers.arxiv_2402_16062.theorem_due_seconda_top`,
  `Papers.arxiv_2402_16062.theorem_due_prima_one`,
  `Papers.arxiv_2402_16062.theorem_due_seconda_one`:
  Theorem 1.2 gradient bounds across all exponents $p \in [1, \infty]$.
* `Papers.arxiv_2402_16062.theorem_due_origin`,
  `Papers.arxiv_2402_16062.theorem_due_origin_sharp`,
  `Papers.arxiv_2402_16062.theorem_due_origin_top`,
  `Papers.arxiv_2402_16062.theorem_due_origin_top_sharp`,
  `Papers.arxiv_2402_16062.theorem_due_origin_one`,
  `Papers.arxiv_2402_16062.theorem_due_origin_one_sharp`:
  sharp differential bounds at the origin $z = 0$ for all $p \in [1, \infty]$.
* `Papers.arxiv_2402_16062.tendsto_gradBoundC_zero`,
  `Papers.arxiv_2402_16062.tendsto_gradBoundConst_zero`,
  `Papers.arxiv_2402_16062.gradBoundC_zero_sharp`,
  `Papers.arxiv_2402_16062.gradBoundConst_zero_sharp`:
  continuity of $C_{\alpha, p}(r)$ and $c_{\alpha, p}$ at $\alpha = 0$ and exact sharpness in the
  harmonic limit $\alpha = 0$.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1, Theorem 1.2 (`\label{due}`, eqs. `\label{prima1}`): `theorem_due_prima`,
    `theorem_due_seconda`, `theorem_due_prima_top`,
    `theorem_due_seconda_top`, `theorem_due_prima_one`, `theorem_due_seconda_one`,
    `theorem_due_origin`, `theorem_due_origin_sharp`, `theorem_due_origin_top`,
    `theorem_due_origin_top_sharp`, `theorem_due_origin_one`, `theorem_due_origin_one_sharp`.
  - Section 2, Proof of Theorem 1.2 (eqs. `\label{Cap}`): `gradP`, `gradQ`,
    `gradU`, `gradV`, `gradBoundC`, `gradBoundConst`, `integral_deriv_moment_le`,
    `tendsto_gradBoundC_zero`, `tendsto_gradBoundConst_zero`, `gradBoundC_zero_sharp`,
    `gradBoundConst_zero_sharp`.

## Formalization Notes

In equations `\label{Cap}` and `\label{cap}` of the proof of Theorem 1.2, the printed display
omits the outer $1/q$-th power on $(P(\alpha, r) U_p + Q(\alpha) V_{p,\alpha}(r))$ required by
`\label{weget2}`, uses $\alpha$ rather than $|\alpha|$ and $2(1 + \alpha)$ rather than
$2 \max(1, 1 + \alpha)$ in $P(\alpha, r)$ (which only matches for $\alpha \ge 0$), and uses the
$m \le 1$ branch of Lemma 2.1 when $-1/2 < m < 0$ (where the maximum is at $0$, not $\pi/2$).
The definitions here incorporate all three corrections while matching the paper identically for
$\alpha \ge 0$ and $m \ge 0$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Gradient Bound Functions and Basic Properties -/

section GradBoundDefs

/-- Auxiliary mean-value perturbation coefficient
$P(\alpha, q, r) = q (2 \max(1, 1 + \alpha))^{q - 1} |\alpha| r$. -/
def gradP (α q r : ℝ) : ℝ :=
  q * (2 * max 1 (1 + α)) ^ (q - 1) * |α| * r

/-- Definitional expansion of `gradP`. -/
theorem gradP_def (α q r : ℝ) :
    gradP α q r = q * (2 * max 1 (1 + α)) ^ (q - 1) * |α| * r := by rfl

/-- For $\alpha \ge 0$, `gradP` simplifies to $q (2(1 + \alpha))^{q - 1} \alpha r$. -/
theorem gradP_of_nonneg {α : ℝ} (hα : 0 ≤ α) (q r : ℝ) :
    gradP α q r = q * (2 * (1 + α)) ^ (q - 1) * α * r := by
  rw [gradP_def, max_eq_right (by linarith), abs_of_nonneg hα]

@[simp]
theorem gradP_zero_left (q r : ℝ) : gradP 0 q r = 0 := by simp [gradP_def]

theorem gradP_nonneg {α q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ gradP α q r := by
  rw [gradP_def]
  have : (0 : ℝ) ≤ 2 * max 1 (1 + α) := by linarith [le_max_left (1 : ℝ) (1 + α)]
  positivity

theorem gradP_le_one {α q r : ℝ} (hq : 0 ≤ q) (hr1 : r ≤ 1) : gradP α q r ≤ gradP α q 1 := by
  rw [gradP_def, gradP_def]
  have : (0 : ℝ) ≤ 2 * max 1 (1 + α) := by linarith [le_max_left (1 : ℝ) (1 + α)]
  exact mul_le_mul_of_nonneg_left hr1 (by positivity)

/-- Leading cosine-moment weight $Q(\alpha, q) = (2 + \alpha)^q$. -/
def gradQ (α q : ℝ) : ℝ := (2 + α) ^ q

/-- Definitional expansion of `gradQ`. -/
theorem gradQ_def (α q : ℝ) : gradQ α q = (2 + α) ^ q := by rfl

@[simp]
theorem gradQ_zero_left (q : ℝ) : gradQ 0 q = 2 ^ q := by simp [gradQ_def]

theorem gradQ_pos {α : ℝ} (hα : -1 < α) (q : ℝ) : 0 < gradQ α q :=
  Real.rpow_pos_of_pos (by linarith) q

theorem gradQ_nonneg {α : ℝ} (hα : -1 < α) (q : ℝ) : 0 ≤ gradQ α q := (gradQ_pos hα q).le

/-- Boundary Poisson-moment upper bound
$U(\alpha, q) = 2^{(2 + \alpha) q - 1} \sqrt{\pi}
  \Gamma(-1/2 + q + \alpha q / 2) / \Gamma(q + \alpha q / 2)$. -/
def gradU (α q : ℝ) : ℝ :=
  2 ^ ((2 + α) * q - 1) * Real.sqrt π * Real.Gamma (-1 / 2 + q + α * q / 2) /
    Real.Gamma (q + α * q / 2)

/-- Definitional expansion of `gradU`. -/
theorem gradU_def (α q : ℝ) :
    gradU α q =
      2 ^ ((2 + α) * q - 1) * Real.sqrt π * Real.Gamma (-1 / 2 + q + α * q / 2) /
        Real.Gamma (q + α * q / 2) := by rfl

private lemma exponent_gt_neg_half {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    -1 / 2 < q * (1 + α / 2) - 1 := by nlinarith

theorem gradU_pos {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) : 0 < gradU α q := by
  have hm := exponent_gt_neg_half hα hq
  rw [gradU_def]
  have hg1 : 0 < Real.Gamma (-1 / 2 + q + α * q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma (q + α * q / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

theorem gradU_nonneg {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) : 0 ≤ gradU α q :=
  (gradU_pos hα hq).le

/-- Extremal weighted cosine-moment integral $V(\alpha, q, r)$, taking $y = \pi/2$ when
$0 \le q(1 + \alpha/2) - 1 \le 1$ and $y = 0$ otherwise. -/
def gradV (α q r : ℝ) : ℝ :=
  if 0 ≤ q * (1 + α / 2) - 1 ∧ q * (1 + α / 2) - 1 ≤ 1 then
    weightedCosIntegral q (q * (1 + α / 2) - 1) r (π / 2)
  else
    weightedCosIntegral q (q * (1 + α / 2) - 1) r 0

/-- Definitional expansion of `gradV`. -/
theorem gradV_def (α q r : ℝ) :
    gradV α q r =
      if 0 ≤ q * (1 + α / 2) - 1 ∧ q * (1 + α / 2) - 1 ≤ 1 then
        weightedCosIntegral q (q * (1 + α / 2) - 1) r (π / 2)
      else
        weightedCosIntegral q (q * (1 + α / 2) - 1) r 0 := by rfl

private lemma poisson_base_nonneg (r θ : ℝ) : 0 ≤ 1 + r ^ 2 + 2 * r * Real.cos θ := by
  have habs : |r * Real.cos θ| ≤ |r| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
  have hneg : -(r * Real.cos θ) ≤ |r| := (neg_le_abs _).trans habs
  nlinarith [sq_nonneg (1 - |r|), sq_abs r]

private lemma weightedCosIntegral_nonneg (q m r y : ℝ) : 0 ≤ weightedCosIntegral q m r y := by
  rw [weightedCosIntegral_def]
  exact intervalIntegral.integral_nonneg (by positivity) fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (poisson_base_nonneg r _) _)

theorem gradV_nonneg (α q r : ℝ) : 0 ≤ gradV α q r := by
  rw [gradV_def]
  split_ifs <;> exact weightedCosIntegral_nonneg _ _ _ _

/-- Upper bound on `weightedCosIntegral` by `gradV` for all angles $y \in \mathbb{R}$. -/
theorem weightedCosIntegral_le_gradV {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) :
    weightedCosIntegral q (q * (1 + α / 2) - 1) r y ≤ gradV α q r := by
  set m : ℝ := q * (1 + α / 2) - 1
  have hm_gt : -1 / 2 < m := exponent_gt_neg_half hα hq
  rw [gradV_def]
  split_ifs with h
  · exact weightedCosIntegral_le_pi_div_two h.1 h.2 (by linarith) hr0 hr1 y
  · rcases lt_or_ge m 0 with hm0 | hm0
    · exact weightedCosIntegral_le_zero_of_neg hm_gt hm0.le (by linarith) hr0 hr1 y
    · exact weightedCosIntegral_le_zero_of_one_le
        (by by_contra hlt; exact h ⟨hm0, le_of_not_ge hlt⟩) (by linarith) hr0 hr1 y

/-- Monotonicity of `gradV` to the boundary radius $r = 1$. -/
theorem gradV_le_one {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    gradV α q r ≤ gradV α q 1 := by
  set m : ℝ := q * (1 + α / 2) - 1
  have hm_gt : -1 / 2 < m := exponent_gt_neg_half hα hq
  rw [gradV_def, gradV_def]
  split_ifs with h
  · simpa only [weightedCosIntegralB_eq_weightedCosIntegral] using
      weightedCosIntegralB_le_one_pi_div_two h.1 h.2 (by linarith) hr0 hr1 (π / 2)
  · rcases lt_or_ge m 0 with hm0 | hm0
    · simpa only [weightedCosIntegralB_eq_weightedCosIntegral] using
        weightedCosIntegralB_le_one_zero_of_neg hm_gt hm0.le (by linarith) hr0 hr1 0
    · have hm1 : 1 ≤ m := by by_contra hlt; exact h ⟨hm0, le_of_not_ge hlt⟩
      simpa only [weightedCosIntegralB_eq_weightedCosIntegral] using
        weightedCosIntegralB_le_one_zero_of_one_le hm1 (by linarith) hr0 hr1 0

/-- Radial gradient bound function $C_{\alpha, p}(r)$ for conjugate exponent
$q \in [1, \infty)$. -/
def gradBoundC (α q r : ℝ) : ℝ :=
  alphaPoissonNormConst α *
    ((2 * π)⁻¹ * (gradP α q r * gradU α q + gradQ α q * gradV α q r)) ^ (1 / q)

/-- Definitional expansion of `gradBoundC`. -/
theorem gradBoundC_def (α q r : ℝ) :
    gradBoundC α q r =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * (gradP α q r * gradU α q + gradQ α q * gradV α q r)) ^ (1 / q) := by rfl

/-- Global boundary gradient constant $c_{\alpha, p} = C_{\alpha, p}(1)$ for
$q \in [1, \infty)$. -/
def gradBoundConst (α q : ℝ) : ℝ :=
  alphaPoissonNormConst α *
    ((2 * π)⁻¹ * (gradP α q 1 * gradU α q + gradQ α q * gradV α q 1)) ^ (1 / q)

/-- Definitional expansion of `gradBoundConst`. -/
theorem gradBoundConst_def (α q : ℝ) :
    gradBoundConst α q =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * (gradP α q 1 * gradU α q + gradQ α q * gradV α q 1)) ^ (1 / q) := by rfl

theorem gradBoundC_one (α q : ℝ) : gradBoundC α q 1 = gradBoundConst α q := by rfl

/-- Radial gradient bound function $C_{\alpha, 1}(r)$ for $p = 1$ ($q = \infty$). -/
def gradBoundCOne (α r : ℝ) : ℝ :=
  alphaPoissonNormConst α * (2 + α + |α| * r) * (1 + r) ^ (2 + α)

/-- Definitional expansion of `gradBoundCOne`. -/
theorem gradBoundCOne_def (α r : ℝ) :
    gradBoundCOne α r = alphaPoissonNormConst α * (2 + α + |α| * r) * (1 + r) ^ (2 + α) := by rfl

/-- Global boundary gradient constant $c_{\alpha, 1} = C_{\alpha, 1}(1)$ for $p = 1$. -/
def gradBoundConstOne (α : ℝ) : ℝ :=
  alphaPoissonNormConst α * (2 + α + |α|) * 2 ^ (2 + α)

/-- Definitional expansion of `gradBoundConstOne`. -/
theorem gradBoundConstOne_def (α : ℝ) :
    gradBoundConstOne α = alphaPoissonNormConst α * (2 + α + |α|) * 2 ^ (2 + α) := by rfl

theorem gradBoundC_nonneg {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q) (hr0 : 0 ≤ r) :
    0 ≤ gradBoundC α q r := by
  rw [gradBoundC_def]
  have h1 := alphaPoissonNormConst_pos hα
  have h2 := gradP_nonneg (α := α) (by linarith : 0 ≤ q) hr0
  have h3 := gradU_nonneg hα hq
  have h4 := gradQ_nonneg hα q
  have h5 := gradV_nonneg α q r
  positivity

theorem gradBoundCOne_nonneg {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) :
    0 ≤ gradBoundCOne α r := by
  rw [gradBoundCOne_def]
  have h1 : 0 ≤ 2 + α + |α| * r := by linarith [mul_nonneg (abs_nonneg α) hr0]
  have h2 := alphaPoissonNormConst_pos hα
  have h3 : (0 : ℝ) ≤ 1 + r := by linarith
  positivity

/-- The radial gradient bound is bounded above by the boundary constant $C_{\alpha, p}(1)$. -/
theorem gradBoundC_le_gradBoundConst {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    gradBoundC α q r ≤ gradBoundConst α q := by
  rw [gradBoundC_def, gradBoundConst_def]
  refine mul_le_mul_of_nonneg_left ?_ (alphaPoissonNormConst_pos hα).le
  have hP0 := gradP_nonneg (α := α) (by linarith : 0 ≤ q) hr0
  have hU0 := gradU_nonneg hα hq
  have hQ0 := gradQ_nonneg hα q
  have hV0 := gradV_nonneg α q r
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (gradP_le_one (by linarith) hr1) hU0)
    (mul_le_mul_of_nonneg_left (gradV_le_one hα hq hr0 hr1) hQ0)

/-- The $p = 1$ radial gradient bound is bounded above by `gradBoundConstOne`. -/
theorem gradBoundCOne_le_gradBoundConstOne {α r : ℝ} (hα : -1 < α)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    gradBoundCOne α r ≤ gradBoundConstOne α := by
  rw [gradBoundCOne_def, gradBoundConstOne_def]
  have hc := (alphaPoissonNormConst_pos hα).le
  have h1 : 2 + α + |α| * r ≤ 2 + α + |α| := by
    linarith [mul_le_mul_of_nonneg_left hr1 (abs_nonneg α)]
  have h2 : (1 + r) ^ (2 + α) ≤ (2 : ℝ) ^ (2 + α) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hlin0 : 0 ≤ 2 + α + |α| * r := by linarith [mul_nonneg (abs_nonneg α) hr0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2
    (Real.rpow_nonneg (by linarith) _) (mul_nonneg hc (by linarith))

end GradBoundDefs

/-! ### 2. Pointwise MVT Inequality and Moment Bound -/

section MomentBound

private lemma abs_add_two_add_eq (α : ℝ) : |α| + (2 + α) = 2 * max 1 (1 + α) := by
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg hα, max_eq_right (by linarith)]; ring
  · rw [abs_of_neg hα, max_eq_left (by linarith)]; ring

private lemma abs_sub_rpow_le {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b η : ℝ) :
    |α * r * Real.cos η - (2 + α) * Real.cos (b + η)| ^ q ≤
      gradQ α q * |Real.cos (b + η)| ^ q + gradP α q r := by
  have h2α : 0 ≤ 2 + α := by linarith
  set A : ℝ := (2 + α) * |Real.cos (b + η)|
  set y : ℝ := |α| * r * |Real.cos η|
  have hA0 : 0 ≤ A := mul_nonneg h2α (abs_nonneg _)
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg (abs_nonneg α) hr0) (abs_nonneg _)
  have htri : |α * r * Real.cos η - (2 + α) * Real.cos (b + η)| ≤ y + A := by
    calc |α * r * Real.cos η - (2 + α) * Real.cos (b + η)|
        ≤ |α * r * Real.cos η| + |(2 + α) * Real.cos (b + η)| := abs_sub _ _
      _ = |α| * |r| * |Real.cos η| + |2 + α| * |Real.cos (b + η)| := by simp only [abs_mul]
      _ = y + A := by rw [abs_of_nonneg hr0, abs_of_nonneg h2α]
  refine (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans ?_
  rw [show gradQ α q * |Real.cos (b + η)| ^ q = A ^ q by
    rw [gradQ_def, Real.mul_rpow h2α (abs_nonneg _)]]
  rcases eq_or_lt_of_le hy0 with hy_eq | hy_pos
  · rw [← hy_eq, zero_add]
    linarith [gradP_nonneg (α := α) (by linarith : 0 ≤ q) hr0]
  · let g : ℝ → ℝ := fun t ↦ (t + A) ^ q
    let g' : ℝ → ℝ := fun t ↦ q * (t + A) ^ (q - 1)
    have hcont : ContinuousOn g (Icc 0 y) :=
      ((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    have hderiv : ∀ t ∈ Ioo 0 y, HasDerivAt g (g' t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + A) 1 t := (hasDerivAt_id t).add_const A
      simpa [g, g', mul_one] using h1.rpow_const (p := q) (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hy_pos hcont hderiv
    have hdiff : (y + A) ^ q - A ^ q = q * (c + A) ^ (q - 1) * y := by
      have h0 : g 0 = A ^ q := by simp [g]
      rw [h0, sub_zero] at hslope
      linarith [(eq_div_iff hy_pos.ne').mp hslope]
    have hy_le : y ≤ |α| * r := by
      simpa [y] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one η)
        (mul_nonneg (abs_nonneg α) hr0)
    have hcA_le : c + A ≤ 2 * max 1 (1 + α) := by
      have hA_le : A ≤ 2 + α := by
        simpa [A] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (b + η)) h2α
      have hc_le : c ≤ |α| := by
        linarith [hc.2, hy_le, mul_le_mul_of_nonneg_left hr1 (abs_nonneg α)]
      rw [← abs_add_two_add_eq α]
      linarith
    have hpow_le : (c + A) ^ (q - 1) ≤ (2 * max 1 (1 + α)) ^ (q - 1) :=
      Real.rpow_le_rpow (by linarith [hc.1]) hcA_le (by linarith)
    have hbound : q * (c + A) ^ (q - 1) * y ≤ gradP α q r := by
      rw [gradP_def]
      calc q * (c + A) ^ (q - 1) * y
          ≤ q * (2 * max 1 (1 + α)) ^ (q - 1) * (|α| * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hy_le hy0
              (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hc.1, hcA_le]) _))
        _ = q * (2 * max 1 (1 + α)) ^ (q - 1) * |α| * r := by ring
    linarith

private lemma integral_poisson_power_le_gradU {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ b in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1) ≤
      gradU α q := by
  set m : ℝ := q * (1 + α / 2) - 1
  have hmean := integral_one_add_sq_add_two_mul_cos_rpow_le_one
    (exponent_gt_neg_half hα hq) hr0 hr1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hmul : ∫ b in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos b) ^ m ≤
      (2 * π) * (2 ^ (2 * m) * Real.Gamma (m + 1 / 2) / (Real.sqrt π * Real.Gamma (m + 1))) := by
    have h := mul_le_mul_of_nonneg_left hmean h2pi.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at h
  refine hmul.trans_eq ?_
  rw [gradU_def]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ ((2 + α) * q - 1) := by
    have h := Real.rpow_add two_pos 1 (2 * m)
    rw [Real.rpow_one] at h
    rw [← h]; congr 1; dsimp only [m]; ring
  have hdiv : π / Real.sqrt π = Real.sqrt π :=
    (div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mpr (Real.mul_self_sqrt Real.pi_pos.le).symm
  rw [show m + 1 / 2 = -1 / 2 + q + α * q / 2 by dsimp only [m]; ring,
    show m + 1 = q + α * q / 2 by dsimp only [m]; ring]
  calc (2 * π) * (2 ^ (2 * m) * Real.Gamma (-1 / 2 + q + α * q / 2) /
          (Real.sqrt π * Real.Gamma (q + α * q / 2)))
      = (2 * 2 ^ (2 * m)) * (π / Real.sqrt π) * Real.Gamma (-1 / 2 + q + α * q / 2) /
          Real.Gamma (q + α * q / 2) := by ring
    _ = 2 ^ ((2 + α) * q - 1) * Real.sqrt π * Real.Gamma (-1 / 2 + q + α * q / 2) /
          Real.Gamma (q + α * q / 2) := by rw [h2pow, hdiv]

/-- Core integral moment upper bound splitting the projected kernel derivative moment into
the mean-value perturbation term and the extremal weighted cosine integral. -/
theorem integral_deriv_moment_le {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (η : ℝ) :
    ∫ b in (0 : ℝ)..(2 * π),
        |α * r * Real.cos η - (2 + α) * Real.cos (b + η)| ^ q *
          (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1) ≤
      gradP α q r * gradU α q + gradQ α q * gradV α q r := by
  set m : ℝ := q * (1 + α / 2) - 1
  have hbase_pos : ∀ b : ℝ, 0 < 1 + r ^ 2 + 2 * r * Real.cos b := fun b ↦ by
    nlinarith [Real.neg_one_le_cos b, sq_nonneg (1 - r)]
  have hcont_base : Continuous (fun b : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const fun b ↦
      Or.inl (hbase_pos b).ne'
  have hcont_cos : Continuous (fun b : ℝ ↦ |Real.cos (b + η)| ^ q) :=
    (continuous_abs.comp (Real.continuous_cos.comp
      (continuous_id.add continuous_const))).rpow_const fun _ ↦ Or.inr (by linarith)
  have hcont_lhs : Continuous (fun b : ℝ ↦
      |α * r * Real.cos η - (2 + α) * Real.cos (b + η)| ^ q *
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) :=
    ((continuous_abs.comp (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.add continuous_const))))).rpow_const
      fun _ ↦ Or.inr (by linarith)).mul hcont_base
  have h1_int : IntervalIntegrable
      (fun b : ℝ ↦ gradP α q r * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m) volume 0 (2 * π) :=
    (continuous_const.mul hcont_base).intervalIntegrable _ _
  have h2_int : IntervalIntegrable
      (fun b : ℝ ↦ gradQ α q * (|Real.cos (b + η)| ^ q *
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ m)) volume 0 (2 * π) :=
    (continuous_const.mul (hcont_cos.mul hcont_base)).intervalIntegrable _ _
  have hmono :
      ∫ b in (0 : ℝ)..(2 * π),
          |α * r * Real.cos η - (2 + α) * Real.cos (b + η)| ^ q *
            (1 + r ^ 2 + 2 * r * Real.cos b) ^ m ≤
        ∫ b in (0 : ℝ)..(2 * π),
          (gradP α q r * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m +
            gradQ α q * (|Real.cos (b + η)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ m)) :=
    intervalIntegral.integral_mono_on (by positivity) (hcont_lhs.intervalIntegrable _ _)
      (h1_int.add h2_int) fun b _ ↦ by
        linarith [mul_le_mul_of_nonneg_right (abs_sub_rpow_le hα hq hr0 hr1.le b η)
          (Real.rpow_nonneg (hbase_pos b).le m)]
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← weightedCosIntegral_eq_shift_add q m r η]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (integral_poisson_power_le_gradU hα hq hr0 hr1.le)
      (gradP_nonneg (by linarith) hr0))
    (mul_le_mul_of_nonneg_left (weightedCosIntegral_le_gradV hα hq hr0 hr1.le η)
      (gradQ_nonneg hα q))

end MomentBound

/-! ### 3. Main Theorem 1.2 Gradient Bounds for All $p \in [1, \infty]$ -/

section MainGradientBounds

private lemma ennreal_holderConjugate_of_real {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  ⟨by simpa using hpq.inv_add_inv_ennreal⟩

private lemma two_mul_planarWirtingerDerivBar_eq_expr (α : ℝ) {z ζ : ℂ}
    (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z =
      alphaKernelDerivExpr α z ζ := by
  rw [alphaKernelDerivExpr_def]
  exact two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz hζ

private lemma circleLpNorm_realDeriv_eq {α q : ℝ} (hα : -1 < α) (hq : 0 < q)
    {z : ℂ} (hz : z ∈ openUnitDisk) (τ : ℝ) :
    circleLpNorm (ENNReal.ofReal q) (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) =
      alphaPoissonNormConst α / (1 - ‖z‖ ^ 2) ^ (2 - 1 / q) *
        ((2 * π)⁻¹ * ∫ b in (0 : ℝ)..(2 * π),
          |α * ‖z‖ * Real.cos (τ - z.arg) - (2 + α) * Real.cos (b + (τ - z.arg))| ^ q *
            (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hc : 0 < alphaPoissonNormConst α := alphaPoissonNormConst_pos hα
  rw [circleLpNorm_eq_intervalIntegral hq
    (memLp_realDeriv_alphaPoissonKernel α (ENNReal.ofReal q) hz (unitCircleParam (-τ)))]
  have hpt : ∀ t : ℝ,
      ‖(((2 * planarWirtingerDerivBar
          (fun w ↦ (alphaPoissonKernel α (w * star (unitCircleParam t)) : ℂ)) z *
          unitCircleParam (-τ)).re : ℝ) : ℂ)‖ ^ q =
        |(alphaKernelDerivExpr α z (unitCircleParam t) *
          unitCircleParam (-τ)).re| ^ q := fun t ↦ by
    rw [two_mul_planarWirtingerDerivBar_eq_expr α hz (unitCircleParam_mem_unitCircleSet t),
      Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hpt]
  rw [integral_abs_re_alphaKernelDerivExpr_rpow_eq hα hz τ]
  have hint_nonneg : 0 ≤ (2 * π)⁻¹ * ∫ b in (0 : ℝ)..(2 * π),
      |α * ‖z‖ * Real.cos (τ - z.arg) - (2 + α) * Real.cos (b + (τ - z.arg))| ^ q *
        (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q * (1 + α / 2) - 1) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun b _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (poisson_base_nonneg ‖z‖ b) _))
  have hdiv0 : 0 ≤ alphaPoissonNormConst α ^ q / (1 - ‖z‖ ^ 2) ^ (2 * q - 1) :=
    div_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hM.le _)
  rw [Real.mul_rpow hdiv0 hint_nonneg,
    Real.div_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hq.ne', Real.rpow_one, ← Real.rpow_mul hM.le,
    show (2 * q - 1) * (1 / q) = 2 - 1 / q by field_simp [hq.ne']]

private lemma circleLpNorm_realDeriv_le {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    {z : ℂ} (hz : z ∈ openUnitDisk) (τ : ℝ) :
    circleLpNorm (ENNReal.ofReal q) (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) ≤
      gradBoundC α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (2 - 1 / q) := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [circleLpNorm_realDeriv_eq hα (by linarith) hz τ, gradBoundC_def, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (alphaPoissonNormConst_pos hα).le (Real.rpow_nonneg hM.le _))
  have hint_nonneg : 0 ≤ (2 * π)⁻¹ * ∫ b in (0 : ℝ)..(2 * π),
      |α * ‖z‖ * Real.cos (τ - z.arg) - (2 + α) * Real.cos (b + (τ - z.arg))| ^ q *
        (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q * (1 + α / 2) - 1) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun b _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (poisson_base_nonneg ‖z‖ b) _))
  exact Real.rpow_le_rpow hint_nonneg
    (mul_le_mul_of_nonneg_left (integral_deriv_moment_le hα hq (norm_nonneg z) hr1 (τ - z.arg))
      (by positivity)) (by positivity)

/-- Radial pointwise gradient bound for $1 < p < \infty$:
$$|D P_\alpha[f^\ast](z)| \le \frac{C_{\alpha, p}(|z|)}{(1 - |z|^2)^{1 + 1/p}} \|f^\ast\|_p.$$ -/
theorem theorem_due_prima {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundC α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        circleLpNorm (ENNReal.ofReal p) f := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ennreal_holderConjugate_of_real hpq
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hexp : 2 - 1 / q = 1 + 1 / p := by
    have h := hpq.inv_add_inv_eq_one
    simp only [one_div] at h ⊢; linarith
  refine norm_fderiv_alphaPoissonIntegral_le (q := ENNReal.ofReal q) hf hz
    (div_nonneg (gradBoundC_nonneg hα hpq.symm.lt.le (norm_nonneg z)) (Real.rpow_nonneg hM.le _))
    fun τ ↦ ?_
  rw [← hexp]
  exact circleLpNorm_realDeriv_le hα hpq.symm.lt.le hz τ

/-- Global-constant pointwise gradient bound for $1 < p < \infty$:
$$|D P_\alpha[f^\ast](z)| \le \frac{c_{\alpha, p}}{(1 - |z|^2)^{1 + 1/p}} \|f^\ast\|_p.$$ -/
theorem theorem_due_seconda {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundConst α q / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        circleLpNorm (ENNReal.ofReal p) f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) :=
    Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z]) _
  refine (theorem_due_prima hα hpq hf hz).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (circleLpNorm_nonneg _ _)
  exact div_le_div_of_nonneg_right
    (gradBoundC_le_gradBoundConst hα hpq.symm.lt.le (norm_nonneg z) hr1.le) hM.le

/-- Radial pointwise gradient bound for $p = \infty$ ($q = 1$):
$$|D P_\alpha[f^\ast](z)| \le \frac{C_{\alpha, \infty}(|z|)}{1 - |z|^2} \|f^\ast\|_\infty.$$ -/
theorem theorem_due_prima_top {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundC α 1 ‖z‖ / (1 - ‖z‖ ^ 2) * circleLpNorm ⊤ f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine norm_fderiv_alphaPoissonIntegral_le (p := ⊤) (q := 1) hf hz
    (div_nonneg (gradBoundC_nonneg hα le_rfl (norm_nonneg z)) hM.le) fun τ ↦ ?_
  have h := circleLpNorm_realDeriv_le hα le_rfl hz τ
  rw [ENNReal.ofReal_one, show (2 : ℝ) - 1 / 1 = 1 by norm_num, Real.rpow_one] at h
  exact h

/-- Global-constant pointwise gradient bound for $p = \infty$ ($q = 1$):
$$|D P_\alpha[f^\ast](z)| \le \frac{c_{\alpha, \infty}}{1 - |z|^2} \|f^\ast\|_\infty.$$ -/
theorem theorem_due_seconda_top {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundConst α 1 / (1 - ‖z‖ ^ 2) * circleLpNorm ⊤ f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine (theorem_due_prima_top hα hf hz).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (circleLpNorm_nonneg _ _)
  exact div_le_div_of_nonneg_right
    (gradBoundC_le_gradBoundConst hα le_rfl (norm_nonneg z) hr1.le) hM.le

/-- Radial pointwise gradient bound for $p = 1$ ($q = \infty$):
$$|D P_\alpha[f^\ast](z)| \le \frac{C_{\alpha, 1}(|z|)}{(1 - |z|^2)^2} \|f^\ast\|_1.$$ -/
theorem theorem_due_prima_one {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundCOne α ‖z‖ / (1 - ‖z‖ ^ 2) ^ 2 * circleLpNorm 1 f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hC : 0 ≤ gradBoundCOne α ‖z‖ / (1 - ‖z‖ ^ 2) ^ 2 :=
    div_nonneg (gradBoundCOne_nonneg hα (norm_nonneg z)) (pow_nonneg hM.le 2)
  refine norm_fderiv_alphaPoissonIntegral_le_of_integrable hf hz hC fun τ ↦ ?_
  refine circleLpNorm_top_le_of_ae hC
    (memLp_realDeriv_alphaPoissonKernel α ⊤ hz (unitCircleParam (-τ))).aestronglyMeasurable ?_
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [two_mul_planarWirtingerDerivBar_eq_expr α hz hζ, Complex.norm_real, Real.norm_eq_abs,
    gradBoundCOne_def]
  exact abs_re_alphaKernelDerivExpr_le_of_mem_unitCircleSet hα hz hζ τ

/-- Global-constant pointwise gradient bound for $p = 1$ ($q = \infty$):
$$|D P_\alpha[f^\ast](z)| \le \frac{c_{\alpha, 1}}{(1 - |z|^2)^2} \|f^\ast\|_1.$$ -/
theorem theorem_due_seconda_one {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
      gradBoundConstOne α / (1 - ‖z‖ ^ 2) ^ 2 * circleLpNorm 1 f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < (1 - ‖z‖ ^ 2) ^ 2 := pow_pos (by nlinarith [norm_nonneg z]) 2
  refine (theorem_due_prima_one hα hf hz).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (circleLpNorm_nonneg _ _)
  exact div_le_div_of_nonneg_right
    (gradBoundCOne_le_gradBoundConstOne hα (norm_nonneg z) hr1.le) hM.le

end MainGradientBounds

/-! ### 4. Sharp Origin Estimate for All $p \in [1, \infty]$ -/

section OriginEstimate

private lemma mul_sign_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    x * ((if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (q - 1)) = |x| ^ q := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)), abs_of_neg hx]
    have hadd := Real.rpow_add (neg_pos.mpr hx) 1 (q - 1)
    rw [Real.rpow_one, add_sub_cancel] at hadd
    calc x * (-1 * (-x) ^ (q - 1)) = (-x) * (-x) ^ (q - 1) := by ring
      _ = (-x) ^ q := hadd.symm
  · rw [zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h), one_mul, abs_of_pos hx]
    have hadd := Real.rpow_add hx 1 (q - 1)
    rw [Real.rpow_one, add_sub_cancel] at hadd
    exact hadd.symm

private lemma norm_sign_abs_rpow {q c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ‖((c * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (q - 1) : ℝ) : ℂ)‖ =
      c * |x| ^ (q - 1) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hsgn : |if 0 ≤ x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  rw [hsgn, mul_one]

/-- Construct a unit-norm $L^p(\mathbb{T})$ extremal attaining Hölder equality against a bounded
measurable real kernel $g$ on the unit circle. -/
private lemma exists_holder_extremal {p q : ℝ} (hpq : p.HolderConjugate q)
    {g : ℂ → ℝ} (hg_meas : AEStronglyMeasurable g unitCircleMeasure)
    {B : ℝ} (hg_bound : ∀ᵐ ζ ∂unitCircleMeasure, |g ζ| ≤ B)
    {M : ℝ} (hM_eq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |g (unitCircleParam t)| ^ q = M)
    (hM_pos : 0 < M) :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      ∫ ζ, ((g ζ : ℝ) : ℂ) * f ζ ∂unitCircleMeasure = ((M ^ (1 / q) : ℝ) : ℂ) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  set c : ℝ := M ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM_pos _
  let f : ℂ → ℂ := fun ζ ↦
    ((c * (if 0 ≤ g ζ then (1 : ℝ) else -1) * |g ζ| ^ (q - 1) : ℝ) : ℂ)
  have hf_meas : AEStronglyMeasurable f unitCircleMeasure := by
    let Φ : ℝ → ℂ := fun x ↦ ((c * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (q - 1) : ℝ) : ℂ)
    have hΦ : Measurable Φ := by
      have hm1 : Measurable (fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else -1) :=
        Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const
      have hm2 : Measurable (fun x : ℝ ↦ |x| ^ (q - 1)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hpq.symm.lt])).measurable
      exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hm1).mul hm2)
    exact (hΦ.comp_aemeasurable hg_meas.aemeasurable).aestronglyMeasurable
  have hf_mem : MemLp f (ENNReal.ofReal p) unitCircleMeasure := by
    refine MemLp.of_bound hf_meas (c * B ^ (q - 1)) ?_
    filter_upwards [hg_bound] with ζ hζ
    rw [norm_sign_abs_rpow hc_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hζ (by linarith [hpq.symm.lt])) hc_pos.le
  have hf_norm : circleLpNorm (ENNReal.ofReal p) f = 1 := by
    rw [circleLpNorm_eq_intervalIntegral hpq.pos hf_mem]
    have hpt : ∀ t : ℝ, ‖f (unitCircleParam t)‖ ^ p =
        M⁻¹ * |g (unitCircleParam t)| ^ q := fun t ↦ by
      dsimp only [f]
      rw [norm_sign_abs_rpow hc_pos.le,
        Real.mul_rpow hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpq.symm.sub_one_mul_conj]
      congr 1
      dsimp only [c]
      rw [← Real.rpow_mul hM_pos.le, neg_mul, one_div_mul_cancel hpq.ne_zero, Real.rpow_neg_one]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc, hM_eq, inv_mul_cancel₀ hM_pos.ne',
      Real.one_rpow]
  have hf_int : ∫ ζ, ((g ζ : ℝ) : ℂ) * f ζ ∂unitCircleMeasure = ((M ^ (1 / q) : ℝ) : ℂ) := by
    rw [integral_unitCircleMeasure_eq]
    have hpt : ∀ t : ℝ, ((g (unitCircleParam t) : ℝ) : ℂ) * f (unitCircleParam t) =
        ((c * |g (unitCircleParam t)| ^ q : ℝ) : ℂ) := fun t ↦ by
      dsimp only [f]
      rw [← Complex.ofReal_mul]
      congr 1
      calc g (unitCircleParam t) *
              (c * (if 0 ≤ g (unitCircleParam t) then 1 else -1) *
                |g (unitCircleParam t)| ^ (q - 1))
          = c * (g (unitCircleParam t) *
              ((if 0 ≤ g (unitCircleParam t) then 1 else -1) *
                |g (unitCircleParam t)| ^ (q - 1))) := by ring
        _ = c * |g (unitCircleParam t)| ^ q := by rw [mul_sign_abs_rpow hpq.symm.lt]
    simp_rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    have hval : (2 * π)⁻¹ * (c * ∫ t in (0 : ℝ)..(2 * π), |g (unitCircleParam t)| ^ q) =
        c * M := by rw [← hM_eq]; ring
    rw [hval]
    dsimp only [c]
    have h1 := Real.rpow_add hM_pos (-(1 / p)) 1
    rw [Real.rpow_one] at h1
    rw [← h1]
    congr 1
    have hsub := hpq.one_sub_inv
    simp only [one_div] at hsub ⊢
    linarith
  exact ⟨f, hf_mem, hf_norm, hf_int⟩

private lemma re_unitCircleParam (t : ℝ) : (unitCircleParam t).re = Real.cos t := by
  rw [unitCircleParam_def, mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im]
  ring

private lemma re_unitCircleParam_mul_neg (t τ : ℝ) :
    (unitCircleParam t * unitCircleParam (-τ)).re = Real.cos (t - τ) := by
  have hmul : unitCircleParam t * unitCircleParam (-τ) = unitCircleParam (t - τ) := by
    rw [unitCircleParam_def, unitCircleParam_def, unitCircleParam_def, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hmul, re_unitCircleParam]

private lemma circleLpNorm_realDeriv_zero {α q : ℝ} (hα : -1 < α) (hq : 0 < q) (τ : ℝ) :
    circleLpNorm (ENNReal.ofReal q) (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) 0 *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) =
      (2 + α) * alphaPoissonNormConst α *
        (Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2))) ^ (1 / q) := by
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  have h2α : 0 < 2 + α := by linarith
  have hc : 0 < alphaPoissonNormConst α := alphaPoissonNormConst_pos hα
  rw [circleLpNorm_eq_intervalIntegral hq
    (memLp_realDeriv_alphaPoissonKernel α (ENNReal.ofReal q) hz0 (unitCircleParam (-τ)))]
  have hpt : ∀ t : ℝ,
      ‖(((2 * planarWirtingerDerivBar
          (fun w ↦ (alphaPoissonKernel α (w * star (unitCircleParam t)) : ℂ)) 0 *
          unitCircleParam (-τ)).re : ℝ) : ℂ)‖ ^ q =
        ((2 + α) * alphaPoissonNormConst α) ^ q * |Real.cos (t - τ)| ^ q := fun t ↦ by
    rw [two_mul_planarWirtingerDerivBar_eq_expr α hz0 (unitCircleParam_mem_unitCircleSet t),
      alphaKernelDerivExpr_zero, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_unitCircleParam_mul_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (mul_pos hc h2α), mul_comm (alphaPoissonNormConst α),
      Real.mul_rpow (mul_pos h2α hc).le (abs_nonneg _)]
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun t : ℝ ↦ |Real.cos t| ^ q) (2 * π) := fun t ↦ by
    dsimp only; rw [Real.cos_add_two_pi]
  have hshift : ∫ t in (0 : ℝ)..(2 * π), |Real.cos (t - τ)| ^ q =
      ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| ^ q := by
    simpa [sub_eq_add_neg] using integral_zero_two_pi_add_shift hper (-τ)
  rw [hshift, ← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc,
    integral_abs_cos_rpow_zero_two_pi (by linarith : -1 < q)]
  have hGpos : 0 < Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos h2α hc).le _) hGpos.le,
    ← Real.rpow_mul (mul_pos h2α hc).le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Sharp origin differential bound for $1 < p < \infty$:
$$|D P_\alpha[f^\ast](0)| \le (2 + \alpha) c_\alpha
  \left(\frac{\Gamma((1 + q)/2)}{\sqrt{\pi}\Gamma((2 + q)/2)}\right)^{1/q} \|f^\ast\|_p.$$ -/
theorem theorem_due_origin {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ ≤
      (2 + α) * alphaPoissonNormConst α *
        (Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2))) ^ (1 / q) *
        circleLpNorm (ENNReal.ofReal p) f := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ennreal_holderConjugate_of_real hpq
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  have hGpos : 0 < Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith [hpq.symm.pos]))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
        (Real.Gamma_pos_of_pos (by linarith [hpq.symm.pos])))
  have hC : 0 ≤ (2 + α) * alphaPoissonNormConst α *
      (Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2))) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (by linarith) (alphaPoissonNormConst_pos hα).le)
      (Real.rpow_nonneg hGpos.le _)
  refine norm_fderiv_alphaPoissonIntegral_le (q := ENNReal.ofReal q) hf hz0 hC fun τ ↦ ?_
  exact (circleLpNorm_realDeriv_zero hα hpq.symm.pos τ).le

/-- Sharpness of the origin differential estimate for $1 < p < \infty$. -/
theorem theorem_due_origin_sharp {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q) :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ =
        (2 + α) * alphaPoissonNormConst α *
          (Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2))) ^ (1 / q) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  set Iq : ℝ := Real.Gamma ((1 + q) / 2) / (Real.sqrt π * Real.Gamma ((2 + q) / 2))
  have hIq_pos : 0 < Iq :=
    div_pos (Real.Gamma_pos_of_pos (by linarith [hpq.symm.pos]))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
        (Real.Gamma_pos_of_pos (by linarith [hpq.symm.pos])))
  have hM_eq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |(unitCircleParam t).re| ^ q = Iq := by
    simp_rw [re_unitCircleParam]
    exact integral_abs_cos_rpow_zero_two_pi (by linarith [hpq.symm.pos])
  have hg_bound : ∀ᵐ ζ ∂unitCircleMeasure, |ζ.re| ≤ 1 := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    exact (Complex.abs_re_le_norm ζ).trans_eq (mem_unitCircleSet_iff.mp hζ)
  obtain ⟨f, hf_mem, hf_norm, hf_int_eq⟩ := exists_holder_extremal hpq
    Complex.continuous_re.aestronglyMeasurable hg_bound hM_eq hIq_pos
  have hf_int : Integrable f unitCircleMeasure :=
    hf_mem.integrable (by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le)
  have hdir : ‖fderiv ℝ (alphaPoissonIntegral α f) 0 1‖ =
      (2 + α) * alphaPoissonNormConst α * Iq ^ (1 / q) := by
    rw [fderiv_alphaPoissonIntegral_apply α hf_int hz0 1]
    have hae : (fun ζ ↦ ((2 * planarWirtingerDerivBar
          (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) 0 * star (1 : ℂ)).re : ℂ) * f ζ) =ᵐ[
          unitCircleMeasure]
        fun ζ ↦ (((2 + α) * alphaPoissonNormConst α : ℝ) : ℂ) * (((ζ.re : ℝ) : ℂ) * f ζ) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      rw [two_mul_planarWirtingerDerivBar_eq_expr α hz0 hζ, alphaKernelDerivExpr_zero, star_one,
        mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      push_cast; ring
    rw [integral_congr_ae hae, integral_const_mul, hf_int_eq, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (alphaPoissonNormConst_pos hα).le) (Real.rpow_nonneg hIq_pos.le _))]
  refine ⟨f, hf_mem, hf_norm, le_antisymm ?_ ?_⟩
  · simpa [hf_norm] using theorem_due_origin hα hpq hf_mem
  · simpa [hdir] using (fderiv ℝ (alphaPoissonIntegral α f) 0).le_opNorm 1

private lemma integral_abs_cos_zero_two_pi_scaled :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |Real.cos t| = 2 / π := by
  have h := integral_abs_cos_rpow_zero_two_pi (q := 1) (by norm_num)
  simp only [Real.rpow_one] at h
  rw [h, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
    show (2 + (1 : ℝ)) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_one,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_pos.ne']
  linarith [hpi]

/-- Sharp origin differential bound for $p = \infty$ ($q = 1$):
$$|D P_\alpha[f^\ast](0)| \le (2 + \alpha) c_\alpha \frac{2}{\pi} \|f^\ast\|_\infty.$$ -/
theorem theorem_due_origin_top {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ ≤
      (2 + α) * alphaPoissonNormConst α * (2 / π) * circleLpNorm ⊤ f := by
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  have hC : 0 ≤ (2 + α) * alphaPoissonNormConst α * (2 / π) :=
    mul_nonneg (mul_nonneg (by linarith) (alphaPoissonNormConst_pos hα).le) (by positivity)
  refine norm_fderiv_alphaPoissonIntegral_le (p := ⊤) (q := 1) hf hz0 hC fun τ ↦ ?_
  have h := circleLpNorm_realDeriv_zero hα one_pos τ
  have hgamma : Real.Gamma ((1 + (1 : ℝ)) / 2) /
      (Real.sqrt π * Real.Gamma ((2 + (1 : ℝ)) / 2)) = 2 / π := by
    rw [← integral_abs_cos_rpow_zero_two_pi (q := 1) (by norm_num)]
    simpa [Real.rpow_one] using integral_abs_cos_zero_two_pi_scaled
  rw [ENNReal.ofReal_one, hgamma, div_one, Real.rpow_one] at h
  exact h.le

/-- Sharpness of the origin differential estimate for $p = \infty$. -/
theorem theorem_due_origin_top_sharp {α : ℝ} (hα : -1 < α) :
    ∃ f : ℂ → ℂ,
      MemLp f ⊤ unitCircleMeasure ∧
      circleLpNorm ⊤ f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ =
        (2 + α) * alphaPoissonNormConst α * (2 / π) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  let f : ℂ → ℂ := fun ζ ↦ if 0 ≤ ζ.re then (1 : ℂ) else -1
  have hf_meas : AEStronglyMeasurable f unitCircleMeasure :=
    (Measurable.ite (measurableSet_le measurable_const Complex.continuous_re.measurable)
      measurable_const measurable_const).aestronglyMeasurable
  have hf_pt_norm : ∀ ζ : ℂ, ‖f ζ‖ = 1 := fun ζ ↦ by dsimp only [f]; split_ifs <;> simp
  have hf_mem : MemLp f ⊤ unitCircleMeasure :=
    MemLp.of_bound hf_meas 1 (Filter.Eventually.of_forall fun ζ ↦ (hf_pt_norm ζ).le)
  have hf_norm : circleLpNorm ⊤ f = 1 := by
    refine le_antisymm (circleLpNorm_top_le_of_ae zero_le_one hf_meas
      (Filter.Eventually.of_forall fun ζ ↦ (hf_pt_norm ζ).le)) ?_
    obtain ⟨ζ, hζ⟩ := (ae_norm_le_circleLpNorm_top hf_mem).exists
    rwa [hf_pt_norm ζ] at hζ
  have hf_int : Integrable f unitCircleMeasure := hf_mem.integrable le_top
  have hdir : ‖fderiv ℝ (alphaPoissonIntegral α f) 0 1‖ =
      (2 + α) * alphaPoissonNormConst α * (2 / π) := by
    rw [fderiv_alphaPoissonIntegral_apply α hf_int hz0 1, integral_unitCircleMeasure_eq]
    have hpt : ∀ t : ℝ,
        ((2 * planarWirtingerDerivBar
          (fun w ↦ (alphaPoissonKernel α (w * star (unitCircleParam t)) : ℂ)) 0 *
          star (1 : ℂ)).re : ℂ) * f (unitCircleParam t) =
        (((2 + α) * alphaPoissonNormConst α * |Real.cos t| : ℝ) : ℂ) := fun t ↦ by
      rw [two_mul_planarWirtingerDerivBar_eq_expr α hz0 (unitCircleParam_mem_unitCircleSet t),
        alphaKernelDerivExpr_zero, star_one, mul_one, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, re_unitCircleParam]
      dsimp only [f]
      rw [re_unitCircleParam]
      split_ifs with hcos
      · rw [mul_one, abs_of_nonneg hcos]; push_cast; ring
      · rw [abs_of_neg (lt_of_not_ge hcos)]; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.real_smul, ← Complex.ofReal_mul]
    rw [show (2 * π)⁻¹ * ((2 + α) * alphaPoissonNormConst α *
        ∫ t in (0 : ℝ)..(2 * π), |Real.cos t|) =
        (2 + α) * alphaPoissonNormConst α * (2 / π) by
      rw [← integral_abs_cos_zero_two_pi_scaled]; ring,
      Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (alphaPoissonNormConst_pos hα).le) (by positivity))]
  refine ⟨f, hf_mem, hf_norm, le_antisymm ?_ ?_⟩
  · simpa [hf_norm] using theorem_due_origin_top hα hf_mem
  · simpa [hdir] using (fderiv ℝ (alphaPoissonIntegral α f) 0).le_opNorm 1

/-- Sharp origin differential bound for $p = 1$:
$$|D P_\alpha[f^\ast](0)| \le (2 + \alpha) c_\alpha \|f^\ast\|_1.$$ -/
theorem theorem_due_origin_one {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure) :
    ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ ≤
      (2 + α) * alphaPoissonNormConst α * circleLpNorm 1 f := by
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  simpa [gradBoundCOne_def, mul_comm (alphaPoissonNormConst α)] using
    theorem_due_prima_one hα hf hz0

/-- Sharpness of the origin differential estimate for $p = 1$. -/
theorem theorem_due_origin_one_sharp {α : ℝ} (hα : -1 < α) :
    ∀ ε > 0, ∃ f : ℂ → ℂ,
      Integrable f unitCircleMeasure ∧
      circleLpNorm 1 f = 1 ∧
      (2 + α) * alphaPoissonNormConst α - ε < ‖fderiv ℝ (alphaPoissonIntegral α f) 0‖ := by
  intro ε hε
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hz0 : (0 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; simp
  set C : ℝ := (2 + α) * alphaPoissonNormConst α
  have hC : 0 < C := mul_pos (by linarith) (alphaPoissonNormConst_pos hα)
  set δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  let g : ℂ → ℝ := fun ζ ↦ max (0 : ℝ) (1 - ‖ζ - 1‖ / δ)
  have hg_cont : Continuous g :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const δ))
  have hg_nonneg : ∀ ζ : ℂ, 0 ≤ g ζ := fun _ ↦ le_max_left _ _
  have hg_le1 : ∀ ζ : ℂ, g ζ ≤ 1 := fun ζ ↦
    max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (ζ - 1)) hδ.le])
  set cI : ℝ := ∫ ζ, g ζ ∂unitCircleMeasure
  have hcI_pos : 0 < cI := by
    dsimp only [cI]
    rw [integral_unitCircleMeasure_eq, smul_eq_mul]
    refine mul_pos (by positivity) ?_
    have h0 : (0 : ℝ) = ∫ _ in (0 : ℝ)..(2 * π), (0 : ℝ) := by simp
    conv_lhs => rw [h0]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) continuousOn_const
      (hg_cont.comp continuous_unitCircleParam).continuousOn (fun t _ ↦ hg_nonneg _)
      ⟨0, ⟨le_rfl, by positivity⟩, by simp [unitCircleParam_def, g]⟩
  let f : ℂ → ℂ := fun ζ ↦ ((cI⁻¹ * g ζ : ℝ) : ℂ)
  have hf_int : Integrable f unitCircleMeasure := by
    have hcont : Continuous f := Complex.continuous_ofReal.comp (continuous_const.mul hg_cont)
    refine (MemLp.of_bound hcont.aestronglyMeasurable cI⁻¹ ?_).integrable le_rfl
    refine Filter.Eventually.of_forall fun ζ ↦ ?_
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcI_pos.le)
      (hg_nonneg ζ))]
    simpa using mul_le_mul_of_nonneg_left (hg_le1 ζ) (inv_nonneg.mpr hcI_pos.le)
  have hf_norm : circleLpNorm 1 f = 1 := by
    rw [circleLpNorm_one_eq_intervalIntegral hf_int]
    have hpt : ∀ t : ℝ, ‖f (unitCircleParam t)‖ = cI⁻¹ * g (unitCircleParam t) := fun t ↦ by
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg _))]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc, ← smul_eq_mul (2 * π)⁻¹,
      ← integral_unitCircleMeasure_eq g, inv_mul_cancel₀ hcI_pos.ne']
  have hre_f : Integrable (fun ζ : ℂ ↦ cI⁻¹ * g ζ) unitCircleMeasure :=
    (Complex.reCLM.integrable_comp hf_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hre_prod : Integrable (fun ζ : ℂ ↦ ζ.re * (cI⁻¹ * g ζ)) unitCircleMeasure := by
    refine (MemLp.of_bound (Complex.continuous_re.mul
      (continuous_const.mul hg_cont)).aestronglyMeasurable cI⁻¹ ?_).integrable le_rfl
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    change ‖ζ.re * (cI⁻¹ * g ζ)‖ ≤ cI⁻¹
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg ζ))]
    have hre1 : |ζ.re| ≤ 1 := (Complex.abs_re_le_norm ζ).trans_eq (mem_unitCircleSet_iff.mp hζ)
    calc |ζ.re| * (cI⁻¹ * g ζ) ≤ 1 * (cI⁻¹ * 1) :=
          mul_le_mul hre1 (mul_le_mul_of_nonneg_left (hg_le1 ζ) (inv_nonneg.mpr hcI_pos.le))
            (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg ζ)) zero_le_one
      _ = cI⁻¹ := by ring
  have hlow_pt : ∀ ζ : ℂ, (1 - δ) * (cI⁻¹ * g ζ) ≤ ζ.re * (cI⁻¹ * g ζ) := fun ζ ↦ by
    by_cases hgz : g ζ = 0
    · simp [hgz]
    · have h1 : 0 < 1 - ‖ζ - 1‖ / δ := by
        by_contra hle; push Not at hle
        exact hgz (max_eq_left hle)
      have hlt : ‖ζ - 1‖ < δ := (div_lt_one hδ).mp (by linarith)
      have habs : |ζ.re - 1| ≤ ‖ζ - 1‖ := by simpa using Complex.abs_re_le_norm (ζ - 1)
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp habs).1])
        (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg ζ))
  have hint_ge : 1 - δ ≤ ∫ ζ, ζ.re * (cI⁻¹ * g ζ) ∂unitCircleMeasure := by
    have hlhs : ∫ ζ, (1 - δ) * (cI⁻¹ * g ζ) ∂unitCircleMeasure = 1 - δ := by
      rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hcI_pos.ne', mul_one]
    rw [← hlhs]
    exact integral_mono (hre_f.const_mul _) hre_prod hlow_pt
  have hdir_val : fderiv ℝ (alphaPoissonIntegral α f) 0 1 =
      ((C * ∫ ζ, ζ.re * (cI⁻¹ * g ζ) ∂unitCircleMeasure : ℝ) : ℂ) := by
    rw [fderiv_alphaPoissonIntegral_apply α hf_int hz0 1]
    have hae : (fun ζ ↦ ((2 * planarWirtingerDerivBar
          (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) 0 * star (1 : ℂ)).re : ℂ) * f ζ) =ᵐ[
          unitCircleMeasure]
        fun ζ ↦ ((C * (ζ.re * (cI⁻¹ * g ζ)) : ℝ) : ℂ) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      rw [two_mul_planarWirtingerDerivBar_eq_expr α hz0 hζ, alphaKernelDerivExpr_zero, star_one,
        mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [f, C]; rw [← Complex.ofReal_mul]; congr 1; ring
    rw [integral_congr_ae hae,
      show (fun ζ ↦ ((C * (ζ.re * (cI⁻¹ * g ζ)) : ℝ) : ℂ)) =
        fun ζ ↦ Complex.ofRealCLM (C * (ζ.re * (cI⁻¹ * g ζ))) from rfl,
      Complex.ofRealCLM.integral_comp_comm (hre_prod.const_mul C), integral_const_mul]
    rfl
  refine ⟨f, hf_int, hf_norm, ?_⟩
  have hlow : C - ε < ‖fderiv ℝ (alphaPoissonIntegral α f) 0 1‖ := by
    rw [hdir_val, Complex.norm_real, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left hint_ge hC.le
    have hCδ : C * (1 - δ) = C - ε / 2 := by dsimp only [δ]; field_simp [hC.ne']
    exact lt_of_lt_of_le (by linarith) ((by linarith : C - ε / 2 ≤ _).trans (le_abs_self _))
  exact hlow.trans_le (by simpa using (fderiv ℝ (alphaPoissonIntegral α f) 0).le_opNorm 1)

end OriginEstimate

/-! ### 5. Continuity and Asymptotic Sharpness as $\alpha \to 0$ -/

section AsymptoticSharpness

private lemma tendsto_ite_of_same_limit {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {P : α → Prop} [DecidablePred P] {f g : α → β} {L : β}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 L)) :
    Tendsto (fun x ↦ if P x then f x else g x) l (𝓝 L) := by
  rw [_root_.tendsto_nhds] at hf hg ⊢
  intro s hs hLs
  filter_upwards [hf s hs hLs, hg s hs hLs] with x hfx hgx
  simp only [Set.mem_preimage] at hfx hgx ⊢
  split_ifs <;> assumption

private lemma continuousAt_gamma_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt

private lemma intervalIntegrable_abs_cos_half_rpow_neg_half :
    IntervalIntegrable (fun b : ℝ ↦ |Real.cos (b / 2)| ^ (-(1 / 2) : ℝ)) volume 0 (2 * π) := by
  have hpi2 : 0 ≤ π / 2 := by positivity
  have hq1 : IntervalIntegrable (fun u : ℝ ↦ |Real.cos u| ^ (-(1 / 2) : ℝ)) volume 0 (π / 2) := by
    refine (Real.intervalIntegrable_cos_rpow (α := -(1 / 2 : ℝ)) (by norm_num) ⟨by linarith, hpi2⟩
      ⟨by linarith, le_rfl⟩).congr fun u hu ↦ ?_
    rw [uIoc_of_le hpi2] at hu
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩)]
  have hq2 : IntervalIntegrable (fun u : ℝ ↦ |Real.cos u| ^ (-(1 / 2) : ℝ)) volume (π / 2) π := by
    have hc := hq1.comp_sub_left π
    have hsub : (fun x : ℝ ↦ |Real.cos (π - x)| ^ (-(1 / 2) : ℝ)) =
        fun x : ℝ ↦ |Real.cos x| ^ (-(1 / 2) : ℝ) := by ext x; simp [Real.cos_pi_sub]
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at hc
    exact by simpa [hsub] using hc.symm
  have hcomp := (hq1.trans hq2).comp_mul_left (c := (1 / 2 : ℝ))
  rw [show (0 : ℝ) / (1 / 2) = 0 by norm_num, show π / (1 / 2) = 2 * π by ring] at hcomp
  simpa [div_eq_mul_inv, mul_comm] using hcomp

private lemma two_add_two_cos_eq_four_cos_half_sq (b : ℝ) :
    1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b = 4 * |Real.cos (b / 2)| ^ 2 := by
  have hc := Real.cos_two_mul (b / 2)
  rw [show 2 * (b / 2) = b by ring] at hc
  rw [sq_abs]; linarith

private lemma two_add_two_cos_pos_of_ne_pi {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) (2 * π)) (hne : b ≠ π) :
    0 < 1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b := by
  rw [two_add_two_cos_eq_four_cos_half_sq]
  have hcos_ne : Real.cos (b / 2) ≠ 0 := by
    intro hzero
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.cos (b / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith⟩
      linarith
    · have hpos : 0 < Real.cos (π - b / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.2], by linarith⟩
      rw [Real.cos_pi_sub] at hpos; linarith
  positivity

private lemma rpow_le_const_add_neg_quarter {B m mhi : ℝ} (hB : 0 < B) (hB4 : B ≤ 4)
    (hmhi0 : 0 ≤ mhi) (hmlo : -(1 / 4 : ℝ) ≤ m) (hmhi : m ≤ mhi) :
    B ^ m ≤ (4 : ℝ) ^ mhi + B ^ (-(1 / 4) : ℝ) := by
  rcases le_or_gt 1 B with hB1 | hB1
  · have h1 := (Real.rpow_le_rpow_of_exponent_le hB1 hmhi).trans
      (Real.rpow_le_rpow hB.le hB4 hmhi0)
    linarith [Real.rpow_nonneg hB.le (-(1 / 4) : ℝ)]
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hB hB1.le hmlo
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) mhi]

private lemma tendsto_weightedCosIntegral_alpha_zero {q r : ℝ} (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : ℝ) :
    Tendsto (fun α : ℝ ↦ weightedCosIntegral q (q * (1 + α / 2) - 1) r y) (𝓝 0)
      (𝓝 (weightedCosIntegral q (q - 1) r y)) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  rw [show q - 1 = q * (1 + (0 : ℝ) / 2) - 1 by ring]
  simp_rw [weightedCosIntegral_eq_shift_add, intervalIntegral.integral_of_le h2pi]
  let G : ℝ → ℝ → ℝ := fun α b ↦
    |Real.cos (b + y)| ^ q * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)
  have hIoo : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  set mhi : ℝ := max (q * (5 / 4) - 1) 0
  have hmhi0 : 0 ≤ mhi := le_max_right _ _
  have hm_bounds : ∀ α ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      -(1 / 4 : ℝ) ≤ q * (1 + α / 2) - 1 ∧ q * (1 + α / 2) - 1 ≤ mhi := fun α hα ↦
    ⟨by nlinarith [hα.1], (by nlinarith [hα.2] : q * (1 + α / 2) - 1 ≤ q * (5 / 4) - 1).trans
      (le_max_left _ _)⟩
  have hcos_le : ∀ b : ℝ, |Real.cos (b + y)| ^ q ≤ 1 := fun b ↦ by
    simpa [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) (Real.abs_cos_le_one (b + y))
      (by linarith : 0 ≤ q)
  have hmeas : ∀ᶠ α in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (G α) (volume.restrict (Ioc 0 (2 * π))) := by
    refine Filter.Eventually.of_forall fun α ↦ ?_
    have hm1 : Measurable (fun b : ℝ ↦ |Real.cos (b + y)| ^ q) :=
      ((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_id.add continuous_const))).rpow_const fun _ ↦ Or.inr (by linarith)).measurable
    have hm2 : Measurable (fun b : ℝ ↦
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)) :=
      (continuous_const.add (continuous_const.mul Real.continuous_cos)).measurable.pow_const _
    exact (hm1.mul hm2).aestronglyMeasurable
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · have hae_ne : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
        b ∈ Ioc (0 : ℝ) (2 * π) ∧ b ≠ π := by
      have hne : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), b ≠ π := by
        rw [ae_iff, show {b : ℝ | ¬b ≠ π} = {π} by ext b; simp]
        have hle : volume.restrict (Ioc (0 : ℝ) (2 * π)) {π} ≤ volume {π} :=
          Measure.restrict_apply_le _ _
        simp only [Real.volume_singleton] at hle
        exact nonpos_iff_eq_zero.mp hle
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with b h1 h2 using ⟨h1, h2⟩
    have hlim : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
        Tendsto (fun α : ℝ ↦ G α b) (𝓝 0) (𝓝 (G 0 b)) := by
      filter_upwards [hae_ne] with b ⟨hb, hne⟩
      have hpos := two_add_two_cos_pos_of_ne_pi hb hne
      exact (continuousAt_const.mul (continuousAt_const.rpow
        (by fun_prop : ContinuousAt (fun α : ℝ ↦ q * (1 + α / 2) - 1) 0)
        (Or.inl hpos.ne'))).tendsto
    let bound : ℝ → ℝ := fun b ↦
      (4 : ℝ) ^ mhi + (4 : ℝ) ^ (-(1 / 4) : ℝ) * |Real.cos (b / 2)| ^ (-(1 / 2) : ℝ)
    have hbound_int : Integrable bound (volume.restrict (Ioc 0 (2 * π))) :=
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp
          (intervalIntegrable_abs_cos_half_rpow_neg_half.const_mul _))
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hmeas ?_ hbound_int hlim
    filter_upwards [hIoo] with α hα
    filter_upwards [hae_ne] with b ⟨hb, hne⟩
    have hpos := two_add_two_cos_pos_of_ne_pi hb hne
    obtain ⟨hmlo, hmhi_le⟩ := hm_bounds α hα
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))]
    have hrpow_le := rpow_le_const_add_neg_quarter hpos (by linarith [Real.cos_le_one b])
      hmhi0 hmlo hmhi_le
    have hrew : (1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos b) ^ (-(1 / 4) : ℝ) =
        (4 : ℝ) ^ (-(1 / 4) : ℝ) * |Real.cos (b / 2)| ^ (-(1 / 2) : ℝ) := by
      rw [two_add_two_cos_eq_four_cos_half_sq, Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast |Real.cos (b / 2)| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; norm_num
    rw [hrew] at hrpow_le
    simpa only [one_mul] using mul_le_mul (hcos_le b) hrpow_le (Real.rpow_nonneg hpos.le _)
      zero_le_one
  · have hbase_pos : ∀ b : ℝ, 0 < 1 + r ^ 2 + 2 * r * Real.cos b := fun b ↦ by
      nlinarith [Real.neg_one_le_cos b, sq_nonneg (1 - r)]
    have hlim : ∀ᵐ b ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
        Tendsto (fun α : ℝ ↦ G α b) (𝓝 0) (𝓝 (G 0 b)) :=
      Filter.Eventually.of_forall fun b ↦
        (continuousAt_const.mul (continuousAt_const.rpow
          (by fun_prop : ContinuousAt (fun α : ℝ ↦ q * (1 + α / 2) - 1) 0)
          (Or.inl (hbase_pos b).ne'))).tendsto
    set C : ℝ := (4 : ℝ) ^ mhi + ((1 - r) ^ 2) ^ (-(1 / 4) : ℝ)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ C) hmeas ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hlim
    filter_upwards [hIoo] with α hα
    refine Filter.Eventually.of_forall fun b ↦ ?_
    obtain ⟨hmlo, hmhi_le⟩ := hm_bounds α hα
    have hpos := hbase_pos b
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpos.le _))]
    have h1 := rpow_le_const_add_neg_quarter hpos (by nlinarith [Real.cos_le_one b])
      hmhi0 hmlo hmhi_le
    have h2 : (1 + r ^ 2 + 2 * r * Real.cos b) ^ (-(1 / 4) : ℝ) ≤
        ((1 - r) ^ 2) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith) 2)
        (by nlinarith [Real.neg_one_le_cos b]) (by norm_num)
    simpa only [one_mul] using mul_le_mul (hcos_le b) (by linarith : _ ≤ C)
      (Real.rpow_nonneg hpos.le _) zero_le_one

private lemma tendsto_gradV_zero {q r : ℝ} (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (fun α : ℝ ↦ gradV α q r) (𝓝 0) (𝓝 (gradV 0 q r)) := by
  have hpi2 := tendsto_weightedCosIntegral_alpha_zero hq hr0 hr1 (π / 2)
  have hzero := tendsto_weightedCosIntegral_alpha_zero hq hr0 hr1 0
  have hm_cont : Tendsto (fun α : ℝ ↦ q * (1 + α / 2) - 1) (𝓝 0) (𝓝 (q - 1)) := by
    simpa using (by fun_prop : Continuous fun α : ℝ ↦ q * (1 + α / 2) - 1).tendsto 0
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [show gradV 0 1 r = weightedCosIntegral 1 0 r 0 by
      rw [gradV_def, show (1 : ℝ) * (1 + 0 / 2) - 1 = 0 by norm_num]
      split_ifs <;> simp [weightedCosIntegral_eq_const_of_m_eq_zero]]
    have hpi2' : Tendsto (fun α : ℝ ↦ weightedCosIntegral 1 (1 * (1 + α / 2) - 1) r (π / 2))
        (𝓝 0) (𝓝 (weightedCosIntegral 1 0 r 0)) := by
      simpa [weightedCosIntegral_eq_const_of_m_eq_zero] using hpi2
    have hzero' : Tendsto (fun α : ℝ ↦ weightedCosIntegral 1 (1 * (1 + α / 2) - 1) r 0)
        (𝓝 0) (𝓝 (weightedCosIntegral 1 0 r 0)) := by simpa using hzero
    simpa only [gradV_def] using tendsto_ite_of_same_limit hpi2' hzero'
  · rcases lt_trichotomy q 2 with hq2 | rfl | hq2
    · rw [show gradV 0 q r = weightedCosIntegral q (q - 1) r (π / 2) by
        rw [gradV_def, show q * (1 + (0 : ℝ) / 2) - 1 = q - 1 by ring,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h]]
      refine hpi2.congr' ?_
      filter_upwards [hm_cont.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < q - 1)
        (by linarith : q - 1 < 1))] with α hα
      rw [gradV_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα.1.le, hα.2.le⟩ h]
    · rw [show gradV 0 2 r = weightedCosIntegral 2 1 r 0 by
        rw [gradV_def, show (2 : ℝ) * (1 + 0 / 2) - 1 = 1 by norm_num]
        split_ifs
        · exact weightedCosIntegral_eq_const_of_m_eq_one (by norm_num) r (π / 2)
        · rfl]
      rw [show (2 : ℝ) - 1 = 1 by norm_num,
        weightedCosIntegral_eq_const_of_m_eq_one (by norm_num : (0 : ℝ) ≤ 2)] at hpi2
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at hzero
      simpa only [gradV_def] using tendsto_ite_of_same_limit hpi2 hzero
    · rw [show gradV 0 q r = weightedCosIntegral q (q - 1) r 0 by
        rw [gradV_def, show q * (1 + (0 : ℝ) / 2) - 1 = q - 1 by ring,
          ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]]
      refine hzero.congr' ?_
      filter_upwards [hm_cont.eventually (Ioi_mem_nhds (by linarith : (1 : ℝ) < q - 1))] with α hα
      rw [gradV_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]

private lemma tendsto_gradBoundC_zero_of_le_one {q r : ℝ} (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (fun α : ℝ ↦ gradBoundC α q r) (𝓝 0) (𝓝 (gradBoundC 0 q r)) := by
  have hc : Tendsto alphaPoissonNormConst (𝓝 0) (𝓝 (alphaPoissonNormConst 0)) := by
    have h1 := (ContinuousAt.comp (g := Real.Gamma) (continuousAt_gamma_pos (by norm_num))
      (by fun_prop : ContinuousAt (fun α : ℝ ↦ 1 + α / 2) 0)).pow 2
    have h2 := ContinuousAt.comp (g := Real.Gamma) (continuousAt_gamma_pos (by norm_num))
      (by fun_prop : ContinuousAt (fun α : ℝ ↦ 1 + α) 0)
    rw [alphaPoissonNormConst_def]
    exact (h1.div h2 (by simp)).tendsto.congr fun α ↦ (alphaPoissonNormConst_def α).symm
  have hP : Tendsto (fun α : ℝ ↦ gradP α q r) (𝓝 0) (𝓝 (gradP 0 q r)) := by
    have hmax : Continuous (fun α : ℝ ↦ 2 * max (1 : ℝ) (1 + α)) :=
      continuous_const.mul (continuous_const.max (continuous_const.add continuous_id))
    exact ((((continuous_const.mul (hmax.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      continuous_abs).mul continuous_const).tendsto 0).congr fun α ↦ (gradP_def α q r).symm
  have hU : Tendsto (fun α : ℝ ↦ gradU α q) (𝓝 0) (𝓝 (gradU 0 q)) := by
    have h2pow : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ ((2 + α) * q - 1)) 0 :=
      continuousAt_const.rpow (by fun_prop) (Or.inl two_ne_zero)
    have hg1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (-1 / 2 + q + α * q / 2)) 0 :=
      ContinuousAt.comp (g := Real.Gamma)
        (continuousAt_gamma_pos (by linarith : (0 : ℝ) < -1 / 2 + q + 0 * q / 2))
        (by fun_prop : ContinuousAt (fun α : ℝ ↦ -1 / 2 + q + α * q / 2) 0)
    have hg2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (q + α * q / 2)) 0 :=
      ContinuousAt.comp (g := Real.Gamma)
        (continuousAt_gamma_pos (by linarith : (0 : ℝ) < q + 0 * q / 2))
        (by fun_prop : ContinuousAt (fun α : ℝ ↦ q + α * q / 2) 0)
    rw [gradU_def]
    exact ((((h2pow.mul continuousAt_const).mul hg1).div hg2
      (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < q + 0 * q / 2)).ne').tendsto).congr
      fun α ↦ (gradU_def α q).symm
  have hQ : Tendsto (fun α : ℝ ↦ gradQ α q) (𝓝 0) (𝓝 (gradQ 0 q)) :=
    (((continuous_const.add continuous_id).rpow_const fun _ ↦
      Or.inr (by linarith)).tendsto 0).congr fun α ↦ (gradQ_def α q).symm
  have hinner : Tendsto (fun α : ℝ ↦
      (2 * π)⁻¹ * (gradP α q r * gradU α q + gradQ α q * gradV α q r)) (𝓝 0)
      (𝓝 ((2 * π)⁻¹ * (gradP 0 q r * gradU 0 q + gradQ 0 q * gradV 0 q r))) :=
    tendsto_const_nhds.mul ((hP.mul hU).add (hQ.mul (tendsto_gradV_zero hq hr0 hr1)))
  have hrpow : Tendsto (fun α : ℝ ↦
      ((2 * π)⁻¹ * (gradP α q r * gradU α q + gradQ α q * gradV α q r)) ^ (1 / q)) (𝓝 0)
      (𝓝 (((2 * π)⁻¹ * (gradP 0 q r * gradU 0 q + gradQ 0 q * gradV 0 q r)) ^ (1 / q))) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ 1 / q)).tendsto _).comp hinner
  rw [gradBoundC_def]
  exact (hc.mul hrpow).congr fun α ↦ (gradBoundC_def α q r).symm

/-- Continuity of the radial gradient bound function $C_{\alpha, p}(r)$ as $\alpha \to 0$. -/
theorem tendsto_gradBoundC_zero {q r : ℝ} (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun α ↦ gradBoundC α q r) (𝓝 0) (𝓝 (gradBoundC 0 q r)) :=
  tendsto_gradBoundC_zero_of_le_one hq hr0 hr1.le

/-- Continuity of the global boundary gradient constant $c_{\alpha, p}$ as $\alpha \to 0$. -/
theorem tendsto_gradBoundConst_zero {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun α ↦ gradBoundConst α q) (𝓝 0) (𝓝 (gradBoundConst 0 q)) := by
  simpa only [← gradBoundC_one] using tendsto_gradBoundC_zero_of_le_one hq zero_le_one le_rfl

private lemma weightedCosIntegral_pos_of_lt_one {q m r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (y : ℝ) : 0 < weightedCosIntegral q m r y := by
  rw [weightedCosIntegral_def]
  have hbase_pos : ∀ x : ℝ, 0 < 1 + r ^ 2 + 2 * r * Real.cos (x - y) := fun x ↦ by
    nlinarith [Real.neg_one_le_cos (x - y), sq_nonneg (1 - r)]
  have hcont : Continuous (fun x : ℝ ↦
      |Real.cos x| ^ q * (1 + r ^ 2 + 2 * r * Real.cos (x - y)) ^ m) :=
    ((continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hq).mul
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)))).rpow_const
        fun x ↦ Or.inl (hbase_pos x).ne')
  have h0 : (0 : ℝ) = ∫ _ in (0 : ℝ)..(2 * π), (0 : ℝ) := by simp
  conv_lhs => rw [h0]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    continuousOn_const hcont.continuousOn
    (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hbase_pos x).le _))
    ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [show |Real.cos π| = 1 by simp, Real.one_rpow, one_mul]
  exact Real.rpow_pos_of_pos (hbase_pos π) m

/-- Exact sharpness of the radial gradient bound $C_{0, p}(|z|)$ in the harmonic limit
$\alpha = 0$ for every $1 < p < \infty$ and every $z \in \mathbb{D}$. -/
theorem gradBoundC_zero_sharp {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral 0 f) z‖ =
        gradBoundC 0 q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  set η₀ : ℝ := if 0 ≤ q - 1 ∧ q - 1 ≤ 1 then π / 2 else 0
  set τ : ℝ := z.arg + η₀
  have hV0 : gradV 0 q ‖z‖ = weightedCosIntegral q (q - 1) ‖z‖ η₀ := by
    rw [gradV_def, show q * (1 + (0 : ℝ) / 2) - 1 = q - 1 by ring]
    dsimp only [η₀]; split_ifs <;> rfl
  let g : ℂ → ℝ := fun ζ ↦
    (2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel 0 (w * star ζ) : ℂ)) z *
      unitCircleParam (-τ)).re
  set M : ℝ := (2 * π)⁻¹ * (2 ^ q * weightedCosIntegral q (q - 1) ‖z‖ η₀) /
    (1 - ‖z‖ ^ 2) ^ (2 * q - 1)
  have hM_eq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |g (unitCircleParam t)| ^ q = M := by
    have hpt : ∀ t : ℝ, |g (unitCircleParam t)| ^ q =
        |(alphaKernelDerivExpr 0 z (unitCircleParam t) *
          unitCircleParam (-τ)).re| ^ q := fun t ↦ by
      dsimp only [g]
      rw [two_mul_planarWirtingerDerivBar_eq_expr 0 hz (unitCircleParam_mem_unitCircleSet t)]
    simp_rw [hpt]
    rw [integral_abs_re_alphaKernelDerivExpr_rpow_eq (α := 0) (by norm_num) hz τ,
      alphaPoissonNormConst_zero, Real.one_rpow, show τ - z.arg = η₀ by dsimp only [τ]; ring]
    have hpt2 : ∀ b : ℝ,
        |(0 : ℝ) * ‖z‖ * Real.cos η₀ - (2 + 0) * Real.cos (b + η₀)| ^ q *
          (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q * (1 + 0 / 2) - 1) =
        2 ^ q * (|Real.cos (b + η₀)| ^ q *
          (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q - 1)) := fun b ↦ by
      rw [show (0 : ℝ) * ‖z‖ * Real.cos η₀ - (2 + 0) * Real.cos (b + η₀) =
          -(2 * Real.cos (b + η₀)) by ring,
        show q * (1 + (0 : ℝ) / 2) - 1 = q - 1 by ring, abs_neg, abs_mul, abs_of_pos two_pos,
        Real.mul_rpow two_pos.le (abs_nonneg _)]
      ring
    simp_rw [hpt2, intervalIntegral.integral_const_mul, ← weightedCosIntegral_eq_shift_add]
    dsimp only [M]; ring
  have hM_pos : 0 < M :=
    div_pos (mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos two_pos q)
      (weightedCosIntegral_pos_of_lt_one (by linarith [hpq.symm.lt]) hr0 hr1 η₀)))
      (Real.rpow_pos_of_pos hM1 _)
  have hM_rpow : M ^ (1 / q) = gradBoundC 0 q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) := by
    rw [gradBoundC_def, alphaPoissonNormConst_zero, one_mul, gradP_zero_left, zero_mul,
      zero_add, gradQ_zero_left, hV0]
    dsimp only [M]
    have hnum_nonneg : 0 ≤ (2 * π)⁻¹ * (2 ^ q * weightedCosIntegral q (q - 1) ‖z‖ η₀) :=
      mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg two_pos.le _) (weightedCosIntegral_nonneg _ _ _ _))
    rw [Real.div_rpow hnum_nonneg (Real.rpow_nonneg hM1.le _), ← Real.rpow_mul hM1.le]
    congr 2
    have h1 : (2 * q - 1) * (1 / q) = 2 - 1 / q := by field_simp [hpq.symm.ne_zero]
    have h2 := hpq.inv_add_inv_eq_one
    simp only [one_div] at h1 h2 ⊢
    linarith
  have hg_meas : AEStronglyMeasurable g unitCircleMeasure :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (memLp_realDeriv_alphaPoissonKernel 0 ⊤ hz
        (unitCircleParam (-τ))).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_bound : ∀ᵐ ζ ∂unitCircleMeasure, |g ζ| ≤ gradBoundCOne 0 ‖z‖ / (1 - ‖z‖ ^ 2) ^ 2 := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    dsimp only [g]
    rw [two_mul_planarWirtingerDerivBar_eq_expr 0 hz hζ, gradBoundCOne_def]
    exact abs_re_alphaKernelDerivExpr_le_of_mem_unitCircleSet (by norm_num) hz hζ τ
  obtain ⟨f, hf_mem, hf_norm, hf_int_eq⟩ :=
    exists_holder_extremal hpq hg_meas hg_bound hM_eq hM_pos
  have hf_int : Integrable f unitCircleMeasure :=
    hf_mem.integrable (by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le)
  have hdir : ‖fderiv ℝ (alphaPoissonIntegral 0 f) z (unitCircleParam τ)‖ =
      gradBoundC 0 q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) := by
    rw [fderiv_alphaPoissonIntegral_apply 0 hf_int hz (unitCircleParam τ), star_unitCircleParam τ,
      hf_int_eq, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hM_pos.le _), hM_rpow]
  refine ⟨f, hf_mem, hf_norm, le_antisymm ?_ ?_⟩
  · simpa [hf_norm] using theorem_due_prima (α := 0) (by norm_num) hpq hf_mem hz
  · simpa [norm_unitCircleParam, hdir] using
      (fderiv ℝ (alphaPoissonIntegral 0 f) z).le_opNorm (unitCircleParam τ)

/-- Sharpness of the global boundary gradient constant $c_{0, p}$ in the harmonic limit
$\alpha = 0$ for every $1 < p < \infty$. -/
theorem gradBoundConst_zero_sharp {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∀ ε > 0, ∃ z ∈ openUnitDisk, ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      (gradBoundConst 0 q - ε) / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) <
        ‖fderiv ℝ (alphaPoissonIntegral 0 f) z‖ := by
  intro ε hε
  set η₀ : ℝ := if 0 ≤ q - 1 ∧ q - 1 ≤ 1 then π / 2 else 0
  have hV_eq : ∀ r : ℝ, gradV 0 q r = weightedCosIntegral q (q - 1) r η₀ := fun r ↦ by
    rw [gradV_def, show q * (1 + (0 : ℝ) / 2) - 1 = q - 1 by ring]
    dsimp only [η₀]; split_ifs <;> rfl
  have hlim_V : Tendsto (fun r : ℝ ↦ gradV 0 q r) (𝓝[<] 1) (𝓝 (gradV 0 q 1)) := by
    simp_rw [hV_eq]
    exact tendsto_weightedCosIntegral_one
      (by linarith [hpq.symm.lt]) (by linarith [hpq.symm.lt]) η₀
  have hlim_C : Tendsto (fun r : ℝ ↦ gradBoundC 0 q r) (𝓝[<] 1) (𝓝 (gradBoundConst 0 q)) := by
    rw [← gradBoundC_one]
    simp_rw [gradBoundC_def, alphaPoissonNormConst_zero, one_mul, gradP_zero_left, zero_mul,
      zero_add, gradQ_zero_left]
    have hinner : Tendsto (fun r : ℝ ↦ (2 * π)⁻¹ * (2 ^ q * gradV 0 q r)) (𝓝[<] 1)
        (𝓝 ((2 * π)⁻¹ * (2 ^ q * gradV 0 q 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hlim_V)
    exact ((continuous_id.rpow_const fun _ ↦
      Or.inr (div_nonneg zero_le_one hpq.symm.pos.le)).tendsto _).comp hinner
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, gradBoundConst 0 q - ε < gradBoundC 0 q r :=
    hlim_C.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r, ⟨hr0, hr1⟩, hlt⟩ := (hIoo.and hev).exists
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz : (r : ℂ) ∈ openUnitDisk := mem_openUnitDisk_iff.mpr (hnorm_r.trans_lt hr1)
  obtain ⟨f, hf_mem, hf_norm, hf_eq⟩ := gradBoundC_zero_sharp hpq hz
  refine ⟨(r : ℂ), hz, f, hf_mem, hf_norm, ?_⟩
  rw [hf_eq, hnorm_r]
  exact div_lt_div_of_pos_right hlt (Real.rpow_pos_of_pos (by nlinarith) _)

end AsymptoticSharpness

end Papers.arxiv_2402_16062
