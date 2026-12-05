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
public import Papers.arxiv_2402_16062.HypergeometricMeans
public import Papers.arxiv_2402_16062.MobiusChange

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sharp Pointwise Estimates for $\alpha$-Harmonic Functions

Sharp pointwise bounds for $\alpha$-harmonic functions represented as $\alpha$-Poisson integrals
$P_\alpha[f^\ast](z)$ with boundary data $f^\ast \in L^p(\mathbb{T})$ ($1 \le p \le \infty$) for
David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic functions* (`arXiv:2402.16062`),
proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16062.pointBoundB`, `Papers.arxiv_2402_16062.pointBoundConst`,
  `Papers.arxiv_2402_16062.pointBoundBOne`, `Papers.arxiv_2402_16062.pointBoundConstOne`:
  the sharp radial bound functions and boundary constants for $1 < p \le \infty$ and $p = 1$.
* `Papers.arxiv_2402_16062.pointBoundB_eq_hypergeom`,
  `Papers.arxiv_2402_16062.pointBoundB_one_eq_pointBoundConst`,
  `Papers.arxiv_2402_16062.monotoneOn_pointBoundB`,
  `Papers.arxiv_2402_16062.pointBoundB_le_pointBoundConst`,
  `Papers.arxiv_2402_16062.tendsto_pointBoundB_one`,
  `Papers.arxiv_2402_16062.tendsto_pointBoundB_atTop`:
  hypergeometric representation, monotonicity, boundary values, and $q \to \infty$ limit.
* `Papers.arxiv_2402_16062.theorem_one_prima`,
  `Papers.arxiv_2402_16062.theorem_one_seconda`,
  `Papers.arxiv_2402_16062.theorem_one_prima_sharp`,
  `Papers.arxiv_2402_16062.theorem_one_seconda_sharp`:
  sharp pointwise bounds for $1 < p < \infty$.
* `Papers.arxiv_2402_16062.theorem_one_prima_one`,
  `Papers.arxiv_2402_16062.theorem_one_seconda_one`,
  `Papers.arxiv_2402_16062.theorem_one_prima_one_sharp`,
  `Papers.arxiv_2402_16062.theorem_one_seconda_one_sharp`:
  sharp pointwise bounds for $p = 1$.
* `Papers.arxiv_2402_16062.theorem_one_prima_top`,
  `Papers.arxiv_2402_16062.theorem_one_prima_top_sharp`,
  `Papers.arxiv_2402_16062.theorem_one_seconda_top_sharp`,
  `Papers.arxiv_2402_16062.theorem_one_linfty_le`,
  `Papers.arxiv_2402_16062.theorem_one_linfty_lt`:
  sharp pointwise bounds and strict/non-strict $L^\infty$ bounds for $p = \infty$.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1, Theorem 1.1 (`\label{one}`, `L214–223`) and
    Section 2 (`\label{bealr}`, `L259–277`):
    `pointBoundB`, `pointBoundConst`, `pointBoundBOne`, `pointBoundConstOne`,
    `pointBoundB_eq_hypergeom`, `pointBoundB_one_eq_pointBoundConst`, `monotoneOn_pointBoundB`,
    `theorem_one_prima`, `theorem_one_seconda`, `theorem_one_prima_sharp`,
    `theorem_one_seconda_sharp`, `theorem_one_prima_one`, `theorem_one_seconda_one`,
    `theorem_one_prima_one_sharp`, `theorem_one_seconda_one_sharp`, `theorem_one_prima_top`,
    `theorem_one_prima_top_sharp`, `theorem_one_linfty_le`, `theorem_one_linfty_lt`.

## Formalization Notes

In `main.tex` (`L222`), the strict inequality $|f(z)| < \|f\|_{L^\infty(\mathbb{T})}$ requires
$\alpha \ne 0$ and $\|f^\ast\|_\infty > 0$ (equality holds for $f^\ast \equiv 0$, or for
$\alpha = 0$ and $f^\ast \equiv 1$); both the universal non-strict bound `theorem_one_linfty_le`
and the sharp strict bound `theorem_one_linfty_lt` are proved here. At $p = 1$ ($q = \infty$),
the radial function and boundary constant are given by the $q \to \infty$ limits
`pointBoundBOne` and `pointBoundConstOne`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Radial Bound Functions and Boundary Constants -/

section PointBounds

/-- The sharp pointwise bound function $B_{\alpha, p}(r)$ parameterized by the conjugate
exponent $q \in [1, \infty)$:
$$B_{\alpha, p}(r) = c_\alpha \left(\frac{1}{2\pi}\int_0^{2\pi}
  (1 + r^2 + 2r \cos s)^{q(1 + \alpha / 2) - 1}\,ds\right)^{1/q}.$$ -/
def pointBoundB (α q r : ℝ) : ℝ :=
  alphaPoissonNormConst α *
    ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
      (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q)

/-- Definitional expansion of `pointBoundB`. -/
theorem pointBoundB_def (α q r : ℝ) :
    pointBoundB α q r =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) := by rfl

/-- The sharp boundary constant $b_{\alpha, p} = B_{\alpha, p}(1)$ parameterized by the
conjugate exponent $q \in [1, \infty)$:
$$b_{\alpha, p} = c_\alpha \left(\frac{2^{(2 + \alpha) q - 2} \,
  \Gamma(-1/2 + q + \alpha q / 2)}{\sqrt{\pi}\,\Gamma(q + \alpha q / 2)}\right)^{1/q}.$$ -/
def pointBoundConst (α q : ℝ) : ℝ :=
  alphaPoissonNormConst α *
    (2 ^ ((2 + α) * q - 2) * Real.Gamma (-1 / 2 + q + α * q / 2) /
      (Real.sqrt π * Real.Gamma (q + α * q / 2))) ^ (1 / q)

/-- Definitional expansion of `pointBoundConst`. -/
theorem pointBoundConst_def (α q : ℝ) :
    pointBoundConst α q =
      alphaPoissonNormConst α *
        (2 ^ ((2 + α) * q - 2) * Real.Gamma (-1 / 2 + q + α * q / 2) /
          (Real.sqrt π * Real.Gamma (q + α * q / 2))) ^ (1 / q) := by rfl

/-- The sharp $p = 1$ ($q = \infty$) radial bound function
$B_{\alpha, 1}(r) = c_\alpha (1 + r)^{2 + \alpha}$. -/
def pointBoundBOne (α r : ℝ) : ℝ :=
  alphaPoissonNormConst α * (1 + r) ^ (2 + α)

/-- Definitional expansion of `pointBoundBOne`. -/
theorem pointBoundBOne_def (α r : ℝ) :
    pointBoundBOne α r = alphaPoissonNormConst α * (1 + r) ^ (2 + α) := by rfl

/-- The sharp $p = 1$ ($q = \infty$) boundary constant
$b_{\alpha, 1} = c_\alpha 2^{2 + \alpha}$. -/
def pointBoundConstOne (α : ℝ) : ℝ :=
  alphaPoissonNormConst α * 2 ^ (2 + α)

/-- Definitional expansion of `pointBoundConstOne`. -/
theorem pointBoundConstOne_def (α : ℝ) :
    pointBoundConstOne α = alphaPoissonNormConst α * 2 ^ (2 + α) := by rfl

private lemma exp_gt_neg_half {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    -1 / 2 < q * (1 + α / 2) - 1 := by nlinarith

private lemma circular_mean_zero (m : ℝ) :
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
      ((1 : ℝ) + 0 ^ 2 + 2 * 0 * Real.cos s) ^ m = 1 := by
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    zero_mul, Real.one_rpow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity)

private lemma one_le_circular_mean {m r : ℝ} (hm : -1 / 2 < m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m := by
  have hmono := monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow hm
    ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
  dsimp only at hmono
  rwa [circular_mean_zero m] at hmono

private lemma circular_mean_pos_of_lt_one (m : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ m := by
  have hpos : ∀ s : ℝ, 0 < (1 + r ^ 2 + 2 * r * Real.cos s) ^ m := fun s ↦ by
    refine Real.rpow_pos_of_pos ?_ m
    have hcos : -1 ≤ Real.cos s := Real.neg_one_le_cos s
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have hcont : Continuous (fun s : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos s) ^ m) := by
    refine Continuous.rpow_const (continuous_const.add (continuous_const.mul Real.continuous_cos))
      fun s ↦ Or.inl ?_
    have hcos : -1 ≤ Real.cos s := Real.neg_one_le_cos s
    have : 0 < 1 + r ^ 2 + 2 * r * Real.cos s := by nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
    exact this.ne'
  refine mul_pos (by positivity) ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _) hpos
    (by positivity)

/-- Value of `pointBoundB` at the origin $r = 0$. -/
@[simp]
theorem pointBoundB_zero (α q : ℝ) : pointBoundB α q 0 = alphaPoissonNormConst α := by
  rw [pointBoundB_def, circular_mean_zero, Real.one_rpow, mul_one]

/-- Specialization of `pointBoundB` at $q = 1$ ($p = \infty$). -/
theorem pointBoundB_one_right (α r : ℝ) :
    pointBoundB α 1 r =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2)) := by
  rw [pointBoundB_def]
  have hexp : (1 : ℝ) * (1 + α / 2) - 1 = α / 2 := by ring
  rw [hexp, div_one, Real.rpow_one]

/-- Hypergeometric representation of `pointBoundB` for $r \in [0, 1)$. -/
theorem pointBoundB_eq_hypergeom {α q r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    pointBoundB α q r =
      alphaPoissonNormConst α *
        ((1 + r ^ 2) ^ (q * (1 + α / 2) - 1) *
          ordinaryHypergeometric (1 / 2 - (q * (1 + α / 2) - 1) / 2)
            (-(q * (1 + α / 2) - 1) / 2) 1 (4 * r ^ 2 / (1 + r ^ 2) ^ 2)) ^ (1 / q) := by
  rw [pointBoundB_def, integral_one_add_sq_add_two_mul_cos_rpow_eq_hypergeom _ hr0 hr1]

/-- Boundary evaluation $B_{\alpha, p}(1) = b_{\alpha, p}$ for $\alpha > -1$ and $q \ge 1$. -/
theorem pointBoundB_one_eq_pointBoundConst {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    pointBoundB α q 1 = pointBoundConst α q := by
  rw [pointBoundB_def, pointBoundConst_def]
  have h1 : ∀ s : ℝ, (1 : ℝ) + 1 ^ 2 + 2 * 1 * Real.cos s = 2 + 2 * Real.cos s := fun _ ↦ by ring
  simp_rw [h1]
  rw [integral_two_add_two_mul_cos_rpow (exp_gt_neg_half hα hq)]
  have he1 : 2 * (q * (1 + α / 2) - 1) = (2 + α) * q - 2 := by ring
  have he2 : q * (1 + α / 2) - 1 + 1 / 2 = -1 / 2 + q + α * q / 2 := by ring
  have he3 : q * (1 + α / 2) - 1 + 1 = q + α * q / 2 := by ring
  rw [he1, he2, he3]

/-- Monotonicity of $r \mapsto B_{\alpha, p}(r)$ on $[0, 1]$ for $\alpha > -1$ and $q \ge 1$. -/
theorem monotoneOn_pointBoundB {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    MonotoneOn (pointBoundB α q) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [pointBoundB_def, pointBoundB_def]
  have hm := exp_gt_neg_half hα hq
  have hmean := monotoneOn_integral_one_add_sq_add_two_mul_cos_rpow hm hr₁ hr₂ hle
  dsimp only at hmean
  have hnn : 0 ≤ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
      (1 + r₁ ^ 2 + 2 * r₁ * Real.cos s) ^ (q * (1 + α / 2) - 1) :=
    zero_le_one.trans (one_le_circular_mean hm hr₁.1 hr₁.2)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnn hmean (by positivity))
    (alphaPoissonNormConst_pos hα).le

/-- Radial upper bound $B_{\alpha, p}(r) \le b_{\alpha, p}$ for $r \in [0, 1]$. -/
theorem pointBoundB_le_pointBoundConst {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pointBoundB α q r ≤ pointBoundConst α q := by
  rw [← pointBoundB_one_eq_pointBoundConst hα hq]
  exact monotoneOn_pointBoundB hα hq ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1

/-- Left-hand boundary limit $\lim_{r \to 1^-} B_{\alpha, p}(r) = b_{\alpha, p}$. -/
theorem tendsto_pointBoundB_one {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    Tendsto (pointBoundB α q) (𝓝[<] 1) (𝓝 (pointBoundConst α q)) := by
  have hm := exp_gt_neg_half hα hq
  have hbase := tendsto_integral_one_add_sq_add_two_mul_cos_rpow_one hm
  have he1 : 2 * (q * (1 + α / 2) - 1) = (2 + α) * q - 2 := by ring
  have he2 : q * (1 + α / 2) - 1 + 1 / 2 = -1 / 2 + q + α * q / 2 := by ring
  have he3 : q * (1 + α / 2) - 1 + 1 = q + α * q / 2 := by ring
  rw [he1, he2, he3] at hbase
  have hLpos : 0 < 2 ^ ((2 + α) * q - 2) * Real.Gamma (-1 / 2 + q + α * q / 2) /
      (Real.sqrt π * Real.Gamma (q + α * q / 2)) := by
    refine div_pos
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by nlinarith)))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by nlinarith)))
  rw [show pointBoundB α q = fun r ↦ alphaPoissonNormConst α *
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) from
    funext (pointBoundB_def α q), pointBoundConst_def]
  exact (hbase.rpow_const (p := 1 / q) (Or.inl hLpos.ne')).const_mul (alphaPoissonNormConst α)

/-- Strict positivity of `pointBoundB` for $\alpha > -1$, $q \ge 1$, and $r \in [0, 1]$. -/
theorem pointBoundB_pos {α q r : ℝ} (hα : -1 < α) (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < pointBoundB α q r := by
  rw [pointBoundB_def]
  have hmean : 0 < (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
      (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) :=
    zero_lt_one.trans_le (one_le_circular_mean (exp_gt_neg_half hα hq) hr0 hr1)
  exact mul_pos (alphaPoissonNormConst_pos hα) (Real.rpow_pos_of_pos hmean _)

/-- Strict positivity of `pointBoundConst` for $\alpha > -1$ and $q \ge 1$. -/
theorem pointBoundConst_pos {α q : ℝ} (hα : -1 < α) (hq : 1 ≤ q) :
    0 < pointBoundConst α q := by
  rw [← pointBoundB_one_eq_pointBoundConst hα hq]
  exact pointBoundB_pos hα hq zero_le_one le_rfl

/-- At $q = 1$ ($p = \infty$) and $r = 1$, the radial bound equals $1$. -/
theorem pointBoundB_one_q_one {α : ℝ} (hα : -1 < α) : pointBoundB α 1 1 = 1 := by
  rw [pointBoundB_one_right]
  have h1 : ∀ s : ℝ, (1 : ℝ) + 1 ^ 2 + 2 * 1 * Real.cos s = 2 + 2 * Real.cos s := fun _ ↦ by ring
  simp_rw [h1]
  exact alphaPoissonNormConst_mul_integral_two_add_two_mul_cos hα

/-- At $q = 1$ ($p = \infty$), the boundary constant equals $1$. -/
theorem pointBoundConst_one_right {α : ℝ} (hα : -1 < α) : pointBoundConst α 1 = 1 := by
  rw [← pointBoundB_one_eq_pointBoundConst hα le_rfl, pointBoundB_one_q_one hα]

/-- Value of `pointBoundBOne` at the origin $r = 0$. -/
@[simp]
theorem pointBoundBOne_zero (α : ℝ) : pointBoundBOne α 0 = alphaPoissonNormConst α := by
  simp [pointBoundBOne_def]

/-- Boundary value $B_{\alpha, 1}(1) = b_{\alpha, 1}$. -/
@[simp]
theorem pointBoundBOne_one (α : ℝ) : pointBoundBOne α 1 = pointBoundConstOne α := by
  rw [pointBoundBOne_def, pointBoundConstOne_def]
  norm_num

/-- Strict positivity of `pointBoundBOne` for $\alpha > -1$ and $r \ge 0$. -/
theorem pointBoundBOne_pos {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) :
    0 < pointBoundBOne α r := by
  rw [pointBoundBOne_def]
  exact mul_pos (alphaPoissonNormConst_pos hα) (Real.rpow_pos_of_pos (by linarith) _)

/-- Strict positivity of `pointBoundConstOne` for $\alpha > -1$. -/
theorem pointBoundConstOne_pos {α : ℝ} (hα : -1 < α) : 0 < pointBoundConstOne α := by
  rw [← pointBoundBOne_one]
  exact pointBoundBOne_pos hα zero_le_one

/-- Monotonicity of $r \mapsto B_{\alpha, 1}(r)$ on $[0, 1]$ for $\alpha > -1$. -/
theorem monotoneOn_pointBoundBOne {α : ℝ} (hα : -1 < α) :
    MonotoneOn (pointBoundBOne α) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [pointBoundBOne_def, pointBoundBOne_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith [hr₁.1]) (by linarith) (by linarith))
    (alphaPoissonNormConst_pos hα).le

/-- Radial upper bound $B_{\alpha, 1}(r) \le b_{\alpha, 1}$ for $r \in [0, 1]$. -/
theorem pointBoundBOne_le_pointBoundConstOne {α r : ℝ} (hα : -1 < α)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pointBoundBOne α r ≤ pointBoundConstOne α := by
  rw [← pointBoundBOne_one]
  exact monotoneOn_pointBoundBOne hα ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1

/-- Left-hand boundary limit $\lim_{r \to 1^-} B_{\alpha, 1}(r) = b_{\alpha, 1}$. -/
theorem tendsto_pointBoundBOne_one (α : ℝ) :
    Tendsto (pointBoundBOne α) (𝓝[<] 1) (𝓝 (pointBoundConstOne α)) := by
  have hcont : ContinuousAt (pointBoundBOne α) 1 := by
    rw [show pointBoundBOne α = fun r ↦ alphaPoissonNormConst α * (1 + r) ^ (2 + α) from
      funext (pointBoundBOne_def α)]
    exact continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num)))
  rw [← pointBoundBOne_one]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit as $q \to \infty$ ($p \to 1^+$): $B_{\alpha, p}(r) \to B_{\alpha, 1}(r)$ for every
$\alpha > -1$ and $r \in [0, 1)$. -/
theorem tendsto_pointBoundB_atTop {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun q : ℝ ↦ pointBoundB α q r) atTop (𝓝 (pointBoundBOne α r)) := by
  rw [show (fun q : ℝ ↦ pointBoundB α q r) = fun q ↦
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) from
    funext fun q ↦ pointBoundB_def α q r, pointBoundBOne_def]
  refine Tendsto.const_mul _ ?_
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r2_pos : 0 < (1 + r) ^ 2 := sq_pos_of_pos h1r_pos
  have hbase_pos : ∀ s : ℝ, 0 < 1 + r ^ 2 + 2 * r * Real.cos s := fun s ↦ by
    nlinarith [Real.neg_one_le_cos s, sq_pos_of_pos (sub_pos.mpr hr1)]
  have hbase_le : ∀ s : ℝ, 1 + r ^ 2 + 2 * r * Real.cos s ≤ (1 + r) ^ 2 := fun s ↦ by
    nlinarith [Real.cos_le_one s]
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a ≤ 0
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q _
      exact ha0.trans_lt (Real.rpow_pos_of_pos
        (circular_mean_pos_of_lt_one _ hr0 hr1) _)
    · push Not at ha0
      obtain ⟨c, hac, hc_lt⟩ := exists_between ha
      have hc0 : 0 < c := ha0.trans hac
      have hcont_phi : Continuous (fun s : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2)) :=
        (continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
          fun s ↦ Or.inl (hbase_pos s).ne'
      have hphi0 : (1 + r ^ 2 + 2 * r * Real.cos 0) ^ (1 + α / 2) = (1 + r) ^ (2 + α) := by
        rw [Real.cos_zero, mul_one, show 1 + r ^ 2 + 2 * r = (1 + r) ^ 2 by ring,
          ← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul h1r_pos.le]
        congr 1; ring
      have hc_lt0 : c < (1 + r ^ 2 + 2 * r * Real.cos 0) ^ (1 + α / 2) := by
        rwa [hphi0]
      have hopen : ∀ᶠ s in 𝓝 (0 : ℝ),
          c < (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) :=
        hcont_phi.continuousAt.eventually (Ioi_mem_nhds hc_lt0)
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hopen
      set δ : ℝ := min (δ₀ / 2) π
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) Real.pi_pos
      have hδ_le : δ ≤ 2 * π := (min_le_right _ _).trans (by linarith [Real.pi_pos])
      have hδ_bound : ∀ s ∈ Icc (0 : ℝ) δ,
          c ≤ (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) := fun s hs ↦ by
        refine (hball ?_).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
      set K : ℝ := δ / (2 * π * (1 + r) ^ 2)
      have hK_pos : 0 < K := by positivity
      have hK_lim : Tendsto (fun q : ℝ ↦ K ^ (1 / q) * c) atTop (𝓝 c) := by
        have h1q : Tendsto (fun q : ℝ ↦ (1 : ℝ) / q) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hKr := ((Real.continuousAt_const_rpow hK_pos.ne').tendsto.comp h1q).mul_const c
        simpa [Real.rpow_zero] using hKr
      have hev_K : ∀ᶠ q : ℝ in atTop, a < K ^ (1 / q) * c :=
        hK_lim.eventually (Ioi_mem_nhds hac)
      filter_upwards [eventually_ge_atTop (1 : ℝ), hev_K] with q hq hKa
      have hq_pos : 0 < q := by linarith
      have hcont_int : Continuous
          (fun s : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) :=
        (continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
          fun s ↦ Or.inl (hbase_pos s).ne'
      have hsplit : ∫ s in (0 : ℝ)..(2 * π),
            (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) =
          (∫ s in (0 : ℝ)..δ, (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) +
          (∫ s in δ..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_int.intervalIntegrable _ _) (hcont_int.intervalIntegrable _ _)).symm
      have htail_nn : 0 ≤ ∫ s in δ..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) :=
        intervalIntegral.integral_nonneg hδ_le fun s _ ↦ (Real.rpow_pos_of_pos (hbase_pos s) _).le
      have hhead_ge : δ * (c ^ q / (1 + r) ^ 2) ≤
          ∫ s in (0 : ℝ)..δ, (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
        have hconst : ∫ _ in (0 : ℝ)..δ, (c ^ q / (1 + r) ^ 2) = δ * (c ^ q / (1 + r) ^ 2) := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hδ_pos.le
          (continuous_const.intervalIntegrable _ _) (hcont_int.intervalIntegrable _ _) fun s hs ↦ ?_
        have hrew : (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) =
            ((1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2)) ^ q /
              (1 + r ^ 2 + 2 * r * Real.cos s) := by
          rw [← Real.rpow_mul (hbase_pos s).le, mul_comm (1 + α / 2) q,
            Real.rpow_sub (hbase_pos s), Real.rpow_one]
        rw [hrew]
        exact div_le_div₀ (Real.rpow_nonneg (Real.rpow_nonneg (hbase_pos s).le _) _)
          (Real.rpow_le_rpow hc0.le (hδ_bound s hs) hq_pos.le) (hbase_pos s) (hbase_le s)
      have hmean_ge : K * c ^ q ≤ (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
        have h1 : δ * (c ^ q / (1 + r) ^ 2) ≤ ∫ s in (0 : ℝ)..(2 * π),
            (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
          linarith [hsplit, htail_nn, hhead_ge]
        have h2 : (2 * π)⁻¹ * (δ * (c ^ q / (1 + r) ^ 2)) = K * c ^ q := by
          dsimp only [K]
          field_simp [Real.pi_ne_zero, h1r_pos.ne']
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpow_ge : K ^ (1 / q) * c ≤
          ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
            (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) := by
        have hKc : (K * c ^ q) ^ (1 / q) = K ^ (1 / q) * c := by
          rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
            mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        rw [← hKc]
        exact Real.rpow_le_rpow (mul_nonneg hK_pos.le (Real.rpow_nonneg hc0.le _)) hmean_ge
          (by positivity)
      exact hKa.trans_le hpow_ge
  · intro b hb
    have hlim_up : Tendsto (fun q : ℝ ↦ (1 + r) ^ (2 + α - 2 / q)) atTop
        (𝓝 ((1 + r) ^ (2 + α))) := by
      have hdiv0 : Tendsto (fun q : ℝ ↦ (2 : ℝ) / q) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hexp : Tendsto (fun q : ℝ ↦ 2 + α - 2 / q) atTop (𝓝 (2 + α)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := 2 + α)).sub hdiv0
      exact (Real.continuousAt_const_rpow h1r_pos.ne').tendsto.comp hexp
    have hev_up : ∀ᶠ q : ℝ in atTop, (1 + r) ^ (2 + α - 2 / q) < b :=
      hlim_up.eventually (Iio_mem_nhds hb)
    have hq_thresh : 0 < 1 + α / 2 := by linarith
    filter_upwards [eventually_gt_atTop (max 1 (1 / (1 + α / 2))), hev_up] with q hq hup
    have hq_pos : 0 < q := (lt_max_of_lt_left zero_lt_one).trans hq
    have hm_pos : 0 < q * (1 + α / 2) - 1 := by
      have hq2 : 1 / (1 + α / 2) < q := (le_max_right _ _).trans_lt hq
      have hmul := (div_lt_iff₀ hq_thresh).mp hq2
      linarith
    have hcont_int : Continuous
        (fun s : ℝ ↦ (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) :=
      (continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
        fun s ↦ Or.inl (hbase_pos s).ne'
    have hmean_le : (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) ≤
        ((1 + r) ^ 2) ^ (q * (1 + α / 2) - 1) := by
      have hconst : (2 * π)⁻¹ * ∫ _ in (0 : ℝ)..(2 * π),
          ((1 + r) ^ 2) ^ (q * (1 + α / 2) - 1) =
          ((1 + r) ^ 2) ^ (q * (1 + α / 2) - 1) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [← hconst]
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on (by positivity)
          (hcont_int.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun s _ ↦ Real.rpow_le_rpow (hbase_pos s).le (hbase_le s) hm_pos.le) (by positivity)
    have hpow_le : ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) ≤
        (1 + r) ^ (2 + α - 2 / q) := by
      have hrhs : (((1 + r) ^ 2) ^ (q * (1 + α / 2) - 1)) ^ (1 / q) =
          (1 + r) ^ (2 + α - 2 / q) := by
        rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul h1r_pos.le,
          ← Real.rpow_mul h1r_pos.le]
        congr 1
        field_simp [hq_pos.ne']
        ring
      rw [← hrhs]
      exact Real.rpow_le_rpow (circular_mean_pos_of_lt_one _ hr0 hr1).le hmean_le (by positivity)
    exact hpow_le.trans_lt hup

end PointBounds

/-! ### 2. Kernel Continuity, `MemLp`, and $L^q$-Norm Identity -/

section KernelLp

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

private lemma continuousOn_alphaPoissonKernel_mul_star (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ContinuousOn (fun ζ : ℂ ↦ alphaPoissonKernel α (z * star ζ)) unitCircleSet := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [show (fun ζ : ℂ ↦ alphaPoissonKernel α (z * star ζ)) =
      fun ζ : ℂ ↦ alphaPoissonNormConst α * (1 - ‖z * star ζ‖ ^ 2) ^ (α + 1) /
        ‖1 - z * star ζ‖ ^ (α + 2) from funext fun ζ ↦ alphaPoissonKernel_def α _]
  have harg : Continuous (fun ζ : ℂ ↦ z * star ζ) := continuous_const.mul continuous_star
  refine ContinuousOn.div ?_ ?_ fun ζ hζ ↦ ?_
  · refine continuousOn_const.mul
      ((continuousOn_const.sub (harg.norm.pow 2).continuousOn).rpow_const fun ζ hζ ↦ Or.inl ?_)
    rw [mem_unitCircleSet_iff] at hζ
    change (1 : ℝ) - ‖z * star ζ‖ ^ 2 ≠ 0
    rw [norm_mul, norm_star, hζ, mul_one]
    exact hM.ne'
  · refine (continuousOn_const.sub harg.continuousOn).norm.rpow_const fun ζ hζ ↦ Or.inl ?_
    rw [mem_unitCircleSet_iff] at hζ
    refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    have hn := congrArg norm heq
    rw [norm_one, norm_mul, norm_star, hζ, mul_one] at hn
    linarith
  · rw [mem_unitCircleSet_iff] at hζ
    refine (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)) _).ne'
    have hn := congrArg norm heq
    rw [norm_one, norm_mul, norm_star, hζ, mul_one] at hn
    linarith

private lemma kernel_mul_star_mem_openUnitDisk {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) : z * star ζ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff] at hz ⊢
  rw [mem_unitCircleSet_iff] at hζ
  simpa [norm_mul, norm_star, hζ] using hz

private lemma circleLpNorm_alphaPoissonKernel_of_pos {α q : ℝ} (hα : -1 < α) (hq : 0 < q)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    circleLpNorm (ENNReal.ofReal q) (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) =
      pointBoundB α q ‖z‖ * (1 - ‖z‖ ^ 2) ^ (1 / q - 1) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hc : 0 < alphaPoissonNormConst α := alphaPoissonNormConst_pos hα
  have hmem : MemLp (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (ENNReal.ofReal q)
      unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_alphaPoissonKernel_mul_star α hz)) _
  rw [circleLpNorm_eq_intervalIntegral hq hmem]
  have hnorm : ∀ t : ℝ,
      ‖(alphaPoissonKernel α (z * star (unitCircleParam t)) : ℂ)‖ ^ q =
        alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q := fun t ↦ by
    rw [star_unitCircleParam, Complex.norm_real, Real.norm_of_nonneg]
    exact alphaPoissonKernel_nonneg hα
      (kernel_mul_star_mem_openUnitDisk hz (unitCircleParam_mem_unitCircleSet t) |> fun h ↦ by
        rwa [star_unitCircleParam] at h)
  simp_rw [hnorm]
  rw [integral_alphaPoissonKernel_rpow_eq hα hz]
  have hmean_pos := circular_mean_pos_of_lt_one (q * (1 + α / 2) - 1) hr0 hr1
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hM.le _))
      hmean_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hq.ne', Real.rpow_one,
    ← Real.rpow_mul hM.le, pointBoundB_def]
  have hexp : (1 - q) * (1 / q) = 1 / q - 1 := by
    field_simp [hq.ne']
  rw [hexp]
  ring

/-- Exact $L^q(\mathbb{T})$ norm of the $\alpha$-Poisson kernel
$\zeta \mapsto K_\alpha(z \bar\zeta)$ for conjugate exponents $p, q \in (1, \infty)$. -/
theorem circleLpNorm_alphaPoissonKernel {α p q : ℝ} (hα : -1 < α)
    (hpq : p.HolderConjugate q) {z : ℂ} (hz : z ∈ openUnitDisk) :
    circleLpNorm (ENNReal.ofReal q) (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) =
      pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) := by
  rw [circleLpNorm_alphaPoissonKernel_of_pos hα hpq.symm.pos hz]
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hexp : 1 / q - 1 = -(1 / p) := by
    have h := hpq.symm.inv_sub_one
    simpa only [one_div] using h
  rw [hexp, Real.rpow_neg hM.le, ← div_eq_mul_inv]

/-- Evaluation of the $\alpha$-Poisson integral of the constant function $1$. -/
theorem alphaPoissonIntegral_const_one {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ openUnitDisk) :
    alphaPoissonIntegral α (fun _ ↦ 1) z = (pointBoundB α 1 ‖z‖ : ℂ) := by
  rw [alphaPoissonIntegral_eq_intervalIntegral]
  simp only [mul_one, intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [integral_alphaPoissonKernel_eq hα hz, pointBoundB_one_right]

end KernelLp

/-! ### 3. Sharp Pointwise Bounds for $1 < p < \infty$ -/

section FiniteExponent

private lemma ennreal_holderConjugate_of_real {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
  ⟨by simpa using hpq.symm.inv_add_inv_ennreal⟩

/-- Sharp radial pointwise estimate for $1 < p < \infty$:
$$|P_\alpha[f^\ast](z)| \le \frac{B_{\alpha, p}(|z|)}{(1 - |z|^2)^{1/p}} \|f^\ast\|_p.$$ -/
theorem theorem_one_prima {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤
      pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) * circleLpNorm (ENNReal.ofReal p) f := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    ennreal_holderConjugate_of_real hpq
  have hK : MemLp (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (ENNReal.ofReal q)
      unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_alphaPoissonKernel_mul_star α hz)) _
  rw [alphaPoissonIntegral_def]
  calc ‖∫ ζ, (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ ∂unitCircleMeasure‖
      ≤ circleLpNorm (ENNReal.ofReal q) (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) *
          circleLpNorm (ENNReal.ofReal p) f := norm_integral_mul_le_circleLpNorm hK hf
    _ = pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) * circleLpNorm (ENNReal.ofReal p) f := by
        rw [circleLpNorm_alphaPoissonKernel hα hpq hz]

/-- Sharp global-constant pointwise estimate for $1 < p < \infty$:
$$|P_\alpha[f^\ast](z)| \le \frac{b_{\alpha, p}}{(1 - |z|^2)^{1/p}} \|f^\ast\|_p.$$ -/
theorem theorem_one_seconda {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤
      pointBoundConst α q / (1 - ‖z‖ ^ 2) ^ (1 / p) * circleLpNorm (ENNReal.ofReal p) f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < (1 - ‖z‖ ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z]) _
  refine (theorem_one_prima hα hpq hf hz).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (circleLpNorm_nonneg _ _)
  exact div_le_div_of_nonneg_right
    (pointBoundB_le_pointBoundConst hα hpq.symm.lt.le (norm_nonneg z) hr1.le) hM.le

/-- Sharpness of the radial bound $B_{\alpha, p}(|z|)$ for $1 < p < \infty$: for every
$z \in \mathbb{D}$ there exists a unit-norm boundary function attaining equality. -/
theorem theorem_one_prima_sharp {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      ‖alphaPoissonIntegral α f z‖ = pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  set M : ℝ := (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
    alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q
  have hM_eq : M = alphaPoissonNormConst α ^ q * (1 - ‖z‖ ^ 2) ^ (1 - q) *
      ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos s) ^ (q * (1 + α / 2) - 1)) :=
    integral_alphaPoissonKernel_rpow_eq hα hz
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact mul_pos
      (mul_pos (Real.rpow_pos_of_pos (alphaPoissonNormConst_pos hα) _)
        (Real.rpow_pos_of_pos hM1 _))
      (circular_mean_pos_of_lt_one _ hr0 hr1)
  have hM_rpow : M ^ (1 / q) = pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) := by
    have hK := circleLpNorm_alphaPoissonKernel hα hpq hz
    have hK_mem : MemLp (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (ENNReal.ofReal q)
        unitCircleMeasure :=
      memLp_of_continuousOn_unitCircleSet
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_alphaPoissonKernel_mul_star α hz)) _
    rw [circleLpNorm_eq_intervalIntegral hpq.symm.pos hK_mem] at hK
    have hnorm : ∀ t : ℝ,
        ‖(alphaPoissonKernel α (z * star (unitCircleParam t)) : ℂ)‖ ^ q =
          alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q := fun t ↦ by
      rw [star_unitCircleParam, Complex.norm_real, Real.norm_of_nonneg]
      exact alphaPoissonKernel_nonneg hα
        (by rw [← star_unitCircleParam]
            exact kernel_mul_star_mem_openUnitDisk hz (unitCircleParam_mem_unitCircleSet t))
    simpa only [hnorm, M] using hK
  set c : ℝ := M ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM_pos _
  let f : ℂ → ℂ := fun ζ ↦ ((c * alphaPoissonKernel α (z * star ζ) ^ (q - 1) : ℝ) : ℂ)
  have hf_cont : ContinuousOn f unitCircleSet := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.mul
      ((continuousOn_alphaPoissonKernel_mul_star α hz).rpow_const fun ζ hζ ↦ Or.inl ?_)
    exact (alphaPoissonKernel_pos hα (kernel_mul_star_mem_openUnitDisk hz hζ)).ne'
  have hf_mem : MemLp f (ENNReal.ofReal p) unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet hf_cont _
  have hK_pos : ∀ t : ℝ, 0 < alphaPoissonKernel α (z * unitCircleParam (-t)) := fun t ↦ by
    rw [← star_unitCircleParam]
    exact alphaPoissonKernel_pos hα
      (kernel_mul_star_mem_openUnitDisk hz (unitCircleParam_mem_unitCircleSet t))
  have hf_norm : circleLpNorm (ENNReal.ofReal p) f = 1 := by
    rw [circleLpNorm_eq_intervalIntegral hpq.pos hf_mem]
    have hpt : ∀ t : ℝ, ‖f (unitCircleParam t)‖ ^ p =
        M⁻¹ * alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q := fun t ↦ by
      dsimp only [f]
      rw [star_unitCircleParam, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (hK_pos t).le _)),
        Real.mul_rpow hc_pos.le (Real.rpow_nonneg (hK_pos t).le _),
        ← Real.rpow_mul (hK_pos t).le, hpq.symm.sub_one_mul_conj]
      congr 1
      dsimp only [c]
      rw [← Real.rpow_mul hM_pos.le, neg_mul, one_div_mul_cancel hpq.ne_zero, Real.rpow_neg_one]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc, inv_mul_cancel₀ hM_pos.ne', Real.one_rpow]
  have hf_int : ‖alphaPoissonIntegral α f z‖ = pointBoundB α q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 / p) := by
    rw [alphaPoissonIntegral_eq_intervalIntegral]
    have hpt : ∀ t : ℝ,
        (alphaPoissonKernel α (z * unitCircleParam (-t)) : ℂ) * f (unitCircleParam t) =
          ((c * alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q : ℝ) : ℂ) := fun t ↦ by
      dsimp only [f]
      rw [star_unitCircleParam, ← Complex.ofReal_mul]
      congr 1
      have hadd := Real.rpow_add (hK_pos t) 1 (q - 1)
      rw [Real.rpow_one, add_sub_cancel] at hadd
      calc alphaPoissonKernel α (z * unitCircleParam (-t)) *
              (c * alphaPoissonKernel α (z * unitCircleParam (-t)) ^ (q - 1))
          = c * (alphaPoissonKernel α (z * unitCircleParam (-t)) *
              alphaPoissonKernel α (z * unitCircleParam (-t)) ^ (q - 1)) := by ring
        _ = c * alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q := by rw [← hadd]
    simp_rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.real_smul, ← Complex.ofReal_mul]
    have hmul : (2 * π)⁻¹ * (c * ∫ t in (0 : ℝ)..(2 * π),
        alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q) = c * M := by
      dsimp only [M]; ring
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_pos.le hM_pos.le), ← hM_rpow]
    dsimp only [c]
    have h1 := Real.rpow_add hM_pos (-(1 / p)) 1
    rw [Real.rpow_one] at h1
    rw [← h1]
    congr 1
    have hsub := hpq.one_sub_inv
    simp only [one_div] at hsub ⊢
    linarith
  exact ⟨f, hf_mem, hf_norm, hf_int⟩

private lemma exists_mem_openUnitDisk_of_tendsto_nhdsLT {g : ℝ → ℝ} {L δ : ℝ}
    (hlim : Tendsto g (𝓝[<] 1) (𝓝 L)) (hδ : 0 < δ) :
    ∃ (r : ℝ) (z : ℂ), 0 < r ∧ r < 1 ∧ z ∈ openUnitDisk ∧ ‖z‖ = r ∧ L - δ < g r := by
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, L - δ < g r := hlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r, ⟨hr0, hr1⟩, hlt⟩ := (hIoo.and hev).exists
  have hnorm_z : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  exact ⟨r, (r : ℂ), hr0, hr1, mem_openUnitDisk_iff.mpr (hnorm_z.trans_lt hr1), hnorm_z, hlt⟩

/-- Sharpness of the global boundary constant $b_{\alpha, p}$ for $1 < p < \infty$. -/
theorem theorem_one_seconda_sharp {α p q : ℝ} (hα : -1 < α) (hpq : p.HolderConjugate q) :
    ∀ ε > 0, ∃ z ∈ openUnitDisk, ∃ f : ℂ → ℂ,
      MemLp f (ENNReal.ofReal p) unitCircleMeasure ∧
      circleLpNorm (ENNReal.ofReal p) f = 1 ∧
      (pointBoundConst α q - ε) / (1 - ‖z‖ ^ 2) ^ (1 / p) < ‖alphaPoissonIntegral α f z‖ := by
  intro ε hε
  obtain ⟨r, z, _, hr1, hz, hnorm_z, hlt⟩ :=
    exists_mem_openUnitDisk_of_tendsto_nhdsLT (tendsto_pointBoundB_one hα hpq.symm.lt.le) hε
  obtain ⟨f, hf_mem, hf_norm, hf_eq⟩ := theorem_one_prima_sharp hα hpq hz
  refine ⟨z, hz, f, hf_mem, hf_norm, ?_⟩
  rw [hf_eq, hnorm_z]
  exact div_lt_div_of_pos_right hlt (Real.rpow_pos_of_pos (by nlinarith) _)

end FiniteExponent

/-! ### 4. Sharp Pointwise Bounds for $p = 1$ ($q = \infty$) -/

section ExponentOne

private lemma one_sub_sq_rpow_div_one_sub_rpow (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r ^ 2) ^ (α + 1) / (1 - r) ^ (α + 2) = (1 + r) ^ (2 + α) / (1 - r ^ 2) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := by linarith
  have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have h1 : (1 - r ^ 2) ^ (α + 1) = (1 - r) ^ (α + 1) * (1 + r) ^ (α + 1) := by
    rw [hfac, Real.mul_rpow h1mr.le h1pr.le]
  have h2 : (1 - r) ^ (α + 2) = (1 - r) ^ (α + 1) * (1 - r) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add h1mr, Real.rpow_one]
  have h3 : (1 + r) ^ (2 + α) = (1 + r) ^ (α + 1) * (1 + r) := by
    rw [show 2 + α = (α + 1) + 1 by ring, Real.rpow_add h1pr, Real.rpow_one]
  rw [h1, h2, h3, hfac]
  have hne1 : (1 - r) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos h1mr _).ne'
  field_simp [hne1, h1mr.ne', h1pr.ne']

private lemma alphaPoissonKernel_le_pointBoundBOne_div {α : ℝ} (hα : -1 < α)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    alphaPoissonKernel α (z * star ζ) ≤ pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_openUnitDisk_iff.mp hz
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hnorm_arg : ‖z * star ζ‖ = r := by
    rw [mem_unitCircleSet_iff] at hζ
    rw [norm_mul, norm_star, hζ, mul_one]
  have hdist : 1 - r ≤ ‖1 - z * star ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * star ζ)
    rwa [norm_one, hnorm_arg] at h
  have hpow : (1 - r) ^ (α + 2) ≤ ‖1 - z * star ζ‖ ^ (α + 2) :=
    Real.rpow_le_rpow h1mr.le hdist (by linarith)
  rw [alphaPoissonKernel_def, hnorm_arg, pointBoundBOne_def]
  calc alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) / ‖1 - z * star ζ‖ ^ (α + 2)
      ≤ alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) / (1 - r) ^ (α + 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (alphaPoissonNormConst_pos hα).le (Real.rpow_nonneg hM.le _))
          (Real.rpow_pos_of_pos h1mr _) hpow
    _ = alphaPoissonNormConst α * ((1 - r ^ 2) ^ (α + 1) / (1 - r) ^ (α + 2)) :=
        mul_div_assoc _ _ _
    _ = alphaPoissonNormConst α * ((1 + r) ^ (2 + α) / (1 - r ^ 2)) := by
        rw [one_sub_sq_rpow_div_one_sub_rpow α hr0 hr1]
    _ = alphaPoissonNormConst α * (1 + r) ^ (2 + α) / (1 - r ^ 2) :=
        (mul_div_assoc _ _ _).symm

private lemma alphaPoissonKernel_ofReal_norm {z : ℂ} (α : ℝ) (hz : z ∈ openUnitDisk) :
    alphaPoissonKernel α (‖z‖ : ℂ) = pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_openUnitDisk_iff.mp hz
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hnd : ‖1 - (r : ℂ)‖ = 1 - r := by
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1mr.le]
  rw [alphaPoissonKernel_def, hnr, hnd, pointBoundBOne_def, mul_div_assoc,
    one_sub_sq_rpow_div_one_sub_rpow α hr0 hr1, ← mul_div_assoc]

/-- Sharp radial pointwise estimate for $p = 1$:
$$|P_\alpha[f^\ast](z)| \le \frac{B_{\alpha, 1}(|z|)}{1 - |z|^2} \|f^\ast\|_1.$$ -/
theorem theorem_one_prima_one {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) * circleLpNorm 1 f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hB : 0 ≤ pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) :=
    div_nonneg (pointBoundBOne_pos hα (norm_nonneg z)).le hM.le
  have hK : MemLp (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) ⊤ unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_alphaPoissonKernel_mul_star α hz)) ⊤
  have hK_le : circleLpNorm ⊤ (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) ≤
      pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) := by
    refine circleLpNorm_top_le_of_ae hB hK.aestronglyMeasurable ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [Complex.norm_real,
      Real.norm_of_nonneg (alphaPoissonKernel_nonneg hα (kernel_mul_star_mem_openUnitDisk hz hζ))]
    exact alphaPoissonKernel_le_pointBoundBOne_div hα hz hζ
  have : ENNReal.HolderConjugate ⊤ 1 := ⟨by simp⟩
  have hf1 : MemLp f 1 unitCircleMeasure := memLp_one_iff_integrable.mpr hf
  rw [alphaPoissonIntegral_def]
  exact (norm_integral_mul_le_circleLpNorm hK hf1).trans
    (mul_le_mul_of_nonneg_right hK_le (circleLpNorm_nonneg 1 f))

/-- Sharp global-constant pointwise estimate for $p = 1$:
$$|P_\alpha[f^\ast](z)| \le \frac{b_{\alpha, 1}}{1 - |z|^2} \|f^\ast\|_1.$$ -/
theorem theorem_one_seconda_one {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ pointBoundConstOne α / (1 - ‖z‖ ^ 2) * circleLpNorm 1 f := by
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine (theorem_one_prima_one hα hf hz).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (circleLpNorm_nonneg 1 f)
  exact div_le_div_of_nonneg_right
    (pointBoundBOne_le_pointBoundConstOne hα (norm_nonneg z) hr1.le) hM.le

/-- Sharpness of the radial bound $B_{\alpha, 1}(|z|)$ for $p = 1$. -/
theorem theorem_one_prima_one_sharp {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∀ ε > 0, ∃ f : ℂ → ℂ,
      Integrable f unitCircleMeasure ∧
      circleLpNorm 1 f = 1 ∧
      (pointBoundBOne α ‖z‖ - ε) / (1 - ‖z‖ ^ 2) < ‖alphaPoissonIntegral α f z‖ := by
  intro ε hε
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hM : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set ζ₀ : ℂ := unitCircleParam z.arg
  have hprod : z * star ζ₀ = (‖z‖ : ℂ) := by
    have hpolar : z = (‖z‖ : ℂ) * unitCircleParam z.arg := by
      rw [unitCircleParam_def, mul_comm I]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    conv_lhs => rw [hpolar]
    dsimp only [ζ₀]
    rw [star_unitCircleParam, mul_assoc, unitCircleParam_def, unitCircleParam_def,
      ← Complex.exp_add]
    have hzero : I * (z.arg : ℂ) + I * ((-z.arg : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  have hK0 : alphaPoissonKernel α (z * star ζ₀) = pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) := by
    rw [hprod, alphaPoissonKernel_ofReal_norm α hz]
  have hcont_at : ContinuousAt (fun ζ : ℂ ↦ alphaPoissonKernel α (z * star ζ)) ζ₀ := by
    have harg : Continuous (fun ζ : ℂ ↦ z * star ζ) := continuous_const.mul continuous_star
    have hnorm0 : ‖z * star ζ₀‖ = ‖z‖ := by
      rw [hprod, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    have hsub0 : 1 - z * star ζ₀ ≠ 0 := by
      refine sub_ne_zero.mpr fun heq ↦ ?_
      have hn := congrArg norm heq
      rw [norm_one, hnorm0] at hn
      linarith
    rw [show (fun ζ : ℂ ↦ alphaPoissonKernel α (z * star ζ)) =
        fun ζ : ℂ ↦ alphaPoissonNormConst α * (1 - ‖z * star ζ‖ ^ 2) ^ (α + 1) /
          ‖1 - z * star ζ‖ ^ (α + 2) from funext fun ζ ↦ alphaPoissonKernel_def α _]
    refine ContinuousAt.div ?_ ?_ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hsub0) _).ne'
    · refine continuousAt_const.mul
        ((continuousAt_const.sub (harg.norm.pow 2).continuousAt).rpow_const (Or.inl ?_))
      change (1 : ℝ) - ‖z * star ζ₀‖ ^ 2 ≠ 0
      rw [hnorm0]
      exact hM.ne'
    · exact (continuousAt_const.sub harg.continuousAt).norm.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hsub0))
  set η : ℝ := ε / (2 * (1 - ‖z‖ ^ 2))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at η hη
  let g : ℂ → ℝ := fun ζ ↦ max (0 : ℝ) (1 - ‖ζ - ζ₀‖ / δ)
  have hg_cont : Continuous g :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const δ))
  have hg_nonneg : ∀ ζ : ℂ, 0 ≤ g ζ := fun _ ↦ le_max_left _ _
  have hg_zero : g ζ₀ = 1 := by simp [g]
  have hg_supp : ∀ ζ : ℂ, g ζ ≠ 0 → ‖ζ - ζ₀‖ < δ := fun ζ hne ↦ by
    have hpos : 0 < g ζ := lt_of_le_of_ne (hg_nonneg ζ) hne.symm
    have h1 : 0 < 1 - ‖ζ - ζ₀‖ / δ := by
      by_contra hle
      push Not at hle
      have : g ζ = 0 := max_eq_left hle
      linarith
    have h2 : ‖ζ - ζ₀‖ / δ < 1 := by linarith
    exact (div_lt_one hδ_pos).mp h2
  set cI : ℝ := ∫ ζ, g ζ ∂unitCircleMeasure
  have hcI_pos : 0 < cI := by
    dsimp only [cI]
    rw [integral_unitCircleMeasure_eq, smul_eq_mul]
    refine mul_pos (by positivity) ?_
    have hper : Function.Periodic (fun t : ℝ ↦ g (unitCircleParam t)) (2 * π) := fun t ↦ by
      dsimp only
      have h2pi : unitCircleParam (t + 2 * π) = unitCircleParam t := by
        rw [unitCircleParam_def, unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]
        have h : Complex.I * ((2 * π : ℝ) : ℂ) = (2 * π : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.exp_two_pi_mul_I, mul_one]
      rw [h2pi]
    rw [← integral_zero_two_pi_add_shift hper (z.arg - π)]
    have h0 : (0 : ℝ) = ∫ _ in (0 : ℝ)..(2 * π), (0 : ℝ) := by simp
    conv_lhs => rw [h0]
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    have hcont_g : Continuous (fun t : ℝ ↦ g (unitCircleParam (t + (z.arg - π)))) :=
      hg_cont.comp (continuous_unitCircleParam.comp (continuous_id.add continuous_const))
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h2pi_pos
      continuousOn_const hcont_g.continuousOn
      (fun t _ ↦ hg_nonneg _) ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    have harg_eq : π + (z.arg - π) = z.arg := by ring
    rw [harg_eq]
    simpa only [ζ₀, hg_zero] using zero_lt_one
  let f : ℂ → ℂ := fun ζ ↦ ((cI⁻¹ * g ζ : ℝ) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (continuous_const.mul hg_cont)
  have hf_mem1 : MemLp f 1 unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet hf_cont.continuousOn 1
  have hf_int : Integrable f unitCircleMeasure := memLp_one_iff_integrable.mp hf_mem1
  have hf_norm : circleLpNorm 1 f = 1 := by
    rw [circleLpNorm_one_eq_intervalIntegral hf_int]
    have hpt : ∀ t : ℝ, ‖f (unitCircleParam t)‖ = cI⁻¹ * g (unitCircleParam t) := fun t ↦ by
      dsimp only [f]
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg _))]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_comm (2 * π)⁻¹, mul_assoc, ← smul_eq_mul (2 * π)⁻¹,
      ← integral_unitCircleMeasure_eq g, inv_mul_cancel₀ hcI_pos.ne']
  have hKf_int : Integrable (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ))
      unitCircleMeasure := by
    have hmem : MemLp (fun ζ ↦ ((alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ) : ℝ) : ℂ))
        1 unitCircleMeasure :=
      memLp_of_continuousOn_unitCircleSet
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_alphaPoissonKernel_mul_star α hz).mul
            (continuousOn_const.mul hg_cont.continuousOn))) 1
    have h1 := Complex.reCLM.integrable_comp (memLp_one_iff_integrable.mp hmem)
    exact h1.congr (Filter.Eventually.of_forall fun ζ ↦ Complex.ofReal_re _)
  have hg_int : Integrable (fun ζ ↦ cI⁻¹ * g ζ) unitCircleMeasure := by
    have h1 := Complex.reCLM.integrable_comp hf_int
    exact h1.congr (Filter.Eventually.of_forall fun ζ ↦ Complex.ofReal_re _)
  have hlow_pt : ∀ ζ : ℂ,
      (pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η) * (cI⁻¹ * g ζ) ≤
        alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ) := fun ζ ↦ by
    by_cases hgz : g ζ = 0
    · simp [hgz]
    · have hdist : dist ζ ζ₀ < δ := by
        rw [Complex.dist_eq]
        exact hg_supp ζ hgz
      have hK_near := hδ hdist
      rw [Real.dist_eq, hK0] at hK_near
      have hK_ge : pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η ≤
          alphaPoissonKernel α (z * star ζ) := by
        linarith [(abs_lt.mp hK_near).1]
      exact mul_le_mul_of_nonneg_right hK_ge (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg ζ))
  have hval_ge : pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η ≤
      ∫ ζ, alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ) ∂unitCircleMeasure := by
    have hlhs : ∫ ζ, (pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η) * (cI⁻¹ * g ζ) ∂unitCircleMeasure =
        pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η := by
      rw [integral_const_mul, integral_const_mul, inv_mul_cancel₀ hcI_pos.ne', mul_one]
    rw [← hlhs]
    exact integral_mono (hg_int.const_mul _) hKf_int hlow_pt
  have hval_nonneg :
      0 ≤ ∫ ζ, alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ) ∂unitCircleMeasure := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    exact mul_nonneg (alphaPoissonKernel_nonneg hα (kernel_mul_star_mem_openUnitDisk hz hζ))
      (mul_nonneg (inv_nonneg.mpr hcI_pos.le) (hg_nonneg ζ))
  have hpoi : ‖alphaPoissonIntegral α f z‖ =
      ∫ ζ, alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ) ∂unitCircleMeasure := by
    rw [alphaPoissonIntegral_eq_intervalIntegral]
    have hpt : ∀ t : ℝ,
        (alphaPoissonKernel α (z * unitCircleParam (-t)) : ℂ) * f (unitCircleParam t) =
          ((alphaPoissonKernel α (z * star (unitCircleParam t)) *
            (cI⁻¹ * g (unitCircleParam t)) : ℝ) : ℂ) := fun t ↦ by
      dsimp only [f]
      rw [star_unitCircleParam, ← Complex.ofReal_mul]
    simp_rw [hpt, intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
    rw [← smul_eq_mul (2 * π)⁻¹,
      ← integral_unitCircleMeasure_eq
        (fun ζ ↦ alphaPoissonKernel α (z * star ζ) * (cI⁻¹ * g ζ)),
      Complex.norm_real, Real.norm_of_nonneg hval_nonneg]
  refine ⟨f, hf_int, hf_norm, ?_⟩
  rw [hpoi]
  have hlt : (pointBoundBOne α ‖z‖ - ε) / (1 - ‖z‖ ^ 2) <
      pointBoundBOne α ‖z‖ / (1 - ‖z‖ ^ 2) - η := by
    dsimp only [η]
    rw [sub_div, sub_lt_sub_iff_left]
    have h2 : ε / (2 * (1 - ‖z‖ ^ 2)) = (ε / (1 - ‖z‖ ^ 2)) / 2 := by
      field_simp [hM.ne']
    rw [h2]
    exact half_lt_self (div_pos hε hM)
  exact hlt.trans_le hval_ge

/-- Sharpness of the global boundary constant $b_{\alpha, 1}$ for $p = 1$. -/
theorem theorem_one_seconda_one_sharp {α : ℝ} (hα : -1 < α) :
    ∀ ε > 0, ∃ z ∈ openUnitDisk, ∃ f : ℂ → ℂ,
      Integrable f unitCircleMeasure ∧
      circleLpNorm 1 f = 1 ∧
      (pointBoundConstOne α - ε) / (1 - ‖z‖ ^ 2) < ‖alphaPoissonIntegral α f z‖ := by
  intro ε hε
  obtain ⟨r, z, _, hr1, hz, hnorm_z, hlt⟩ :=
    exists_mem_openUnitDisk_of_tendsto_nhdsLT (tendsto_pointBoundBOne_one α) (half_pos hε)
  obtain ⟨f, hf_int, hf_norm, hf_gt⟩ := theorem_one_prima_one_sharp hα hz (ε / 2) (half_pos hε)
  refine ⟨z, hz, f, hf_int, hf_norm, ?_⟩
  have hM : 0 < 1 - ‖z‖ ^ 2 := by rw [hnorm_z]; nlinarith
  have hnum : pointBoundConstOne α - ε < pointBoundBOne α ‖z‖ - ε / 2 := by
    rw [hnorm_z]; linarith
  exact (div_lt_div_of_pos_right hnum hM).trans hf_gt

end ExponentOne

/-! ### 5. Sharp Pointwise Bounds and $L^\infty$ Estimates for $p = \infty$ ($q = 1$) -/

section ExponentTop

/-- Sharp radial pointwise estimate for $p = \infty$ ($q = 1$):
$$|P_\alpha[f^\ast](z)| \le B_{\alpha, \infty}(|z|)\, \|f^\ast\|_\infty.$$ -/
theorem theorem_one_prima_top {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ pointBoundB α 1 ‖z‖ * circleLpNorm ⊤ f := by
  have : ENNReal.HolderConjugate 1 ⊤ := ⟨by simp⟩
  have hK : MemLp (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) 1 unitCircleMeasure :=
    memLp_of_continuousOn_unitCircleSet
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_alphaPoissonKernel_mul_star α hz)) 1
  have hK_norm : circleLpNorm 1 (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) =
      pointBoundB α 1 ‖z‖ := by
    have h := circleLpNorm_alphaPoissonKernel_of_pos (q := 1) hα one_pos hz
    simpa [div_one, sub_self, Real.rpow_zero, mul_one] using h
  rw [alphaPoissonIntegral_def, ← hK_norm]
  exact norm_integral_mul_le_circleLpNorm hK hf

/-- Sharpness of the radial bound $B_{\alpha, \infty}(|z|)$ for $p = \infty$, attained by
$f^\ast \equiv 1$. -/
theorem theorem_one_prima_top_sharp {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ,
      MemLp f ⊤ unitCircleMeasure ∧
      circleLpNorm ⊤ f = 1 ∧
      ‖alphaPoissonIntegral α f z‖ = pointBoundB α 1 ‖z‖ := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  refine ⟨fun _ ↦ 1, memLp_const 1, ?_, ?_⟩
  · rw [circleLpNorm_const ENNReal.top_ne_zero, norm_one]
  · rw [alphaPoissonIntegral_const_one hα hz, Complex.norm_real,
      Real.norm_of_nonneg
        (pointBoundB_pos hα le_rfl (norm_nonneg z) (mem_openUnitDisk_iff.mp hz).le).le]

/-- Sharpness of the global boundary constant $1$ for $p = \infty$. -/
theorem theorem_one_seconda_top_sharp {α : ℝ} (hα : -1 < α) :
    ∀ ε > 0, ∃ z ∈ openUnitDisk, ∃ f : ℂ → ℂ,
      MemLp f ⊤ unitCircleMeasure ∧
      circleLpNorm ⊤ f = 1 ∧
      1 - ε < ‖alphaPoissonIntegral α f z‖ := by
  intro ε hε
  have hlim := tendsto_pointBoundB_one hα le_rfl
  rw [pointBoundConst_one_right hα] at hlim
  obtain ⟨r, z, _, _, hz, hnorm_z, hlt⟩ := exists_mem_openUnitDisk_of_tendsto_nhdsLT hlim hε
  obtain ⟨f, hf_mem, hf_norm, hf_eq⟩ := theorem_one_prima_top_sharp hα hz
  refine ⟨z, hz, f, hf_mem, hf_norm, ?_⟩
  rwa [hf_eq, hnorm_z]

/-- Universal non-strict $L^\infty$ bound for all $\alpha > -1$ and $z \in \mathbb{D}$:
$|P_\alpha[f^\ast](z)| \le \|f^\ast\|_\infty$. -/
theorem theorem_one_linfty_le {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ circleLpNorm ⊤ f := by
  have hB : pointBoundB α 1 ‖z‖ ≤ 1 := by
    rw [pointBoundB_one_right]
    exact alphaPoissonNormConst_mul_integral_le_one hα (norm_nonneg z)
      (mem_openUnitDisk_iff.mp hz).le
  calc ‖alphaPoissonIntegral α f z‖
      ≤ pointBoundB α 1 ‖z‖ * circleLpNorm ⊤ f := theorem_one_prima_top hα hf hz
    _ ≤ 1 * circleLpNorm ⊤ f := mul_le_mul_of_nonneg_right hB (circleLpNorm_nonneg ⊤ f)
    _ = circleLpNorm ⊤ f := one_mul _

/-- Strict $L^\infty$ bound for $\alpha > -1$, $\alpha \ne 0$, $\|f^\ast\|_\infty > 0$, and
$z \in \mathbb{D}$: $|P_\alpha[f^\ast](z)| < \|f^\ast\|_\infty$. -/
theorem theorem_one_linfty_lt {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0)
    {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure) (hf0 : 0 < circleLpNorm ⊤ f)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaPoissonIntegral α f z‖ < circleLpNorm ⊤ f := by
  have hB : pointBoundB α 1 ‖z‖ < 1 := by
    rw [pointBoundB_one_right]
    exact alphaPoissonNormConst_mul_integral_lt_one hα hα0 (norm_nonneg z)
      (mem_openUnitDisk_iff.mp hz)
  calc ‖alphaPoissonIntegral α f z‖
      ≤ pointBoundB α 1 ‖z‖ * circleLpNorm ⊤ f := theorem_one_prima_top hα hf hz
    _ < 1 * circleLpNorm ⊤ f := mul_lt_mul_of_pos_right hB hf0
    _ = circleLpNorm ⊤ f := one_mul _

end ExponentTop

end Papers.arxiv_2402_16062
