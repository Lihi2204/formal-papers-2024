module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Garcia-Sanchez, Ana Maria Mancho,
   Makrina Agaoglou, Stephen Wiggins, "New links between invariant dynamical structures and
   uncertainty quantification", arXiv:2401.14760 (v1), https://arxiv.org/abs/2401.14760v1, DOI:
   https://doi.org/10.1016/j.physd.2023.133826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14760/README.md.
-/

public import Papers.arxiv_2401_14760.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Appendix Asymptotics and Singular-Feature Alignment with the Unstable Manifold

This module formalizes the complete analytical proof in the Appendix of García-Sánchez, Mancho,
Agaoglou, and Wiggins (`arXiv:2401.14760v1`, `P25.tex`, lines 375–483): for the planar linear
hyperbolic saddle system $\dot{x} = \lambda x$, $\dot{y} = -\lambda y$ ($\lambda > 0$), the
unstable manifold $W^u(0,0)$ of the hyperbolic fixed point $(0,0)$ is aligned with singular
features of $L_{BUQ}$ (loci where the transversal derivative $\partial_{y_1} L_{BUQ}$ is
undefined) for sufficiently large backward integration time $\tau$.

## Main declarations

- `Papers.arxiv_2401_14760.saddleBackwardUQ_factorization`: exact algebraic factorization
  $L_{BUQ}((x_1, y_1), t_1, \tau, p) = |x_1|^p |\omega - a|^p + |y_1|^p \omega^{-p} |1 - b\omega|^p$
  where $\omega = e^{-\lambda\tau}$, $a = x^*/x_1$, and $b = y^*/y_1$.
- `Papers.arxiv_2401_14760.exists_threshold_sub_pos`,
  `Papers.arxiv_2401_14760.exists_threshold_one_sub_mul_pos`: existence of the backward-time
  threshold $t_L$ guaranteeing $a - \omega > 0$ (for $a > 0$) and $1 - b\omega > 0$ (for
  $y_1 \neq 0$) for all $\tau > t_L$.
- `Papers.arxiv_2401_14760.saddleBackwardUQ_firstTerm_isBigO`: asymptotic expansion
  $|x_1 e^{-\lambda\tau} - x^*|^p - |x^*|^p = O(e^{-\lambda\tau})$ as $\tau \to +\infty$ for
  $x^* \neq 0$.
- `Papers.arxiv_2401_14760.saddleBackwardUQ_secondTerm_isBigO`: asymptotic expansion
  $|y_1 e^{\lambda\tau} - y^*|^p - |y_1|^p e^{\lambda\tau p} = O(e^{-\lambda(1-p)\tau})$ as
  $\tau \to +\infty$ for $0 < p < 1$ and $y_1 \neq 0$.
- `Papers.arxiv_2401_14760.tendsto_saddleBackwardUQ_sub_leading`: convergence of
  $L_{BUQ}((x_1, y_1), t_1, \tau, p) - (|x^*|^p + |y_1|^p e^{\lambda\tau p}) \to 0$ as
  $\tau \to +\infty$ for $0 < p < 1$ and $y_1 \neq 0$.
- `Papers.arxiv_2401_14760.not_differentiableAt_leading_transversal`: non-differentiability of
  the leading asymptotic profile $y \mapsto |x^*|^p + |y|^p e^{\lambda\tau p}$ at $y = 0$
  along $W^u(0,0)$ for all $0 < p \le 1$.
- `Papers.arxiv_2401_14760.not_differentiableAt_saddleBackwardUQ_transversal_iff` and
  `Papers.arxiv_2401_14760.tendsto_singularLocus_zero`: exact characterization of the
  transversal singular locus $y = y^* e^{-\lambda\tau}$ of $L_{BUQ}$ and its exponential
  alignment with $W^u(0,0)$ as $\tau \to +\infty$.
- `Papers.arxiv_2401_14760.erratum_taylor_pos_sign_counterexample`,
  `Papers.arxiv_2401_14760.erratum_zero_target_decay_counterexample`: compiling counterexamples
  documenting two minor discrepancies in the Appendix display formulas.

## Source correspondence

- `P25.tex` Appendix Eqs. `\eqref{LUQsaddle}`, `\eqref{dominant positive unstable}`,
  `\eqref{dominant abs unstable}`, and `\eqref{luqapp1}`.
-/

public section

namespace Papers.arxiv_2401_14760

/-- Exact algebraic factorization of $L_{BUQ}$ for the linear saddle when $x_1 \neq 0$ and
$y_1 \neq 0$, setting $\omega = e^{-\lambda\tau}$, $a = x^*/x_1$, and $b = y^*/y_1$:
$$L_{BUQ}((x_1, y_1), t_1, \tau, p) =
|x_1|^p |\omega - a|^p + |y_1|^p \omega^{-p} |1 - b\omega|^p.$$ -/
theorem saddleBackwardUQ_factorization (lam : ℝ) {x₁ y₁ : ℝ} (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0)
    (xStar yStar t₁ τ p : ℝ) :
    let ω := Real.exp (-lam * τ)
    let a := xStar / x₁
    let b := yStar / y₁
    saddleBackwardUQ lam x₁ y₁ xStar yStar t₁ τ p =
      |x₁| ^ p * |ω - a| ^ p + |y₁| ^ p * ω ^ (-p) * |1 - b * ω| ^ p := by
  intro ω a b
  rw [saddleBackwardUQ_apply]
  have hωpos : 0 < ω := Real.exp_pos (-lam * τ)
  have h1 : |x₁ * ω - xStar| ^ p = |x₁| ^ p * |ω - a| ^ p := by
    have hmul : x₁ * ω - xStar = x₁ * (ω - a) := by
      dsimp [a]
      field_simp [hx₁]
    rw [hmul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h2 : |y₁ * Real.exp (lam * τ) - yStar| ^ p =
      |y₁| ^ p * ω ^ (-p) * |1 - b * ω| ^ p := by
    have hexp : Real.exp (lam * τ) = ω⁻¹ := by
      dsimp [ω]
      rw [← Real.exp_neg]
      congr 1
      ring
    have hmul : y₁ * ω⁻¹ - yStar = (y₁ * ω⁻¹) * (1 - b * ω) := by
      dsimp [b]
      have hωne : ω ≠ 0 := hωpos.ne'
      field_simp [hy₁, hωne]
    rw [hexp, hmul, abs_mul, abs_mul, abs_inv, abs_of_pos hωpos,
      Real.mul_rpow (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hωpos.le)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hωpos.le),
      Real.inv_rpow hωpos.le, Real.rpow_neg hωpos.le]
  exact congrArg₂ (· + ·) h1 h2

/-- When $\lambda > 0$ and $a > 0$, there exists a threshold $t_L \in \mathbb{R}$ such that
$a - e^{-\lambda\tau} > 0$ (and hence $|e^{-\lambda\tau} - a| = a - e^{-\lambda\tau}$) for all
$\tau > t_L$. -/
theorem exists_threshold_sub_pos {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) :
    ∃ tL : ℝ, ∀ τ : ℝ, tL < τ → 0 < a - Real.exp (-lam * τ) := by
  refine ⟨-Real.log a / lam, fun τ hτ => ?_⟩
  have h1 : -Real.log a < τ * lam := (div_lt_iff₀ hlam).mp hτ
  have h2 : -lam * τ < Real.log a := by linarith
  have h3 : Real.exp (-lam * τ) < a := by
    calc
      Real.exp (-lam * τ) < Real.exp (Real.log a) := Real.exp_lt_exp.mpr h2
      _ = a := Real.exp_log ha
  linarith

/-- For $\lambda > 0$ and any $b \in \mathbb{R}$, there exists a threshold $t_L \in \mathbb{R}$
such that $|b| e^{-\lambda\tau} < 1$ and $1 - b e^{-\lambda\tau} > 0$ for all $\tau > t_L$. -/
theorem exists_threshold_one_sub_mul_pos {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    ∃ tL : ℝ, ∀ τ : ℝ, tL < τ →
      |b| * Real.exp (-lam * τ) < 1 ∧ 0 < 1 - b * Real.exp (-lam * τ) := by
  have hb1 : 0 < |b| + 1 := by linarith [abs_nonneg b]
  refine ⟨Real.log (|b| + 1) / lam, fun τ hτ => ?_⟩
  have h1 : Real.log (|b| + 1) < τ * lam := (div_lt_iff₀ hlam).mp hτ
  have h2 : -lam * τ < -Real.log (|b| + 1) := by linarith
  have hexp : Real.exp (-lam * τ) < (|b| + 1)⁻¹ := by
    calc
      Real.exp (-lam * τ) < Real.exp (-Real.log (|b| + 1)) := Real.exp_lt_exp.mpr h2
      _ = (Real.exp (Real.log (|b| + 1)))⁻¹ := Real.exp_neg _
      _ = (|b| + 1)⁻¹ := by rw [Real.exp_log hb1]
  have hmul : |b| * Real.exp (-lam * τ) < 1 := by
    calc
      |b| * Real.exp (-lam * τ) ≤ |b| * (|b| + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp.le (abs_nonneg b)
      _ < 1 := by
        rw [mul_inv_lt_iff₀ hb1]
        linarith
  have hle : b * Real.exp (-lam * τ) ≤ |b| * Real.exp (-lam * τ) :=
    mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_nonneg _)
  exact ⟨hmul, by linarith⟩

private theorem tendsto_exp_neg_mul_zero' {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun τ : ℝ => Real.exp (-lam * τ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun τ : ℝ => lam * τ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hlam Filter.tendsto_id
  have hneg : Filter.Tendsto (fun u : ℝ => -u) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot
  have hcomp : Filter.Tendsto (fun τ : ℝ => -(lam * τ)) Filter.atTop Filter.atBot :=
    hneg.comp h1
  have h2 : Filter.Tendsto (fun τ : ℝ => -lam * τ) Filter.atTop Filter.atBot := by
    convert hcomp using 1
    ext τ
    ring
  exact Real.tendsto_exp_atBot.comp h2

private theorem rpow_sub_isBigO_of_pos {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun h : ℝ => (c + h) ^ p - c ^ p) =O[nhds 0] (fun h : ℝ => h) := by
  have hd : HasDerivAt (fun u : ℝ => u ^ p) (p * c ^ (p - 1)) (c + 0) := by
    simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl hc.ne')
  have hadd : HasDerivAt (fun h : ℝ => c + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add c
  have hcomp : HasDerivAt (fun h : ℝ => (c + h) ^ p) (p * c ^ (p - 1) * 1) 0 :=
    hd.comp (0 : ℝ) hadd
  simpa using hcomp.isBigO_sub

/-- First-term asymptotic expansion in the Appendix: for $\lambda > 0$, $x^* \neq 0$, and any
$x_1, p \in \mathbb{R}$,
$$|x_1 e^{-\lambda\tau} - x^*|^p - |x^*|^p = O(e^{-\lambda\tau})
\quad \text{as } \tau \to +\infty.$$ -/
theorem saddleBackwardUQ_firstTerm_isBigO {lam : ℝ} (hlam : 0 < lam) (x₁ : ℝ)
    {xStar : ℝ} (hxStar : xStar ≠ 0) (p : ℝ) :
    (fun τ : ℝ => |x₁ * Real.exp (-lam * τ) - xStar| ^ p - |xStar| ^ p)
      =O[Filter.atTop] (fun τ : ℝ => Real.exp (-lam * τ)) := by
  have hc : 0 < |xStar| := abs_pos.mpr hxStar
  set h : ℝ → ℝ := fun τ => |x₁ * Real.exp (-lam * τ) - xStar| - |xStar|
  have hh_bound : ∀ τ : ℝ, ‖h τ‖ ≤ |x₁| * Real.exp (-lam * τ) := by
    intro τ
    rw [Real.norm_eq_abs]
    have h1 : |h τ| ≤ |x₁ * Real.exp (-lam * τ) - xStar - (-xStar)| := by
      simpa [h, abs_neg] using abs_abs_sub_abs_le (x₁ * Real.exp (-lam * τ) - xStar) (-xStar)
    have h2 : x₁ * Real.exp (-lam * τ) - xStar - (-xStar) = x₁ * Real.exp (-lam * τ) := by ring
    rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
    exact h1
  have hh_zero : Filter.Tendsto h Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun τ => x₁ * Real.exp (-lam * τ) - xStar)
        Filter.atTop (nhds (x₁ * 0 - xStar)) :=
      ((tendsto_exp_neg_mul_zero' hlam).const_mul x₁).sub_const xStar
    simpa [h] using hlim.abs.sub_const |xStar|
  have hcomp : (fun τ => (|xStar| + h τ) ^ p - |xStar| ^ p) =O[Filter.atTop] h :=
    (rpow_sub_isBigO_of_pos hc p).comp_tendsto hh_zero
  have hheq : (fun τ => (|xStar| + h τ) ^ p - |xStar| ^ p) =
      (fun τ => |x₁ * Real.exp (-lam * τ) - xStar| ^ p - |xStar| ^ p) := by
    ext τ
    simp [h]
  rw [hheq] at hcomp
  have hhO : h =O[Filter.atTop] (fun τ => Real.exp (-lam * τ)) := by
    refine Asymptotics.IsBigO.of_bound |x₁| (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hh_bound τ
  exact hcomp.trans hhO

/-- Second-term asymptotic expansion in the Appendix: for $\lambda > 0$, $y_1 \neq 0$, and
$y^*, p \in \mathbb{R}$,
$$|y_1 e^{\lambda\tau} - y^*|^p - |y_1|^p e^{\lambda\tau p} =
O\big(e^{-\lambda(1-p)\tau}\big) \quad \text{as } \tau \to +\infty.$$ -/
theorem saddleBackwardUQ_secondTerm_isBigO {lam : ℝ} (hlam : 0 < lam) {y₁ : ℝ} (hy₁ : y₁ ≠ 0)
    (yStar p : ℝ) :
    (fun τ : ℝ => |y₁ * Real.exp (lam * τ) - yStar| ^ p - |y₁| ^ p * Real.exp (lam * τ * p))
      =O[Filter.atTop] (fun τ : ℝ => Real.exp (-lam * (1 - p) * τ)) := by
  set b := yStar / y₁
  set g : ℝ → ℝ := fun τ => |1 - b * Real.exp (-lam * τ)| - 1
  have hg_bound : ∀ τ : ℝ, ‖g τ‖ ≤ |b| * Real.exp (-lam * τ) := by
    intro τ
    rw [Real.norm_eq_abs]
    have h1 : |g τ| ≤ |1 - b * Real.exp (-lam * τ) - 1| := by
      simpa [g] using abs_abs_sub_abs_le (1 - b * Real.exp (-lam * τ)) 1
    have h2 : 1 - b * Real.exp (-lam * τ) - 1 = -(b * Real.exp (-lam * τ)) := by ring
    rw [h2, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
    exact h1
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun τ => 1 - b * Real.exp (-lam * τ))
        Filter.atTop (nhds (1 - b * 0)) :=
      tendsto_const_nhds.sub ((tendsto_exp_neg_mul_zero' hlam).const_mul b)
    simpa [g] using hlim.abs.sub_const 1
  have hcomp : (fun τ => (1 + g τ) ^ p - (1 : ℝ) ^ p) =O[Filter.atTop] g :=
    (rpow_sub_isBigO_of_pos zero_lt_one p).comp_tendsto hg_zero
  have hgO : g =O[Filter.atTop] (fun τ => Real.exp (-lam * τ)) := by
    refine Asymptotics.IsBigO.of_bound |b| (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hg_bound τ
  have hbase : (fun τ => |1 - b * Real.exp (-lam * τ)| ^ p - 1) =O[Filter.atTop]
      (fun τ => Real.exp (-lam * τ)) := by
    have heq : (fun τ => (1 + g τ) ^ p - (1 : ℝ) ^ p) =
        (fun τ => |1 - b * Real.exp (-lam * τ)| ^ p - 1) := by
      ext τ
      simp [g]
    rw [← heq]
    exact hcomp.trans hgO
  rcases hbase.exists_pos with ⟨C, hCpos, hC⟩
  rw [Asymptotics.isBigOWith_iff] at hC
  refine Asymptotics.IsBigO.of_bound (|y₁| ^ p * C) ?_
  filter_upwards [hC] with τ hτ
  have hexp_eq : Real.exp (lam * τ * p) = Real.exp (lam * τ) ^ p :=
    Real.exp_mul (lam * τ) p
  have hfactor : |y₁ * Real.exp (lam * τ) - yStar| ^ p - |y₁| ^ p * Real.exp (lam * τ * p) =
      |y₁| ^ p * Real.exp (lam * τ) ^ p * (|1 - b * Real.exp (-lam * τ)| ^ p - 1) := by
    have hlin : y₁ * Real.exp (lam * τ) - yStar =
        (y₁ * Real.exp (lam * τ)) * (1 - b * Real.exp (-lam * τ)) := by
      dsimp [b]
      have hprod : Real.exp (lam * τ) * Real.exp (-lam * τ) = 1 := by
        rw [← Real.exp_add]
        have hz : lam * τ + -lam * τ = 0 := by ring
        rw [hz, Real.exp_zero]
      calc
        y₁ * Real.exp (lam * τ) - yStar
            = y₁ * Real.exp (lam * τ) - yStar * (Real.exp (lam * τ) * Real.exp (-lam * τ)) := by
              rw [hprod, mul_one]
        _ = (y₁ * Real.exp (lam * τ)) * (1 - yStar / y₁ * Real.exp (-lam * τ)) := by
              field_simp [hy₁]
    rw [hexp_eq, hlin, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (Real.exp_nonneg _)]
    ring
  rw [hfactor, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)] at hτ
  calc
    |y₁| ^ p * Real.exp (lam * τ) ^ p * |(|1 - b * Real.exp (-lam * τ)| ^ p - 1)|
        ≤ |y₁| ^ p * Real.exp (lam * τ) ^ p * (C * Real.exp (-lam * τ)) := by
          gcongr
    _ = |y₁| ^ p * C * (Real.exp (lam * τ) ^ p * Real.exp (-lam * τ)) := by ring
    _ = |y₁| ^ p * C * Real.exp (-lam * (1 - p) * τ) := by
          congr 1
          rw [← Real.exp_mul, ← Real.exp_add]
          congr 1
          ring

/-- Leading-order asymptotic approximation of $L_{BUQ}$ in Eq. `\eqref{luqapp1}`: for
$\lambda > 0$, $0 < p < 1$, and $y_1 \neq 0$,
$$L_{BUQ}((x_1, y_1), t_1, \tau, p) - \big(|x^*|^p + |y_1|^p e^{\lambda\tau p}\big)
\xrightarrow{\tau \to +\infty} 0.$$ -/
theorem tendsto_saddleBackwardUQ_sub_leading {lam p : ℝ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hp1 : p < 1) (x₁ : ℝ) {y₁ : ℝ} (hy₁ : y₁ ≠ 0) (xStar yStar t₁ : ℝ) :
    Filter.Tendsto
      (fun τ : ℝ =>
        saddleBackwardUQ lam x₁ y₁ xStar yStar t₁ τ p -
          (|xStar| ^ p + |y₁| ^ p * Real.exp (lam * τ * p)))
      Filter.atTop (nhds 0) := by
  have ht1 : Filter.Tendsto
      (fun τ : ℝ => |x₁ * Real.exp (-lam * τ) - xStar| ^ p - |xStar| ^ p)
      Filter.atTop (nhds 0) := by
    by_cases hxStar : xStar = 0
    · subst hxStar
      simp only [sub_zero, abs_zero, Real.zero_rpow hp0.ne']
      simp_rw [abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (abs_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
      have hrate : Filter.Tendsto (fun τ : ℝ => Real.exp (-(lam * p) * τ))
          Filter.atTop (nhds 0) := by
        simpa [neg_mul] using tendsto_exp_neg_mul_zero' (mul_pos hlam hp0)
      have hlim : Filter.Tendsto (fun τ : ℝ => |x₁| ^ p * Real.exp (-(lam * p) * τ))
          Filter.atTop (nhds (|x₁| ^ p * 0)) :=
        hrate.const_mul (|x₁| ^ p)
      convert hlim using 1
      · ext τ
        ring_nf
      · simp
    · exact (saddleBackwardUQ_firstTerm_isBigO hlam x₁ hxStar p).trans_tendsto
        (tendsto_exp_neg_mul_zero' hlam)
  have ht2 : Filter.Tendsto
      (fun τ : ℝ => |y₁ * Real.exp (lam * τ) - yStar| ^ p - |y₁| ^ p * Real.exp (lam * τ * p))
      Filter.atTop (nhds 0) := by
    have hrate : Filter.Tendsto (fun τ : ℝ => Real.exp (-lam * (1 - p) * τ))
        Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using tendsto_exp_neg_mul_zero' (mul_pos hlam (sub_pos.mpr hp1))
    exact (saddleBackwardUQ_secondTerm_isBigO hlam hy₁ yStar p).trans_tendsto hrate
  have hsum := ht1.add ht2
  convert hsum using 1
  · ext τ
    rw [saddleBackwardUQ_apply]
    ring
  · simp

/-- For any exponent $0 < p \le 1$, the map $y \mapsto |y|^p$ is not differentiable at $y = 0$. -/
theorem not_differentiableAt_rpow_abs_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ DifferentiableAt ℝ (fun y : ℝ => |y| ^ p) 0 := by
  intro hd
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · simp only [Real.rpow_one] at hd
    have hright : Filter.Tendsto (fun h : ℝ => h⁻¹ * (|0 + h| - |0|))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv abs 0)) :=
      hd.hasDerivAt.tendsto_slope_zero_right
    have hleft : Filter.Tendsto (fun h : ℝ => h⁻¹ * (|0 + h| - |0|))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv abs 0)) :=
      hd.hasDerivAt.tendsto_slope_zero_left
    have h1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv abs 0)) := by
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [abs_of_pos hh, inv_mul_cancel₀ (ne_of_gt hh)]
    have h2 : Filter.Tendsto (fun _ : ℝ => (-1 : ℝ))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv abs 0)) := by
      refine hleft.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      rw [zero_add, abs_zero, sub_zero, abs_of_neg hh, mul_neg, inv_mul_cancel₀ (ne_of_lt hh)]
    have hd1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
      tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ)))
    have hd2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
      tendsto_nhds_unique h2 (tendsto_const_nhds (x := (-1 : ℝ)))
    linarith
  · have hslope : Filter.Tendsto
        (fun h : ℝ => h⁻¹ * (|0 + h| ^ p - |0| ^ p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (fun y : ℝ => |y| ^ p) 0)) :=
      hd.hasDerivAt.tendsto_slope_zero_right
    have hrew : Filter.Tendsto (fun h : ℝ => (h ^ (1 - p))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (fun y : ℝ => |y| ^ p) 0)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [zero_add, abs_zero, Real.zero_rpow hp0.ne', sub_zero, abs_of_pos hh,
        ← Real.rpow_neg_one h, ← Real.rpow_add hh, ← Real.rpow_neg hh.le]
      congr 1
      ring
    have h1p : 0 < 1 - p := sub_pos.mpr hlt
    have ht0 : Filter.Tendsto (fun h : ℝ => h ^ (1 - p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun h : ℝ => h ^ (1 - p)) 0 :=
          (Real.continuous_rpow_const h1p.le).continuousAt
        simpa [Real.zero_rpow h1p.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact Real.rpow_pos_of_pos hh _
    have hatTop : Filter.Tendsto (fun h : ℝ => (h ^ (1 - p))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp ht0
    exact not_tendsto_atTop_of_tendsto_nhds hrew hatTop

/-- Singular feature of the leading asymptotic profile along the unstable manifold $W^u(0,0)$:
for any $\lambda > 0$, $\tau > 0$, $0 < p \le 1$, and $x^* \in \mathbb{R}$, the transversal slice
$y \mapsto |x^*|^p + |y|^p e^{\lambda\tau p}$ fails to be differentiable at $y = 0$. -/
theorem not_differentiableAt_leading_transversal {lam tau p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (xStar : ℝ) :
    ¬ DifferentiableAt ℝ (fun y : ℝ => |xStar| ^ p + |y| ^ p * Real.exp (lam * tau * p)) 0 := by
  intro hd
  have hsub : DifferentiableAt ℝ (fun y : ℝ => |y| ^ p * Real.exp (lam * tau * p)) 0 := by
    simpa using hd.sub (differentiableAt_const (|xStar| ^ p))
  have hdiv : DifferentiableAt ℝ (fun y : ℝ => |y| ^ p) 0 := by
    simpa [Real.exp_ne_zero] using hsub.div_const (Real.exp (lam * tau * p))
  exact not_differentiableAt_rpow_abs_zero hp0 hp1 hdiv

/-- Exact characterization of the transversal singular locus of $L_{BUQ}$ for the linear
saddle: for $0 < p \le 1$, the transversal slice $y \mapsto L_{BUQ}((x_1, y), t_1, \tau, p)$
fails to have a derivative at $y$ if and only if $y = y^* e^{-\lambda\tau}$. -/
theorem not_differentiableAt_saddleBackwardUQ_transversal_iff
    {lam p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x₁ xStar yStar t₁ τ y : ℝ) :
    ¬ DifferentiableAt ℝ (fun y' : ℝ => saddleBackwardUQ lam x₁ y' xStar yStar t₁ τ p) y ↔
      y = yStar * Real.exp (-lam * τ) := by
  have hrew : (fun y' : ℝ => saddleBackwardUQ lam x₁ y' xStar yStar t₁ τ p) =
      (fun y' : ℝ =>
        |x₁ * Real.exp (-lam * τ) - xStar| ^ p +
          Real.exp (lam * τ) ^ p * |y' - yStar * Real.exp (-lam * τ)| ^ p) := by
    ext y'
    rw [saddleBackwardUQ_apply]
    congr 1
    have hexp : Real.exp (lam * τ) * Real.exp (-lam * τ) = 1 := by
      rw [← Real.exp_add]
      have hz : lam * τ + -lam * τ = 0 := by ring
      rw [hz, Real.exp_zero]
    have hmul : y' * Real.exp (lam * τ) - yStar =
        Real.exp (lam * τ) * (y' - yStar * Real.exp (-lam * τ)) := by
      calc
        y' * Real.exp (lam * τ) - yStar
            = y' * Real.exp (lam * τ) - yStar * (Real.exp (lam * τ) * Real.exp (-lam * τ)) := by
              rw [hexp, mul_one]
        _ = Real.exp (lam * τ) * (y' - yStar * Real.exp (-lam * τ)) := by ring
    rw [hmul, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (Real.exp_nonneg _) (abs_nonneg _)]
  rw [hrew]
  set y₀ := yStar * Real.exp (-lam * τ)
  set c := Real.exp (lam * τ) ^ p
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos _) p).ne'
  constructor
  · intro hnd
    by_contra hne
    have hsub : y - y₀ ≠ 0 := sub_ne_zero.mpr hne
    have hd_abs : DifferentiableAt ℝ (fun u : ℝ => |u|) (y - y₀) := by
      rcases lt_or_gt_of_ne hsub with hlt | hgt
      · exact ((hasDerivAt_id (y - y₀)).neg.congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds hlt) fun u hu => abs_of_neg hu)).differentiableAt
      · exact ((hasDerivAt_id (y - y₀)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun u hu => abs_of_pos hu)).differentiableAt
    have hd_rpow : DifferentiableAt ℝ (fun u : ℝ => |u| ^ p) (y - y₀) :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hsub))).differentiableAt.comp
        (y - y₀) hd_abs
    have hd_shift : DifferentiableAt ℝ (fun y' : ℝ => |y' - y₀| ^ p) y :=
      hd_rpow.comp y ((differentiableAt_id).sub (differentiableAt_const y₀))
    have hd_full : DifferentiableAt ℝ
        (fun y' : ℝ => |x₁ * Real.exp (-lam * τ) - xStar| ^ p + c * |y' - y₀| ^ p) y :=
      (differentiableAt_const _).add (hd_shift.const_mul c)
    exact hnd hd_full
  · rintro rfl hd_full
    have hd_mul : DifferentiableAt ℝ (fun y' : ℝ => c * |y' - y₀| ^ p) y₀ := by
      simpa using hd_full.sub (differentiableAt_const (|x₁ * Real.exp (-lam * τ) - xStar| ^ p))
    have hd_shift : DifferentiableAt ℝ (fun y' : ℝ => |y' - y₀| ^ p) (0 + y₀) := by
      simpa [hc] using hd_mul.div_const c
    have hd_zero : DifferentiableAt ℝ (fun u : ℝ => |u| ^ p) 0 := by
      have hcomp := hd_shift.comp (0 : ℝ) ((differentiableAt_id).add (differentiableAt_const y₀))
      convert hcomp using 1
      ext u
      simp
    exact not_differentiableAt_rpow_abs_zero hp0 hp1 hd_zero

/-- Exponential alignment of the transversal singular locus with $W^u(0,0)$: as $\tau \to +\infty$,
the singular ordinate $y_{\mathrm{sing}}(\tau) = y^* e^{-\lambda\tau}$ converges exponentially
to $0$ (and equals $0$ identically for all $\tau$ whenever $y^* = 0$). -/
theorem tendsto_singularLocus_zero {lam : ℝ} (hlam : 0 < lam) (yStar : ℝ) :
    Filter.Tendsto (fun τ : ℝ => yStar * Real.exp (-lam * τ)) Filter.atTop (nhds 0) := by
  simpa using (tendsto_exp_neg_mul_zero' hlam).const_mul yStar

/-- Compiling counterexample for the Taylor expansion sign in `P25.tex` Eq.
`\eqref{dominant abs unstable}` (line 436): for $a = 1 > 0$, $p = 1/2$, and $\omega = 1/4$,
$|\omega - a|^p = (3/4)^{1/2} < 1$, whereas $a^p + p \omega a^{p-1} = 9/8 > 1$. -/
theorem erratum_taylor_pos_sign_counterexample :
    |(1 : ℝ) / 4 - 1| ^ ((1 : ℝ) / 2) < 1 ∧
      (1 : ℝ) < (1 : ℝ) ^ ((1 : ℝ) / 2) + ((1 : ℝ) / 2) * ((1 : ℝ) / 4) *
        (1 : ℝ) ^ (((1 : ℝ) / 2) - 1) := by
  constructor
  · have h1 : |(1 : ℝ) / 4 - 1| ^ ((1 : ℝ) / 2) = Real.sqrt (3 / 4) := by
      have habs : |(1 : ℝ) / 4 - 1| = 3 / 4 := by norm_num
      rw [habs, ← Real.sqrt_eq_rpow]
    rw [h1, Real.sqrt_lt' (by norm_num)]
    norm_num
  · norm_num

/-- Compiling counterexample for the $O(e^{-\lambda\tau})$ remainder bound in `P25.tex` Eq.
`\eqref{dominant abs unstable}` (line 450) when $x^* = 0$ ($a = 0$): for $x_1 = 1$, $x^* = 0$,
$\lambda = 1$, and $p = 1/2$, the ratio $(|x_1 e^{-\lambda\tau} - x^*|^p - |x^*|^p) /
e^{-\lambda\tau}$ diverges to $+\infty$ as $\tau \to +\infty$. -/
theorem erratum_zero_target_decay_counterexample :
    Filter.Tendsto
      (fun τ : ℝ =>
        (|(1 : ℝ) * Real.exp (-1 * τ) - 0| ^ ((1 : ℝ) / 2) - |(0 : ℝ)| ^ ((1 : ℝ) / 2)) /
          Real.exp (-1 * τ))
      Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun τ : ℝ => Real.exp (((1 : ℝ) / 2) * τ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
  refine h1.congr' (Filter.Eventually.of_forall fun τ => ?_)
  simp only [one_mul, sub_zero, abs_zero, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0),
    abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
  rw [← Real.exp_sub]
  congr 1
  ring

end Papers.arxiv_2401_14760
