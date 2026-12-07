/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2401_02516.Defs
public import Papers.arxiv_2401_02516.HyperbolicKernel
public import Papers.arxiv_2401_02516.ParabolicBackstepping
public import Papers.arxiv_2401_02516.ParabolicBacksteppingPDE
public import Papers.arxiv_2401_02516.ParabolicKernel
public import Papers.arxiv_2401_02516.ParabolicMHE

import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2401_02516.ParabolicGoursatHelpers

/-!
# Formalization Notes Counterexamples for arXiv:2401.02516v2

Genuine-carrier Lean 4 counterexamples under **all** standing and local hypotheses of
`IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`) for the three
compiled mathematical inaccuracies identified in the paper:

1. `erratum_hyperbolicKernelBound_false`: Theorem 1 (`\label{eq:hyperbolicKernelBound}`, L186)
   states $|k(x, y)| \le M_f(1 - x) e^{M_f(x - y)(1 - x)}$ on $\mathcal{T}$. For $f \equiv 1$,
   $g \equiv 0$, $x = 9/10$, $y = 0$, the exact kernel satisfies $k(9/10, 0) \le -29/200$, violating
   $M_f(1 - 9/10) e^{M_f(9/10)(1 - 9/10)} = 0.1\,e^{0.09} < 29/200$ (repaired by
   `hyperbolicKernel_abs_le` with exponent $(1 - y)$).
2. `erratum_hyperbolicLyapunov_false`: The proof of Theorem 2 (L244-252) evaluates the time
   derivative of $V(t) = \frac{1}{2} \int_0^1 e^{c x}\tilde{w}^2\,dx$ as
   $\dot{V} = -\tilde{w}(0, t)^2 - 2 c V$ (missing the factor $\frac{1}{2}$ on both terms) and
   states `\eqref{eq:hyperbolicVSandwich}` $(1 + \bar{k})^{-2}\Vert \tilde{u}\Vert^2 \le V$
   (missing $\frac{1}{2}$). For $f \equiv 0$, $g \equiv 0$, $U \equiv 0$, $u_0(x) = (1 - x)^2$,
   $\hat{u}_0 \equiv 0$, $c = 1/2$, both claims fail at $t = 0$.
3. `erratum_parabolicTargetAndMHE_false`: Equations `\eqref{eq:parabolicTarget1}` (L492) and
   `\eqref{eq:whatsolution}` (L446-447) write the boundary-control forcing as
   $-k(1, 1) l(1, x) U(t)$ instead of $-l_x(1, x) U(t)$, and Theorem 6 asserts pointwise
   convergence of the Dirichlet sine series for all $x \in [0, 1]$ despite $\phi_n(1) = 0$. For
   $\lambda \equiv 1$, $U \equiv 1$, $u_0(x) = x$, $\hat{u}_0(x) = 2x - x^2$, we prove
   $k_x(1, 1) = -1/8$ and $l_x(1, 1) = 1/8 \ne 1/4 = k(1, 1) l(1, 1)$, so the paper's target
   forcing differs from the true forcing in $L^2((0, 1))$, the transformed observer state does not
   satisfy `\eqref{eq:parabolicTarget1}`, and the sine series fails to converge pointwise at
   $x = 1$.

## Main declarations

* `Papers.arxiv_2401_02516.erratum_hyperbolicKernelBound_false`.
* `Papers.arxiv_2401_02516.erratum_hyperbolicLyapunov_false`.
* `Papers.arxiv_2401_02516.parabolicKernel_const_one_fst_at_one`,
  `Papers.arxiv_2401_02516.erratum_parabolicTargetAndMHE_false`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`):
  * Theorem 1 (`\label{eq:hyperbolicKernelBound}`, L186):
    `erratum_hyperbolicKernelBound_false`.
  * Theorem 2 proof (L248, L252):
    `erratum_hyperbolicLyapunov_false`.
  * Theorem 6 (`\label{eq:whatsolution}`, L446-447; `\label{eq:parabolicTarget1}`, L492):
    `parabolicKernel_const_one_fst_at_one`, `erratum_parabolicTargetAndMHE_false`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral DirichletHeat TauCeti TauCeti.PDE
open scoped ContDiff Real

/-! ### 1. Erratum 1: Theorem 1 Kernel Bound (`eq:hyperbolicKernelBound`, L186) -/

section Erratum1

private lemma hyperbolicKernel_const_one_nonpos {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    hyperbolicKernel (fun _ _ ↦ 1) p.1 p.2 ≤ 0 := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let k := hyperbolicKernel f
  have hk_c : ContinuousOn k.uncurry (triangleIcc 0 1) :=
    continuousOn_hyperbolicKernel continuousOn_const
  let φ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-2 * (q.1 - q.2)) * k q.1 q.2
  have hφ_c : ContinuousOn φ (triangleIcc 0 1) :=
    ((Real.continuous_exp.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      -2 * (q.1 - q.2))).continuousOn).mul hk_c
  obtain ⟨p₀, hp₀, hp₀_max⟩ := (isCompact_triangleIcc 0 1).exists_isMaxOn
    ⟨(1, 1), mem_triangleIcc.2 (by norm_num)⟩ hφ_c
  let M : ℝ := φ p₀
  have h11 : φ (1, 1) ≤ M := hp₀_max (mem_triangleIcc.2 (by norm_num))
  have hM0 : 0 ≤ M := by
    have hk11 : k 1 1 = 0 := hyperbolicKernel_bc continuousOn_const (right_mem_Icc.2 zero_le_one)
    simpa [φ, hk11] using h11
  have hM_le : M ≤ 0 := by
    by_contra! hM_pos
    have hk_ub : ∀ q ∈ triangleIcc (0 : ℝ) 1, k q.1 q.2 ≤ M * Real.exp (2 * (q.1 - q.2)) := by
      intro q hq
      have hq_le : φ q ≤ M := hp₀_max hq
      have hexp : 0 < Real.exp (2 * (q.1 - q.2)) := Real.exp_pos _
      calc k q.1 q.2
          = Real.exp (2 * (q.1 - q.2)) * φ q := by
            dsimp only [φ]
            rw [← mul_assoc, ← Real.exp_add,
              show 2 * (q.1 - q.2) + -2 * (q.1 - q.2) = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (2 * (q.1 - q.2)) * M := mul_le_mul_of_nonneg_left hq_le hexp.le
        _ = M * Real.exp (2 * (q.1 - q.2)) := mul_comm _ _
    have hk_eq := hyperbolicKernel_eq (f := f) continuousOn_const hp₀
    have hp₀_m := mem_triangleIcc.1 hp₀
    let d : ℝ := p₀.1 - p₀.2
    have hd0 : 0 ≤ d := sub_nonneg.2 hp₀_m.2.1
    have h_inner : ∀ ξ ∈ Icc p₀.1 1,
        (∫ σ in (0 : ℝ)..d, 1 * k (ξ - σ) (ξ - p₀.1 + p₀.2)) ≤
          M * ((Real.exp (2 * d) - 1) / 2) := by
      intro ξ hξ
      have h_le_on : ∀ σ ∈ Icc (0 : ℝ) d,
          1 * k (ξ - σ) (ξ - p₀.1 + p₀.2) ≤ M * Real.exp (2 * (d - σ)) := by
        intro σ hσ
        have hq : (ξ - σ, ξ - p₀.1 + p₀.2) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2
          ⟨by linarith [hp₀_m.1, hξ.1], by dsimp only [d] at hσ; linarith [hσ.2],
            by linarith [hξ.2, hσ.1]⟩
        rw [one_mul]
        refine (hk_ub _ hq).trans_eq ?_
        dsimp only [d]; ring_nf
      have hi1 : IntervalIntegrable (fun σ ↦ 1 * k (ξ - σ) (ξ - p₀.1 + p₀.2)) volume 0 d := by
        refine (ContinuousOn.const_mul ?_ 1).intervalIntegrable_of_Icc hd0
        exact hk_c.comp
          (by fun_prop : Continuous fun σ : ℝ ↦ (ξ - σ, ξ - p₀.1 + p₀.2)).continuousOn
          fun σ hσ ↦ mem_triangleIcc.2 ⟨by linarith [hp₀_m.1, hξ.1],
            by dsimp only [d] at hσ; linarith [hσ.2], by linarith [hξ.2, hσ.1]⟩
      have hi2 : IntervalIntegrable (fun σ ↦ M * Real.exp (2 * (d - σ))) volume 0 d :=
        (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 d
      have hmono := intervalIntegral.integral_mono_on hd0 hi1 hi2 h_le_on
      have hint_exp : ∫ σ in (0 : ℝ)..d, M * Real.exp (2 * (d - σ)) =
          M * ((Real.exp (2 * d) - 1) / 2) := by
        rw [intervalIntegral.integral_const_mul]
        have hdrv : ∀ σ ∈ uIcc (0 : ℝ) d,
            HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.exp (2 * (d - s)))
              (Real.exp (2 * (d - σ))) σ := fun σ _ ↦ by
          have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * (d - s)) (-2) σ := by
            simpa using ((hasDerivAt_id σ).const_sub d).const_mul 2
          simpa using
            (((Real.hasDerivAt_exp _).comp σ hd1).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv
          ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 d)
        rw [hftc, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
        ring
      exact hmono.trans_eq hint_exp
    have hi_outer1 : IntervalIntegrable
        (fun ξ ↦ ∫ σ in (0 : ℝ)..d, 1 * k (ξ - σ) (ξ - p₀.1 + p₀.2)) volume p₀.1 1 := by
      have hbox : ContinuousOn
          (fun p : ℝ × ℝ ↦ 1 * k (p.1 - p.2) (p.1 - p₀.1 + p₀.2)) (Icc p₀.1 1 ×ˢ Icc 0 d) := by
        refine continuousOn_const.mul (hk_c.comp
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 - p₀.1 + p₀.2)).continuousOn
            ?_)
        rintro ⟨ξ, σ⟩ ⟨hξ, hσ⟩
        exact mem_triangleIcc.2 ⟨by linarith [hp₀_m.1, hξ.1],
          by dsimp only [d] at hσ; linarith [hσ.2], by linarith [hξ.2, hσ.1]⟩
      have hcont_box := continuousOn_intervalIntegral_box hp₀_m.2.2 (le_refl (0 : ℝ)) hd0
        (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ d)
        (H := fun p σ ↦ 1 * k (p.1 - σ) (p.1 - p₀.1 + p₀.2))
        continuousOn_const continuousOn_const
        (hbox.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)).continuousOn
          fun q hq ↦ ⟨hq.1.1, hq.2⟩)
        (fun _ _ ↦ left_mem_Icc.2 hd0) (fun _ _ ↦ right_mem_Icc.2 hd0)
      exact (hcont_box.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨hξ, ⟨le_rfl, le_rfl⟩⟩).intervalIntegrable_of_Icc hp₀_m.2.2
    have houter := intervalIntegral.integral_mono_on hp₀_m.2.2 hi_outer1
      (continuousOn_const.intervalIntegrable_of_Icc hp₀_m.2.2) h_inner
    rw [intervalIntegral.integral_const, smul_eq_mul] at houter
    have hexp_ge1 : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (by positivity)
    have hhalf_nn : 0 ≤ M * ((Real.exp (2 * d) - 1) / 2) :=
      mul_nonneg hM_pos.le (div_nonneg (sub_nonneg.2 hexp_ge1) zero_le_two)
    have hk_eq' : k p₀.1 p₀.2 = -(1 - p₀.1) +
        ∫ ξ in p₀.1..1, ∫ σ in (0 : ℝ)..d, 1 * k (ξ - σ) (ξ - p₀.1 + p₀.2) := by
      simpa [f, k, d] using hk_eq
    have hp₀_val : k p₀.1 p₀.2 = M * Real.exp (2 * d) := by
      dsimp only [M, φ, d]
      rw [mul_right_comm, ← Real.exp_add, show -2 * (p₀.1 - p₀.2) + 2 * (p₀.1 - p₀.2) = 0 by ring,
        Real.exp_zero, one_mul]
    have hlt : M * ((Real.exp (2 * d) - 1) / 2) < M * Real.exp (2 * d) := by nlinarith
    have h1x : 1 - p₀.1 ≤ 1 := by linarith [hp₀_m.1, hp₀_m.2.1]
    have hm1 : (1 - p₀.1) * (M * ((Real.exp (2 * d) - 1) / 2)) ≤
        M * ((Real.exp (2 * d) - 1) / 2) := mul_le_of_le_one_left hhalf_nn h1x
    have hneg : -(1 - p₀.1) ≤ 0 := by linarith [hp₀_m.2.2]
    linarith
  have hM_le_p := hp₀_max hp
  calc k p.1 p.2
      = Real.exp (2 * (p.1 - p.2)) * φ p := by
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add, show 2 * (p.1 - p.2) + -2 * (p.1 - p.2) = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * (p.1 - p.2)) * M := mul_le_mul_of_nonneg_left hM_le_p (Real.exp_pos _).le
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hM_le

/-- **Erratum 1 Counterexample (`eq:hyperbolicKernelBound`, Theorem 1, L186)**: for $f \equiv 1$,
$g \equiv 0$, $x = 9/10$, $y = 0$, the unique $C^1(\mathcal{T})$ solution $k$ of
`IsHyperbolicKernelPDE f k` satisfies $M_f(1 - x) e^{M_f(x - y)(1 - x)} < |k(x, y)|$. -/
theorem erratum_hyperbolicKernelBound_false :
    ∃ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x y : ℝ),
      IsHyperbolicAssmp f g ∧
      IsHyperbolicKernelPDE f k ∧
      (x, y) ∈ triDomain ∧
      M_f f * (1 - x) * Real.exp (M_f f * (x - y) * (1 - x)) < |k x y| := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  let k := hyperbolicKernel f
  refine ⟨f, g, k, 9 / 10, 0, ⟨contDiffOn_const, contDiffOn_const⟩,
    hyperbolicKernel_spec contDiffOn_const, mem_triDomain.2 (by norm_num), ?_⟩
  have hMf : M_f f = 1 := by
    refine le_antisymm (M_f_le_of_forall_le fun _ _ ↦ by simp [f]) ?_
    simpa [f] using abs_le_M_f (f := f) continuousOn_const (x := 0) (y := 0)
      (mem_triangleIcc.2 (by norm_num))
  have hk_c : ContinuousOn k.uncurry (triangleIcc 0 1) :=
    continuousOn_hyperbolicKernel continuousOn_const
  have hk_le_neg : ∀ q ∈ triangleIcc (0 : ℝ) 1, k q.1 q.2 ≤ -(1 - q.1) := by
    intro ⟨a, b⟩ hab
    have hm := mem_triangleIcc.1 hab
    have hkeq := hyperbolicKernel_eq (f := f) continuousOn_const hab
    have h_inner_np : ∀ ξ ∈ Icc a 1,
        (∫ σ in (0 : ℝ)..(a - b), f ξ (ξ - σ) * k (ξ - σ) (ξ - a + b)) ≤ 0 := by
      intro ξ hξ
      have hi : IntervalIntegrable (fun σ ↦ f ξ (ξ - σ) * k (ξ - σ) (ξ - a + b))
          volume 0 (a - b) := by
        refine (ContinuousOn.const_mul ?_ 1).intervalIntegrable_of_Icc (sub_nonneg.2 hm.2.1)
        exact hk_c.comp (by fun_prop : Continuous fun σ : ℝ ↦ (ξ - σ, ξ - a + b)).continuousOn
          fun σ hσ ↦ mem_triangleIcc.2 ⟨by linarith [hm.1, hξ.1], by linarith [hσ.2],
            by linarith [hξ.2, hσ.1]⟩
      refine (intervalIntegral.integral_mono_on (sub_nonneg.2 hm.2.1) hi
        (continuousOn_const.intervalIntegrable_of_Icc (sub_nonneg.2 hm.2.1))
        fun σ hσ ↦ ?_).trans_eq intervalIntegral.integral_zero
      have hq : (ξ - σ, ξ - a + b) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2
        ⟨by linarith [hm.1, hξ.1], by linarith [hσ.2], by linarith [hξ.2, hσ.1]⟩
      simpa [f] using hyperbolicKernel_const_one_nonpos hq
    have hi_outer : IntervalIntegrable
        (fun ξ ↦ ∫ σ in (0 : ℝ)..(a - b), f ξ (ξ - σ) * k (ξ - σ) (ξ - a + b)) volume a 1 := by
      have hbox : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (p.1 - p.2) * k (p.1 - p.2) (p.1 - a + b))
          (Icc a 1 ×ˢ Icc 0 (a - b)) := by
        refine continuousOn_const.mul (hk_c.comp
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 - a + b)).continuousOn ?_)
        rintro ⟨ξ, σ⟩ ⟨hξ, hσ⟩
        exact mem_triangleIcc.2 ⟨by linarith [hm.1, hξ.1], by linarith [hσ.2],
          by linarith [hξ.2, hσ.1]⟩
      have hcont_box := continuousOn_intervalIntegral_box hm.2.2 (le_refl (0 : ℝ))
        (sub_nonneg.2 hm.2.1) (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ a - b)
        (H := fun p σ ↦ f p.1 (p.1 - σ) * k (p.1 - σ) (p.1 - a + b))
        continuousOn_const continuousOn_const
        (hbox.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)).continuousOn
          fun q hq ↦ ⟨hq.1.1, hq.2⟩)
        (fun _ _ ↦ left_mem_Icc.2 (sub_nonneg.2 hm.2.1))
        (fun _ _ ↦ right_mem_Icc.2 (sub_nonneg.2 hm.2.1))
      exact (hcont_box.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨hξ, ⟨le_rfl, le_rfl⟩⟩).intervalIntegrable_of_Icc hm.2.2
    have houter := (intervalIntegral.integral_mono_on hm.2.2 hi_outer
      (continuousOn_const.intervalIntegrable_of_Icc hm.2.2) h_inner_np).trans_eq
      intervalIntegral.integral_zero
    have h1 : (-∫ ξ in a..1, f ξ (ξ - (a - b))) = -(1 - a) := by
      simp [f, intervalIntegral.integral_const]
    dsimp only [k] at hkeq ⊢
    linarith [hkeq, houter, h1]
  have h09 : ((9 / 10 : ℝ), (0 : ℝ)) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 (by norm_num)
  have hkeq09 := hyperbolicKernel_eq (f := f) continuousOn_const h09
  have h_inner_09 : ∀ ξ ∈ Icc (9 / 10 : ℝ) 1,
      (∫ σ in (0 : ℝ)..(9 / 10 - 0), f ξ (ξ - σ) * k (ξ - σ) (ξ - 9 / 10 + 0)) ≤
        (-(9 / 10 : ℝ) * (1 - ξ) - 81 / 200) := by
    intro ξ hξ
    have hle : ∀ σ ∈ Icc (0 : ℝ) (9 / 10 - 0),
        f ξ (ξ - σ) * k (ξ - σ) (ξ - 9 / 10 + 0) ≤ -(1 - (ξ - σ)) := fun σ hσ ↦ by
      have hq : (ξ - σ, ξ - 9 / 10 + 0) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2
        ⟨by linarith [hξ.1], by linarith [hσ.2], by linarith [hξ.2, hσ.1]⟩
      simpa [f] using hk_le_neg (ξ - σ, ξ - 9 / 10 + 0) hq
    have hi1 : IntervalIntegrable (fun σ ↦ f ξ (ξ - σ) * k (ξ - σ) (ξ - 9 / 10 + 0))
        volume 0 (9 / 10 - 0) := by
      refine (ContinuousOn.const_mul ?_ 1).intervalIntegrable_of_Icc (by norm_num)
      exact hk_c.comp (by fun_prop : Continuous fun σ : ℝ ↦ (ξ - σ, ξ - 9 / 10 + 0)).continuousOn
        fun σ hσ ↦ mem_triangleIcc.2 ⟨by linarith [hξ.1], by linarith [hσ.2],
          by linarith [hξ.2, hσ.1]⟩
    have hi2 : IntervalIntegrable (fun σ : ℝ ↦ -(1 - (ξ - σ))) volume 0 (9 / 10 - 0) :=
      (by fun_prop : Continuous fun σ : ℝ ↦ -(1 - (ξ - σ))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 hle
    have hint2 : (∫ σ in (0 : ℝ)..(9 / 10 - 0), -(1 - (ξ - σ))) =
        -(9 / 10 : ℝ) * (1 - ξ) - 81 / 200 := by
      have hdrv : ∀ σ ∈ uIcc (0 : ℝ) (9 / 10 - 0),
          HasDerivAt (fun s : ℝ ↦ -(1 - ξ) * s - s ^ 2 / 2) (-(1 - (ξ - σ))) σ := fun σ _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 - ξ) * s) (-(1 - ξ)) σ := by
          simpa using (hasDerivAt_id σ).const_mul (-(1 - ξ))
        have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) σ σ := by
          simpa using ((hasDerivAt_pow 2 σ).div_const 2).congr_deriv (by ring)
        exact (hd1.sub hd2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv hi2]
      norm_num; ring
    exact hmono.trans_eq hint2
  have hi_outer09 : IntervalIntegrable
      (fun ξ ↦ ∫ σ in (0 : ℝ)..(9 / 10 - 0), f ξ (ξ - σ) * k (ξ - σ) (ξ - 9 / 10 + 0))
      volume (9 / 10) 1 := by
    have hbox : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (p.1 - p.2) * k (p.1 - p.2) (p.1 - 9 / 10 + 0))
        (Icc (9 / 10) 1 ×ˢ Icc 0 (9 / 10 - 0)) := by
      refine continuousOn_const.mul (hk_c.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 - 9 / 10 + 0)).continuousOn ?_)
      rintro ⟨ξ, σ⟩ ⟨hξ, hσ⟩
      exact mem_triangleIcc.2 ⟨by linarith [hξ.1], by linarith [hσ.2], by linarith [hξ.2, hσ.1]⟩
    have hcont_box := continuousOn_intervalIntegral_box (by norm_num : (9 / 10 : ℝ) ≤ 1)
      (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 9 / 10 - 0)
      (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ 9 / 10 - 0)
      (H := fun p σ ↦ f p.1 (p.1 - σ) * k (p.1 - σ) (p.1 - 9 / 10 + 0))
      continuousOn_const continuousOn_const
      (hbox.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)).continuousOn
        fun q hq ↦ ⟨hq.1.1, hq.2⟩)
      (fun _ _ ↦ left_mem_Icc.2 (by norm_num)) (fun _ _ ↦ right_mem_Icc.2 (by norm_num))
    exact (hcont_box.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ ⟨hξ, ⟨le_rfl, le_rfl⟩⟩).intervalIntegrable_of_Icc (by norm_num)
  have hi_rhs : IntervalIntegrable (fun ξ : ℝ ↦ -(9 / 10 : ℝ) * (1 - ξ) - 81 / 200)
      volume (9 / 10) 1 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ -(9 / 10 : ℝ) * (1 - ξ) - 81 / 200).intervalIntegrable _ _
  have houter09 := intervalIntegral.integral_mono_on (by norm_num) hi_outer09 hi_rhs h_inner_09
  have hint_rhs : (∫ ξ in (9 / 10 : ℝ)..1, -(9 / 10 : ℝ) * (1 - ξ) - 81 / 200) = -9 / 200 := by
    have hdrv : ∀ ξ ∈ uIcc (9 / 10 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (9 / 20 : ℝ) * (1 - t) ^ 2 - (81 / 200 : ℝ) * t)
          (-(9 / 10 : ℝ) * (1 - ξ) - 81 / 200) ξ := fun ξ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (9 / 20 : ℝ) * (1 - t) ^ 2)
          (-(9 / 10 : ℝ) * (1 - ξ)) ξ :=
        ((((hasDerivAt_id' ξ).const_sub 1).pow 2).const_mul (9 / 20 : ℝ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (81 / 200 : ℝ) * t) (81 / 200) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (81 / 200 : ℝ)
      exact hd1.sub hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv hi_rhs]
    norm_num
  have hfirst : (-∫ ξ in (9 / 10 : ℝ)..1, f ξ (ξ - (9 / 10 - 0))) = -1 / 10 := by
    simp [f, intervalIntegral.integral_const]; norm_num
  have hk_val_le : k (9 / 10) 0 ≤ -29 / 200 := by
    dsimp only [k] at hkeq09 ⊢
    linarith [hkeq09, houter09, hint_rhs, hfirst]
  have hk_abs : 29 / 200 ≤ |k (9 / 10) 0| := by
    rw [abs_of_nonpos (hk_val_le.trans (by norm_num))]
    linarith
  have hexp_lt : Real.exp (9 / 100 : ℝ) < 29 / 20 := by
    have hpow : Real.exp (9 / 100 : ℝ) ^ 10 < (29 / 20 : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul]
      have h910 : Real.exp ((10 : ℕ) * (9 / 100 : ℝ)) < 3 := by
        calc Real.exp ((10 : ℕ) * (9 / 100 : ℝ))
            = Real.exp (9 / 10 : ℝ) := by norm_num
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
          _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact h910.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 hpow
  rw [hMf]
  calc 1 * (1 - 9 / 10 : ℝ) * Real.exp (1 * (9 / 10 - 0) * (1 - 9 / 10))
      = (1 / 10 : ℝ) * Real.exp (9 / 100 : ℝ) := by ring_nf
    _ < (1 / 10 : ℝ) * (29 / 20 : ℝ) := by gcongr
    _ = 29 / 200 := by norm_num
    _ ≤ |k (9 / 10) 0| := hk_abs

end Erratum1

/-! ### 2. Erratum 2: Theorem 2 Proof (`eq:hyperbolicVSandwich` and L248 $\dot{V}$) -/

section Erratum2

private lemma contDiff_one_hingeSq :
    ContDiff ℝ 1 (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) := by
  let φ : ℝ → ℝ := fun s ↦ (max (1 - s) 0) ^ 2
  let φ' : ℝ → ℝ := fun s ↦ -2 * max (1 - s) 0
  have hd : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (φ' s) s := by
        refine ((((hasDerivAt_id' s).const_sub 1).pow 2).congr_deriv ?_)
        dsimp only [φ']; rw [max_eq_left (by linarith)]; ring
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs1] with t ht
      dsimp only [φ]; rw [max_eq_left (by linarith [show t < 1 from ht])]
    · have hL : HasDerivWithinAt φ 0 (Iic (1 : ℝ)) 1 := by
        refine (((((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2).congr_deriv
          (by norm_num)).hasDerivWithinAt).congr
          (fun t ht ↦ by dsimp only [φ]; rw [max_eq_left (sub_nonneg.2 ht)]; rfl) (by simp [φ])
      have hR : HasDerivWithinAt φ 0 (Ici (1 : ℝ)) 1 := by
        refine (hasDerivWithinAt_const 1 (Ici (1 : ℝ)) (0 : ℝ)).congr (fun t ht ↦ ?_)
          (by simp [φ])
        dsimp only [φ]; rw [max_eq_right (sub_nonpos.2 ht), sq, mul_zero]
      have h0 : φ' 1 = 0 := by simp [φ']
      rw [h0]; simpa [Iic_union_Ici] using hL.union hR
    · refine ((hasDerivAt_const s (0 : ℝ)).congr_deriv (by
        dsimp only [φ']; rw [max_eq_right (by linarith)]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht
      dsimp only [φ]; rw [max_eq_right (by linarith [show 1 < t from ht]), sq, mul_zero]
  refine contDiff_one_iff_deriv.2 ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
  rw [show deriv φ = φ' from funext fun s ↦ (hd s).deriv]
  dsimp only [φ']; fun_prop

/-- **Erratum 2 Counterexample (Theorem 2 Proof, L248 & `eq:hyperbolicVSandwich` L252)**: for
$f \equiv 0$, $g \equiv 0$, $U \equiv 0$, $u_0(x) = (1 - x)^2$, $\hat{u}_0 \equiv 0$, and
$c = 1/2$, all standing and compatibility hypotheses hold, $u(x, t) = (\max(1 - x - t, 0))^2$ and
$\hat{u} \equiv 0$ are genuine classical $C^1$ solutions, yet both `eq:hyperbolicVSandwich`
(omitted factor $1/2$) and the formula $\dot{V}(0) = -\tilde{w}(0, 0)^2 - 2c V(0)$ (L248, off by
factor $2$) fail at $t = 0$. -/
theorem erratum_hyperbolicLyapunov_false :
    ∃ (f : ℝ → ℝ → ℝ) (g U u₀ uHat₀ : ℝ → ℝ) (u uHat : ℝ → ℝ → ℝ) (c : ℝ),
      IsHyperbolicAssmp f g ∧
      ContDiffOn ℝ 1 U (Ici 0) ∧
      ContDiffOn ℝ 1 u₀ (Icc 0 1) ∧
      ContDiffOn ℝ 1 uHat₀ (Icc 0 1) ∧
      IsHyperbolicCompat f g U u₀ ∧
      IsHyperbolicObsCompat f g (hyperbolicObsGain g (hyperbolicKernel f)) U u₀ uHat₀ ∧
      IsHyperbolicPlantSol f g U u₀ u ∧
      IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat ∧
      0 < c ∧
      let kBar : ℝ := sSup ((fun p : ℝ × ℝ ↦ |hyperbolicKernel f p.1 p.2|) '' triDomain)
      let uTilde : ℝ → ℝ → ℝ := fun x t ↦ u x t - uHat x t
      let wTilde : ℝ → ℝ → ℝ := fun x t ↦
        uTilde x t + volterraLowerIntegral (hyperbolicInvKernel f) 0 (fun y ↦ uTilde y t) x
      let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * wTilde x t ^ 2
      V 0 < 1 / (1 + kBar) ^ 2 * ∫ x in (0 : ℝ)..1, uTilde x 0 ^ 2 ∧
      ¬ HasDerivWithinAt V (-wTilde 0 0 ^ 2 - 2 * c * V 0) (Ici 0) 0 := by
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g : ℝ → ℝ := fun _ ↦ 0
  let U : ℝ → ℝ := fun _ ↦ 0
  let u₀ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2
  let uHat₀ : ℝ → ℝ := fun _ ↦ 0
  let φ : ℝ → ℝ := fun s ↦ (max (1 - s) 0) ^ 2
  let φ' : ℝ → ℝ := fun s ↦ -2 * max (1 - s) 0
  let u : ℝ → ℝ → ℝ := fun x t ↦ φ (x + t)
  let uHat : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let c : ℝ := 1 / 2
  have hMf : M_f f = 0 := le_antisymm (M_f_le_of_forall_le fun _ _ ↦ by simp [f])
    (M_f_nonneg continuousOn_const)
  have hk_zero : ∀ p ∈ triangleIcc (0 : ℝ) 1, hyperbolicKernel f p.1 p.2 = 0 := fun p hp ↦ by
    have hle := hyperbolicKernel_abs_le (f := f) continuousOn_const hp
    rw [hMf, zero_mul, zero_mul] at hle
    exact abs_nonpos_iff.1 hle
  have hl_zero : ∀ p ∈ triangleIcc (0 : ℝ) 1, hyperbolicInvKernel f p.1 p.2 = 0 := fun p hp ↦ by
    have hle := hyperbolicInvKernel_abs_le (f := f) continuousOn_const hp
    rw [hMf, zero_mul, zero_mul] at hle
    exact abs_nonpos_iff.1 hle
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_one_hingeSq
  have hφ_drv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · refine ((((hasDerivAt_id' s).const_sub 1).pow 2).congr_deriv (by
        dsimp only [φ']; rw [max_eq_left (by linarith)]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs1] with t ht
      dsimp only [φ]; rw [max_eq_left (by linarith [show t < 1 from ht])]; rfl
    · have hL : HasDerivWithinAt φ 0 (Iic (1 : ℝ)) 1 := by
        refine (((((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2).congr_deriv
          (by norm_num)).hasDerivWithinAt).congr
          (fun t ht ↦ by dsimp only [φ]; rw [max_eq_left (sub_nonneg.2 ht)]; rfl) (by simp [φ])
      have hR : HasDerivWithinAt φ 0 (Ici (1 : ℝ)) 1 := by
        refine (hasDerivWithinAt_const 1 (Ici (1 : ℝ)) (0 : ℝ)).congr
          (fun t ht ↦ by dsimp only [φ]; rw [max_eq_right (sub_nonpos.2 ht), sq, mul_zero])
          (by simp [φ])
      rw [show φ' 1 = 0 by simp [φ']]; simpa [Iic_union_Ici] using hL.union hR
    · refine ((hasDerivAt_const s (0 : ℝ)).congr_deriv (by
        dsimp only [φ']; rw [max_eq_right (by linarith)]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht
      dsimp only [φ]; rw [max_eq_right (by linarith [show 1 < t from ht]), sq, mul_zero]
  have hu_c1 : ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici 0) :=
    (hφ_c1.comp (contDiff_fst.add contDiff_snd)).contDiffOn
  have hu₀_d : derivWithin u₀ (Icc (0 : ℝ) 1) 1 = 0 := by
    have hd : HasDerivAt u₀ 0 1 :=
      ((((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2).congr_deriv
        (by norm_num)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2
      zero_le_one))
  have hU_d0 : derivWithin U (Ici (0 : ℝ)) 0 = 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  have hcomp_plant : IsHyperbolicCompat f g U u₀ :=
    { bc := by simp [u₀, U]
      deriv_compat := by
        rw [hU_d0, hu₀_d]
        simp [f, g] }
  have hp1_1 : hyperbolicObsGain g (hyperbolicKernel f) 1 = 0 := by
    rw [hyperbolicObsGain_apply, hk_zero (1, 0) (mem_triangleIcc.2 (by norm_num))]
    simp [g]
  have hcomp_obs : IsHyperbolicObsCompat f g (hyperbolicObsGain g (hyperbolicKernel f)) U u₀
      uHat₀ :=
    { bc := by simp [uHat₀, U]
      deriv_compat := by
        have huHat₀_d : derivWithin uHat₀ (Icc (0 : ℝ) 1) 1 = 0 :=
          (hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
            (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
        rw [hU_d0, huHat₀_d, hp1_1]
        simp [f, g, uHat₀] }
  have hsol_plant : IsHyperbolicPlantSol f g U u₀ u :=
    { c1 := hu_c1
      pde := fun x hx t ht ↦ by
        have hdt : HasDerivWithinAt (fun τ ↦ u x τ) (φ' (x + t)) (Ici 0) t :=
          (((hφ_drv (x + t)).comp t ((hasDerivAt_id' t).const_add x)).congr_deriv
            (mul_one _)).hasDerivWithinAt
        have hdx : HasDerivWithinAt (fun ξ ↦ u ξ t) (φ' (x + t)) (Icc 0 1) x := by
          dsimp only [u]
          exact (((hφ_drv (x + t)).comp x ((hasDerivAt_id' x).add_const t)).congr_deriv
            (mul_one _)).hasDerivWithinAt
        rw [hdt.derivWithin (uniqueDiffOn_Ici 0 t ht),
          hdx.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
        simp [f, g]
      bc := fun t ht ↦ by
        dsimp only [u, φ, U]
        rw [max_eq_right (by linarith), sq, mul_zero]
      ic := fun x hx ↦ by
        dsimp only [u, φ, u₀]
        rw [add_zero, max_eq_left (sub_nonneg.2 hx.2)] }
  have hsol_obs : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u
      uHat :=
    { c1 := contDiffOn_const
      pde := fun x hx t ht ↦ by
        have hp1x : hyperbolicObsGain g (hyperbolicKernel f) x = 0 := by
          rw [hyperbolicObsGain_apply, hk_zero (x, 0) (mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)]
          simp [g]
        have hdt : derivWithin (fun τ ↦ uHat x τ) (Ici (0 : ℝ)) t = 0 :=
          (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht)
        have hdx : derivWithin (fun ξ ↦ uHat ξ t) (Icc (0 : ℝ) 1) x = 0 :=
          (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
            (uniqueDiffOn_Icc zero_lt_one x hx)
        rw [hdt, hdx, hp1x]
        simp [f, g, uHat]
      bc := fun _ _ ↦ rfl
      ic := fun _ _ ↦ rfl }
  refine ⟨f, g, U, u₀, uHat₀, u, uHat, c, ⟨contDiffOn_const, contDiffOn_const⟩,
    contDiffOn_const, (by fun_prop : ContDiff ℝ 1 u₀).contDiffOn, contDiffOn_const,
    hcomp_plant, hcomp_obs, hsol_plant, hsol_obs, by norm_num, ?_⟩
  dsimp only
  have hkBar : sSup ((fun p : ℝ × ℝ ↦ |hyperbolicKernel f p.1 p.2|) '' triDomain) = 0 := by
    have h0 : ∀ p ∈ triDomain, |hyperbolicKernel f p.1 p.2| = 0 := fun p hp ↦ by
      rw [mem_triDomain] at hp
      rw [hk_zero p (mem_triangleIcc.2 hp), abs_zero]
    refine le_antisymm (csSup_le ⟨0, ⟨(0, 0), mem_triDomain.2 (by norm_num), by
      dsimp only; rw [h0 (0, 0) (mem_triDomain.2 (by norm_num))]⟩⟩ ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [h0 p hp]
    · exact le_csSup_of_le ⟨0, fun _ ⟨p, hp, h⟩ ↦ by subst h; dsimp only; rw [h0 p hp]⟩
        ⟨(0, 0), mem_triDomain.2 (by norm_num), rfl⟩ (abs_nonneg _)
  have hw_eq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      (u x t - uHat x t) + volterraLowerIntegral (hyperbolicInvKernel f) 0
        (fun y ↦ u y t - uHat y t) x = u x t := fun x hx t _ ↦ by
    rw [volterraLowerIntegral_apply]
    have hzero : ∫ y in (0 : ℝ)..x, hyperbolicInvKernel f x y * (u y t - uHat y t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy
        rw [hl_zero (x, y) (mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩), zero_mul],
        intervalIntegral.integral_zero]
    rw [hzero, add_zero]; simp [uHat]
  have hu0_eq : ∀ x ∈ Icc (0 : ℝ) 1, (u x 0 - uHat x 0) ^ 2 = (1 - x) ^ 4 := fun x hx ↦ by
    rw [hsol_plant.ic x hx]
    simp [uHat, u₀]; ring
  have hw0_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      ((u x 0 - uHat x 0) + volterraLowerIntegral (hyperbolicInvKernel f) 0
        (fun y ↦ u y 0 - uHat y 0) x) ^ 2 = (1 - x) ^ 4 := fun x hx ↦ by
    rw [hw_eq x hx 0 le_rfl, hsol_plant.ic x hx]
    simp [u₀]; ring
  have hexp_half : Real.exp (1 / 2 : ℝ) < 9 / 5 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (9 / 5 : ℝ) ^ 2 := by
      calc Real.exp (1 / 2 : ℝ) ^ 2
          = Real.exp (2 * (1 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 1 := by norm_num
        _ < 2.7182818286 := Real.exp_one_lt_d9
        _ < (9 / 5 : ℝ) ^ 2 := by norm_num
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 hsq
  have hint_norm : ∫ x in (0 : ℝ)..1, (1 - x) ^ 4 = 1 / 5 := by
    have hdrv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 / 5 : ℝ) * (1 - t) ^ 5) ((1 - x) ^ 4) x := fun x _ ↦
      ((((hasDerivAt_id' x).const_sub 1).pow 5).const_mul (-(1 / 5 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 4).intervalIntegrable 0 1)]
    norm_num
  have hV_val_le : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) *
      ((u x 0 - uHat x 0) + volterraLowerIntegral (hyperbolicInvKernel f) 0
        (fun y ↦ u y 0 - uHat y 0) x) ^ 2 ≤ (9 / 10 : ℝ) * (1 / 5 : ℝ) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (c * x) * (1 - x) ^ 4) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (c * x) * (1 - x) ^ 4).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (9 / 5 : ℝ) * (1 - x) ^ 4) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (9 / 5 : ℝ) * (1 - x) ^ 4).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 hi2
      fun x hx ↦ mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.2 (show c * x ≤ 1 / 2 by dsimp only [c]; linarith [hx.2])).trans
          hexp_half.le)
        (by positivity)
    rw [intervalIntegral.integral_const_mul, hint_norm] at hmono
    have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (c * x) *
          ((u x 0 - uHat x 0) + volterraLowerIntegral (hyperbolicInvKernel f) 0
            (fun y ↦ u y 0 - uHat y 0) x) ^ 2 =
        ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (1 - x) ^ 4 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hw0_eq x hx]
    rw [hcongr]
    linarith
  have hR_eq : 1 / (1 + sSup ((fun p : ℝ × ℝ ↦ |hyperbolicKernel f p.1 p.2|) '' triDomain)) ^ 2 *
      ∫ x in (0 : ℝ)..1, (u x 0 - uHat x 0) ^ 2 = 1 / 5 := by
    have hI_eq : ∫ x in (0 : ℝ)..1, (u x 0 - uHat x 0) ^ 2 = ∫ x in (0 : ℝ)..1, (1 - x) ^ 4 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        exact hu0_eq x hx
    rw [hkBar, hI_eq, hint_norm]
    norm_num
  constructor
  · linarith
  · let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) *
      ((u x t - uHat x t) + volterraLowerIntegral (hyperbolicInvKernel f) 0
        (fun y ↦ u y t - uHat y t) x) ^ 2
    let V0 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (c * x) * u x t ^ 2
    have hV_eq_V0 : ∀ t ≥ (0 : ℝ), V t = V0 t := fun t ht ↦ by
      dsimp only [V, V0]; congr 1
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx; rw [hw_eq x hx t ht]
    let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (c * x) * u x t ^ 2
    let Ft : ℝ → ℝ → ℝ := fun x t ↦ 2 * Real.exp (c * x) * u x t * φ' (x + t)
    have hsub_dom : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
      fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have hF_c : ContinuousOn F.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (c * p.1)).continuousOn.mul
        ((hu_c1.continuousOn.mono hsub_dom).pow 2)
    have hFt_c : ContinuousOn Ft.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
      refine (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * Real.exp (c * p.1)).continuousOn).mul
        (hu_c1.continuousOn.mono hsub_dom)).mul ?_
      dsimp only [φ']; fun_prop
    have hdrv_F : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun σ ↦ F x σ) (Ft x s) (Icc 0 1) s := fun x _ s _ ↦ by
      have hd_u : HasDerivAt (fun σ ↦ u x σ) (φ' (x + s)) s :=
        ((hφ_drv (x + s)).comp s ((hasDerivAt_id s).const_add x)).congr_deriv (mul_one _)
      exact (((hd_u.mul hd_u).const_mul (Real.exp (c * x))).congr_deriv
        (by dsimp only [Ft]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
          simp only [F, sq, Pi.mul_apply]) |>.hasDerivWithinAt
    have hInt_d := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      (F := F) (Ft := Ft) hF_c hFt_c hdrv_F (left_mem_Icc.2 zero_le_one)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ left_mem_Icc.2 zero_le_one)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ right_mem_Icc.2 zero_le_one)
      (hasDerivWithinAt_const 0 (Icc 0 1) (0 : ℝ)) (hasDerivWithinAt_const 0 (Icc 0 1) (1 : ℝ))
    have hmem_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, mem_Iio.2 zero_lt_one, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    have hV0_d : HasDerivWithinAt V0 ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Ft x 0) (Ici 0) 0 := by
      have h1 : HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t)
          (∫ x in (0 : ℝ)..1, Ft x 0) (Ici 0) 0 :=
        (hInt_d.mono_of_mem_nhdsWithin hmem_nhds).congr_deriv (by simp)
      exact h1.const_mul (1 / 2 : ℝ)
    have hFt_eq : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Ft x 0 = -(1 / 2 : ℝ) - c * V 0 := by
      have hiA : IntervalIntegrable (fun x ↦ (c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4)
          volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          (c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4).intervalIntegrable 0 1
      have hiB : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Ft x 0) volume 0 1 :=
        ((hFt_c.comp (by fun_prop : Continuous fun x : ℝ ↦ (x, (0 : ℝ))).continuousOn
          fun x hx ↦ ⟨hx, left_mem_Icc.2 zero_le_one⟩).const_mul
          (1 / 2 : ℝ)).intervalIntegrable_of_Icc zero_le_one
      have hibp_int : ∫ x in (0 : ℝ)..1,
          ((c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4 + (1 / 2 : ℝ) * Ft x 0) =
          (0 : ℝ) - (1 / 2 : ℝ) := by
        let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4
        have hG_c : ContinuousOn G (Icc 0 1) := by dsimp only [G]; fun_prop
        have hG_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G
            ((c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4 + (1 / 2 : ℝ) * Ft x 0) x :=
          fun x hx ↦ by
            have hd1 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.exp (c * t))
                ((c / 2 : ℝ) * Real.exp (c * x)) x := by
              simpa using (((Real.hasDerivAt_exp (c * x)).comp x
                ((hasDerivAt_id' x).const_mul c)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
            have hd2 : HasDerivAt (fun t ↦ (1 - t) ^ 4) (-4 * (1 - x) ^ 3) x :=
              (((hasDerivAt_id' x).const_sub 1).pow 4).congr_deriv (by ring)
            refine (hd1.mul hd2).congr_deriv ?_
            dsimp only [Ft, u, φ, φ']
            rw [add_zero, max_eq_left (sub_nonneg.2 hx.2.le)]
            ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_c hG_d
          (hiA.add hiB)
        simpa [G] using hftc
      rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul] at hibp_int
      have hA_eq : ∫ x in (0 : ℝ)..1, (c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4 =
          c * V 0 := by
        rw [hV_eq_V0 0 le_rfl]
        dsimp only [V0]
        rw [show (∫ x in (0 : ℝ)..1, (c / 2 : ℝ) * Real.exp (c * x) * (1 - x) ^ 4) =
            ∫ x in (0 : ℝ)..1, c * ((1 / 2 : ℝ) * (Real.exp (c * x) * u x 0 ^ 2)) from
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le zero_le_one] at hx
            dsimp only [u, φ]; rw [add_zero, max_eq_left (sub_nonneg.2 hx.2)]; ring,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    intro hbad
    have hV_d : HasDerivWithinAt V (-(1 / 2 : ℝ) - c * V 0) (Ici 0) 0 :=
      (hV0_d.congr (fun t ht ↦ hV_eq_V0 t ht) (hV_eq_V0 0 le_rfl)).congr_deriv hFt_eq
    have heq := (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl).eq_deriv _ hV_d hbad
    have hw00 : (u 0 0 - uHat 0 0 +
        volterraLowerIntegral (hyperbolicInvKernel f) 0 (fun y ↦ u y 0 - uHat y 0) 0) ^ 2 = 1 := by
      rw [hw_eq 0 (left_mem_Icc.2 zero_le_one) 0 le_rfl]
      simp [u, φ]
    have hV_nn : 0 ≤ V 0 := by
      rw [hV_eq_V0 0 le_rfl]
      dsimp only [V0]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    rw [hw00] at heq
    change -(1 / 2 : ℝ) - c * V 0 = -1 - 2 * c * V 0 at heq
    dsimp only [c] at heq
    linarith

end Erratum2

/-! ### 3. Erratum 3: Parabolic Target Forcing and Theorem 6 (`eq:parabolicTarget1`) -/

section Erratum3

/-- Exact first partial derivative $k_x(1, 1) = -1/8$ for any $C^2(\mathcal{T})$ solution $k$ of
the parabolic kernel Goursat PDE with $\lambda \equiv 1$, showing $k_x(1, 1) \ne 0$ and hence
$l_x(1, 1) = 1/8 \ne 1/4 = k(1, 1) l(1, 1)$. -/
theorem parabolicKernel_const_one_fst_at_one {k : ℝ → ℝ → ℝ}
    (hk : IsParabolicKernelPDE (fun _ ↦ 1) k) :
    fderivWithin ℝ k.uncurry (triangleIcc 0 1) (1, 1) (1, 0) = -1 / 8 := by
  let T : Set (ℝ × ℝ) := triangleIcc 0 1
  have hU_T : UniqueDiffOn ℝ T := uniqueDiffOn_triangleIcc zero_lt_one
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ k.uncurry T
  let kx : ℝ × ℝ → ℝ := fun p ↦ D p (1, 0)
  let ky : ℝ × ℝ → ℝ := fun p ↦ D p (0, 1)
  have hD_c1 : ContDiffOn ℝ 1 D T :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) k.uncurry T from hk.c2).fderivWithin hU_T le_rfl
  have hD_val : ∀ (p : ℝ × ℝ) (hp : p ∈ T) (u v : ℝ × ℝ),
      fderivWithin ℝ (fun q ↦ D q v) T p u = (fderivWithin ℝ D T p u) v := fun p hp u v ↦ by
    have hDp : HasFDerivWithinAt D (fderivWithin ℝ D T p) T p :=
      (hD_c1.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
    have hDv := hDp.clm_apply (hasFDerivWithinAt_const v p T)
    have hfeq := hDv.fderivWithin (hU_T p hp)
    simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L u) hfeq
  have hdiag_mem : ∀ s ∈ Icc (0 : ℝ) 1, (s, s) ∈ T := fun s hs ↦
    mem_triangleIcc.2 ⟨hs.1, le_rfl, hs.2⟩
  have hdiag_sum : ∀ s ∈ Icc (0 : ℝ) 1, kx (s, s) + ky (s, s) = -(1 / 2 : ℝ) := fun s hs ↦ by
    have hss := hdiag_mem s hs
    have hfk := ((hk.c2.of_le one_le_two).differentiableOn one_ne_zero _ hss).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, t)) ((1 : ℝ), (1 : ℝ)) (Icc 0 1) s :=
      (hasDerivWithinAt_id s (Icc 0 1)).prodMk (hasDerivWithinAt_id s (Icc 0 1))
    have hcomp := hfk.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, t)) s hline hdiag_mem
    have heq_line : EqOn (fun t ↦ k.uncurry (t, t)) (fun t ↦ -(1 / 2 : ℝ) * t) (Icc 0 1) :=
      fun t ht ↦ by simpa [intervalIntegral.integral_const] using hk.bc_diag t ht
    have hcomp' : HasDerivWithinAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t)
        (D (s, s) ((1 : ℝ), (1 : ℝ))) (Icc (0 : ℝ) 1) s :=
      hcomp.congr (fun t ht ↦ (heq_line ht).symm) (heq_line hs).symm
    have hrhs : HasDerivWithinAt (fun t ↦ -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) (Icc 0 1) s :=
      (((hasDerivAt_id' s).const_mul (-(1 / 2 : ℝ))).congr_deriv (mul_one _)).hasDerivWithinAt
    have hd_eq := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ hcomp' hrhs
    have hadd : D (s, s) ((1 : ℝ), (1 : ℝ)) = kx (s, s) + ky (s, s) := by
      dsimp only [kx, ky]
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> norm_num, map_add]
    linarith
  have hkx00 : kx (0, 0) = 0 := by
    have h00 := hdiag_mem 0 (left_mem_Icc.2 zero_le_one)
    have hfk := ((hk.c2.of_le one_le_two).differentiableOn one_ne_zero _ h00).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ))
        (Icc (0 : ℝ) 1) (0 : ℝ) :=
      (hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).prodMk
        (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ))
    have hcomp := hfk.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) 0 hline
      fun t ht ↦ mem_triangleIcc.2 ⟨le_rfl, ht.1, ht.2⟩
    have heq_line : EqOn (fun t ↦ k.uncurry (t, 0)) (fun _ ↦ (0 : ℝ)) (Icc 0 1) := fun t ht ↦
      hk.bc_zero t ht
    have hcomp' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (D (0, 0) ((1 : ℝ), (0 : ℝ))) (Icc (0 : ℝ) 1) 0 :=
      hcomp.congr (fun t ht ↦ (heq_line ht).symm) (heq_line (left_mem_Icc.2 zero_le_one)).symm
    exact (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      hcomp' (hasDerivWithinAt_const 0 (Icc 0 1) (0 : ℝ))
  have hky00 : ky (0, 0) = -(1 / 2 : ℝ) := by
    have hsum := hdiag_sum 0 (left_mem_Icc.2 zero_le_one)
    linarith
  have hclos : ∀ s ∈ Icc (0 : ℝ) 1, (s, s) ∈ closure (interior T) := fun s hs ↦ by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let q : ℝ × ℝ := ((1 - t) * s + t * (2 / 3), (1 - t) * s + t * (1 / 3))
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} :=
      (isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))
    have hsub : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} ⊆ T := fun p hp ↦
      mem_triangleIcc.2 ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have hq_mem : q ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} := by
      dsimp only [q]; rw [mem_ofPred_eq]
      exact ⟨by nlinarith [hs.1, ht_pos, ht_le], by nlinarith [ht_pos],
        by nlinarith [hs.2, ht_pos, ht_le]⟩
    refine ⟨q, mem_interior.2 ⟨_, hsub, hopen, hq_mem⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only [q]
    have h1 : |s - ((1 - t) * s + t * (2 / 3))| ≤ t := by
      rw [show s - ((1 - t) * s + t * (2 / 3)) = t * (s - 2 / 3) by ring, abs_mul,
        abs_of_pos ht_pos]
      exact mul_le_of_le_one_right ht_pos.le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : |s - ((1 - t) * s + t * (1 / 3))| ≤ t := by
      rw [show s - ((1 - t) * s + t * (1 / 3)) = t * (s - 1 / 3) by ring, abs_mul,
        abs_of_pos ht_pos]
      exact mul_le_of_le_one_right ht_pos.le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact (max_le h1 h2).trans_lt ((min_le_right (1 / 2) (ε / 2)).trans_lt (half_lt_self hε))
  let φ : ℝ → ℝ := fun s ↦ kx (s, s) - ky (s, s)
  have hφ_drv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (-(1 / 2 : ℝ) * s) (Icc 0 1) s := fun s hs ↦ by
    have hss := hdiag_mem s hs
    have hDp : HasFDerivWithinAt D (fderivWithin ℝ D T (s, s)) T (s, s) :=
      (hD_c1.differentiableOn one_ne_zero _ hss).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, t)) ((1 : ℝ), (1 : ℝ)) (Icc 0 1) s :=
      (hasDerivWithinAt_id s (Icc 0 1)).prodMk (hasDerivWithinAt_id s (Icc 0 1))
    have hx_d : HasDerivWithinAt (fun t ↦ kx (t, t))
        ((fderivWithin ℝ D T (s, s) (1, 1)) (1, 0)) (Icc 0 1) s := by
      have h1 := (hDp.clm_apply (hasFDerivWithinAt_const ((1 : ℝ), (0 : ℝ)) (s, s)
        T)).comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, t)) s hline hdiag_mem
      refine h1.congr_deriv ?_
      simp
    have hy_d : HasDerivWithinAt (fun t ↦ ky (t, t))
        ((fderivWithin ℝ D T (s, s) (1, 1)) (0, 1)) (Icc 0 1) s := by
      have h1 := (hDp.clm_apply (hasFDerivWithinAt_const ((0 : ℝ), (1 : ℝ)) (s, s)
        T)).comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, t)) s hline hdiag_mem
      refine h1.congr_deriv ?_
      simp
    have hsymm : IsSymmSndFDerivWithinAt ℝ k.uncurry T (s, s) :=
      (hk.c2.contDiffWithinAt hss).isSymmSndFDerivWithinAt
        (by simp [minSmoothness_of_isRCLikeNormedField]) hU_T (hclos s hs) hss
    have hsw := hsymm.eq (1, 0) (0, 1)
    have h11 : fderivWithin ℝ D T (s, s) (1, 1) =
        fderivWithin ℝ D T (s, s) (1, 0) + fderivWithin ℝ D T (s, s) (0, 1) := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]
    have hpde := hk.pde (s, s) hss
    have hk_diag : k s s = -(1 / 2 : ℝ) * s := by
      simpa [intervalIntegral.integral_const] using hk.bc_diag s hs
    refine (hx_d.sub hy_d).congr_deriv ?_
    have hD10 := hD_val (s, s) hss (1, 0) (1, 0)
    have hD01 := hD_val (s, s) hss (0, 1) (0, 1)
    dsimp only [kx, ky, D] at hD10 hD01 hpde
    rw [h11, add_apply, add_apply]
    linarith [hsw, hpde, hk_diag, hD10, hD01]
  have hφ_c : ContinuousOn φ (Icc 0 1) := by
    have hdiag_c : ContinuousOn (fun s : ℝ ↦ D (s, s)) (Icc 0 1) :=
      hD_c1.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn hdiag_mem
    exact (hdiag_c.clm_apply continuousOn_const).sub (hdiag_c.clm_apply continuousOn_const)
  have hint_φ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_c
    (fun s hs ↦ ((hφ_drv s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).hasDerivAt
      (Ioo_mem_nhds hs.1 hs.2))
    ((by fun_prop : Continuous fun s : ℝ ↦ -(1 / 2 : ℝ) * s).intervalIntegrable 0 1)
  have hint_val : ∫ s in (0 : ℝ)..1, -(1 / 2 : ℝ) * s = -1 / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hφ0 : φ 0 = 1 / 2 := by dsimp only [φ]; rw [hkx00, hky00]; norm_num
  have hsum1 := hdiag_sum 1 (right_mem_Icc.2 zero_le_one)
  dsimp only [φ, kx, ky, D] at hint_φ hφ0 hsum1
  linarith [hint_φ, hint_val, hφ0, hsum1]

private lemma isFiniteMeasure_Ioo_zero_one_err :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma memLp_two_Ioo_err {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one_err
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound ((hf.aestronglyMeasurable).mono_measure Measure.restrict_le_self) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hM x (Ioo_subset_Icc_self hx))

private lemma exists_quadratic_h2_err (a b : ℝ) :
    ∃ u : H2₀, ∀ x : Icc (0 : ℝ) 1, h2Rep u x = a * x.1 + b * x.1 ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ a * x + b * x ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞ω) f := by dsimp only [f]; fun_prop
  have hd : deriv f = fun x ↦ a + 2 * b * x := funext fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ b * t ^ 2) (2 * b * x) x :=
      ((hasDerivAt_pow 2 x).const_mul b).congr_deriv (by ring)
    exact (h1.add h2).deriv
  have hdd : iteratedDeriv 2 f = fun _ ↦ 2 * b := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    simp
  obtain ⟨u, hu0, _, _⟩ := Wkp.exists_two_of_contDiffOn
    (hf_cd.contDiffOn.of_le le_top) (memLp_two_Ioo_err hf_cd.continuous)
    (hd ▸ memLp_two_Ioo_err (by fun_prop)) (hdd ▸ memLp_two_Ioo_err continuous_const)
  exact ⟨u, fun x ↦ h2Rep_eq_of_continuousOn u hf_cd.continuous.continuousOn hu0 x⟩

/-- **Erratum 3 Counterexample (`eq:parabolicTarget1` L492, `eq:whatsolution` L446-447, and
pointwise convergence at $x = 1$)**: for $\lambda \equiv 1$, $U \equiv 1$, $u_0(x) = x$, and
$\hat{u}_0(x) = 2x - x^2$, all standing and compatibility hypotheses hold, yet:
1. $k_x(1, 1) = -1/8$ and $l_x(1, 1) = 1/8 \ne 1/4 = k(1, 1) l(1, 1)$;
2. for all $t \ge 0$, the exact target forcing `parabolicObsTargetForcing lam U u t` differs in
   $L^2((0, 1))$ from the paper's forcing $l(1, \cdot)[u_x(1, t) - k(1, 1) U(t)]$;
3. $\hat{w}(t) = (I + V_l^*)\hat{u}(t)$ does not satisfy `\eqref{eq:parabolicTarget1}`; and
4. the Dirichlet sine series of $\hat{w}(x, t)$ fails to converge pointwise at $x = 1$. -/
theorem erratum_parabolicTargetAndMHE_false :
    ∃ (lam U : ℝ → ℝ) (hlam : IsParabolicAssmp lam) (u₀ uHat₀ : H2₀) (u uHat : ℝ → H2₀),
      ContDiffOn ℝ 2 U (Ici 0) ∧
      IsParabolicCompat U u₀ ∧
      IsParabolicCompat U uHat₀ ∧
      IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u ∧
      IsParabolicObsSol lam hlam.lam_c1.continuousOn
        (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat ∧
      let k := parabolicKernel lam
      let l := parabolicInvKernel lam
      let F_paper : ℝ → L2₀ := fun t ↦
        (h2DerivRep (u t) ⟨1, by norm_num⟩ - k 1 1 * U t) • spatialSliceLp (l 1)
      fderivWithin ℝ k.uncurry (triangleIcc 0 1) (1, 1) (1, 0) = -1 / 8 ∧
      fderivWithin ℝ l.uncurry (triangleIcc 0 1) (1, 1) (1, 0) = 1 / 8 ∧
      k 1 1 * l 1 1 = 1 / 4 ∧
      (∀ t ≥ (0 : ℝ), parabolicObsTargetForcing lam U u t ≠ F_paper t) ∧
      ¬ IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U F_paper 0
          (fun t ↦ backsteppingForwardH2 lam hlam.lam_c1 (uHat t)) ∧
      (∀ T t : ℝ, 0 ≤ T → T ≤ t →
        ¬ Tendsto (fun N : ℕ ↦ ∑ k' ∈ Finset.range N,
              parabolicMHECoeff lam U u uHat t T k' *
                (Real.sqrt 2 * dirichletSineMode k' 1))
            atTop
            (𝓝 (h2Rep (backsteppingForwardH2 lam hlam.lam_c1 (uHat t)) ⟨1, by norm_num⟩))) := by
  let lam : ℝ → ℝ := fun _ ↦ 1
  let U : ℝ → ℝ := fun _ ↦ 1
  have hlam : IsParabolicAssmp lam := ⟨contDiffOn_const⟩
  have hU : ContDiffOn ℝ 2 U (Ici 0) := contDiffOn_const
  obtain ⟨u₀, hu₀_rep⟩ := exists_quadratic_h2_err 1 0
  obtain ⟨uHat₀, huHat₀_rep⟩ := exists_quadratic_h2_err 2 (-1)
  have hu₀_c : IsParabolicCompat U u₀ :=
    { bc_left := by rw [hu₀_rep]; ring
      bc_right := by rw [hu₀_rep]; simp [U] }
  have huHat₀_c : IsParabolicCompat U uHat₀ :=
    { bc_left := by rw [huHat₀_rep]; ring
      bc_right := by rw [huHat₀_rep]; simp [U]; norm_num }
  obtain ⟨u, hu, _⟩ := existsUnique_isParabolicPlantSol hlam hU hu₀_c
  obtain ⟨uHat, huHat, _⟩ := existsUnique_isParabolicObsSol hlam hu₀_c huHat₀_c hu
  refine ⟨lam, U, hlam, u₀, uHat₀, u, uHat, hU, hu₀_c, huHat₀_c, hu, huHat, ?_⟩
  dsimp only
  let k := parabolicKernel lam
  let l := parabolicInvKernel lam
  let lx1 : ℝ → ℝ := fun x ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) (1, x) (1, 0)
  have hk_spec := parabolicKernel_spec hlam.lam_c1
  have hkx11 : fderivWithin ℝ k.uncurry (triangleIcc 0 1) (1, 1) (1, 0) = -1 / 8 :=
    parabolicKernel_const_one_fst_at_one hk_spec
  have hk11 : k 1 1 = -1 / 2 := by
    have h := hk_spec.bc_diag 1 (right_mem_Icc.2 zero_le_one)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    dsimp only [k, lam] at h ⊢
    linarith
  have hl11 : l 1 1 = -1 / 2 := by
    have h1 := parabolicInvKernel_at_one_eq hlam.lam_c1 (right_mem_Icc.2 zero_le_one)
    rw [volterraUpperIntegral_apply, intervalIntegral.integral_same, add_zero,
      parabolicObsGain_apply] at h1
    exact h1.trans hk11
  have hlx11 : lx1 1 = 1 / 8 := by
    have h1 := parabolicInvKernel_fst_at_one_eq hlam.lam_c1
    dsimp only [lx1]
    rw [h1]
    dsimp only [k] at hkx11 hk11
    rw [hkx11, hk11]
    norm_num
  have hkl : k 1 1 * l 1 1 = 1 / 4 := by rw [hk11, hl11]; norm_num
  have hl_c2 := contDiffOn_two_parabolicInvKernel hlam.lam_c1
  have hl1_c : ContinuousOn (l 1) (Icc (0 : ℝ) 1) :=
    hl_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hlx1_c : ContinuousOn lx1 (Icc (0 : ℝ) 1) :=
    (((hl_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  let diffFun : ℝ → ℝ := fun x ↦ k 1 1 * l 1 x - lx1 x
  have hdiff_c : ContinuousOn diffFun (Icc (0 : ℝ) 1) := (continuousOn_const.mul hl1_c).sub hlx1_c
  have hdiff_ne : spatialSliceLp diffFun ≠ 0 := by
    have hdiff1 : diffFun 1 = 1 / 8 := by dsimp only [diffFun]; rw [hk11, hl11, hlx11]; norm_num
    obtain ⟨δ', hδ', hcont⟩ := Metric.continuousOn_iff.1 hdiff_c 1 (right_mem_Icc.2 zero_le_one)
      (1 / 16) (by norm_num)
    let δ : ℝ := min (1 / 2) (δ' / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ')
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hge : ∀ x ∈ Icc (1 - δ) 1, 1 / 16 ≤ diffFun x := fun x hx ↦ by
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ_le], hx.2⟩
      have hdist : dist x 1 < δ' := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
        exact (by linarith [hx.1] : 1 - x ≤ δ).trans_lt
          ((min_le_right (1 / 2) (δ' / 2)).trans_lt (half_lt_self hδ'))
      have hc := hcont x hx01 hdist
      rw [Real.dist_eq, hdiff1, abs_lt] at hc
      linarith [hc.1]
    have hpos_int : 0 < ∫ x in (1 - δ)..1, diffFun x := by
      have hle : 1 - δ ≤ 1 := sub_le_self 1 hδ_pos.le
      have hi : IntervalIntegrable diffFun volume (1 - δ) 1 :=
        (hdiff_c.mono (Icc_subset_Icc_left (by linarith [hδ_le]))).intervalIntegrable_of_Icc hle
      have hmono := intervalIntegral.integral_mono_on hle
        (continuousOn_const.intervalIntegrable_of_Icc hle) hi hge
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    intro h0
    have hae : (diffFun : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [coeFn_spatialSliceLp hdiff_c, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1))]
        with x hx1 hx2
      rw [← hx1, h0, hx2]
    have hae_sub : (diffFun : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (1 - δ) 1)] 0 :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by linarith [hδ_le])) le_rfl) hae
    have hint0 : ∫ x in (1 - δ)..1, diffFun x = 0 := by
      rw [intervalIntegral.integral_of_le (sub_le_self 1 hδ_pos.le),
        integral_Ioc_eq_integral_Ioo, integral_congr_ae hae_sub]
      simp
    linarith
  have hF_ne : ∀ t ≥ (0 : ℝ), parabolicObsTargetForcing lam U u t ≠
      (h2DerivRep (u t) ⟨1, by norm_num⟩ - k 1 1 * U t) • spatialSliceLp (l 1) := by
    intro t _ heq
    apply hdiff_ne
    have hdiff_eq : spatialSliceLp diffFun =
        parabolicObsTargetForcing lam U u t -
          (h2DerivRep (u t) ⟨1, by norm_num⟩ - k 1 1 * U t) • spatialSliceLp (l 1) := by
      rw [parabolicObsTargetForcing_def]
      ext1
      filter_upwards [coeFn_spatialSliceLp hdiff_c,
        Lp.coeFn_sub (h2DerivRep (u t) ⟨1, by norm_num⟩ • spatialSliceLp (l 1) -
            U t • spatialSliceLp lx1)
          ((h2DerivRep (u t) ⟨1, by norm_num⟩ - k 1 1 * U t) • spatialSliceLp (l 1)),
        Lp.coeFn_sub (h2DerivRep (u t) ⟨1, by norm_num⟩ • spatialSliceLp (l 1))
          (U t • spatialSliceLp lx1),
        Lp.coeFn_smul (h2DerivRep (u t) ⟨1, by norm_num⟩) (spatialSliceLp (l 1)),
        Lp.coeFn_smul (U t) (spatialSliceLp lx1),
        coeFn_spatialSliceLp hl1_c,
        coeFn_spatialSliceLp hlx1_c,
        Lp.coeFn_smul (h2DerivRep (u t) ⟨1, by norm_num⟩ - k 1 1 * U t)
          (spatialSliceLp (l 1))] with x h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [diffFun, l, lx1, U] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      rw [h1, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul, h6,
        h5, Pi.smul_apply, smul_eq_mul, h7, h8, Pi.smul_apply, smul_eq_mul, h6]
      ring
    rw [hdiff_eq, heq, sub_self]
  refine ⟨hkx11, hlx11, hkl, hF_ne, ?_, ?_⟩
  · intro hbad
    have htrue := isStrongDirichletHeatSol_backsteppingForwardH2_of_obs hlam.lam_c1 huHat.sol
    have hd1 := htrue.pde 0 le_rfl
    have hd2 := hbad.pde 0 le_rfl
    have hdeq := (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl).eq_deriv _ hd1 hd2
    have hF0 : parabolicObsTargetForcing lam U u 0 =
        (h2DerivRep (u 0) ⟨1, by norm_num⟩ - k 1 1 * U 0) • spatialSliceLp (l 1) := by
      have h0 : lamMulLp (fun _ ↦ (0 : ℝ)) continuousOn_const
          (Wkp.value 2 (backsteppingForwardH2 lam hlam.lam_c1 (uHat 0))) = 0 :=
        lamMulLp_zero_eq_zero _
      rw [h0, add_zero] at hdeq
      exact add_left_cancel hdeq
    exact hF_ne 0 le_rfl hF0
  · intro T t hT ht
    exact parabolic_mhe_not_tendsto_at_one hlam hu huHat hT ht (by norm_num : U t ≠ 0)

end Erratum3

end Papers.arxiv_2401_02516

end
