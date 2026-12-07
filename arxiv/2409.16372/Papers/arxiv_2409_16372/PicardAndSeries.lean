module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v2), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16372.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Picard Iteration and Power Series Method (`arXiv:2409.16372v2`, §§6–7)

Formalizes Sections 6 (Picard's Iterative Method) and 7 (Power Series Method) of Bolle, Jarra,
and Secrest (`arXiv:2409.16372v2`) for the $\kappa$-deformed decay ODE
$\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$ with $f(0) = 1$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.16372».hasDerivAt_iff_eq_picard`,
  `Papers.«arxiv-2409.16372».picard_fixedPoint_iff_solvesKappaDecayODE`:
  integral-equation fixed-point equivalence via `ODE.picard` on `kappaDecaySlope`.
* `Papers.«arxiv-2409.16372».picardApprox`, `Papers.«arxiv-2409.16372».picardApprox_eq_sum`,
  `Papers.«arxiv-2409.16372».picardApprox_one`, ...,
  `Papers.«arxiv-2409.16372».picardApprox_five`:
  Picard iterates, closed-form sum in `Real.kNum κ x`, and explicit $\kappa \ne 0$ iterates
  $f_1, \dots, f_5$.
* `Papers.«arxiv-2409.16372».tendstoUniformlyOn_picardApprox`,
  `Papers.«arxiv-2409.16372».tendsto_picardApprox`,
  `Papers.«arxiv-2409.16372».kExp_neg_sub_picardApprox_five_isBigO`,
  `Papers.«arxiv-2409.16372».picardApprox_five_sub_taylor5_isLittleO`,
  `Papers.«arxiv-2409.16372».taylorWithinEval_picardApprox_five`:
  uniform convergence on compact intervals `[-R, R]` to $\exp_\kappa(-x)$ and fifth-order Taylor
  agreement with `kExpTaylorPoly5 κ (-x)`.
* `Papers.«arxiv-2409.16372».kappaSqrtSeries`, `Papers.«arxiv-2409.16372».kappaSqrtSeries_sq`,
  `Papers.«arxiv-2409.16372».coeff_kappaSqrtSeries_two_mul`,
  `Papers.«arxiv-2409.16372».coeff_kappaSqrtSeries_two_mul_add_one`:
  binomial power series of $\sqrt{1 + \kappa^2 X^2}$ on `PowerSeries ℝ` and its coefficients.
* `Papers.«arxiv-2409.16372».SolvesFormalKappaDecayODE`,
  `Papers.«arxiv-2409.16372».coeff_recurrence_of_solvesFormalKappaDecayODE`,
  `Papers.«arxiv-2409.16372».eq_of_solvesFormalKappaDecayODE`,
  `Papers.«arxiv-2409.16372».kappaDecaySeries`,
  `Papers.«arxiv-2409.16372».coeff_sqrt_eq_coeff_kappaSqrtSeries`,
  `Papers.«arxiv-2409.16372».solvesFormalKappaDecayODE_kappaDecaySeries`,
  `Papers.«arxiv-2409.16372».eval_trunc_kappaDecaySeries`:
  formal power series ODE, coefficient recurrences, uniqueness, construction of the Maclaurin
  solution `kappaDecaySeries`, explicit coefficients $a_0, \dots, a_5$, and fifth-order
  polynomial truncation agreement with `kExpTaylorPoly5 κ (-x)`.

## Source correspondence

* `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v2`):
  - Lines 444–468: `hasDerivAt_iff_eq_picard`, `picard_fixedPoint_iff_solvesKappaDecayODE`.
  - Lines 467–495 (`eqn:picard_approx_1`, `eqn:picard_approx_2`, `eqn:picard_approx_5`):
    `picardApprox`, `picardApprox_eq_sum`, `picardApprox_one` through `picardApprox_five`.
  - Lines 497–505 (`eqn:picard_soln`): `tendstoUniformlyOn_picardApprox`,
    `tendsto_picardApprox`, `kExp_neg_sub_picardApprox_five_isBigO`,
    `picardApprox_five_sub_taylor5_isLittleO`, `taylorWithinEval_picardApprox_five`.
  - Lines 529–534: `kappaSqrtSeries`, `kappaSqrtSeries_sq`, `coeff_zero_kappaSqrtSeries` through
    `coeff_five_kappaSqrtSeries`.
  - Lines 517–566 (`eqn:series_ansatz`, `eqn:series_soln`): `SolvesFormalKappaDecayODE`,
    `coeff_recurrence_of_solvesFormalKappaDecayODE`, `coeff_one_of_solvesFormalKappaDecayODE`
    through `coeff_five_of_solvesFormalKappaDecayODE`, `eq_of_solvesFormalKappaDecayODE`,
    `kappaDecaySeries`, `solvesFormalKappaDecayODE_kappaDecaySeries`,
    `coeff_zero_kappaDecaySeries` through `coeff_five_kappaDecaySeries`,
    `eval_trunc_kappaDecaySeries`.

## Source discrepancies

See `Papers/arxiv-2409.16372/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2409.16372/Counterexamples.lean` for discrepancies in
`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v2`) within §§6–7
(lines 485, 525, and 531).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2409_16372

/-! ### 1. Picard's Iterative Method -/

private lemma continuous_uncurry_kappaDecaySlope (κ : ℝ) :
    Continuous (Function.uncurry (kappaDecaySlope κ)) := by
  have hne : ∀ p : ℝ × ℝ, √(1 + κ ^ 2 * p.1 ^ 2) ≠ 0 := fun p ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Function.uncurry_def, kappaDecaySlope_apply]
  exact ((continuous_snd.div ((continuous_const.add
    (continuous_const.mul (continuous_fst.pow 2))).sqrt) hne)).neg

/-- Equivalence between a global first-order IVP $f'(x) = G(x, f(x))$, $f(x_0) = f_0$ for a
continuous vector field $G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and the Picard
integral fixed-point equation $f(x) = f_0 + \int_{x_0}^x G(t, f(t))\,dt$. -/
theorem hasDerivAt_iff_eq_picard {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (x₀ f₀ : ℝ) (f : ℝ → ℝ) :
    (f x₀ = f₀ ∧ ∀ x : ℝ, HasDerivAt f (G x (f x)) x) ↔
      (Continuous f ∧ ∀ x : ℝ, f x = ODE.picard G x₀ f₀ f x) := by
  constructor
  · rintro ⟨hf₀, hf⟩
    refine ⟨continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt, fun x ↦ ?_⟩
    have hpic := ODE.picard_eq_of_hasDerivAt (u := Set.univ) (t₀ := x₀) (t := x)
      hG.continuousOn (fun t _ ↦ (hf t).hasDerivWithinAt) (mapsTo_univ _ _)
    rw [hf₀] at hpic
    exact hpic.symm
  · rintro ⟨hcont, hpic⟩
    refine ⟨by rw [hpic x₀, ODE.picard_apply₀], fun x ↦ ?_⟩
    have hg : Continuous (fun t : ℝ ↦ G t (f t)) := by
      have hcomp : (fun t : ℝ ↦ G t (f t)) = Function.uncurry G ∘ (fun t ↦ (t, f t)) := rfl
      rw [hcomp]
      exact hG.comp (continuous_id.prodMk hcont)
    have hint : HasDerivAt (fun t : ℝ ↦ f₀ + ∫ τ in x₀..t, G τ (f τ)) (G x (f x)) x := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable x₀ x) (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
      simpa using hi.const_add f₀
    have hfun : f = fun t : ℝ ↦ f₀ + ∫ τ in x₀..t, G τ (f τ) := by
      ext t
      simpa only [ODE.picard_apply] using hpic t
    rw [← hfun] at hint
    exact hint

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the $\kappa$-decay IVP
$\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$, $f(0) = 1$ if and only if $f$ is continuous and a
fixed point of the Picard operator for `kappaDecaySlope κ`. -/
theorem picard_fixedPoint_iff_solvesKappaDecayODE (κ : ℝ) (f : ℝ → ℝ) :
    (SolvesKappaDecayODE κ f ∧ f 0 = 1) ↔
      (Continuous f ∧ ∀ x : ℝ, f x = ODE.picard (kappaDecaySlope κ) 0 1 f x) := by
  rw [← hasDerivAt_iff_eq_picard (continuous_uncurry_kappaDecaySlope κ) 0 1 f,
    solvesKappaDecayODE_iff, and_comm]
  refine and_congr Iff.rfl (forall_congr' fun x ↦ ?_)
  simp [kappaDecaySlope_apply, neg_div]

/-- The $n$-th Picard iterate $f_n$ for the $\kappa$-decay IVP starting from $f_0(x) = 1$. -/
noncomputable def picardApprox (κ : ℝ) (n : ℕ) : ℝ → ℝ :=
  (ODE.picard (kappaDecaySlope κ) 0 1)^[n] (fun _ ↦ 1)

/-- Unfolding of `picardApprox`. -/
lemma picardApprox_def (κ : ℝ) (n : ℕ) :
    picardApprox κ n = (ODE.picard (kappaDecaySlope κ) 0 1)^[n] (fun _ ↦ 1) := by
  rfl

/-- Base iterate $f_0(x) = 1$. -/
@[simp]
theorem picardApprox_zero (κ x : ℝ) : picardApprox κ 0 x = 1 := by
  rw [picardApprox_def]
  rfl

/-- Inductive step $f_{n+1}(x) = 1 + \int_0^x G_\kappa(t, f_n(t))\,dt$. -/
theorem picardApprox_succ (κ : ℝ) (n : ℕ) (x : ℝ) :
    picardApprox κ (n + 1) x =
      1 + ∫ t in (0 : ℝ)..x, kappaDecaySlope κ t (picardApprox κ n t) := by
  rw [picardApprox_def, Function.iterate_succ_apply', ODE.picard_apply]
  rfl

/-- Exact closed form of the $n$-th Picard iterate for all $n \in \mathbb{N}$:
$f_n(x) = \sum_{k=0}^n (-x_{\{\kappa\}})^k / k!$. -/
theorem picardApprox_eq_sum (κ : ℝ) (n : ℕ) (x : ℝ) :
    picardApprox κ n x =
      ∑ k ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ k / (Nat.factorial k : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [picardApprox_succ]
    have hcongr : (∫ t in (0 : ℝ)..x, kappaDecaySlope κ t (picardApprox κ n t)) =
        ∫ t in (0 : ℝ)..x,
          (-(∑ k ∈ Finset.range (n + 1), (-Real.kNum κ t) ^ k / (Nat.factorial k : ℝ))) /
            √(1 + κ ^ 2 * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [kappaDecaySlope_apply, ih t, neg_div]
    let h : ℝ → ℝ := fun t ↦
      -(∑ k ∈ Finset.range (n + 1), (-Real.kNum κ t) ^ k / (Nat.factorial k : ℝ))
    have hh_cont : Continuous h := by
      refine Continuous.neg (continuous_finsetSum _ fun k _ ↦ ?_)
      exact (((Real.continuous_kNum κ).neg).pow k).div_const _
    have hsub : (∫ t in (0 : ℝ)..x, h t / √(1 + κ ^ 2 * t ^ 2)) =
        ∫ u in (0 : ℝ)..Real.kNum κ x,
          -(∑ k ∈ Finset.range (n + 1), (-u) ^ k / (Nat.factorial k : ℝ)) := by
      have hi := Real.intervalIntegral_mul_div_sqrt_eq κ 0 x hh_cont.continuousOn
      rw [Real.kNum_zero] at hi
      refine hi.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
      simp only [h, Real.kNum_kDualNum]
    let P : ℝ → ℝ := fun u ↦
      ∑ k ∈ Finset.range (n + 1), (-u) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
    have hP_deriv : ∀ u : ℝ, HasDerivAt P
        (-(∑ k ∈ Finset.range (n + 1), (-u) ^ k / (Nat.factorial k : ℝ))) u := fun u ↦ by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (-((-u) ^ k / (Nat.factorial k : ℝ))) u := fun k _ ↦ by
        have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) u := (hasDerivAt_id' u).neg
        have hpow := (hneg.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)
        refine hpow.congr_deriv ?_
        have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hfac]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp [hk1, hfk]
      have hsum := HasDerivAt.fun_sum hterm
      simpa only [← Finset.sum_neg_distrib] using hsum
    have hP_cont : Continuous (fun u : ℝ ↦
        -(∑ k ∈ Finset.range (n + 1), (-u) ^ k / (Nat.factorial k : ℝ))) := by
      refine Continuous.neg (continuous_finsetSum _ fun k _ ↦ ?_)
      exact (continuous_neg.pow k).div_const _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hP_deriv u) (hP_cont.intervalIntegrable 0 (Real.kNum κ x))
    have hP0 : P 0 = 0 := by
      simp [P, zero_pow (Nat.succ_ne_zero _)]
    rw [hcongr, hsub, hftc, hP0, sub_zero]
    rw [Finset.sum_range_succ']
    dsimp [P]
    simp [add_comm]

/-- Continuity of each Picard iterate `picardApprox κ n`. -/
theorem continuous_picardApprox (κ : ℝ) (n : ℕ) : Continuous (picardApprox κ n) := by
  have heq : picardApprox κ n = fun x ↦
      ∑ k ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ k / (Nat.factorial k : ℝ) :=
    funext (picardApprox_eq_sum κ n)
  rw [heq]
  exact continuous_finsetSum _ fun k _ ↦ (((Real.continuous_kNum κ).neg).pow k).div_const _

/-- Smoothness of each Picard iterate `picardApprox κ n`. -/
theorem contDiff_picardApprox (κ : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (picardApprox κ n) := by
  have heq : picardApprox κ n = fun x ↦
      ∑ k ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ k / (Nat.factorial k : ℝ) :=
    funext (picardApprox_eq_sum κ n)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ (((Real.contDiff_kNum κ).neg).pow k).div_const _

/-- Classical $\kappa = 0$ specialization of the Picard iterate formula:
$f_n(x) = \sum_{k=0}^n (-x)^k / k!$. -/
theorem picardApprox_zero_param (n : ℕ) (x : ℝ) :
    picardApprox 0 n x = ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (Nat.factorial k : ℝ) := by
  rw [picardApprox_eq_sum, Real.kNum_zero_param]

/-- First Picard iterate for $\kappa \ne 0$: $f_1(x) = 1 - \mathrm{arsinh}(\kappa x)/\kappa$. -/
theorem picardApprox_one {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    picardApprox κ 1 x = 1 - Real.arsinh (κ * x) / κ := by
  rw [picardApprox_eq_sum, Real.kNum_def]
  simp [Finset.sum_range_succ, hκ, Nat.factorial]
  ring

/-- Second Picard iterate for $\kappa \ne 0$:
$f_2(x) = \frac{1}{2} + \frac{(\kappa - \mathrm{arsinh}(\kappa x))^2}{2\kappa^2}$. -/
theorem picardApprox_two {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    picardApprox κ 2 x = 1 / 2 + (κ - Real.arsinh (κ * x)) ^ 2 / (2 * κ ^ 2) := by
  rw [picardApprox_eq_sum, Real.kNum_def]
  simp [Finset.sum_range_succ, hκ, Nat.factorial]
  field_simp [hκ]
  ring

/-- Third Picard iterate for $\kappa \ne 0$ (repairing the missing exponent in the source):
$f_3(x) = 1 - \frac{\mathrm{arsinh}(\kappa x)(6\kappa^2 - 3\kappa\mathrm{arsinh}(\kappa x)
+ \mathrm{arsinh}(\kappa x)^2)}{6\kappa^3}$. -/
theorem picardApprox_three {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    picardApprox κ 3 x =
      1 - Real.arsinh (κ * x) *
        (6 * κ ^ 2 - 3 * κ * Real.arsinh (κ * x) + Real.arsinh (κ * x) ^ 2) /
        (6 * κ ^ 3) := by
  rw [picardApprox_eq_sum, Real.kNum_def]
  simp [Finset.sum_range_succ, hκ, Nat.factorial]
  field_simp [hκ]
  ring

/-- Fourth Picard iterate for $\kappa \ne 0$:
$f_4(x) = 1 + \frac{\mathrm{arsinh}(\kappa x)}{24\kappa^4}(-24\kappa^3 +
12\kappa^2\mathrm{arsinh}(\kappa x) - 4\kappa\mathrm{arsinh}(\kappa x)^2 +
\mathrm{arsinh}(\kappa x)^3)$. -/
theorem picardApprox_four {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    picardApprox κ 4 x =
      1 + Real.arsinh (κ * x) / (24 * κ ^ 4) *
        (-24 * κ ^ 3 + 12 * κ ^ 2 * Real.arsinh (κ * x) - 4 * κ * Real.arsinh (κ * x) ^ 2 +
          Real.arsinh (κ * x) ^ 3) := by
  rw [picardApprox_eq_sum, Real.kNum_def]
  simp [Finset.sum_range_succ, hκ, Nat.factorial]
  field_simp [hκ]
  ring

/-- Fifth Picard iterate for $\kappa \ne 0$:
$f_5(x) = 1 - \frac{\mathrm{arsinh}(\kappa x)}{120\kappa^5}(120\kappa^4 -
60\kappa^3\mathrm{arsinh}(\kappa x) + 20\kappa^2\mathrm{arsinh}(\kappa x)^2 -
5\kappa\mathrm{arsinh}(\kappa x)^3 + \mathrm{arsinh}(\kappa x)^4)$. -/
theorem picardApprox_five {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    picardApprox κ 5 x =
      1 - Real.arsinh (κ * x) / (120 * κ ^ 5) *
        (120 * κ ^ 4 - 60 * κ ^ 3 * Real.arsinh (κ * x) + 20 * κ ^ 2 * Real.arsinh (κ * x) ^ 2 -
          5 * κ * Real.arsinh (κ * x) ^ 3 + Real.arsinh (κ * x) ^ 4) := by
  rw [picardApprox_eq_sum, Real.kNum_def]
  simp [Finset.sum_range_succ, hκ, Nat.factorial]
  field_simp [hκ]
  ring

private lemma abs_kNum_le (κ x : ℝ) : |Real.kNum κ x| ≤ |x| := by
  have hsub := Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x
  rw [Real.kNum_zero, sub_zero] at hsub
  rw [← hsub, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun t _ ↦ ?_).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg t)]))

/-- Uniform convergence of the Picard iterates `picardApprox κ` to $\exp_\kappa(-x)$ on every
compact interval `[-R, R]`. -/
theorem tendstoUniformlyOn_picardApprox (κ R : ℝ) :
    TendstoUniformlyOn (picardApprox κ) (fun x ↦ Real.kExp κ (-x)) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |R|)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (|R| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) atTop
      (𝓝 0) := by
    have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop |R|).comp (tendsto_add_atTop_nat 1)
    simpa using ht.const_mul 2
  filter_upwards [eventually_ge_atTop N, hlim.eventually (gt_mem_nhds hε)] with n hn hlt x hx
  have hxR : |x| ≤ |R| := abs_le.mpr
    ⟨by linarith [hx.1, le_abs_self R], by linarith [hx.2, le_abs_self R]⟩
  have hkx : |-Real.kNum κ x| ≤ |R| := by
    rw [abs_neg]
    exact (abs_kNum_le κ x).trans hxR
  have hhalf : ‖((-Real.kNum κ x : ℝ) : ℂ)‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hden : (0 : ℝ) < (n + 1).succ := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    calc |-Real.kNum κ x| * 2 ≤ |R| * 2 := by linarith
      _ ≤ (N : ℝ) := by linarith
      _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
      _ ≤ (1 : ℝ) * ((n + 1).succ : ℝ) := by norm_cast; omega
  have hcb := Complex.exp_bound' (x := ((-Real.kNum κ x : ℝ) : ℂ)) (n := n + 1) hhalf
  have hreal : |Real.exp (-Real.kNum κ x) -
      ∑ m ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ m / (Nat.factorial m : ℝ)| ≤
      |-Real.kNum κ x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * 2 := by
    have hnorm : ‖((Real.exp (-Real.kNum κ x) -
        ∑ m ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)‖ =
        |Real.exp (-Real.kNum κ x) -
          ∑ m ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ m / (Nat.factorial m : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm]
    refine le_trans (le_of_eq ?_) (hcb.trans_eq ?_)
    · push_cast
      rfl
    · rw [Complex.norm_real, Real.norm_eq_abs]
  have hkexp : Real.kExp κ (-x) = Real.exp (-Real.kNum κ x) := by
    simp only [Real.kExp_def, Real.kNum_neg]
  rw [Real.dist_eq, hkexp, picardApprox_eq_sum]
  calc |Real.exp (-Real.kNum κ x) -
        ∑ m ∈ Finset.range (n + 1), (-Real.kNum κ x) ^ m / (Nat.factorial m : ℝ)|
      ≤ |-Real.kNum κ x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * 2 := hreal
    _ ≤ |R| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) * 2 := by
        gcongr
    _ < ε := by linarith

/-- Pointwise convergence of the Picard iterates `picardApprox κ n x` to $\exp_\kappa(-x)$ for
every $x \in \mathbb{R}$. -/
theorem tendsto_picardApprox (κ x : ℝ) :
    Tendsto (fun n ↦ picardApprox κ n x) atTop (𝓝 (Real.kExp κ (-x))) :=
  (tendstoUniformlyOn_picardApprox κ |x|).tendsto_at
    (Set.mem_Icc.mpr ⟨neg_abs_le x, le_abs_self x⟩)

/-- Sixth-order remainder estimate between $\exp_\kappa(-x)$ and the fifth Picard iterate $f_5$:
$\exp_\kappa(-x) - f_5(x) = O(x^6)$ as $x \to 0$. -/
theorem kExp_neg_sub_picardApprox_five_isBigO (κ : ℝ) :
    (fun x : ℝ ↦ Real.kExp κ (-x) - picardApprox κ 5 x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 6) := by
  refine IsBigO.of_bound ((7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hkx : |-Real.kNum κ x| ≤ 1 := by
    rw [abs_neg]
    exact (abs_kNum_le κ x).trans hx.le
  have hb := Real.exp_bound (x := -Real.kNum κ x) hkx (n := 6) (by norm_num)
  have hkexp : Real.kExp κ (-x) = Real.exp (-Real.kNum κ x) := by
    simp only [Real.kExp_def, Real.kNum_neg]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hkexp, picardApprox_eq_sum, abs_pow]
  refine hb.trans ?_
  have hpow6 : |-Real.kNum κ x| ^ 6 ≤ |x| ^ 6 := by
    rw [abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_kNum_le κ x) 6
  have hmul : |-Real.kNum κ x| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤
      |x| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
    gcongr
  refine hmul.trans_eq ?_
  norm_num [Nat.succ_eq_add_one]
  ring

/-- Fifth-order Taylor agreement of the fifth Picard iterate `picardApprox κ 5` with
`kExpTaylorPoly5 κ (-x)`: $f_5(x) - P_5(\kappa, -x) = o(x^5)$ as $x \to 0$. -/
theorem picardApprox_five_sub_taylor5_isLittleO (κ : ℝ) :
    (fun x : ℝ ↦ picardApprox κ 5 x - kExpTaylorPoly5 κ (-x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  have h1 : (fun x : ℝ ↦ Real.kExp κ (-x) - picardApprox κ 5 x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
    (kExp_neg_sub_picardApprox_five_isBigO κ).trans_isLittleO
      (isLittleO_pow_pow (by norm_num : 5 < 6))
  have hcomp : (fun x : ℝ ↦ Real.kExp κ (-x) - kExpTaylorPoly5 κ (-x)) =o[𝓝 0]
      (fun x : ℝ ↦ x ^ 5) := by
    have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    have hneg5 : (fun x : ℝ ↦ (-x) ^ 5) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
      (isBigO_refl (fun x : ℝ ↦ x ^ 5) (𝓝 0)).neg_left.congr_left fun x ↦ by ring
    exact ((kExp_sub_taylor5_isLittleO κ).comp_tendsto hneg).trans_isBigO hneg5
  have hdiff := hcomp.sub h1
  refine hdiff.congr_left fun x ↦ by ring

private lemma eq_zero_of_sum_range_six_isLittleO {d : ℕ → ℝ}
    (hd : (fun x : ℝ ↦ ∑ k ∈ Finset.range 6, d k * x ^ k) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5)) :
    ∀ k < 6, d k = 0 := by
  have hlt : ∀ m : ℕ, m < 6 → ∀ k ≤ m, d k = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      rw [Nat.le_zero.mp hk]
      have h0 : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range 6, d k * x ^ k) (𝓝 0) (𝓝 0) :=
        hd.tendsto_zero_of_tendsto (by simpa using (continuous_pow 5).tendsto (0 : ℝ))
      have h1 : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range 6, d k * x ^ k) (𝓝 0) (𝓝 (d 0)) := by
        have hc : Continuous (fun x : ℝ ↦ ∑ k ∈ Finset.range 6, d k * x ^ k) := by fun_prop
        simpa [Finset.sum_range_succ] using hc.tendsto 0
      exact tendsto_nhds_unique h1 h0
    | succ m ih =>
      intro hm k hk
      rcases Nat.lt_or_eq_of_le hk with hkm | rfl
      · exact ih (Nat.lt_of_succ_lt hm) k (Nat.lt_succ_iff.mp hkm)
      · have hprev : ∀ j < m + 1, d j = 0 := fun j hj ↦
          ih (Nat.lt_of_succ_lt hm) j (Nat.lt_succ_iff.mp hj)
        let r : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico (m + 2) 6, d j * x ^ (j - (m + 1))
        have hr_tend : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous r := by
            dsimp [r]
            exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow _)
          have hr0 : r 0 = 0 := by
            dsimp [r]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_gt : m + 1 < j := by
              rw [Finset.mem_Ico] at hj
              omega
            rw [zero_pow (Nat.sub_ne_zero_of_lt hj_gt), mul_zero]
          simpa [hr0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have heq : ∀ x : ℝ, x ≠ 0 →
            (∑ j ∈ Finset.range 6, d j * x ^ j) / x ^ (m + 1) = d (m + 1) + r x := by
          intro x hx
          have hsplit : ∑ j ∈ Finset.range 6, d j * x ^ j =
              ∑ j ∈ Finset.Ico (m + 1) 6, d j * x ^ j := by
            rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive
              (fun j ↦ d j * x ^ j) (Nat.zero_le (m + 1)) hm.le]
            have hz : ∑ j ∈ Finset.Ico 0 (m + 1), d j * x ^ j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              rw [hprev j hj.2, zero_mul]
            rw [hz, zero_add]
          rw [hsplit, Finset.sum_eq_sum_Ico_succ_bot hm, add_div,
            mul_div_cancel_right₀ _ (pow_ne_zero _ hx), Finset.sum_div]
          congr 1
          dsimp [r]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hpow : x ^ j = x ^ (m + 1) * x ^ (j - (m + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow]
          field_simp [pow_ne_zero (m + 1) hx]
        have hdiv_tend : Tendsto (fun x : ℝ ↦ (∑ j ∈ Finset.range 6, d j * x ^ j) / x ^ (m + 1))
            (𝓝[≠] 0) (𝓝 0) := by
          have ho : (fun x : ℝ ↦ (∑ j ∈ Finset.range 6, d j * x ^ j) / x ^ (m + 1)) =o[𝓝[≠] 0]
              fun _ : ℝ ↦ (1 : ℝ) := by
            have h1 := ((hd.mono nhdsWithin_le_nhds).mul_isBigO
              (isBigO_refl (fun x : ℝ ↦ (x ^ (m + 1))⁻¹) (𝓝[≠] 0))).congr
              (fun x ↦ (div_eq_mul_inv _ _).symm) (fun _ ↦ rfl)
            have hxm : (fun x : ℝ ↦ x ^ 5 * (x ^ (m + 1))⁻¹) =ᶠ[𝓝[≠] 0]
                fun x : ℝ ↦ x ^ (5 - (m + 1)) := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hpow : x ^ 5 = x ^ (m + 1) * x ^ (5 - (m + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              rw [hpow, ← div_eq_mul_inv, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
            have h1' := h1.congr' EventuallyEq.rfl hxm
            have hle : (fun x : ℝ ↦ x ^ (5 - (m + 1))) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
              ((continuous_pow _).continuousAt (x := 0)).isBigO_one ℝ |>.mono nhdsWithin_le_nhds
            exact h1'.trans_isBigO hle
          simpa using ho.tendsto_zero_of_tendsto tendsto_const_nhds
        have hrhs : Tendsto (fun x : ℝ ↦ d (m + 1) + r x) (𝓝[≠] 0) (𝓝 (d (m + 1))) := by
          simpa using tendsto_const_nhds.add hr_tend
        have hev : (fun x : ℝ ↦ (∑ j ∈ Finset.range 6, d j * x ^ j) / x ^ (m + 1)) =ᶠ[𝓝[≠] 0]
            fun x : ℝ ↦ d (m + 1) + r x := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact heq x hx
        exact tendsto_nhds_unique (hrhs.congr' hev.symm) hdiv_tend
  intro k hk
  exact hlt k hk k le_rfl

/-- Exact fifth-order Taylor polynomial of `picardApprox κ 5` around $x = 0$, matching
`kExpTaylorPoly5 κ (-x)`. -/
theorem taylorWithinEval_picardApprox_five (κ x : ℝ) :
    taylorWithinEval (picardApprox κ 5) 5 Set.univ 0 x = kExpTaylorPoly5 κ (-x) := by
  let a : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | 1 => -1
    | 2 => 1 / 2
    | 3 => -(1 - κ ^ 2) / 6
    | 4 => (1 - 4 * κ ^ 2) / 24
    | _ => -(1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120
  have ha : ∀ t : ℝ, ∑ k ∈ Finset.range 6, a k * t ^ k = kExpTaylorPoly5 κ (-t) := fun t ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [a]
    rw [kExpTaylorPoly5_def]
    field_simp
    ring
  have htay : (fun t : ℝ ↦ picardApprox κ 5 t -
      taylorWithinEval (picardApprox κ 5) 5 Set.univ 0 t) =o[𝓝 0] (fun t ↦ t ^ 5) := by
    have h := (taylor_isLittleO convex_univ (Set.mem_univ (0 : ℝ))
      ((contDiff_picardApprox κ 5 (m := (5 : ℕ))).contDiffOn)).congr_right
      fun t ↦ by rw [sub_zero]
    rwa [nhdsWithin_univ] at h
  have hrem : (fun t : ℝ ↦ picardApprox κ 5 t - ∑ k ∈ Finset.range 6, a k * t ^ k) =o[𝓝 0]
      (fun t ↦ t ^ 5) := by
    simpa only [ha] using picardApprox_five_sub_taylor5_isLittleO κ
  have hdiff := hrem.sub htay
  let c : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ)⁻¹ *
    iteratedDerivWithin k (picardApprox κ 5) Set.univ 0
  have hsum_eq : ∀ t : ℝ, taylorWithinEval (picardApprox κ 5) 5 Set.univ 0 t =
      ∑ k ∈ Finset.range 6, c k * t ^ k := fun t ↦ by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c]
    simp only [sub_zero]
    ring
  have hd_zero := eq_zero_of_sum_range_six_isLittleO (d := fun k ↦ c k - a k) (by
    refine hdiff.congr_left fun t ↦ ?_
    rw [hsum_eq t, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul])
  rw [hsum_eq x, ← ha x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hzero : c k - a k = 0 := hd_zero k (Finset.mem_range.mp hk)
  rw [sub_eq_zero.mp hzero]

/-! ### 2. Power Series Method -/

/-- Formal power series for $\sqrt{1 + \kappa^2 X^2}$ obtained by substituting
$\kappa^2 X^2$ into the binomial series `(1 + X)^{1/2}`. -/
noncomputable def kappaSqrtSeries (κ : ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2)

/-- Unfolding of `kappaSqrtSeries`. -/
lemma kappaSqrtSeries_def (κ : ℝ) :
    kappaSqrtSeries κ =
      (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst
        (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) := by
  rfl

private lemma hasSubst_sq_X_sq (κ : ℝ) :
    PowerSeries.HasSubst (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

/-- Fundamental quadratic identity $(\sqrt{1 + \kappa^2 X^2})^2 = 1 + \kappa^2 X^2$ in
`PowerSeries ℝ`. -/
theorem kappaSqrtSeries_sq (κ : ℝ) :
    kappaSqrtSeries κ ^ 2 = 1 + PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2 := by
  let u : PowerSeries ℝ := PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2
  have hu : PowerSeries.HasSubst u := hasSubst_sq_X_sq κ
  rw [kappaSqrtSeries_def, ← PowerSeries.subst_pow hu]
  have hbin : PowerSeries.binomialSeries ℝ (1 / 2 : ℝ) ^ 2 = 1 + PowerSeries.X := by
    rw [sq, ← PowerSeries.binomialSeries_add,
      show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num, PowerSeries.binomialSeries_nat,
      pow_one]
  rw [hbin, ← PowerSeries.coe_substAlgHom hu, map_add, map_one, PowerSeries.substAlgHom_X]

/-- Even-degree coefficients of `kappaSqrtSeries κ`:
$[X^{2m}]\sqrt{1 + \kappa^2 X^2} = \binom{1/2}{m}\,\kappa^{2m}$. -/
theorem coeff_kappaSqrtSeries_two_mul (κ : ℝ) (m : ℕ) :
    PowerSeries.coeff (2 * m) (kappaSqrtSeries κ) =
      Ring.choose (1 / 2 : ℝ) m * κ ^ (2 * m) := by
  have hu : PowerSeries.HasSubst (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) :=
    hasSubst_sq_X_sq κ
  have hpow : ∀ d : ℕ, (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) ^ d =
      PowerSeries.C (κ ^ (2 * d)) * PowerSeries.X ^ (2 * d) := fun d ↦ by
    rw [mul_pow, ← map_pow, ← pow_mul κ 2 d, ← pow_mul PowerSeries.X 2 d]
  rw [kappaSqrtSeries_def, PowerSeries.coeff_subst' hu, finsum_eq_single _ m]
  · rw [hpow m, PowerSeries.coeff_C_mul_X_pow]
    simp
  · intro d hd
    have hne : 2 * m ≠ 2 * d := by omega
    rw [hpow d, PowerSeries.coeff_C_mul_X_pow]
    simp [hne]

/-- Odd-degree coefficients of `kappaSqrtSeries κ` vanish. -/
theorem coeff_kappaSqrtSeries_two_mul_add_one (κ : ℝ) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (kappaSqrtSeries κ) = 0 := by
  have hu : PowerSeries.HasSubst (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) :=
    hasSubst_sq_X_sq κ
  have hpow : ∀ d : ℕ, (PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2) ^ d =
      PowerSeries.C (κ ^ (2 * d)) * PowerSeries.X ^ (2 * d) := fun d ↦ by
    rw [mul_pow, ← map_pow, ← pow_mul κ 2 d, ← pow_mul PowerSeries.X 2 d]
  rw [kappaSqrtSeries_def, PowerSeries.coeff_subst' hu, finsum_eq_zero_of_forall_eq_zero]
  intro d
  have hne : 2 * m + 1 ≠ 2 * d := by omega
  rw [hpow d, PowerSeries.coeff_C_mul_X_pow]
  simp [hne]

/-- Degree-$0$ coefficient of `kappaSqrtSeries κ`. -/
theorem coeff_zero_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 0 (kappaSqrtSeries κ) = 1 := by
  simpa using coeff_kappaSqrtSeries_two_mul κ 0

/-- Constant coefficient of `kappaSqrtSeries κ` equals $1$. -/
@[simp]
theorem constantCoeff_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.constantCoeff (kappaSqrtSeries κ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_kappaSqrtSeries]

/-- Degree-$1$ coefficient of `kappaSqrtSeries κ`. -/
@[simp]
theorem coeff_one_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 1 (kappaSqrtSeries κ) = 0 :=
  coeff_kappaSqrtSeries_two_mul_add_one κ 0

/-- Degree-$2$ coefficient of `kappaSqrtSeries κ`: $\kappa^2 / 2$. -/
@[simp]
theorem coeff_two_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 2 (kappaSqrtSeries κ) = κ ^ 2 / 2 := by
  have h := coeff_kappaSqrtSeries_two_mul κ 1
  rw [mul_one, Ring.choose_one_right] at h
  rw [h]
  ring

/-- Degree-$3$ coefficient of `kappaSqrtSeries κ`. -/
@[simp]
theorem coeff_three_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 3 (kappaSqrtSeries κ) = 0 :=
  coeff_kappaSqrtSeries_two_mul_add_one κ 1

/-- Degree-$4$ coefficient of `kappaSqrtSeries κ`: $-(\kappa^4 / 8)$. -/
@[simp]
theorem coeff_four_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 4 (kappaSqrtSeries κ) = -(κ ^ 4 / 8) := by
  have h := coeff_kappaSqrtSeries_two_mul κ 2
  have hchoose : Ring.choose (1 / 2 : ℝ) 2 = -(1 / 8 : ℝ) := by
    rw [Ring.choose_eq_smul, smul_eq_mul, _root_.descPochhammer_succ_right,
      _root_.descPochhammer_one]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      pow_one, Nat.cast_one, Nat.factorial]
    norm_num
  rw [show 2 * 2 = 4 by norm_num, hchoose] at h
  rw [h]
  ring

/-- Degree-$5$ coefficient of `kappaSqrtSeries κ`. -/
@[simp]
theorem coeff_five_kappaSqrtSeries (κ : ℝ) :
    PowerSeries.coeff 5 (kappaSqrtSeries κ) = 0 :=
  coeff_kappaSqrtSeries_two_mul_add_one κ 2

/-- Formal power series formulation of the $\kappa$-deformed decay ODE
$\sqrt{1 + \kappa^2 X^2}\,F'(X) = -F(X)$. -/
def SolvesFormalKappaDecayODE (κ : ℝ) (F : PowerSeries ℝ) : Prop :=
  kappaSqrtSeries κ * PowerSeries.derivative F = -F

/-- Characterization of `SolvesFormalKappaDecayODE`. -/
lemma solvesFormalKappaDecayODE_iff (κ : ℝ) (F : PowerSeries ℝ) :
    SolvesFormalKappaDecayODE κ F ↔ kappaSqrtSeries κ * PowerSeries.derivative F = -F := by
  rfl

/-- General coefficient recurrence satisfied by any formal power series solution $F$ of
`SolvesFormalKappaDecayODE κ F`. -/
theorem coeff_recurrence_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) (n : ℕ) :
    ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) F +
      ∑ i ∈ Finset.range n,
        PowerSeries.coeff (i + 1) (kappaSqrtSeries κ) *
          ((n - i : ℕ) : ℝ) * PowerSeries.coeff (n - i) F =
      -PowerSeries.coeff n F := by
  rw [solvesFormalKappaDecayODE_iff] at hF
  have hc := congrArg (PowerSeries.coeff n) hF
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (kappaSqrtSeries κ) *
      PowerSeries.coeff j (PowerSeries.derivative F)), Finset.sum_range_succ',
    coeff_zero_kappaSqrtSeries, one_mul, Nat.sub_zero, PowerSeries.coeff_derivative,
    mul_comm (PowerSeries.coeff (n + 1) F), map_neg, add_comm] at hc
  rw [← hc]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [PowerSeries.coeff_derivative]
  have hidx : n - (i + 1) + 1 = n - i := by omega
  rw [hidx]
  push_cast [Nat.cast_sub hin.le, Nat.cast_sub (Nat.succ_le_of_lt hin)]
  ring

/-- First coefficient recurrence: $a_1 = -a_0$. -/
theorem coeff_one_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) :
    PowerSeries.coeff 1 F = -PowerSeries.coeff 0 F := by
  simpa using coeff_recurrence_of_solvesFormalKappaDecayODE hF 0

/-- Second coefficient recurrence: $2a_2 = -a_1$. -/
theorem coeff_two_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) :
    2 * PowerSeries.coeff 2 F = -PowerSeries.coeff 1 F := by
  have h := coeff_recurrence_of_solvesFormalKappaDecayODE hF 1
  simp at h
  linarith

/-- Third coefficient recurrence: $3a_3 + \frac{\kappa^2}{2}a_1 = -a_2$. -/
theorem coeff_three_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) :
    3 * PowerSeries.coeff 3 F + κ ^ 2 / 2 * PowerSeries.coeff 1 F =
      -PowerSeries.coeff 2 F := by
  have h := coeff_recurrence_of_solvesFormalKappaDecayODE hF 2
  simp [Finset.sum_range_succ] at h
  linarith

/-- Fourth coefficient recurrence: $4a_4 + \kappa^2 a_2 = -a_3$. -/
theorem coeff_four_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) :
    4 * PowerSeries.coeff 4 F + κ ^ 2 * PowerSeries.coeff 2 F = -PowerSeries.coeff 3 F := by
  have h := coeff_recurrence_of_solvesFormalKappaDecayODE hF 3
  simp [Finset.sum_range_succ] at h
  linarith

/-- Fifth coefficient recurrence: $5a_5 + \frac{3\kappa^2}{2}a_3 - \frac{\kappa^4}{8}a_1 =
-a_4$. -/
theorem coeff_five_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) :
    5 * PowerSeries.coeff 5 F + 3 * κ ^ 2 / 2 * PowerSeries.coeff 3 F -
        κ ^ 4 / 8 * PowerSeries.coeff 1 F =
      -PowerSeries.coeff 4 F := by
  have h := coeff_recurrence_of_solvesFormalKappaDecayODE hF 4
  simp [Finset.sum_range_succ] at h
  linarith

/-- Uniqueness for `SolvesFormalKappaDecayODE`: two formal solutions with the same constant
coefficient are equal. -/
theorem eq_of_solvesFormalKappaDecayODE {κ : ℝ} {F G : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) (hG : SolvesFormalKappaDecayODE κ G)
    (hc : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G) : F = G := by
  have hle : ∀ n : ℕ, ∀ k ≤ n, PowerSeries.coeff k F = PowerSeries.coeff k G := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hkn | rfl
      · exact ih k (Nat.lt_succ_iff.mp hkn)
      · have hrecF := coeff_recurrence_of_solvesFormalKappaDecayODE hF n
        have hrecG := coeff_recurrence_of_solvesFormalKappaDecayODE hG n
        have hsum : ∑ i ∈ Finset.range n,
            PowerSeries.coeff (i + 1) (kappaSqrtSeries κ) *
              ((n - i : ℕ) : ℝ) * PowerSeries.coeff (n - i) F =
            ∑ i ∈ Finset.range n,
              PowerSeries.coeff (i + 1) (kappaSqrtSeries κ) *
                ((n - i : ℕ) : ℝ) * PowerSeries.coeff (n - i) G := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ih (n - i) (Nat.sub_le n i)]
        have hrhs : -PowerSeries.coeff n F = -PowerSeries.coeff n G := by
          rw [ih n le_rfl]
        have hmul : ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) F =
            ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) G := by
          linarith
        exact mul_left_cancel₀ (by positivity) hmul
  ext n
  exact hle n n le_rfl

private noncomputable def maclaurin (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (Nat.factorial n : ℝ)

private lemma coeff_maclaurin (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (maclaurin f) = iteratedDeriv n f 0 / (Nat.factorial n : ℝ) :=
  PowerSeries.coeff_mk n _

private lemma constantCoeff_maclaurin (f : ℝ → ℝ) :
    PowerSeries.constantCoeff (maclaurin f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maclaurin, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

private lemma maclaurin_neg (f : ℝ → ℝ) : maclaurin (fun t ↦ -f t) = -maclaurin f := by
  ext n
  rw [coeff_maclaurin, map_neg, coeff_maclaurin, iteratedDeriv_fun_neg, neg_div]

private lemma maclaurin_mul {f g : ℝ → ℝ}
    (hf : ∀ n : ℕ, ContDiffAt ℝ n f 0) (hg : ∀ n : ℕ, ContDiffAt ℝ n g 0) :
    maclaurin (fun t ↦ f t * g t) = maclaurin f * maclaurin g := by
  ext n
  rw [coeff_maclaurin, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (maclaurin f) * PowerSeries.coeff j (maclaurin g)),
    iteratedDeriv_fun_mul (hf n) (hg n), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch := Nat.choose_mul_factorial_mul_factorial hin
  have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfni : (Nat.factorial (n - i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchR : (n.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast hch
  rw [coeff_maclaurin, coeff_maclaurin]
  field_simp [hfi, hfni, hfn]
  rw [mul_assoc (n.choose i : ℝ), ← hchR]
  ring

private lemma derivative_maclaurin (f : ℝ → ℝ) :
    PowerSeries.derivative (maclaurin f) = maclaurin (deriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_maclaurin, coeff_maclaurin, ← iteratedDeriv_succ']
  have hfac : (Nat.factorial (n + 1) : ℝ) = (Nat.factorial n : ℝ) * ((n : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac]
  field_simp [hn1, hfn]

private lemma maclaurin_one_add_sq_mul (κ : ℝ) :
    maclaurin (fun t : ℝ ↦ 1 + κ ^ 2 * t ^ 2) =
      1 + PowerSeries.C (κ ^ 2) * PowerSeries.X ^ 2 := by
  ext n
  rw [coeff_maclaurin, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  have hid : iteratedDeriv n (fun t : ℝ ↦ 1 + κ ^ 2 * t ^ 2) 0 =
      iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) 0 +
        κ ^ 2 * iteratedDeriv n (fun t : ℝ ↦ t ^ 2) 0 := by
    rw [iteratedDeriv_fun_add contDiffAt_const (by fun_prop),
      iteratedDeriv_const_mul (κ ^ 2) (by fun_prop)]
  rw [hid, iteratedDeriv_fun_pow_zero]
  rcases n with _ | _ | _ | n
  · simp
  · simp [iteratedDeriv_const]
  · simp [Nat.factorial, iteratedDeriv_const]
  · simp [iteratedDeriv_const]

private lemma eq_of_sq_eq_of_constantCoeff_eq_one {A B : PowerSeries ℝ}
    (hsq : A ^ 2 = B ^ 2)
    (hA : PowerSeries.constantCoeff A = 1) (hB : PowerSeries.constantCoeff B = 1) :
    A = B := by
  have hmul : (A - B) * (A + B) = 0 := by
    calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hle : ∀ n : ℕ, ∀ k ≤ n, PowerSeries.coeff k (A - B) = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hA, hB, sub_self]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hkn | rfl
      · exact ih k (Nat.lt_succ_iff.mp hkn)
      · have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
        rw [map_zero, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (A - B) * PowerSeries.coeff j (A + B)),
          Finset.sum_range_succ] at hc
        have hzero : ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i (A - B) * PowerSeries.coeff (n + 1 - i) (A + B) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_mul]
        rw [hzero, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          map_add, hA, hB] at hc
        linarith
  ext n
  have := hle n n le_rfl
  rwa [map_sub, sub_eq_zero] at this

/-- Coefficient-wise agreement between the Maclaurin series of $\sqrt{1 + \kappa^2 t^2}$ and
`kappaSqrtSeries κ`. -/
theorem coeff_sqrt_eq_coeff_kappaSqrtSeries (κ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ √(1 + κ ^ 2 * t ^ 2)) 0 / (Nat.factorial n : ℝ) =
      PowerSeries.coeff n (kappaSqrtSeries κ) := by
  let g : ℝ → ℝ := fun t ↦ √(1 + κ ^ 2 * t ^ 2)
  have hg_cd : ∀ m : ℕ, ContDiffAt ℝ m g 0 := fun m ↦ by
    have hc : ContDiff ℝ m g := ContDiff.sqrt
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun t ↦ by positivity
    exact hc.contDiffAt
  have hsq : maclaurin g ^ 2 = kappaSqrtSeries κ ^ 2 := by
    rw [sq, ← maclaurin_mul hg_cd hg_cd, kappaSqrtSeries_sq, ← maclaurin_one_add_sq_mul κ]
    congr 1
    ext t
    exact Real.mul_self_sqrt (by positivity)
  have heq : maclaurin g = kappaSqrtSeries κ :=
    eq_of_sq_eq_of_constantCoeff_eq_one hsq
      (by rw [constantCoeff_maclaurin]; simp [g]) (constantCoeff_kappaSqrtSeries κ)
  rw [← coeff_maclaurin g n, heq]

/-- The Maclaurin power series of $t \mapsto \exp_\kappa(-t)$ around $t = 0$. -/
noncomputable def kappaDecaySeries (κ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n (fun t : ℝ ↦ Real.kExp κ (-t)) 0 / (Nat.factorial n : ℝ)

/-- Unfolding of `kappaDecaySeries`. -/
lemma kappaDecaySeries_def (κ : ℝ) :
    kappaDecaySeries κ =
      PowerSeries.mk fun n ↦
        iteratedDeriv n (fun t : ℝ ↦ Real.kExp κ (-t)) 0 / (Nat.factorial n : ℝ) := by
  rfl

/-- Coefficient formula for `kappaDecaySeries κ`. -/
@[simp]
theorem coeff_kappaDecaySeries (κ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (kappaDecaySeries κ) =
      iteratedDeriv n (fun t : ℝ ↦ Real.kExp κ (-t)) 0 / (Nat.factorial n : ℝ) := by
  rw [kappaDecaySeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `kappaDecaySeries κ` equals $1$. -/
@[simp]
theorem constantCoeff_kappaDecaySeries (κ : ℝ) :
    PowerSeries.constantCoeff (kappaDecaySeries κ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kappaDecaySeries,
    iteratedDeriv_zero, neg_zero, Real.kExp_zero, Nat.factorial_zero, Nat.cast_one, div_one]

/-- The Maclaurin series `kappaDecaySeries κ` solves the formal $\kappa$-decay power series
ODE. -/
theorem solvesFormalKappaDecayODE_kappaDecaySeries (κ : ℝ) :
    SolvesFormalKappaDecayODE κ (kappaDecaySeries κ) := by
  rw [solvesFormalKappaDecayODE_iff]
  let f : ℝ → ℝ := fun t ↦ Real.kExp κ (-t)
  let g : ℝ → ℝ := fun t ↦ √(1 + κ ^ 2 * t ^ 2)
  have hf_cd : ∀ m : ℕ, ContDiffAt ℝ m f 0 := fun m ↦
    ((Real.contDiff_kExp κ).comp contDiff_neg).contDiffAt
  have hderiv_eq : deriv f = fun t ↦ -(f t) / g t := by
    ext t
    exact (Real.hasDerivAt_kExp_neg κ t).deriv
  have hdf_cd : ∀ m : ℕ, ContDiffAt ℝ m (deriv f) 0 := fun m ↦ by
    have hcd : ContDiff ℝ m f := (Real.contDiff_kExp κ).comp contDiff_neg
    have hg_cd : ContDiff ℝ m g := ContDiff.sqrt
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun t ↦ by positivity
    rw [hderiv_eq]
    exact (hcd.neg.div hg_cd fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').contDiffAt
  have hg_cd : ∀ m : ℕ, ContDiffAt ℝ m g 0 := fun m ↦ by
    have hg : ContDiff ℝ m g := ContDiff.sqrt
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun t ↦ by positivity
    exact hg.contDiffAt
  have hg_eq : maclaurin g = kappaSqrtSeries κ := by
    ext n
    rw [coeff_maclaurin, coeff_sqrt_eq_coeff_kappaSqrtSeries]
  have hf_eq : maclaurin f = kappaDecaySeries κ := by
    rw [kappaDecaySeries_def]
    rfl
  have hprod : (fun t : ℝ ↦ g t * deriv f t) = fun t ↦ -f t := by
    ext t
    rw [hderiv_eq]
    have hne : g t ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  rw [← hg_eq, ← hf_eq, derivative_maclaurin, ← maclaurin_mul hg_cd hdf_cd, hprod, maclaurin_neg]

/-- Any formal solution of `SolvesFormalKappaDecayODE κ F` with constant term $1$ equals
`kappaDecaySeries κ`. -/
theorem kappaDecaySeries_eq_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) (hc : PowerSeries.constantCoeff F = 1) :
    F = kappaDecaySeries κ :=
  eq_of_solvesFormalKappaDecayODE hF (solvesFormalKappaDecayODE_kappaDecaySeries κ)
    (hc.trans (constantCoeff_kappaDecaySeries κ).symm)

/-- Degree-$0$ coefficient of `kappaDecaySeries κ`: $a_0 = 1$. -/
theorem coeff_zero_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 0 (kappaDecaySeries κ) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kappaDecaySeries]

/-- Degree-$1$ coefficient of `kappaDecaySeries κ`: $a_1 = -1$. -/
theorem coeff_one_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 1 (kappaDecaySeries κ) = -1 := by
  have h := coeff_one_of_solvesFormalKappaDecayODE (solvesFormalKappaDecayODE_kappaDecaySeries κ)
  rw [coeff_zero_kappaDecaySeries] at h
  exact h

/-- Degree-$2$ coefficient of `kappaDecaySeries κ`: $a_2 = 1 / 2$. -/
theorem coeff_two_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 2 (kappaDecaySeries κ) = 1 / 2 := by
  have h := coeff_two_of_solvesFormalKappaDecayODE (solvesFormalKappaDecayODE_kappaDecaySeries κ)
  rw [coeff_one_kappaDecaySeries] at h
  linarith

/-- Degree-$3$ coefficient of `kappaDecaySeries κ`: $a_3 = (\kappa^2 - 1) / 6$. -/
theorem coeff_three_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 3 (kappaDecaySeries κ) = (κ ^ 2 - 1) / 6 := by
  have h :=
    coeff_three_of_solvesFormalKappaDecayODE (solvesFormalKappaDecayODE_kappaDecaySeries κ)
  rw [coeff_one_kappaDecaySeries, coeff_two_kappaDecaySeries] at h
  linarith

/-- Degree-$4$ coefficient of `kappaDecaySeries κ`: $a_4 = (1 - 4\kappa^2) / 24$. -/
theorem coeff_four_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 4 (kappaDecaySeries κ) = (1 - 4 * κ ^ 2) / 24 := by
  have h := coeff_four_of_solvesFormalKappaDecayODE (solvesFormalKappaDecayODE_kappaDecaySeries κ)
  rw [coeff_two_kappaDecaySeries, coeff_three_kappaDecaySeries] at h
  linarith

/-- Degree-$5$ coefficient of `kappaDecaySeries κ`:
$a_5 = -(1 - \kappa^2)(1 - 9\kappa^2) / 120$. -/
theorem coeff_five_kappaDecaySeries (κ : ℝ) :
    PowerSeries.coeff 5 (kappaDecaySeries κ) = -(1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120 := by
  have h := coeff_five_of_solvesFormalKappaDecayODE (solvesFormalKappaDecayODE_kappaDecaySeries κ)
  rw [coeff_one_kappaDecaySeries, coeff_three_kappaDecaySeries, coeff_four_kappaDecaySeries] at h
  linarith

/-- Agreement between the fifth-degree polynomial truncation of `kappaDecaySeries κ` and
`kExpTaylorPoly5 κ (-x)`. -/
theorem eval_trunc_kappaDecaySeries (κ x : ℝ) :
    (PowerSeries.trunc 6 (kappaDecaySeries κ)).eval x = kExpTaylorPoly5 κ (-x) := by
  change (PowerSeries.trunc 6 (kappaDecaySeries κ)).eval₂ (RingHom.id ℝ) x = _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  rw [coeff_zero_kappaDecaySeries, coeff_one_kappaDecaySeries, coeff_two_kappaDecaySeries,
    coeff_three_kappaDecaySeries, coeff_four_kappaDecaySeries, coeff_five_kappaDecaySeries,
    kExpTaylorPoly5_def]
  field_simp
  ring

/-- Fifth-degree polynomial truncation agreement for any formal solution $F$ of
`SolvesFormalKappaDecayODE κ F` with constant coefficient $1$. -/
theorem eval_trunc_of_solvesFormalKappaDecayODE {κ : ℝ} {F : PowerSeries ℝ}
    (hF : SolvesFormalKappaDecayODE κ F) (hc : PowerSeries.constantCoeff F = 1) (x : ℝ) :
    (PowerSeries.trunc 6 F).eval x = kExpTaylorPoly5 κ (-x) := by
  rw [kappaDecaySeries_eq_of_solvesFormalKappaDecayODE hF hc, eval_trunc_kappaDecaySeries]

/-- Fifth-order little-$o$ agreement between $\exp_\kappa(-x)$ and the fifth-degree polynomial
truncation of `kappaDecaySeries κ`. -/
theorem kExp_neg_sub_eval_trunc_kappaDecaySeries_isLittleO (κ : ℝ) :
    (fun x : ℝ ↦ Real.kExp κ (-x) - (PowerSeries.trunc 6 (kappaDecaySeries κ)).eval x)
      =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hneg5 : (fun x : ℝ ↦ (-x) ^ 5) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ 5) (𝓝 0)).neg_left.congr_left fun x ↦ by ring
  have hcomp := ((kExp_sub_taylor5_isLittleO κ).comp_tendsto hneg).trans_isBigO hneg5
  refine hcomp.congr_left fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [eval_trunc_kappaDecaySeries]

end Papers.arxiv_2409_16372
