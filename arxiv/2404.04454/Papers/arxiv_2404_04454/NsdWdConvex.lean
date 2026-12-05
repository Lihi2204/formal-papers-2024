module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2404_04454.Preliminaries

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Convex Convergence Analysis for Normalized Steepest Descent with Weight Decay

This module formalizes Section 3.1 and Appendices A.1–A.2 of Xie and Li
(`arXiv:2404.04454v1`), analyzing normalized steepest descent with decoupled weight decay
(`NSD-WD`) on smooth convex losses over arbitrary real normed spaces `E` (reserving
`[FiniteDimensional ℝ E]` strictly for existence of constrained minimizers on closed norm balls).

## Main declarations

* `norm_sub_inv_le_of_wd_bounded`, `norm_sub_inv_le_of_wd_bounded_lt`,
  `norm_le_max_norm_zero_inv`, `tendsto_max_norm_sub_inv_zero`: exponential contraction into the
  closed `lam⁻¹`-ball under bounded updates.
* `IsFrankWolfeStep`, `IsFrankWolfeSeq`, `norm_le_inv_of_isNsdWdStep`,
  `isNsdWdStep_iff_isFrankWolfeStep`, `isNsdWdSeq_iff_isFrankWolfeSeq`: Frank–Wolfe updates and
  exact trajectory equivalence with `NSD-WD` inside the `lam⁻¹`-ball.
* `nsdWd_one_step_descent`: one-step quadratic descent inequality for convex `H`-smooth objectives.
* `tendsto_zero_of_step_rec`, `lr_convergence_neg_counterexample`: repaired step-size convergence
  lemma requiring nonnegativity `∀ t, 0 ≤ a t`, together with a
  concrete counterexample when only `0 ≤ a 0` is assumed.
* `tendsto_nsdWd_of_convexOn`: asymptotic convergence `L (x t) → L xStar` for arbitrary
  initialization `x 0`.
* `nsdWd_suboptimality_le_div`, `nsdWd_abs_suboptimality_le_div`, `exists_isMinOn_closedBall`:
  explicit `O(1 / t)` convergence rate for `η t = 2 / (lam * (t + 1))` and finite-dimensional
  existence of constrained minimizers.

## Source correspondence

From `sections/warm_up.tex` and `sections/normalized_sd_wd.tex`:

* `\label{lem:convergence_to_ball}` (`warm_up.tex:12-14`, `normalized_sd_wd.tex:5-21`):
  `norm_sub_inv_le_of_wd_bounded`, `norm_sub_inv_le_of_wd_bounded_lt`,
  `norm_le_max_norm_zero_inv`, `tendsto_max_norm_sub_inv_zero`.
* `\label{alg:frank_wolfe}` and Frank–Wolfe theorem (`warm_up.tex:17-36`): `IsFrankWolfeStep`,
  `IsFrankWolfeSeq`, `norm_le_inv_of_isNsdWdStep`, `isNsdWdStep_iff_isFrankWolfeStep`,
  `isNsdWdSeq_iff_isFrankWolfeSeq`.
* `\label{lem:one_step_nsd}` (`warm_up.tex:39-41`, `normalized_sd_wd.tex:24-51`):
  `nsdWd_one_step_descent`.
* `\label{lem:lr_convergence}` (`normalized_sd_wd.tex:57-90`): `tendsto_zero_of_step_rec`,
  `lr_convergence_neg_counterexample`.
* `\label{thm:any_rate_convergence}` (`warm_up.tex:45-47`, `normalized_sd_wd.tex:53-55`):
  `tendsto_nsdWd_of_convexOn`.
* `\label{thm:1/t_convergence}` (`warm_up.tex:51-53`, `normalized_sd_wd.tex:92-106`):
  `nsdWd_suboptimality_le_div`, `nsdWd_abs_suboptimality_le_div`, `exists_isMinOn_closedBall`.

## Formalization Notes

* `arXiv:2404.04454v1`, `sections/normalized_sd_wd.tex:57-59`:
  the source lemma assumes only `0 ≤ a 0` rather than `0 ≤ a t` for all `t`. Without global
  nonnegativity, `(1 - η t) * a (t - 1) ≤ Real.exp (-η t) * a (t - 1)` fails when `a (t - 1) < 0`
  and `a t` need not converge to `0` (`lr_convergence_neg_counterexample`). The repaired lemma
  `tendsto_zero_of_step_rec` includes `∀ t, 0 ≤ a t`.
* `arXiv:2404.04454v1`, `sections/warm_up.tex:45-47` and `sections/normalized_sd_wd.tex:53-55`:
  for general initialization `‖x 0‖ > lam⁻¹`, the
  suboptimality `L (x t) - L xStar` may be negative while `x t` lies outside the `lam⁻¹`-ball,
  so `lem:lr_convergence` is applied to `max (L (x t) - L xStar) 0` once `lam * η t < 1`, and a
  matching lower bound via radial projection onto `Metric.closedBall 0 lam⁻¹` yields
  `tendsto_nsdWd_of_convexOn`.
-/

namespace Papers.arxiv_2404_04454

public section

noncomputable section

open Set Filter
open scoped Topology

section ScalarRecurrence

private theorem sum_Icc_shift (f : ℕ → ℝ) (T₀ k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, f (T₀ + i)) + (∑ j ∈ Finset.Icc 1 T₀, f j) =
      ∑ j ∈ Finset.Icc 1 (T₀ + k), f j := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      show T₀ + (k + 1) = (T₀ + k) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ T₀ + k + 1)]
    linarith

private theorem sum_Icc_split (f : ℕ → ℝ) {τ t : ℕ} (hτ : 1 ≤ τ) (hτt : τ ≤ t + 1) :
    ∑ i ∈ Finset.Icc 1 t, f i =
      (∑ i ∈ Finset.Icc 1 (τ - 1), f i) + ∑ i ∈ Finset.Icc τ t, f i := by
  have hle : τ - 1 ≤ t := by omega
  clear hτt
  induction t with
  | zero =>
    have hτ1 : τ = 1 := by omega
    subst hτ1
    simp
  | succ t ih =>
    by_cases hlt : τ ≤ t + 1
    · have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1),
        Finset.sum_Icc_succ_top hlt, ih']
      ring
    · have hτeq : τ - 1 = t + 1 := by omega
      have hempty : Finset.Icc τ (t + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hτeq, hempty, Finset.sum_empty, add_zero]

private theorem sum_Icc_cons_sub_succ (f : ℕ → ℝ) {i t : ℕ} (hit : i ≤ t) :
    ∑ j ∈ Finset.Icc i t, f j = f i + ∑ j ∈ Finset.Icc (i + 1) t, f j := by
  induction t with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ t ih =>
    by_cases hlt : i ≤ t
    · have ih' := ih hlt
      rw [Finset.sum_Icc_succ_top (by omega : i ≤ t + 1),
        Finset.sum_Icc_succ_top (by omega : i + 1 ≤ t + 1), ih']
      ring
    · have hieq : i = t + 1 := by omega
      subst hieq
      have hempty : Finset.Icc (t + 1 + 1) (t + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, add_zero]

private theorem sum_Icc_telescope (F : ℕ → ℝ) {τ t : ℕ} (hτt : τ ≤ t + 1) :
    ∑ i ∈ Finset.Icc τ t, (F (i + 1) - F i) = F (t + 1) - F τ := by
  induction t with
  | zero =>
    by_cases hτ0 : τ = 0
    · subst hτ0
      simp
    · have hτ1 : τ = 1 := by omega
      subst hτ1
      simp
  | succ t ih =>
    by_cases hlt : τ ≤ t + 1
    · have ih' := ih hlt
      rw [Finset.sum_Icc_succ_top hlt, ih']
      ring
    · have hτeq : τ = t + 2 := by omega
      subst hτeq
      have hempty : Finset.Icc (t + 2) (t + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, Finset.sum_empty]
      ring

private theorem sum_Icc_le_sum_Icc_of_nonneg {f : ℕ → ℝ} (hf : ∀ j : ℕ, 0 ≤ f j)
    {a b t : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc b t, f j ≤ ∑ j ∈ Finset.Icc a t, f j := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hf j)
  intro j hj
  simp only [Finset.mem_Icc] at hj ⊢
  exact ⟨hab.trans hj.1, hj.2⟩

private theorem step_rec_le_exp_sum {η a : ℕ → ℝ} {C : ℝ}
    (ha_nonneg : ∀ t : ℕ, 0 ≤ a t)
    (hrec : ∀ t : ℕ, 1 ≤ t → a t ≤ (1 - η t) * a (t - 1) + C * η t ^ 2) (t : ℕ) :
    a t ≤ a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i) +
      C * ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hstep := hrec (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hexp1 : 1 - η (t + 1) ≤ Real.exp (-η (t + 1)) := by
      linarith [Real.add_one_le_exp (-η (t + 1))]
    have h1 : (1 - η (t + 1)) * a t ≤ Real.exp (-η (t + 1)) * a t :=
      mul_le_mul_of_nonneg_right hexp1 (ha_nonneg t)
    have h2 : Real.exp (-η (t + 1)) * a t ≤
        Real.exp (-η (t + 1)) *
          (a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i) +
            C * ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) :=
      mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    have hexp_all :
        Real.exp (-η (t + 1)) * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i) =
          Real.exp (-∑ i ∈ Finset.Icc 1 (t + 1), η i) := by
      rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
      ring_nf
    have hsum_shift :
        Real.exp (-η (t + 1)) *
            (∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) +
          η (t + 1) ^ 2 =
          ∑ i ∈ Finset.Icc 1 (t + 1),
            η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) (t + 1), η j) := by
      rw [Finset.mul_sum, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
      have htail :
          η (t + 1) ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (t + 1 + 1) (t + 1), η j) =
            η (t + 1) ^ 2 := by
        simp
      rw [htail]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      have hsub :
          Real.exp (-η (t + 1)) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) =
            Real.exp (-∑ j ∈ Finset.Icc (i + 1) (t + 1), η j) := by
        rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega : i + 1 ≤ t + 1)]
        ring_nf
      calc
        Real.exp (-η (t + 1)) * (η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j))
            = η i ^ 2 *
                (Real.exp (-η (t + 1)) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) := by
              ring
        _ = η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) (t + 1), η j) := by rw [hsub]
    calc
      a (t + 1) ≤ (1 - η (t + 1)) * a t + C * η (t + 1) ^ 2 := hstep
      _ ≤ Real.exp (-η (t + 1)) * a t + C * η (t + 1) ^ 2 := by linarith
      _ ≤ Real.exp (-η (t + 1)) *
            (a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i) +
              C * ∑ i ∈ Finset.Icc 1 t,
                η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) +
            C * η (t + 1) ^ 2 := by linarith
      _ = a 0 * (Real.exp (-η (t + 1)) * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i)) +
            C * (Real.exp (-η (t + 1)) *
                (∑ i ∈ Finset.Icc 1 t,
                  η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) +
              η (t + 1) ^ 2) := by ring
      _ = a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 (t + 1), η i) +
            C * ∑ i ∈ Finset.Icc 1 (t + 1),
              η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) (t + 1), η j) := by
        rw [hexp_all, hsum_shift]

private theorem tendsto_sum_sq_mul_exp_tail {η : ℕ → ℝ}
    (hη_nonneg : ∀ t : ℕ, 0 ≤ η t)
    (hη_tendsto : Filter.Tendsto η Filter.atTop (𝓝 0))
    (hη_sum : Filter.Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun t : ℕ ↦ ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ηStar : ℝ := min 1 (ε / (4 * Real.exp 1))
  have hηStar_pos : 0 < ηStar := by positivity
  have hηStar_le_one : ηStar ≤ 1 := min_le_left _ _
  have hηStar_mul : ηStar * Real.exp ηStar ≤ ε / 4 := by
    have h1 : ηStar ≤ ε / (4 * Real.exp 1) := min_le_right _ _
    have h2 : Real.exp ηStar ≤ Real.exp 1 := Real.exp_le_exp.mpr hηStar_le_one
    calc
      ηStar * Real.exp ηStar ≤ (ε / (4 * Real.exp 1)) * Real.exp 1 :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = ε / 4 := by
        have hexp0 : Real.exp (1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [hexp0]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hη_tendsto ηStar hηStar_pos
  let τ : ℕ := max N 1
  have hτ1 : 1 ≤ τ := le_max_right N 1
  have hτ_bound : ∀ i : ℕ, τ ≤ i → η i ≤ ηStar := by
    intro i hi
    have hiN : N ≤ i := (le_max_left N 1).trans hi
    have hdist := hN i hiN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nonneg i)] at hdist
    exact hdist.le
  let S₀ : ℝ := ∑ i ∈ Finset.Icc 1 (τ - 1), η i ^ 2
  have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (η i)
  have htail_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ S₀ * Real.exp (-∑ j ∈ Finset.Icc τ t, η j))
        Filter.atTop (𝓝 0) := by
    have hsum_tail :
        Filter.Tendsto (fun t : ℕ ↦ ∑ j ∈ Finset.Icc τ t, η j) Filter.atTop Filter.atTop := by
      have heq : ∀ᶠ t : ℕ in Filter.atTop,
          ∑ j ∈ Finset.Icc τ t, η j =
            (∑ j ∈ Finset.Icc 1 t, η j) - ∑ j ∈ Finset.Icc 1 (τ - 1), η j := by
        rw [Filter.eventually_atTop]
        refine ⟨τ - 1, fun t ht ↦ ?_⟩
        have hsp := sum_Icc_split η hτ1 (by omega : τ ≤ t + 1)
        linarith
      have hsub : Filter.Tendsto
          (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, η j) - ∑ j ∈ Finset.Icc 1 (τ - 1), η j)
          Filter.atTop Filter.atTop :=
        hη_sum.atTop_add tendsto_const_nhds
      exact hsub.congr' (heq.mono fun t ht ↦ ht.symm)
    have hexp_tail :
        Filter.Tendsto (fun t : ℕ ↦ Real.exp (-∑ j ∈ Finset.Icc τ t, η j))
          Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum_tail)
    simpa using tendsto_const_nhds.mul hexp_tail
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / 2) (by positivity)
  refine ⟨max T₀ τ, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (le_max_left T₀ τ).trans ht
  have htτ : τ ≤ t := (le_max_right T₀ τ).trans ht
  have hsplit := sum_Icc_split
    (fun i ↦ η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) hτ1 (by omega : τ ≤ t + 1)
  have hpart1 :
      ∑ i ∈ Finset.Icc 1 (τ - 1), η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) ≤
        S₀ * Real.exp (-∑ j ∈ Finset.Icc τ t, η j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hle_sum : ∑ j ∈ Finset.Icc τ t, η j ≤ ∑ j ∈ Finset.Icc (i + 1) t, η j :=
      sum_Icc_le_sum_Icc_of_nonneg hη_nonneg (by omega : i + 1 ≤ τ)
    have hle_exp :
        Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) ≤ Real.exp (-∑ j ∈ Finset.Icc τ t, η j) :=
      Real.exp_le_exp.mpr (neg_le_neg hle_sum)
    exact mul_le_mul_of_nonneg_left hle_exp (sq_nonneg (η i))
  have htail_lt : S₀ * Real.exp (-∑ j ∈ Finset.Icc τ t, η j) < ε / 2 := by
    have hdist := hT₀ t htT₀
    have hnn : 0 ≤ S₀ * Real.exp (-∑ j ∈ Finset.Icc τ t, η j) :=
      mul_nonneg hS₀_nonneg (Real.exp_pos _).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist
  let F : ℕ → ℝ := fun k ↦ Real.exp (-∑ j ∈ Finset.Icc k t, η j)
  have hpart2 :
      ∑ i ∈ Finset.Icc τ t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) ≤
        ηStar * Real.exp ηStar := by
    have hterm : ∀ i ∈ Finset.Icc τ t,
        η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) ≤
          (ηStar * Real.exp ηStar) * (F (i + 1) - F i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hiη_nonneg : 0 ≤ η i := hη_nonneg i
      have hiη_le : η i ≤ ηStar := hτ_bound i hi.1
      have hsq_le : η i ^ 2 ≤ ηStar * η i := by nlinarith
      have hη_exp : η i ≤ Real.exp ηStar * (1 - Real.exp (-η i)) := by
        have hexp_pos : η i ≤ Real.exp (η i) - 1 := by linarith [Real.add_one_le_exp (η i)]
        have hexp_eq : Real.exp (η i) - 1 = Real.exp (η i) * (1 - Real.exp (-η i)) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h1m_nonneg : 0 ≤ 1 - Real.exp (-η i) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hiη_nonneg)]
        have hexp_le : Real.exp (η i) ≤ Real.exp ηStar := Real.exp_le_exp.mpr hiη_le
        calc
          η i ≤ Real.exp (η i) - 1 := hexp_pos
          _ = Real.exp (η i) * (1 - Real.exp (-η i)) := hexp_eq
          _ ≤ Real.exp ηStar * (1 - Real.exp (-η i)) :=
            mul_le_mul_of_nonneg_right hexp_le h1m_nonneg
      have hF_diff :
          F (i + 1) - F i =
            (1 - Real.exp (-η i)) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) := by
        have hcons := sum_Icc_cons_sub_succ η hi.2
        have hFi :
            F i = Real.exp (-η i) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) := by
          simp only [F, hcons, neg_add, Real.exp_add]
        rw [hFi]
        simp only [F]
        ring
      calc
        η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)
            ≤ (ηStar * η i) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) :=
              mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
        _ ≤ (ηStar * (Real.exp ηStar * (1 - Real.exp (-η i)))) *
              Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hη_exp hηStar_pos.le
        _ = (ηStar * Real.exp ηStar) *
              ((1 - Real.exp (-η i)) * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)) := by ring
        _ = (ηStar * Real.exp ηStar) * (F (i + 1) - F i) := by rw [← hF_diff]
    calc
      ∑ i ∈ Finset.Icc τ t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j)
          ≤ ∑ i ∈ Finset.Icc τ t, (ηStar * Real.exp ηStar) * (F (i + 1) - F i) :=
            Finset.sum_le_sum hterm
      _ = (ηStar * Real.exp ηStar) * ∑ i ∈ Finset.Icc τ t, (F (i + 1) - F i) := by
          rw [← Finset.mul_sum]
      _ = (ηStar * Real.exp ηStar) * (F (t + 1) - F τ) := by
          rw [sum_Icc_telescope F (by omega : τ ≤ t + 1)]
      _ ≤ (ηStar * Real.exp ηStar) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hFt1 : F (t + 1) = 1 := by simp [F]
          have hFτ_pos : 0 ≤ F τ := (Real.exp_pos _).le
          linarith
      _ = ηStar * Real.exp ηStar := mul_one _
  have hsum_nonneg :
      0 ≤ ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg (η i)) (Real.exp_pos _).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg]
  linarith

/-- Repaired step-size convergence lemma: any nonnegative scalar
sequence satisfying `a t ≤ (1 - η t) * a (t - 1) + C * η t ^ 2` with `η t ≥ 0`, `η t → 0`, and
`∑ η = ∞` converges to `0`. -/
theorem tendsto_zero_of_step_rec {η a : ℕ → ℝ} {C : ℝ}
    (hη_nonneg : ∀ t : ℕ, 0 ≤ η t)
    (hη_tendsto : Filter.Tendsto η Filter.atTop (𝓝 0))
    (hη_sum : Filter.Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t)
      Filter.atTop Filter.atTop)
    (hC : 0 < C)
    (ha_nonneg : ∀ t : ℕ, 0 ≤ a t)
    (hrec : ∀ t : ℕ, 1 ≤ t → a t ≤ (1 - η t) * a (t - 1) + C * η t ^ 2) :
    Filter.Tendsto a Filter.atTop (𝓝 0) := by
  have hfirst :
      Filter.Tendsto (fun t : ℕ ↦ a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i))
        Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun t : ℕ ↦ Real.exp (-∑ i ∈ Finset.Icc 1 t, η i))
        Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hη_sum)
    simpa using tendsto_const_nhds.mul hexp
  have hsecond := tendsto_sum_sq_mul_exp_tail hη_nonneg hη_tendsto hη_sum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hfirst (ε / 2) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hsecond (ε / (2 * C)) (by positivity)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have h1 : a 0 * Real.exp (-∑ i ∈ Finset.Icc 1 t, η i) < ε / 2 := by
    have hd := hT₁ t ((le_max_left T₁ T₂).trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have h2 :
      ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) <
        ε / (2 * C) := by
    have hd := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hC_mul :
      C * ∑ i ∈ Finset.Icc 1 t, η i ^ 2 * Real.exp (-∑ j ∈ Finset.Icc (i + 1) t, η j) <
        ε / 2 := by
    have hm := mul_lt_mul_of_pos_left h2 hC
    have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    linarith
  have hbound := step_rec_le_exp_sum ha_nonneg hrec t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg t)]
  linarith

/-- Counterexample showing that the literal hypotheses of `\label{lem:lr_convergence}` (assuming
only `0 ≤ a 0` instead of `∀ t, 0 ≤ a t`) do not imply `a t → 0`: take `η t = 1 / (t + 1)`,
`C = 1`, `a 0 = 0`, and `a (t + 1) = -1`. -/
theorem lr_convergence_neg_counterexample :
    ∃ (η a : ℕ → ℝ) (C : ℝ),
      (∀ t : ℕ, 0 ≤ η t) ∧
      Filter.Tendsto η Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) Filter.atTop Filter.atTop ∧
      0 < C ∧
      0 ≤ a 0 ∧
      (∀ t : ℕ, 1 ≤ t → a t ≤ (1 - η t) * a (t - 1) + C * η t ^ 2) ∧
      ¬ Filter.Tendsto a Filter.atTop (𝓝 0) := by
  let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
  let a : ℕ → ℝ := fun t ↦ if t = 0 then 0 else -1
  refine ⟨η, a, 1, ?_, ?_, ?_, zero_lt_one, ?_, ?_, ?_⟩
  · intro t
    positivity
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hsum_eq : ∀ T : ℕ,
        ∑ t ∈ Finset.Icc 1 T, η t =
          (∑ k ∈ Finset.range (T + 1), (1 / ((k : ℝ) + 1))) - 1 := by
      intro T
      induction T with
      | zero => simp [η]
      | succ T ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1),
          Finset.sum_range_succ _ (T + 1), ih]
        simp only [η]
        ring
    have hshift : Filter.Tendsto
        (fun T : ℕ ↦ (∑ k ∈ Finset.range (T + 1), (1 / ((k : ℝ) + 1))) - 1)
        Filter.atTop Filter.atTop := by
      have hcomp :=
        Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      exact hcomp.atTop_add tendsto_const_nhds
    exact hshift.congr (fun T ↦ (hsum_eq T).symm)
  · simp [a]
  · intro t ht
    cases t with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        simp only [a, η]
        norm_num
      | succ m =>
        have ha1 : a (m + 1 + 1) = -1 := by simp [a]
        have ha0 : a (m + 1 + 1 - 1) = -1 := by simp [a]
        rw [ha1, ha0]
        have hnonneg : 0 ≤ η (m + 1 + 1) := by positivity
        nlinarith [sq_nonneg (η (m + 1 + 1))]
  · intro hlim
    have hshift : Filter.Tendsto (fun t : ℕ ↦ a (t + 1)) Filter.atTop (𝓝 0) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) Filter.atTop (𝓝 0) :=
      hshift.congr (fun t ↦ by simp [a])
    have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    norm_num at heq

end ScalarRecurrence

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Ball contraction under bounded updates -/

private theorem norm_sub_inv_le_prod_of_wd_bounded {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E} {η : ℕ → ℝ} {t : ℕ}
    (hstep : ∀ i ∈ Finset.Icc 1 t,
      0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i) :
    ‖x t‖ - lam⁻¹ ≤ (∏ i ∈ Finset.Icc 1 t, (1 - lam * η i)) * (‖x 0‖ - lam⁻¹) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hsub : ∀ i ∈ Finset.Icc 1 t,
        0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
          x i = (1 - lam * η i) • x (i - 1) - η i • Δ i := by
      intro i hi
      apply hstep i
      simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨hi.1, hi.2.trans (Nat.le_succ t)⟩
    have ih' := ih hsub
    have hcur := hstep (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases hcur with ⟨hη, hlamη, hΔ, hrec⟩
    simp only [Nat.add_sub_cancel] at hrec
    have h1m_nonneg : 0 ≤ 1 - lam * η (t + 1) := sub_nonneg.mpr hlamη
    have htri :
        ‖x (t + 1)‖ ≤ (1 - lam * η (t + 1)) * ‖x t‖ + η (t + 1) := by
      calc
        ‖x (t + 1)‖ = ‖(1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1)‖ := by rw [hrec]
        _ ≤ ‖(1 - lam * η (t + 1)) • x t‖ + ‖η (t + 1) • Δ (t + 1)‖ := norm_sub_le _ _
        _ = (1 - lam * η (t + 1)) * ‖x t‖ + η (t + 1) * ‖Δ (t + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m_nonneg, Real.norm_of_nonneg hη]
        _ ≤ (1 - lam * η (t + 1)) * ‖x t‖ + η (t + 1) * 1 := by
          gcongr
        _ = (1 - lam * η (t + 1)) * ‖x t‖ + η (t + 1) := by ring
    have hstep_ineq :
        ‖x (t + 1)‖ - lam⁻¹ ≤ (1 - lam * η (t + 1)) * (‖x t‖ - lam⁻¹) := by
      have hid : (1 - lam * η (t + 1)) * (‖x t‖ - lam⁻¹) =
          (1 - lam * η (t + 1)) * ‖x t‖ + η (t + 1) - lam⁻¹ := by
        have hlam0 : lam ≠ 0 := hlam.ne'
        field_simp [hlam0]
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih' h1m_nonneg
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1)]
    calc
      ‖x (t + 1)‖ - lam⁻¹ ≤ (1 - lam * η (t + 1)) * (‖x t‖ - lam⁻¹) := hstep_ineq
      _ ≤ (1 - lam * η (t + 1)) *
            ((∏ i ∈ Finset.Icc 1 t, (1 - lam * η i)) * (‖x 0‖ - lam⁻¹)) := hmul
      _ = ((∏ i ∈ Finset.Icc 1 t, (1 - lam * η i)) * (1 - lam * η (t + 1))) *
            (‖x 0‖ - lam⁻¹) := by ring

/-- Ball-convergence bound for any bounded-update trajectory
satisfying `0 ≤ η i`, `lam * η i ≤ 1`, and `‖Δ i‖ ≤ 1`. -/
theorem norm_sub_inv_le_of_wd_bounded {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E} {η : ℕ → ℝ} {t : ℕ}
    (hstep : ∀ i ∈ Finset.Icc 1 t,
      0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i) :
    ‖x t‖ - lam⁻¹ ≤
      max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) * (‖x 0‖ - lam⁻¹)) 0 := by
  have hprod := norm_sub_inv_le_prod_of_wd_bounded hlam hstep
  have hnonneg : ∀ i ∈ Finset.Icc 1 t, 0 ≤ 1 - lam * η i := by
    intro i hi
    exact sub_nonneg.mpr (hstep i hi).2.1
  by_cases hx0 : ‖x 0‖ ≤ lam⁻¹
  · have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc 1 t, (1 - lam * η i) :=
      Finset.prod_nonneg hnonneg
    have hle0 : (∏ i ∈ Finset.Icc 1 t, (1 - lam * η i)) * (‖x 0‖ - lam⁻¹) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hprod_nonneg (sub_nonpos.mpr hx0)
    exact (hprod.trans hle0).trans (le_max_right _ 0)
  · push Not at hx0
    have hpos : 0 < ‖x 0‖ - lam⁻¹ := sub_pos.mpr hx0
    have hprod_le :
        ∏ i ∈ Finset.Icc 1 t, (1 - lam * η i) ≤ Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) := by
      calc
        ∏ i ∈ Finset.Icc 1 t, (1 - lam * η i)
            ≤ ∏ i ∈ Finset.Icc 1 t, Real.exp (-lam * η i) := by
              refine Finset.prod_le_prod₀ hnonneg fun i _ ↦ ?_
              linarith [Real.add_one_le_exp (-lam * η i)]
        _ = Real.exp (∑ i ∈ Finset.Icc 1 t, (-lam * η i)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) := by
          rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_right hprod_le hpos.le
    exact (hprod.trans hmul).trans (le_max_left _ 0)

/-- Strict step-size specialization (`lam * η i < 1`) of `norm_sub_inv_le_of_wd_bounded`,
matching `\label{lem:convergence_to_ball}` verbatim. -/
theorem norm_sub_inv_le_of_wd_bounded_lt {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E} {η : ℕ → ℝ} {t : ℕ}
    (hstep : ∀ i ∈ Finset.Icc 1 t,
      0 ≤ η i ∧ lam * η i < 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i) :
    ‖x t‖ - lam⁻¹ ≤
      max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) * (‖x 0‖ - lam⁻¹)) 0 :=
  norm_sub_inv_le_of_wd_bounded hlam fun i hi ↦
    let ⟨h1, h2, h3, h4⟩ := hstep i hi
    ⟨h1, h2.le, h3, h4⟩

/-- Uniform norm bound `‖x t‖ ≤ max ‖x 0‖ lam⁻¹` under bounded updates with `0 ≤ η i` and
`lam * η i ≤ 1`. -/
theorem norm_le_max_norm_zero_inv {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E} {η : ℕ → ℝ} {t : ℕ}
    (hstep : ∀ i ∈ Finset.Icc 1 t,
      0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i) :
    ‖x t‖ ≤ max ‖x 0‖ lam⁻¹ := by
  have hbound := norm_sub_inv_le_of_wd_bounded hlam hstep
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 t, η i :=
    Finset.sum_nonneg fun i hi ↦ (hstep i hi).1
  have hexp_le_one : Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp_pos : 0 ≤ Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) := (Real.exp_pos _).le
  by_cases hx0 : ‖x 0‖ ≤ lam⁻¹
  · have hmax : max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) * (‖x 0‖ - lam⁻¹)) 0 = 0 :=
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hexp_pos (sub_nonpos.mpr hx0))
    rw [hmax] at hbound
    exact le_trans (by linarith) (le_max_right ‖x 0‖ lam⁻¹)
  · push Not at hx0
    have hmul :
        Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) * (‖x 0‖ - lam⁻¹) ≤ ‖x 0‖ - lam⁻¹ := by
      nlinarith
    have hmax : max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 t, η i) * (‖x 0‖ - lam⁻¹)) 0 ≤
        ‖x 0‖ - lam⁻¹ := max_le hmul (by linarith)
    have hxt : ‖x t‖ ≤ ‖x 0‖ := by linarith
    exact hxt.trans (le_max_left ‖x 0‖ lam⁻¹)

/-- Asymptotic ball convergence: if `∑ η = ∞` and the bounded-update assumptions hold eventually
from `T₀`, then `max (‖x t‖ - lam⁻¹) 0 → 0`. -/
theorem tendsto_max_norm_sub_inv_zero {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E} {η : ℕ → ℝ}
    (hsum : Filter.Tendsto (fun T : ℕ ↦ ∑ i ∈ Finset.Icc 1 T, η i)
      Filter.atTop Filter.atTop)
    {T₀ : ℕ}
    (hstep : ∀ i : ℕ, T₀ < i →
      0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i) :
    Filter.Tendsto (fun t : ℕ ↦ max (‖x t‖ - lam⁻¹) 0) Filter.atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat T₀]
  have hshift_bound : ∀ k : ℕ,
      max (‖x (k + T₀)‖ - lam⁻¹) 0 ≤
        max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 k, η (T₀ + i)) * (‖x T₀‖ - lam⁻¹)) 0 := by
    intro k
    have hbound := norm_sub_inv_le_of_wd_bounded hlam
      (x := fun i ↦ x (T₀ + i)) (Δ := fun i ↦ Δ (T₀ + i)) (η := fun i ↦ η (T₀ + i)) (t := k)
      fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        have h := hstep (T₀ + i) (by omega)
        rcases h with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        rw [h4, show T₀ + i - 1 = T₀ + (i - 1) by omega]
    simp only [add_zero, Nat.add_comm T₀ k] at hbound
    exact max_le hbound (le_max_right _ 0)
  have hsum_shift :
      Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, η (T₀ + i))
        Filter.atTop Filter.atTop := by
    have heq : ∀ k : ℕ,
        ∑ i ∈ Finset.Icc 1 k, η (T₀ + i) =
          (∑ j ∈ Finset.Icc 1 (T₀ + k), η j) - ∑ j ∈ Finset.Icc 1 T₀, η j := by
      intro k
      linarith [sum_Icc_shift η T₀ k]
    have hadd_tendsto : Filter.Tendsto (fun k : ℕ ↦ T₀ + k) Filter.atTop Filter.atTop :=
      (Filter.tendsto_add_atTop_nat T₀).congr fun k ↦ Nat.add_comm k T₀
    have hcomp := (hsum.comp hadd_tendsto).atTop_add
      (tendsto_const_nhds (x := -(∑ j ∈ Finset.Icc 1 T₀, η j)))
    exact hcomp.congr fun k ↦ by simp [heq k, sub_eq_add_neg]
  have hexp_tendsto :
      Filter.Tendsto (fun k : ℕ ↦
          max (Real.exp (-lam * ∑ i ∈ Finset.Icc 1 k, η (T₀ + i)) * (‖x T₀‖ - lam⁻¹)) 0)
        Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ -lam * ∑ i ∈ Finset.Icc 1 k, η (T₀ + i))
        Filter.atTop Filter.atBot := by
      have hneg : Filter.Tendsto (fun k : ℕ ↦ -(∑ i ∈ Finset.Icc 1 k, η (T₀ + i)))
          Filter.atTop Filter.atBot := Filter.tendsto_neg_atTop_atBot.comp hsum_shift
      have hmul := Filter.Tendsto.const_mul_atBot hlam hneg
      exact hmul.congr fun k ↦ by ring
    have h2 : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp (-lam * ∑ i ∈ Finset.Icc 1 k, η (T₀ + i)) * (‖x T₀‖ - lam⁻¹))
        Filter.atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).mul tendsto_const_nhds
    simpa using h2.max (tendsto_const_nhds (x := (0 : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tendsto
    (fun k ↦ le_max_right _ 0) hshift_bound

/-! ### Frank–Wolfe updates and equivalence with NSD-WD -/

/-- Single step of the Frank–Wolfe algorithm for `L : E → ℝ` over
constraint set `X : Set E` with step size `γ`: `y` minimizes the linear surrogate
`fderiv ℝ L xPrev` over `X`, and `xNext = (1 - γ) • xPrev + γ • y`. -/
def IsFrankWolfeStep (L : E → ℝ) (X : Set E) (γ : ℝ) (xPrev y xNext : E) : Prop :=
  y ∈ X ∧ (∀ y' ∈ X, fderiv ℝ L xPrev y ≤ fderiv ℝ L xPrev y') ∧ xNext = (1 - γ) • xPrev + γ • y

/-- Defining equivalence for `IsFrankWolfeStep`. -/
theorem isFrankWolfeStep_def (L : E → ℝ) (X : Set E) (γ : ℝ) (xPrev y xNext : E) :
    IsFrankWolfeStep L X γ xPrev y xNext ↔
      y ∈ X ∧ (∀ y' ∈ X, fderiv ℝ L xPrev y ≤ fderiv ℝ L xPrev y') ∧
        xNext = (1 - γ) • xPrev + γ • y :=
  Iff.rfl

/-- Characterization of `IsFrankWolfeStep`. -/
@[simp, grind =]
theorem isFrankWolfeStep_iff {L : E → ℝ} {X : Set E} {γ : ℝ} {xPrev y xNext : E} :
    IsFrankWolfeStep L X γ xPrev y xNext ↔
      y ∈ X ∧ (∀ y' ∈ X, fderiv ℝ L xPrev y ≤ fderiv ℝ L xPrev y') ∧
        xNext = (1 - γ) • xPrev + γ • y :=
  Iff.rfl

/-- Feasibility of the linear-minimization oracle point `y` in `IsFrankWolfeStep`. -/
theorem IsFrankWolfeStep.mem {L : E → ℝ} {X : Set E} {γ : ℝ} {xPrev y xNext : E}
    (h : IsFrankWolfeStep L X γ xPrev y xNext) : y ∈ X :=
  (isFrankWolfeStep_iff.mp h).1

/-- Linear optimality of `y` over `X` in `IsFrankWolfeStep`. -/
theorem IsFrankWolfeStep.apply_le {L : E → ℝ} {X : Set E} {γ : ℝ} {xPrev y xNext : E}
    (h : IsFrankWolfeStep L X γ xPrev y xNext) {y' : E} (hy' : y' ∈ X) :
    fderiv ℝ L xPrev y ≤ fderiv ℝ L xPrev y' :=
  (isFrankWolfeStep_iff.mp h).2.1 y' hy'

/-- Convex-combination iterate update in `IsFrankWolfeStep`. -/
theorem IsFrankWolfeStep.eq_add {L : E → ℝ} {X : Set E} {γ : ℝ} {xPrev y xNext : E}
    (h : IsFrankWolfeStep L X γ xPrev y xNext) :
    xNext = (1 - γ) • xPrev + γ • y :=
  (isFrankWolfeStep_iff.mp h).2.2

/-- Trajectory predicate for Frank–Wolfe: every iterate `x t` lies in
`X`, and each transition `(x t, y (t + 1), x (t + 1))` is a Frank–Wolfe step with step size
`γ (t + 1)`. -/
def IsFrankWolfeSeq (L : E → ℝ) (X : Set E) (γ : ℕ → ℝ) (x y : ℕ → E) : Prop :=
  (∀ t : ℕ, x t ∈ X) ∧ ∀ t : ℕ, IsFrankWolfeStep L X (γ (t + 1)) (x t) (y (t + 1)) (x (t + 1))

/-- Defining equivalence for `IsFrankWolfeSeq`. -/
theorem isFrankWolfeSeq_def (L : E → ℝ) (X : Set E) (γ : ℕ → ℝ) (x y : ℕ → E) :
    IsFrankWolfeSeq L X γ x y ↔
      (∀ t : ℕ, x t ∈ X) ∧
        ∀ t : ℕ, IsFrankWolfeStep L X (γ (t + 1)) (x t) (y (t + 1)) (x (t + 1)) :=
  Iff.rfl

/-- Expanded characterization of `IsFrankWolfeSeq`. -/
@[simp, grind =]
theorem isFrankWolfeSeq_iff {L : E → ℝ} {X : Set E} {γ : ℕ → ℝ} {x y : ℕ → E} :
    IsFrankWolfeSeq L X γ x y ↔
      (∀ t : ℕ, x t ∈ X) ∧
        ∀ t : ℕ,
          y (t + 1) ∈ X ∧
            (∀ y' ∈ X, fderiv ℝ L (x t) (y (t + 1)) ≤ fderiv ℝ L (x t) y') ∧
            x (t + 1) = (1 - γ (t + 1)) • x t + γ (t + 1) • y (t + 1) := by
  simp only [isFrankWolfeSeq_def, isFrankWolfeStep_iff]

/-- Feasibility of iterate `x t` extracted from `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.mem {L : E → ℝ} {X : Set E} {γ : ℕ → ℝ} {x y : ℕ → E}
    (h : IsFrankWolfeSeq L X γ x y) (t : ℕ) : x t ∈ X :=
  (isFrankWolfeSeq_def L X γ x y |>.mp h).1 t

/-- Single-step predicate at index `t` extracted from `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.step_succ {L : E → ℝ} {X : Set E} {γ : ℕ → ℝ} {x y : ℕ → E}
    (h : IsFrankWolfeSeq L X γ x y) (t : ℕ) :
    IsFrankWolfeStep L X (γ (t + 1)) (x t) (y (t + 1)) (x (t + 1)) :=
  (isFrankWolfeSeq_def L X γ x y |>.mp h).2 t

/-- Iterate recurrence at step `t` extracted from `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.eq_add_succ {L : E → ℝ} {X : Set E} {γ : ℕ → ℝ} {x y : ℕ → E}
    (h : IsFrankWolfeSeq L X γ x y) (t : ℕ) :
    x (t + 1) = (1 - γ (t + 1)) • x t + γ (t + 1) • y (t + 1) :=
  (h.step_succ t).eq_add

/-- Invariance of the `lam⁻¹`-ball under a single `NSD-WD` step with `0 ≤ η` and `lam * η ≤ 1`. -/
theorem norm_le_inv_of_isNsdWdStep {L : E → ℝ} {lam η : ℝ} (hlam : 0 < lam)
    (hη : 0 ≤ η) (hlamη : lam * η ≤ 1) {xPrev Δ xNext : E}
    (hxPrev : ‖xPrev‖ ≤ lam⁻¹) (hstep : IsNsdWdStep L lam η xPrev Δ xNext) :
    ‖xNext‖ ≤ lam⁻¹ := by
  have h1m_nonneg : 0 ≤ 1 - lam * η := sub_nonneg.mpr hlamη
  have hΔ : ‖Δ‖ ≤ 1 := hstep.norm_le_one
  have heq : xNext = (1 - lam * η) • xPrev - η • Δ := hstep.eq_sub
  calc
    ‖xNext‖ = ‖(1 - lam * η) • xPrev - η • Δ‖ := by rw [heq]
    _ ≤ ‖(1 - lam * η) • xPrev‖ + ‖η • Δ‖ := norm_sub_le _ _
    _ = (1 - lam * η) * ‖xPrev‖ + η * ‖Δ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m_nonneg, Real.norm_of_nonneg hη]
    _ ≤ (1 - lam * η) * lam⁻¹ + η * 1 := by gcongr
    _ = lam⁻¹ := by
      have hlam0 : lam ≠ 0 := hlam.ne'
      field_simp [hlam0]
      ring

/-- Single-step algebraic equivalence between `NSD-WD` and Frank–Wolfe over
`Metric.closedBall 0 lam⁻¹` with step size `lam * η` and oracle point `-lam⁻¹ • Δ`. -/
theorem isNsdWdStep_iff_isFrankWolfeStep {L : E → ℝ} {lam η : ℝ} (hlam : 0 < lam)
    {xPrev Δ xNext : E} :
    IsNsdWdStep L lam η xPrev Δ xNext ↔
      IsFrankWolfeStep L (Metric.closedBall (0 : E) lam⁻¹)
        (lam * η) xPrev (-lam⁻¹ • Δ) xNext := by
  rw [isNsdWdStep_iff, isFrankWolfeStep_iff]
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hnorm_iff : ‖Δ‖ ≤ 1 ↔ (-lam⁻¹ • Δ) ∈ Metric.closedBall (0 : E) lam⁻¹ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
      Real.norm_of_nonneg hinv_pos.le]
    constructor
    · intro h
      calc
        lam⁻¹ * ‖Δ‖ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h hinv_pos.le
        _ = lam⁻¹ := mul_one _
    · intro h
      have h1 : lam⁻¹ * ‖Δ‖ ≤ lam⁻¹ * 1 := by simpa [mul_one] using h
      exact le_of_mul_le_mul_left h1 hinv_pos
  have hopt_iff :
      (∀ Δ' : E, ‖Δ'‖ ≤ 1 → fderiv ℝ L xPrev Δ' ≤ fderiv ℝ L xPrev Δ) ↔
        (∀ y' ∈ Metric.closedBall (0 : E) lam⁻¹,
          fderiv ℝ L xPrev (-lam⁻¹ • Δ) ≤ fderiv ℝ L xPrev y') := by
    constructor
    · intro h y' hy'
      rw [Metric.mem_closedBall, dist_zero_right] at hy'
      have hΔ' : ‖-lam • y'‖ ≤ 1 := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le]
        calc
          lam * ‖y'‖ ≤ lam * lam⁻¹ := mul_le_mul_of_nonneg_left hy' hlam.le
          _ = 1 := mul_inv_cancel₀ hlam.ne'
      have hle := h (-lam • y') hΔ'
      rw [map_smul, smul_eq_mul] at hle
      have hmul : lam⁻¹ * (-lam * fderiv ℝ L xPrev y') ≤ lam⁻¹ * fderiv ℝ L xPrev Δ :=
        mul_le_mul_of_nonneg_left hle hinv_pos.le
      have hcancel : lam⁻¹ * (-lam * fderiv ℝ L xPrev y') = -fderiv ℝ L xPrev y' := by
        field_simp [hlam.ne']
      rw [hcancel] at hmul
      rw [map_smul, smul_eq_mul]
      linarith
    · intro h Δ' hΔ'
      have hy' : (-lam⁻¹ • Δ') ∈ Metric.closedBall (0 : E) lam⁻¹ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
          Real.norm_of_nonneg hinv_pos.le]
        calc
          lam⁻¹ * ‖Δ'‖ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left hΔ' hinv_pos.le
          _ = lam⁻¹ := mul_one _
      have hle := h (-lam⁻¹ • Δ') hy'
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hlam.le
      have hlhs : lam * (-lam⁻¹ * fderiv ℝ L xPrev Δ) = -fderiv ℝ L xPrev Δ := by
        field_simp [hlam.ne']
      have hrhs : lam * (-lam⁻¹ * fderiv ℝ L xPrev Δ') = -fderiv ℝ L xPrev Δ' := by
        field_simp [hlam.ne']
      rw [hlhs, hrhs] at hmul
      linarith
  have heq_iff :
      xNext = (1 - lam * η) • xPrev - η • Δ ↔
        xNext = (1 - lam * η) • xPrev + (lam * η) • (-lam⁻¹ • Δ) := by
    have hsmul : (1 - lam * η) • xPrev + (lam * η) • (-lam⁻¹ • Δ) =
        (1 - lam * η) • xPrev - η • Δ := by
      rw [smul_smul]
      have hcoef : lam * η * -lam⁻¹ = -η := by
        field_simp [hlam.ne']
      rw [hcoef, neg_smul]
      abel
    rw [hsmul]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨hnorm_iff.mp h1, hopt_iff.mp h2, heq_iff.mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨hnorm_iff.mpr h1, hopt_iff.mpr h2⟩, heq_iff.mpr h3⟩

/-- Single-step equivalence combined with closed-ball invariance when `‖xPrev‖ ≤ lam⁻¹`, `0 ≤ η`,
and `lam * η ≤ 1`. -/
theorem isNsdWdStep_iff_isFrankWolfeStep_and_mem_closedBall {L : E → ℝ} {lam η : ℝ}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η ≤ 1) {xPrev Δ xNext : E}
    (hxPrev : ‖xPrev‖ ≤ lam⁻¹) :
    IsNsdWdStep L lam η xPrev Δ xNext ↔
      IsFrankWolfeStep L (Metric.closedBall (0 : E) lam⁻¹) (lam * η) xPrev (-lam⁻¹ • Δ) xNext ∧
        xNext ∈ Metric.closedBall (0 : E) lam⁻¹ := by
  constructor
  · intro hstep
    refine ⟨(isNsdWdStep_iff_isFrankWolfeStep hlam).mp hstep, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_inv_of_isNsdWdStep hlam hη hlamη hxPrev hstep
  · rintro ⟨hfw, _⟩
    exact (isNsdWdStep_iff_isFrankWolfeStep hlam).mpr hfw

/-- Strict step-size specialization (`lam * η < 1`) of
`isNsdWdStep_iff_isFrankWolfeStep_and_mem_closedBall`, matching the theorem in `warm_up.tex`. -/
theorem isNsdWdStep_iff_isFrankWolfeStep_and_mem_closedBall_lt {L : E → ℝ} {lam η : ℝ}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η < 1) {xPrev Δ xNext : E}
    (hxPrev : ‖xPrev‖ ≤ lam⁻¹) :
    IsNsdWdStep L lam η xPrev Δ xNext ↔
      IsFrankWolfeStep L (Metric.closedBall (0 : E) lam⁻¹) (lam * η) xPrev (-lam⁻¹ • Δ) xNext ∧
        xNext ∈ Metric.closedBall (0 : E) lam⁻¹ :=
  isNsdWdStep_iff_isFrankWolfeStep_and_mem_closedBall hlam hη hlamη.le hxPrev

/-- Trajectory equivalence between `NSD-WD` initialized in `closedBall 0 lam⁻¹` and Frank–Wolfe
on `closedBall 0 lam⁻¹` with step sizes `lam * η t` and oracle points `-lam⁻¹ • Δ t`. -/
theorem isNsdWdSeq_iff_isFrankWolfeSeq {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} (hη : ∀ t : ℕ, 0 ≤ η (t + 1)) (hlamη : ∀ t : ℕ, lam * η (t + 1) ≤ 1)
    {x Δ : ℕ → E} (hx0 : ‖x 0‖ ≤ lam⁻¹) :
    IsNsdWdSeq L lam η x Δ ↔
      IsFrankWolfeSeq L (Metric.closedBall (0 : E) lam⁻¹) (fun t ↦ lam * η t) x
        (fun t ↦ -lam⁻¹ • Δ t) := by
  constructor
  · intro hseq
    rw [isFrankWolfeSeq_def]
    refine ⟨?_, fun t ↦ (isNsdWdStep_iff_isFrankWolfeStep hlam).mp (hseq.step_succ t)⟩
    intro t
    rw [Metric.mem_closedBall, dist_zero_right]
    induction t with
    | zero => exact hx0
    | succ t ih =>
      exact norm_le_inv_of_isNsdWdStep hlam (hη t) (hlamη t) ih (hseq.step_succ t)
  · intro hfw t
    exact (isNsdWdStep_iff_isFrankWolfeStep hlam).mpr (hfw.step_succ t)

/-- Strict step-size specialization (`lam * η (t + 1) < 1`) of
`isNsdWdSeq_iff_isFrankWolfeSeq`. -/
theorem isNsdWdSeq_iff_isFrankWolfeSeq_lt {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} (hη : ∀ t : ℕ, 0 ≤ η (t + 1)) (hlamη : ∀ t : ℕ, lam * η (t + 1) < 1)
    {x Δ : ℕ → E} (hx0 : ‖x 0‖ ≤ lam⁻¹) :
    IsNsdWdSeq L lam η x Δ ↔
      IsFrankWolfeSeq L (Metric.closedBall (0 : E) lam⁻¹) (fun t ↦ lam * η t) x
        (fun t ↦ -lam⁻¹ • Δ t) :=
  isNsdWdSeq_iff_isFrankWolfeSeq hlam hη (fun t ↦ (hlamη t).le) hx0

/-- Any `NSD-WD` trajectory starting in `closedBall 0 lam⁻¹` with `0 ≤ η (t + 1)` and
`lam * η (t + 1) ≤ 1` admits Frank–Wolfe oracle iterates `y`. -/
theorem exists_isFrankWolfeSeq_of_isNsdWdSeq {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} (hη : ∀ t : ℕ, 0 ≤ η (t + 1)) (hlamη : ∀ t : ℕ, lam * η (t + 1) ≤ 1)
    {x Δ : ℕ → E} (hx0 : ‖x 0‖ ≤ lam⁻¹) (hseq : IsNsdWdSeq L lam η x Δ) :
    ∃ y : ℕ → E,
      IsFrankWolfeSeq L (Metric.closedBall (0 : E) lam⁻¹) (fun t ↦ lam * η t) x y :=
  ⟨fun t ↦ -lam⁻¹ • Δ t, (isNsdWdSeq_iff_isFrankWolfeSeq hlam hη hlamη hx0).mp hseq⟩

/-- Any Frank–Wolfe trajectory on `closedBall 0 lam⁻¹` with step sizes `lam * η t` arises from
an `NSD-WD` update sequence `Δ`. -/
theorem exists_isNsdWdSeq_of_isFrankWolfeSeq {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} {x y : ℕ → E}
    (hfw : IsFrankWolfeSeq L (Metric.closedBall (0 : E) lam⁻¹) (fun t ↦ lam * η t) x y) :
    ∃ Δ : ℕ → E, IsNsdWdSeq L lam η x Δ := by
  refine ⟨fun t ↦ -lam • y t, fun t ↦ ?_⟩
  have hstep := hfw.step_succ t
  have hy_eq : -lam⁻¹ • (-lam • y (t + 1)) = y (t + 1) := by
    rw [smul_smul]
    have hcoef : -lam⁻¹ * -lam = 1 := by field_simp [hlam.ne']
    rw [hcoef, one_smul]
  rw [← hy_eq] at hstep
  exact (isNsdWdStep_iff_isFrankWolfeStep hlam).mpr hstep

/-! ### One-step descent lemma -/

/-- One-step descent lemma for convex `H`-smooth loss `L`: for any
`xStar` with `‖xStar‖ ≤ lam⁻¹` and any `NSD-WD` step with `η ≥ 0`,
`L xNext - L xStar ≤ (1 - lam * η) * (L xPrev - L xStar) +`
`H / 2 * η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2`. -/
theorem nsdWd_one_step_descent {L : E → ℝ} {lam η H : ℝ}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hH : 0 ≤ H)
    (hconv : ConvexOn ℝ Set.univ L) (hL : HasLipschitzGradWrt H L)
    {xStar xPrev Δ xNext : E} (hxStar : ‖xStar‖ ≤ lam⁻¹)
    (hstep : IsNsdWdStep L lam η xPrev Δ xNext) :
    L xNext - L xStar ≤
      (1 - lam * η) * (L xPrev - L xStar) + H / 2 * η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2 := by
  have hdiff : Differentiable ℝ L := hL.differentiable
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hdiff z).hasFDerivAt.hasFDerivWithinAt)).mp hconv
  have hconv_ineq : L xPrev - L xStar ≤ fderiv ℝ L xPrev (xPrev - xStar) := by
    have h := htan xStar (mem_univ xStar) xPrev (mem_univ xPrev)
    have hneg : xStar - xPrev = -(xPrev - xStar) := by abel
    rw [hneg, map_neg] at h
    linarith
  have hxNext : xNext = (1 - lam * η) • xPrev - η • Δ := hstep.eq_sub
  have hdx : xNext - xPrev = -((lam * η) • xPrev) - η • Δ := by
    rw [hxNext]
    module
  have hlin : fderiv ℝ L xPrev (xNext - xPrev) ≤ -(lam * η) * (L xPrev - L xStar) := by
    have hsplit : fderiv ℝ L xPrev (xNext - xPrev) =
        -η * fderiv ℝ L xPrev Δ - (lam * η) * fderiv ℝ L xPrev (xPrev - xStar) -
          (lam * η) * fderiv ℝ L xPrev xStar := by
      rw [hdx, map_sub, map_sub, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hsub : fderiv ℝ L xPrev (xPrev - xStar) =
          fderiv ℝ L xPrev xPrev - fderiv ℝ L xPrev xStar := map_sub _ _ _
      linarith [hsub]
    have hdual : fderiv ℝ L xPrev Δ = ‖fderiv ℝ L xPrev‖ := hstep.apply_eq_norm
    have hxStar_bound : -fderiv ℝ L xPrev xStar ≤ ‖fderiv ℝ L xPrev‖ * lam⁻¹ := by
      calc
        -fderiv ℝ L xPrev xStar ≤ |fderiv ℝ L xPrev xStar| := neg_le_abs _
        _ = ‖fderiv ℝ L xPrev xStar‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ L xPrev‖ * ‖xStar‖ := (fderiv ℝ L xPrev).le_opNorm xStar
        _ ≤ ‖fderiv ℝ L xPrev‖ * lam⁻¹ :=
          mul_le_mul_of_nonneg_left hxStar (norm_nonneg _)
    have hlamη_nonneg : 0 ≤ lam * η := mul_nonneg hlam.le hη
    have hterm1 : (lam * η) * (-fderiv ℝ L xPrev xStar) ≤ η * ‖fderiv ℝ L xPrev‖ := by
      have hmul := mul_le_mul_of_nonneg_left hxStar_bound hlamη_nonneg
      have hcancel : lam * η * (‖fderiv ℝ L xPrev‖ * lam⁻¹) = η * ‖fderiv ℝ L xPrev‖ := by
        field_simp [hlam.ne']
      linarith [hmul, hcancel]
    have hterm2 : -(lam * η) * fderiv ℝ L xPrev (xPrev - xStar) ≤
        -(lam * η) * (L xPrev - L xStar) := by
      have hmul := mul_le_mul_of_nonneg_left hconv_ineq hlamη_nonneg
      linarith
    rw [hsplit, hdual]
    linarith
  have hnorm_dx : ‖xNext - xPrev‖ ≤ η * (1 + lam * ‖xPrev‖) := by
    have hfac : xNext - xPrev = -(η • (Δ + lam • xPrev)) := by
      rw [hdx]
      module
    calc
      ‖xNext - xPrev‖ = ‖-(η • (Δ + lam • xPrev))‖ := by rw [hfac]
      _ = η * ‖Δ + lam • xPrev‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hη]
      _ ≤ η * (‖Δ‖ + ‖lam • xPrev‖) := by gcongr; exact norm_add_le _ _
      _ = η * (‖Δ‖ + lam * ‖xPrev‖) := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ η * (1 + lam * ‖xPrev‖) := by
        gcongr
        exact hstep.norm_le_one
  have hsq_dx : ‖xNext - xPrev‖ ^ 2 ≤ η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2 := by
    have hsq : ‖xNext - xPrev‖ ^ 2 ≤ (η * (1 + lam * ‖xPrev‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_dx 2
    linarith [mul_pow η (1 + lam * ‖xPrev‖) 2]
  have hquad := hL.le_add_fderiv_add_div_two xNext xPrev
  have hH2 : H / 2 * ‖xNext - xPrev‖ ^ 2 ≤ H / 2 * η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_dx (div_nonneg hH zero_le_two)
    linarith [show H / 2 * (η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2) =
      H / 2 * η ^ 2 * (1 + lam * ‖xPrev‖) ^ 2 by ring]
  linarith

/-! ### General convex convergence and `O(1/t)` rate -/

private noncomputable def radialProj (r : ℝ) (z : E) : E :=
  if ‖z‖ ≤ r then z else (r / ‖z‖) • z

private theorem radialProj_norm_le {r : ℝ} (hr : 0 ≤ r) (z : E) :
    ‖radialProj r z‖ ≤ r := by
  dsimp [radialProj]
  split_ifs with hz
  · exact hz
  · push Not at hz
    have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hr hz
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hzpos.le), div_mul_cancel₀ _ hzpos.ne']

private theorem norm_sub_radialProj_eq {r : ℝ} (hr : 0 ≤ r) (z : E) :
    ‖z - radialProj r z‖ = max (‖z‖ - r) 0 := by
  dsimp [radialProj]
  split_ifs with hz
  · simp [hz]
  · push Not at hz
    have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hr hz
    have h1m_nonneg : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.mpr ((div_le_one hzpos).mpr hz.le)
    have hsub : z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg h1m_nonneg, sub_mul, one_mul,
      div_mul_cancel₀ _ hzpos.ne', max_eq_left (sub_nonneg.mpr hz.le)]

/-- General asymptotic convergence of `L (x t)` to `L xStar`
for `NSD-WD` over a convex `H`-smooth loss `L` from any initialization `x 0 : E` (including
`‖x 0‖ > lam⁻¹`), whenever `η t ≥ 0`, `η t → 0`, and `∑ η = ∞`. -/
theorem tendsto_nsdWd_of_convexOn {L : E → ℝ} {lam H : ℝ}
    (hlam : 0 < lam) (hH : 0 ≤ H)
    (hconv : ConvexOn ℝ Set.univ L) (hL : HasLipschitzGradWrt H L)
    {xStar : E} (hxStar : ‖xStar‖ ≤ lam⁻¹)
    (hxStar_min : IsMinOn L (Metric.closedBall (0 : E) lam⁻¹) xStar)
    {η : ℕ → ℝ} (hη_nonneg : ∀ t : ℕ, 0 ≤ η t)
    (hη_tendsto : Filter.Tendsto η Filter.atTop (𝓝 0))
    (hη_sum : Filter.Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t)
      Filter.atTop Filter.atTop)
    {x Δ : ℕ → E} (hseq : IsNsdWdSeq L lam η x Δ) :
    Filter.Tendsto (fun t : ℕ ↦ L (x t)) Filter.atTop (𝓝 (L xStar)) := by
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hlamη_tendsto : Filter.Tendsto (fun t : ℕ ↦ lam * η t) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hη_tendsto
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlamη_tendsto 1 zero_lt_one
  have hlamη_lt : ∀ i : ℕ, T₀ < i → lam * η i < 1 := by
    intro i hi
    have hdist := hT₀ i hi.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hlam.le (hη_nonneg i))] at hdist
    exact hdist
  have hstep_tail : ∀ i : ℕ, T₀ < i →
      0 ≤ η i ∧ lam * η i ≤ 1 ∧ ‖Δ i‖ ≤ 1 ∧
        x i = (1 - lam * η i) • x (i - 1) - η i • Δ i := by
    intro i hi
    have him : i = (i - 1) + 1 := by omega
    refine ⟨hη_nonneg i, (hlamη_lt i hi).le, ?_, ?_⟩
    · simpa [← him] using hseq.norm_le_one (i - 1)
    · have hrec := hseq.eq_sub_succ (i - 1)
      rwa [← him] at hrec
  have hnorm_tail_bound : ∀ k : ℕ, ‖x (T₀ + k)‖ ≤ max ‖x T₀‖ lam⁻¹ := by
    intro k
    have hb := norm_le_max_norm_zero_inv hlam
      (x := fun i ↦ x (T₀ + i)) (Δ := fun i ↦ Δ (T₀ + i)) (η := fun i ↦ η (T₀ + i)) (t := k)
      fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        have h := hstep_tail (T₀ + i) (by omega)
        rcases h with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        rw [h4, show T₀ + i - 1 = T₀ + (i - 1) by omega]
    simpa only [add_zero] using hb
  let B : ℝ := max ‖x T₀‖ lam⁻¹
  let γ : ℕ → ℝ := fun k ↦ lam * η (T₀ + k)
  let a : ℕ → ℝ := fun k ↦ max (L (x (T₀ + k)) - L xStar) 0
  let C : ℝ := H * (1 + lam * B) ^ 2 / (2 * lam ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  have hγ_nonneg : ∀ k : ℕ, 0 ≤ γ k := fun k ↦ mul_nonneg hlam.le (hη_nonneg (T₀ + k))
  have hadd_tendsto : Filter.Tendsto (fun k : ℕ ↦ T₀ + k) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat T₀).congr fun k ↦ Nat.add_comm k T₀
  have hγ_tendsto : Filter.Tendsto γ Filter.atTop (𝓝 0) :=
    hlamη_tendsto.comp hadd_tendsto
  have hγ_sum :
      Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, γ k) Filter.atTop Filter.atTop := by
    have hη_shift :
        Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, η (T₀ + k))
          Filter.atTop Filter.atTop := by
      have heq : ∀ K : ℕ,
          ∑ k ∈ Finset.Icc 1 K, η (T₀ + k) =
            (∑ j ∈ Finset.Icc 1 (T₀ + K), η j) - ∑ j ∈ Finset.Icc 1 T₀, η j := by
        intro K
        linarith [sum_Icc_shift η T₀ K]
      have hcomp := (hη_sum.comp hadd_tendsto).atTop_add
        (tendsto_const_nhds (x := -(∑ j ∈ Finset.Icc 1 T₀, η j)))
      exact hcomp.congr fun K ↦ by simp [heq K, sub_eq_add_neg]
    have hmul := Filter.Tendsto.const_mul_atTop hlam hη_shift
    exact hmul.congr fun K ↦ by simp [γ, Finset.mul_sum]
  have ha_rec : ∀ k : ℕ, 1 ≤ k → a k ≤ (1 - γ k) * a (k - 1) + C * γ k ^ 2 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hstep_m := hseq.step_succ (T₀ + m)
      rw [Nat.add_assoc] at hstep_m
      have hdesc := nsdWd_one_step_descent hlam (hη_nonneg (T₀ + (m + 1))) hH hconv hL hxStar
        hstep_m
      have hγ_lt : γ (m + 1) < 1 := hlamη_lt (T₀ + (m + 1)) (by omega)
      have h1m_nonneg : 0 ≤ 1 - γ (m + 1) := sub_nonneg.mpr hγ_lt.le
      have hprev_le : L (x (T₀ + m)) - L xStar ≤ a m := le_max_left _ 0
      have hterm1 : (1 - γ (m + 1)) * (L (x (T₀ + m)) - L xStar) ≤ (1 - γ (m + 1)) * a m :=
        mul_le_mul_of_nonneg_left hprev_le h1m_nonneg
      have hx_le : ‖x (T₀ + m)‖ ≤ B := hnorm_tail_bound m
      have hB_le : (1 + lam * ‖x (T₀ + m)‖) ^ 2 ≤ (1 + lam * B) ^ 2 := by
        have hinner : 1 + lam * ‖x (T₀ + m)‖ ≤ 1 + lam * B := by gcongr
        exact pow_le_pow_left₀ (by positivity) hinner 2
      have hterm2 :
          H / 2 * η (T₀ + (m + 1)) ^ 2 * (1 + lam * ‖x (T₀ + m)‖) ^ 2 ≤ C * γ (m + 1) ^ 2 := by
        have hstep_le :
            H / 2 * η (T₀ + (m + 1)) ^ 2 * (1 + lam * ‖x (T₀ + m)‖) ^ 2 ≤
              H / 2 * η (T₀ + (m + 1)) ^ 2 * (1 + lam * B) ^ 2 :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        have heq_γ :
            H / 2 * η (T₀ + (m + 1)) ^ 2 * (1 + lam * B) ^ 2 =
              (H * (1 + lam * B) ^ 2 / (2 * lam ^ 2)) * γ (m + 1) ^ 2 := by
          simp only [γ]
          field_simp [hlam.ne']
        have hC_ge : (H * (1 + lam * B) ^ 2 / (2 * lam ^ 2)) * γ (m + 1) ^ 2 ≤
            C * γ (m + 1) ^ 2 := by
          have hsq_nonneg : 0 ≤ γ (m + 1) ^ 2 := sq_nonneg _
          nlinarith
        exact hstep_le.trans (by linarith [heq_γ, hC_ge])
      have hupper :
          L (x (T₀ + (m + 1))) - L xStar ≤ (1 - γ (m + 1)) * a m + C * γ (m + 1) ^ 2 := by
        change L (x (T₀ + (m + 1))) - L xStar ≤
          (1 - γ (m + 1)) * (L (x (T₀ + m)) - L xStar) +
            H / 2 * η (T₀ + (m + 1)) ^ 2 * (1 + lam * ‖x (T₀ + m)‖) ^ 2 at hdesc
        linarith
      have hrhs_nonneg : 0 ≤ (1 - γ (m + 1)) * a m + C * γ (m + 1) ^ 2 :=
        add_nonneg (mul_nonneg h1m_nonneg (le_max_right _ 0))
          (mul_nonneg hC_pos.le (sq_nonneg _))
      exact max_le hupper hrhs_nonneg
  have ha_tendsto : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    tendsto_zero_of_step_rec hγ_nonneg hγ_tendsto hγ_sum hC_pos (fun k ↦ le_max_right _ 0) ha_rec
  have hupper_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ max (L (x t) - L xStar) 0) Filter.atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat T₀).mp
      (ha_tendsto.congr fun k ↦ by simp only [a, Nat.add_comm T₀ k])
  have hdist_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ max (‖x t‖ - lam⁻¹) 0) Filter.atTop (𝓝 0) :=
    tendsto_max_norm_sub_inv_zero hlam hη_sum hstep_tail
  let d : ℕ → ℝ := fun t ↦ max (‖x t‖ - lam⁻¹) 0
  let M : ℝ := ‖fderiv ℝ L 0‖ + H * lam⁻¹
  have hlower_bound : ∀ t : ℕ, -(M * d t + H / 2 * d t ^ 2) ≤ L (x t) - L xStar := by
    intro t
    let p : E := radialProj lam⁻¹ (x t)
    have hp_mem : p ∈ Metric.closedBall (0 : E) lam⁻¹ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact radialProj_norm_le hinv_pos.le (x t)
    have hp_min : L xStar ≤ L p := hxStar_min hp_mem
    have hdiff_pt : ‖x t - p‖ = d t := norm_sub_radialProj_eq hinv_pos.le (x t)
    have hquad := (abs_le.mp (hL.abs_sub_sub_fderiv_le (x t) p)).1
    have hfderiv_p : ‖fderiv ℝ L p‖ ≤ M := by
      calc
        ‖fderiv ℝ L p‖ = ‖fderiv ℝ L 0 + (fderiv ℝ L p - fderiv ℝ L 0)‖ := by
          congr 1; abel
        _ ≤ ‖fderiv ℝ L 0‖ + ‖fderiv ℝ L p - fderiv ℝ L 0‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ L 0‖ + H * ‖p - 0‖ := by gcongr; exact hL.norm_fderiv_sub_le p 0
        _ ≤ ‖fderiv ℝ L 0‖ + H * lam⁻¹ := by
          rw [sub_zero]
          gcongr
          exact radialProj_norm_le hinv_pos.le (x t)
    have hlin_low : -(M * d t) ≤ fderiv ℝ L p (x t - p) := by
      have habs : |fderiv ℝ L p (x t - p)| ≤ M * d t := by
        calc
          |fderiv ℝ L p (x t - p)| = ‖fderiv ℝ L p (x t - p)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ L p‖ * ‖x t - p‖ := (fderiv ℝ L p).le_opNorm _
          _ ≤ M * ‖x t - p‖ := mul_le_mul_of_nonneg_right hfderiv_p (norm_nonneg _)
          _ = M * d t := by rw [hdiff_pt]
      exact (abs_le.mp habs).1
    have hquad_low : -(H / 2 * d t ^ 2) ≤ L (x t) - L p - fderiv ℝ L p (x t - p) := by
      rwa [hdiff_pt] at hquad
    linarith
  have hlower_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ -(M * d t + H / 2 * d t ^ 2)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ M * d t) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hdist_tendsto
    have h2 : Filter.Tendsto (fun t : ℕ ↦ H / 2 * d t ^ 2) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hdist_tendsto.pow 2)
    simpa using (h1.add h2).neg
  have hsub_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ L (x t) - L xStar) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tendsto hupper_tendsto
      hlower_bound (fun t ↦ le_max_left _ 0)
  simpa using hsub_tendsto.add (tendsto_const_nhds (x := L xStar))

private theorem norm_le_inv_succ_of_two_div {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x Δ : ℕ → E}
    (hseq : IsNsdWdSeq L lam (fun t : ℕ ↦ 2 / (lam * ((t : ℝ) + 1))) x Δ) :
    ∀ t : ℕ, 1 ≤ t → ‖x t‖ ≤ lam⁻¹ := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hrec := hseq.eq_sub_succ 0
      simp only [Nat.zero_add, Nat.cast_one] at hrec
      have h1 : lam * (2 / (lam * ((1 : ℝ) + 1))) = 1 := by
        field_simp [hlam.ne']
        ring
      have h2 : 2 / (lam * ((1 : ℝ) + 1)) = lam⁻¹ := by
        field_simp [hlam.ne']
        ring
      rw [h1, h2, sub_self, zero_smul, zero_sub] at hrec
      rw [Nat.zero_add, hrec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam).le]
      calc
        lam⁻¹ * ‖Δ 1‖ ≤ lam⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hseq.norm_le_one 0) (inv_pos.mpr hlam).le
        _ = lam⁻¹ := mul_one _
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hprev := ih hk1
      have hη_nonneg : 0 ≤ 2 / (lam * (((m + 1 + 1 : ℕ) : ℝ) + 1)) := by positivity
      have hlamη_le : lam * (2 / (lam * (((m + 1 + 1 : ℕ) : ℝ) + 1))) ≤ 1 := by
        have hpos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) + 1 := by positivity
        have hcancel : lam * (2 / (lam * (((m + 1 + 1 : ℕ) : ℝ) + 1))) =
            2 / (((m + 1 + 1 : ℕ) : ℝ) + 1) := by
          field_simp [hlam.ne']
        rw [hcancel, div_le_one hpos]
        push_cast
        linarith
      exact norm_le_inv_of_isNsdWdStep hlam hη_nonneg hlamη_le hprev (hseq.step_succ (m + 1))

/-- Explicit `O(1 / t)` convergence rate for `NSD-WD` with
step size `η t = 2 / (lam * (t + 1))`. Holds for all `xStar` with `‖xStar‖ ≤ lam⁻¹`, and in
particular for any constrained minimizer on `Metric.closedBall 0 lam⁻¹`. -/
theorem nsdWd_suboptimality_le_div {L : E → ℝ} {lam H : ℝ}
    (hlam : 0 < lam) (hH : 0 ≤ H)
    (hconv : ConvexOn ℝ Set.univ L) (hL : HasLipschitzGradWrt H L)
    {xStar : E} (hxStar : ‖xStar‖ ≤ lam⁻¹)
    {x Δ : ℕ → E}
    (hseq : IsNsdWdSeq L lam (fun t : ℕ ↦ 2 / (lam * ((t : ℝ) + 1))) x Δ) :
    ∀ t : ℕ, 1 ≤ t →
      L (x t) - L xStar ≤
        2 * H * (1 + lam * max ‖x 0‖ lam⁻¹) ^ 2 / (((t : ℝ) + 2) * lam ^ 2) := by
  let η : ℕ → ℝ := fun t ↦ 2 / (lam * ((t : ℝ) + 1))
  let B : ℝ := max ‖x 0‖ lam⁻¹
  have hnorm_bound : ∀ t : ℕ, ‖x t‖ ≤ B := by
    intro t
    refine norm_le_max_norm_zero_inv hlam (x := x) (Δ := Δ) (η := η) (t := t) fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have him : i = (i - 1) + 1 := by omega
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hcancel : lam * η i = 2 / ((i : ℝ) + 1) := by
        simp only [η]
        field_simp [hlam.ne']
      rw [hcancel, div_le_one hpos]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
      linarith
    · simpa [← him] using hseq.norm_le_one (i - 1)
    · have hrec := hseq.eq_sub_succ (i - 1)
      rwa [← him] at hrec
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hdesc := nsdWd_one_step_descent hlam (by positivity : 0 ≤ η 1) hH hconv hL hxStar
        (hseq.step_succ 0)
      have h1m : 1 - lam * η 1 = 0 := by
        simp only [η]
        push_cast
        field_simp [hlam.ne']
        ring
      have hη1 : η 1 = lam⁻¹ := by
        simp only [η]
        push_cast
        field_simp [hlam.ne']
        ring
      have h0_le : ‖x 0‖ ≤ B := hnorm_bound 0
      have hB_sq : (1 + lam * ‖x 0‖) ^ 2 ≤ (1 + lam * B) ^ 2 := by
        have hinner : 1 + lam * ‖x 0‖ ≤ 1 + lam * B := by gcongr
        exact pow_le_pow_left₀ (by positivity) hinner 2
      have hmid :
          L (x 1) - L xStar ≤ H * (1 + lam * B) ^ 2 / (2 * lam ^ 2) := by
        rw [Nat.zero_add] at hdesc
        rw [h1m, zero_mul, zero_add, hη1] at hdesc
        have h1 : H / 2 * (lam⁻¹) ^ 2 * (1 + lam * ‖x 0‖) ^ 2 ≤
            H / 2 * (lam⁻¹) ^ 2 * (1 + lam * B) ^ 2 :=
          mul_le_mul_of_nonneg_left hB_sq (by positivity)
        have h2 : H / 2 * (lam⁻¹) ^ 2 * (1 + lam * B) ^ 2 =
            H * (1 + lam * B) ^ 2 / (2 * lam ^ 2) := by
          field_simp [hlam.ne']
        linarith
      have hnum_nonneg : 0 ≤ H * (1 + lam * B) ^ 2 := mul_nonneg hH (sq_nonneg _)
      have hfrac :
          H * (1 + lam * B) ^ 2 / (2 * lam ^ 2) ≤
            2 * H * (1 + lam * B) ^ 2 / ((((1 : ℕ) : ℝ) + 2) * lam ^ 2) := by
        have hden1 : 0 < 2 * lam ^ 2 := by positivity
        have hden2 : 0 < (((1 : ℕ) : ℝ) + 2) * lam ^ 2 := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        push_cast
        nlinarith [sq_nonneg lam, hnum_nonneg]
      exact hmid.trans hfrac
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hIH := ih hk1
      have hdesc := nsdWd_one_step_descent hlam (by positivity : 0 ≤ η (m + 2)) hH hconv hL
        hxStar (hseq.step_succ (m + 1))
      have h1m_nonneg : 0 ≤ 1 - lam * η (m + 2) := by
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 := by positivity
        have hcancel : lam * η (m + 2) = 2 / (((m + 2 : ℕ) : ℝ) + 1) := by
          simp only [η]
          field_simp [hlam.ne']
        rw [sub_nonneg, hcancel, div_le_one hpos]
        push_cast
        linarith
      have hx_le : ‖x (m + 1)‖ ≤ B := hnorm_bound (m + 1)
      have hB_sq : (1 + lam * ‖x (m + 1)‖) ^ 2 ≤ (1 + lam * B) ^ 2 := by
        have hinner : 1 + lam * ‖x (m + 1)‖ ≤ 1 + lam * B := by gcongr
        exact pow_le_pow_left₀ (by positivity) hinner 2
      have h1m_mul := mul_le_mul_of_nonneg_left hIH h1m_nonneg
      have hstep_sq :
          H / 2 * η (m + 2) ^ 2 * (1 + lam * ‖x (m + 1)‖) ^ 2 ≤
            H / 2 * η (m + 2) ^ 2 * (1 + lam * B) ^ 2 :=
        mul_le_mul_of_nonneg_left hB_sq (by positivity)
      let K : ℝ := H * (1 + lam * B) ^ 2 / lam ^ 2
      have hK_nonneg : 0 ≤ K := by positivity
      have hcomb_eq :
          (1 - lam * η (m + 2)) *
                (2 * H * (1 + lam * B) ^ 2 / ((((m + 1 : ℕ) : ℝ) + 2) * lam ^ 2)) +
              H / 2 * η (m + 2) ^ 2 * (1 + lam * B) ^ 2 =
            2 * K * (((m : ℝ) + 2) / ((m : ℝ) + 3) ^ 2) := by
        simp only [η, K]
        push_cast
        field_simp [hlam.ne']
        ring
      have halg : ((m : ℝ) + 2) / ((m : ℝ) + 3) ^ 2 ≤ 1 / ((m : ℝ) + 4) := by
        have hd1 : (0 : ℝ) < ((m : ℝ) + 3) ^ 2 := by positivity
        have hd2 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
        rw [div_le_div_iff₀ hd1 hd2]
        nlinarith
      have hrhs_le :
          2 * K * (((m : ℝ) + 2) / ((m : ℝ) + 3) ^ 2) ≤
            2 * H * (1 + lam * B) ^ 2 / ((((m + 2 : ℕ) : ℝ) + 2) * lam ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left halg (mul_nonneg zero_le_two hK_nonneg)
        have heq_target :
            2 * K * (1 / ((m : ℝ) + 4)) =
              2 * H * (1 + lam * B) ^ 2 / ((((m + 2 : ℕ) : ℝ) + 2) * lam ^ 2) := by
          simp only [K]
          push_cast
          field_simp [hlam.ne']
          ring
        linarith [hmul, heq_target]
      have hcombined :
          L (x (m + 2)) - L xStar ≤
            (1 - lam * η (m + 2)) *
                (2 * H * (1 + lam * B) ^ 2 / ((((m + 1 : ℕ) : ℝ) + 2) * lam ^ 2)) +
              H / 2 * η (m + 2) ^ 2 * (1 + lam * B) ^ 2 := by
        change L (x (m + 2)) - L xStar ≤
          (1 - lam * η (m + 2)) * (L (x (m + 1)) - L xStar) +
            H / 2 * η (m + 2) ^ 2 * (1 + lam * ‖x (m + 1)‖) ^ 2 at hdesc
        change L (x (m + 1)) - L xStar ≤
          2 * H * (1 + lam * B) ^ 2 / ((((m + 1 : ℕ) : ℝ) + 2) * lam ^ 2) at hIH
        linarith [hdesc, h1m_mul, hstep_sq]
      exact hcombined.trans (by linarith [hcomb_eq, hrhs_le])

/-- Two-sided `O(1 / t)` suboptimality bound (`0 ≤ L (x t) - L xStar ≤ ...` for all `t ≥ 1`)
when `xStar` is a constrained minimizer on `Metric.closedBall 0 lam⁻¹`, using that `x 1` enters
`closedBall 0 lam⁻¹` in a single step for `η t = 2 / (lam * (t + 1))`. -/
theorem nsdWd_abs_suboptimality_le_div {L : E → ℝ} {lam H : ℝ}
    (hlam : 0 < lam) (hH : 0 ≤ H)
    (hconv : ConvexOn ℝ Set.univ L) (hL : HasLipschitzGradWrt H L)
    {xStar : E} (hxStar : ‖xStar‖ ≤ lam⁻¹)
    (hxStar_min : IsMinOn L (Metric.closedBall (0 : E) lam⁻¹) xStar)
    {x Δ : ℕ → E}
    (hseq : IsNsdWdSeq L lam (fun t : ℕ ↦ 2 / (lam * ((t : ℝ) + 1))) x Δ) :
    ∀ t : ℕ, 1 ≤ t →
      |L (x t) - L xStar| ≤
        2 * H * (1 + lam * max ‖x 0‖ lam⁻¹) ^ 2 / (((t : ℝ) + 2) * lam ^ 2) := by
  intro t ht
  have hmem : x t ∈ Metric.closedBall (0 : E) lam⁻¹ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_inv_succ_of_two_div hlam hseq t ht
  have hnonneg : 0 ≤ L (x t) - L xStar := sub_nonneg.mpr (hxStar_min hmem)
  rw [abs_of_nonneg hnonneg]
  exact nsdWd_suboptimality_le_div hlam hH hconv hL hxStar hseq t ht

/-- Existence of a constrained minimizer `xStar ∈ Metric.closedBall 0 lam⁻¹` for any continuous
objective `L : E → ℝ` on a finite-dimensional real normed space. -/
theorem exists_isMinOn_closedBall [FiniteDimensional ℝ E]
    {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam) (hcont : Continuous L) :
    ∃ xStar ∈ Metric.closedBall (0 : E) lam⁻¹,
      IsMinOn L (Metric.closedBall (0 : E) lam⁻¹) xStar := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) lam⁻¹) := isCompact_closedBall (0 : E) lam⁻¹
  have hne : (Metric.closedBall (0 : E) lam⁻¹).Nonempty :=
    ⟨0, by simp [(inv_pos.mpr hlam).le]⟩
  exact hcomp.exists_isMinOn hne hcont.continuousOn

end NormedSpace

end

end

end Papers.arxiv_2404_04454
