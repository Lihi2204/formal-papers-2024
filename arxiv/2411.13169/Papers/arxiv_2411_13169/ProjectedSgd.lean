module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13169.Defs
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Projected SGD Setup, Single-Step Descent, and General FWA Convergence

Projected stochastic gradient descent setup, single-step and cumulative expected descent, general
Finite Weight Averaging (FWA) convergence bound, and weight-sum normalization sharpness
counterexample from *A Unified Analysis for Finite Weight Averaging* (`arXiv:2411.13169v1`) under
standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2411.13169».IsProjSgdTraj`, `Papers.«arxiv-2411.13169».sum_Icc_F_sub_rv_le`,
  `Papers.«arxiv-2411.13169».single_step_projected_descent`: projected SGD predicate and descent.
* `Papers.«arxiv-2411.13169».abel_sum_Icc_le`, `Papers.«arxiv-2411.13169».fwa_jensen_integral_le`,
  `Papers.«arxiv-2411.13169».fwa_projectedSgd_prop_convergence`: summation by parts, Jensen bound,
  and general weighted FWA convergence bound.
* `Papers.«arxiv-2411.13169».not_fwa_projectedSgd_prop_without_sum_eq`: stochastic counterexample
  on `Bool` when `∑ j ∈ Finset.Icc 1 k, ρ j = k` is omitted.

## Source correspondence
* `preliminary.tex:17-40` (`\label{Convex function}`, `\label{Bounded variance}`,
  `\label{Bounded domain}`); Proposition 1 (`convergence.tex:7-14`, `\label{thm:convergence1}`,
  `\label{result-4.1}`; `appendix.tex:339-396`, `\label{proof-thm-convergence}`).

## Formalization notes
* In `convergence.tex:7-14` (`\label{thm:convergence1}`) and `appendix.tex:345`
  (`\label{proof-3.1-left}`), Jensen's inequality on `w̄_T^k` requires `0 ≤ ρ j` on `1 ≤ j ≤ k` and
  `∑ j ∈ Finset.Icc 1 k, ρ j = k` (`not_fwa_projectedSgd_prop_without_sum_eq`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2411_13169

/-- Telescoping sum `∑ m ∈ Finset.Icc (a + 1) b, (f m - f (m - 1)) = f b - f a` (`a ≤ b`). -/
theorem sum_Icc_sub_pred_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (a + 1) b, (f m - f (m - 1)) = f b - f a := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · rw [show Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) by
          ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp [Finset.mem_Icc]), ih (by omega), Nat.add_sub_cancel]; ring

/-- Telescoping sum `∑ m ∈ Finset.Icc (a + 1) b, (f m - f (m + 1)) = f (a + 1) - f (b + 1)`. -/
theorem sum_Icc_sub_succ_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (a + 1) b, (f m - f (m + 1)) = f (a + 1) - f (b + 1) := by
  have h := sum_Icc_sub_pred_eq hab (fun m ↦ -f (m + 1))
  have hc : ∑ m ∈ Finset.Icc (a + 1) b, (-f (m + 1) - -f (m - 1 + 1)) =
      ∑ m ∈ Finset.Icc (a + 1) b, (f m - f (m + 1)) := Finset.sum_congr rfl fun m hm ↦ by
    rw [Nat.sub_add_cancel (by simp only [Finset.mem_Icc] at hm; omega)]; ring
  linarith

/-- Inverse square-root sum bound `∑ t ∈ Finset.Icc a T, (√t)⁻¹ ≤ 2 * (√T - √(a - 1))`. -/
theorem sum_Icc_inv_sqrt_sub_le {a T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T) :
    ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ))⁻¹ ≤
      2 * (Real.sqrt (T : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ)) := by
  have hle := Finset.sum_le_sum (s := Finset.Icc a T) fun t ht ↦ by
    change (Real.sqrt (t : ℝ))⁻¹ ≤ 2 * (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ))
    have ht1 : 1 ≤ t := ha.trans (Finset.mem_Icc.mp ht).1
    have hsq : (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) *
        (Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ)) = 1 := by
      have : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by push_cast [ht1]; rfl
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg t), Real.sq_sqrt (Nat.cast_nonneg (t - 1))]
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1))]
    nlinarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t 1 : ((t - 1 : ℕ) : ℝ) ≤ t)]
  have hshift : Finset.Icc a T = Finset.Icc ((a - 1) + 1) T := by congr 1; omega
  rwa [← Finset.mul_sum, hshift, sum_Icc_sub_pred_eq (by omega) (fun t ↦ Real.sqrt (t : ℝ)),
    ← hshift] at hle

/-- Inverse square-root sum bound `∑ t ∈ Finset.Icc a T, (Real.sqrt t)⁻¹ ≤ 2 * Real.sqrt T`. -/
theorem sum_Icc_inv_sqrt_le {a T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T) :
    ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ))⁻¹ ≤ 2 * Real.sqrt (T : ℝ) :=
  (sum_Icc_inv_sqrt_sub_le ha haT).trans (by linarith [Real.sqrt_nonneg ((a - 1 : ℕ) : ℝ)])

/-- Summation-by-parts upper bound on `Finset.Icc a b` (`1 ≤ a ≤ b`) when `0 ≤ c b, d (b + 1)`. -/
theorem abel_sum_Icc_le {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) (c d : ℕ → ℝ)
    (hcb : 0 ≤ c b) (hdb1 : 0 ≤ d (b + 1)) :
    ∑ t ∈ Finset.Icc a b, c t * (d t - d (t + 1)) ≤
      c a * d a + ∑ t ∈ Finset.Icc (a + 1) b, d t * (c t - c (t - 1)) := by
  have h1 : ∑ t ∈ Finset.Icc a b, c t * d t =
      c a * d a + ∑ t ∈ Finset.Icc (a + 1) b, c t * d t := by
    rw [show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc])]
  have hbij : ∑ t ∈ Finset.Icc a b, c t * d (t + 1) =
      ∑ s ∈ Finset.Icc (a + 1) (b + 1), c (s - 1) * d s :=
    Finset.sum_bij (fun t _ ↦ t + 1) (fun _ ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨s - 1, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hs; omega,
        by simp only [Finset.mem_Icc] at hs; omega⟩, by simp only [Finset.mem_Icc] at hs; omega⟩)
      (fun _ _ ↦ by simp)
  have hshift : ∑ t ∈ Finset.Icc a b, c t * d (t + 1) =
      (∑ s ∈ Finset.Icc (a + 1) b, c (s - 1) * d s) + c b * d (b + 1) := by
    rw [hbij, show Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc]), Nat.add_sub_cancel, add_comm]
  have hsub : (∑ t ∈ Finset.Icc (a + 1) b, c t * d t) -
      ∑ t ∈ Finset.Icc (a + 1) b, c (t - 1) * d t =
      ∑ t ∈ Finset.Icc (a + 1) b, d t * (c t - c (t - 1)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ∑ t ∈ Finset.Icc a b, c t * (d t - d (t + 1)) =
    (∑ t ∈ Finset.Icc a b, c t * d t) - ∑ t ∈ Finset.Icc a b, c t * d (t + 1) by
    simp_rw [mul_sub, Finset.sum_sub_distrib], h1, hshift]
  linarith [mul_nonneg hcb hdb1]

section ProjectedSgdSetup

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [mΩ : MeasurableSpace Ω] {W : Set E} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ}
  {w ghat : ℕ → Ω → E} {gradF : E → E} {G : ℝ}

/-- Projected stochastic gradient descent trajectory on `W` with respect to `μ` and `ℱ`: starting
from `w 1 ω ∈ W`, iterates follow `w (t + 1) ω = Optimization.metricProj W (w t ω - α t • ghat t ω)`
for `1 ≤ t`, adapted to `ℱ`, with `L²`-integrable unbiased stochastic subgradients `ghat t`
satisfying `μ[ghat t | ℱ t] =ᵐ[μ] fun ω ↦ gradF (w t ω)` and `∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2`. -/
def IsProjSgdTraj (W : Set E) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (w ghat : ℕ → Ω → E) (gradF : E → E) (G : ℝ) : Prop :=
  (∀ ω, w 1 ω ∈ W) ∧
  (∀ t, 1 ≤ t → ∀ ω, w (t + 1) ω = Optimization.metricProj W (w t ω - α t • ghat t ω)) ∧
  (∀ t, 1 ≤ t → StronglyMeasurable[ℱ t] (w t)) ∧ (∀ t, 1 ≤ t → AEStronglyMeasurable (ghat t) μ) ∧
  (∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖ghat t ω‖ ^ 2) μ) ∧
  (∀ t, 1 ≤ t → μ[ghat t | ℱ t] =ᵐ[μ] fun ω ↦ gradF (w t ω)) ∧
  (∀ t, 1 ≤ t → ∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2)

/-- Explicit conjunctive expansion of `IsProjSgdTraj`. -/
theorem isProjSgdTraj_def (W : Set E) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (α : ℕ → ℝ)
    (w ghat : ℕ → Ω → E) (gradF : E → E) (G : ℝ) :
    IsProjSgdTraj W μ ℱ α w ghat gradF G = ((∀ ω, w 1 ω ∈ W) ∧
      (∀ t, 1 ≤ t → ∀ ω, w (t + 1) ω = Optimization.metricProj W (w t ω - α t • ghat t ω)) ∧
      (∀ t, 1 ≤ t → StronglyMeasurable[ℱ t] (w t)) ∧
      (∀ t, 1 ≤ t → AEStronglyMeasurable (ghat t) μ) ∧
      (∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖ghat t ω‖ ^ 2) μ) ∧
      (∀ t, 1 ≤ t → μ[ghat t | ℱ t] =ᵐ[μ] fun ω ↦ gradF (w t ω)) ∧
      (∀ t, 1 ≤ t → ∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2)) := by rfl

/-- Logical characterization of `IsProjSgdTraj`. -/
@[simp] theorem isProjSgdTraj_iff : IsProjSgdTraj W μ ℱ α w ghat gradF G ↔ ((∀ ω, w 1 ω ∈ W) ∧
    (∀ t, 1 ≤ t → ∀ ω, w (t + 1) ω = Optimization.metricProj W (w t ω - α t • ghat t ω)) ∧
    (∀ t, 1 ≤ t → StronglyMeasurable[ℱ t] (w t)) ∧ (∀ t, 1 ≤ t → AEStronglyMeasurable (ghat t) μ) ∧
    (∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖ghat t ω‖ ^ 2) μ) ∧
    (∀ t, 1 ≤ t → μ[ghat t | ℱ t] =ᵐ[μ] fun ω ↦ gradF (w t ω)) ∧
    (∀ t, 1 ≤ t → ∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2)) := by rw [isProjSgdTraj_def]

/-- Every iterate `w t ω` (`1 ≤ t`) of `IsProjSgdTraj` on nonempty closed convex `W` lies in `W`. -/
theorem IsProjSgdTraj.mem_W (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) : ∀ t, 1 ≤ t → ∀ ω, w t ω ∈ W := by
  rw [isProjSgdTraj_iff] at htraj; intro t ht ω; induction t with
  | zero => omega
  | succ t _ =>
      rcases eq_or_lt_of_le ht with h1 | h1
      · simpa [show t + 1 = 1 by omega] using htraj.1 ω
      · rw [htraj.2.1 t (by omega) ω]; exact Optimization.metricProj_mem hW_ne hW_closed hW_conv _

/-- One-step metric-projection update identity for `IsProjSgdTraj` at step `1 ≤ t`. -/
theorem IsProjSgdTraj.step_eq (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : w (t + 1) ω = Optimization.metricProj W (w t ω - α t • ghat t ω) :=
  (isProjSgdTraj_iff.mp htraj).2.1 t ht ω
/-- Adapted strong measurability `StronglyMeasurable[ℱ t] (w t)` of iterate `w t` (`1 ≤ t`). -/
theorem IsProjSgdTraj.stronglyMeasurable_iterate (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
    {t : ℕ} (ht : 1 ≤ t) : StronglyMeasurable[ℱ t] (w t) := (isProjSgdTraj_iff.mp htraj).2.2.1 t ht
/-- Square-norm integrability of the stochastic gradient `ghat t` (`1 ≤ t`). -/
theorem IsProjSgdTraj.integrable_ghat_sq (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ ‖ghat t ω‖ ^ 2) μ :=
  (isProjSgdTraj_iff.mp htraj).2.2.2.2.1 t ht
/-- Second-moment bound `∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2` for `ghat t` (`1 ≤ t`). -/
theorem IsProjSgdTraj.integral_ghat_sq_le (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
    {t : ℕ} (ht : 1 ≤ t) : ∫ ω, ‖ghat t ω‖ ^ 2 ∂μ ≤ G ^ 2 :=
  (isProjSgdTraj_iff.mp htraj).2.2.2.2.2.2 t ht

private lemma IsProjSgdTraj.integrable_ghat [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ} (ht : 1 ≤ t) : Integrable (ghat t) μ :=
  let h := isProjSgdTraj_iff.mp htraj
  ((integrable_const (1 : ℝ)).add (h.2.2.2.2.1 t ht)).mono' (h.2.2.2.1 t ht)
    (Eventually.of_forall fun ω ↦ by dsimp [Pi.add_apply]; nlinarith [sq_nonneg (‖ghat t ω‖ - 1)])

/-- Square-norm integrability of `fun ω ↦ ‖gradF (w t ω)‖ ^ 2` at iterate `w t` (`1 ≤ t`). -/
theorem IsProjSgdTraj.integrable_sq_gradF (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ ‖gradF (w t ω)‖ ^ 2) μ := by
  have h := isProjSgdTraj_iff.mp htraj
  have hsq : Integrable (fun ω ↦ ‖ghat t ω‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two] using h.2.2.2.2.1 t ht
  have hce_int : Integrable (fun ω ↦ ‖μ[ghat t | ℱ t] ω‖ ^ 2) μ := by
    refine (integrable_condExp (m := ℱ t) (f := fun ω ↦ ‖ghat t ω‖ ^ (2 : ℝ))).mono'
      ((stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [Integrable.norm_condExp_rpow_le (m := ℱ t) (p := 2) (by norm_num) hsq] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simpa [Real.rpow_two] using hω
  exact hce_int.congr ((h.2.2.2.2.2.1 t ht).mono fun ω hω ↦ by dsimp only; rw [hω])

/-- Conditional Jensen second-moment bound `∫ ω, ‖gradF (w t ω)‖ ^ 2 ∂μ ≤ G ^ 2` (`1 ≤ t`). -/
theorem integral_norm_sq_gradF_le (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ}
    (ht : 1 ≤ t) : ∫ ω, ‖gradF (w t ω)‖ ^ 2 ∂μ ≤ G ^ 2 := by
  have h := isProjSgdTraj_iff.mp htraj
  have hsq : Integrable (fun ω ↦ ‖ghat t ω‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two] using h.2.2.2.2.1 t ht
  have heq : ∫ ω, ‖gradF (w t ω)‖ ^ 2 ∂μ = ∫ ω, ‖μ[ghat t | ℱ t] ω‖ ^ (2 : ℝ) ∂μ :=
    integral_congr_ae ((h.2.2.2.2.2.1 t ht).mono fun ω hω ↦ by dsimp only; rw [hω, Real.rpow_two])
  rw [heq]; exact (integral_norm_condExp_rpow_le (m := ℱ t) (p := 2) (by norm_num) hsq).trans
    ((le_of_eq (by simp)).trans (h.2.2.2.2.2.2 t ht))

/-- Non-expansiveness of `Optimization.metricProj W` from `x - α • g` toward any anchor `y ∈ W`. -/
theorem metricProj_step_norm_le {x g y : E} (hy : y ∈ W) (α : ℝ) :
    ‖Optimization.metricProj W (x - α • g) - y‖ ≤ ‖(x - y) - α • g‖ := by
  have heq : ‖Optimization.metricProj W (x - α • g) - y‖ =
      dist (Optimization.metricProj W (x - α • g)) (Optimization.metricProj W y) := by
    rw [Optimization.metricProj_eq_self hy, dist_eq_norm]
  rw [heq]; exact ((Optimization.lipschitzWith_one_metricProj W).dist_le_mul _ _).trans_eq
    (by simp [dist_eq_norm, sub_right_comm])

private lemma metricProj_step_norm_sq_le {x g y : E} (hy : y ∈ W) (α : ℝ) :
    ‖Optimization.metricProj W (x - α • g) - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * α ^ 2 * ‖g‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    ((metricProj_step_norm_le (x := x) (g := g) hy α).trans (norm_sub_le (x - y) (α • g))) 2
  have h3 : (‖x - y‖ + ‖α • g‖) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * (α ^ 2 * ‖g‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, ← sq_abs α]
    nlinarith [sq_nonneg (‖x - y‖ - |α| * ‖g‖)]
  linarith

/-- Integrability of `fun ω ↦ ‖w t ω - u ω‖ ^ 2` when `W` has diameter bounded by `D`. -/
theorem integrable_sq_sub_of_bounded (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ} (ht : 1 ≤ t) {u : Ω → E}
    (hu_sm : StronglyMeasurable u) (hu_mem : ∀ ω, u ω ∈ W) :
    Integrable (fun ω ↦ ‖w t ω - u ω‖ ^ 2) μ := by
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  refine (integrable_const (D ^ 2)).mono'
    (((htraj.stronglyMeasurable_iterate ht).mono (ℱ.le t)).sub
      hu_sm |>.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hD (w t ω) (hw_mem t ht ω) (u ω) (hu_mem ω)
  have h2 : 0 ≤ ‖w t ω - u ω‖ := norm_nonneg _; gcongr

private lemma IsProjSgdTraj.integrable_sq_sub (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
    {u : E} (hu : u ∈ W) (hw1_int : Integrable (fun ω ↦ ‖w 1 ω - u‖ ^ 2) μ) :
    ∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖w t ω - u‖ ^ 2) μ := by
  intro t ht; induction t with
  | zero => omega
  | succ t ih =>
      rcases eq_or_lt_of_le ht with h1 | h1
      · simpa [show t + 1 = 1 by omega] using hw1_int
      · have ht1 : 1 ≤ t := by omega
        refine (((ih ht1).const_mul 2).add ((htraj.integrable_ghat_sq ht1).const_mul
            (2 * α t ^ 2))).mono' ((((htraj.stronglyMeasurable_iterate (by omega)).mono
              (ℱ.le (t + 1))).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
        simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, htraj.step_eq ht1 ω]
        exact metricProj_step_norm_sq_le hu (α t)

private lemma stronglyMeasurable_comp_of_continuousOn (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W) {g : Ω → E}
    (hg_sm : StronglyMeasurable g) (hg_mem : ∀ ω, g ω ∈ W) :
    StronglyMeasurable (fun ω ↦ F (g ω)) := by
  have hcomp : Continuous (fun x : E ↦ F (Optimization.metricProj W x)) :=
    hF_cont.comp_continuous (Optimization.continuous_metricProj W)
      (fun x ↦ Optimization.metricProj_mem hW_ne hW_closed hW_conv x)
  rw [show (fun ω ↦ F (g ω)) = fun ω ↦ F (Optimization.metricProj W (g ω)) from
    funext fun ω ↦ by rw [Optimization.metricProj_eq_self (hg_mem ω)]]
  exact hcomp.comp_stronglyMeasurable hg_sm

/-- Integrability of `fun ω ↦ F (v ω) - F (u ω)` for `W`-valued maps with `L²` subgradients. -/
theorem integrable_F_sub_of_gradF (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) {v u : Ω → E}
    (hv_sm : StronglyMeasurable v) (hu_sm : StronglyMeasurable u) (hv_mem : ∀ ω, v ω ∈ W)
    (hu_mem : ∀ ω, u ω ∈ W) (hv_grad : Integrable (fun ω ↦ ‖gradF (v ω)‖ ^ 2) μ)
    (hu_grad : Integrable (fun ω ↦ ‖gradF (u ω)‖ ^ 2) μ)
    (hdiff : Integrable (fun ω ↦ ‖v ω - u ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ F (v ω) - F (u ω)) μ := by
  refine ((hu_grad.add hv_grad).add hdiff).mono'
    ((stronglyMeasurable_comp_of_continuousOn hW_ne hW_closed hW_conv hF_cont hv_sm hv_mem).sub
      (stronglyMeasurable_comp_of_continuousOn hW_ne hW_closed hW_conv hF_cont hu_sm
        hu_mem)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hcs1 := abs_real_inner_le_norm (gradF (u ω)) (v ω - u ω)
  have hcs2 : |⟪gradF (v ω), u ω - v ω⟫_ℝ| ≤ ‖gradF (v ω)‖ * ‖v ω - u ω‖ := by
    simpa [norm_sub_rev] using abs_real_inner_le_norm (gradF (v ω)) (u ω - v ω)
  simp only [Real.norm_eq_abs, abs_le, Pi.add_apply]; constructor <;>
    nlinarith [hgrad (u ω) (hu_mem ω) (v ω) (hv_mem ω), hgrad (v ω) (hv_mem ω) (u ω) (hu_mem ω),
      (abs_le.mp hcs1).1, (abs_le.mp hcs1).2, (abs_le.mp hcs2).1, (abs_le.mp hcs2).2,
      sq_nonneg (‖gradF (u ω)‖ - ‖v ω - u ω‖), sq_nonneg (‖gradF (v ω)‖ - ‖v ω - u ω‖),
      sq_nonneg ‖gradF (u ω)‖, sq_nonneg ‖gradF (v ω)‖, sq_nonneg ‖v ω - u ω‖]

/-- Integrability of `fun ω ↦ F (w t ω) - F u` (`1 ≤ t`) against `u ∈ W` under a finite measure. -/
theorem IsProjSgdTraj.integrable_F_sub_const (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) [IsFiniteMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {u : E} (hu : u ∈ W) {t : ℕ} (ht : 1 ≤ t)
    (hsq : Integrable (fun ω ↦ ‖w t ω - u‖ ^ 2) μ) : Integrable (fun ω ↦ F (w t ω) - F u) μ :=
  integrable_F_sub_of_gradF hW_ne hW_closed hW_conv hF_cont hgrad
    ((htraj.stronglyMeasurable_iterate ht).mono (ℱ.le t)) stronglyMeasurable_const
    (htraj.mem_W hW_ne hW_closed hW_conv t ht) (fun _ ↦ hu)
    (htraj.integrable_sq_gradF ht) (integrable_const _) hsq

/-- Integrability of `fun ω ↦ F (w t ω) - F wStar` (`1 ≤ t`) on a bounded-diameter domain `W`. -/
theorem integrable_F_sub_of_diam (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) {D : ℝ}
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {wStar : E} (hwStar : wStar ∈ W)
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ F (w t ω) - F wStar) μ :=
  htraj.integrable_F_sub_const hW_ne hW_closed hW_conv hF_cont hgrad hwStar ht
    (integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj ht
      stronglyMeasurable_const (fun _ ↦ hwStar))

/-- Integrability of `fun ω ↦ F (∑ i ∈ s, a i • x i ω) - F w_ref` for convex combinations in `W`. -/
theorem integrable_convexComb_F_sub (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (x : ι → Ω → E) (ha_nn : ∀ i ∈ s, 0 ≤ a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hx_sm : ∀ i ∈ s, StronglyMeasurable (x i)) (hx_mem : ∀ i ∈ s, ∀ ω, x i ω ∈ W) {w_ref : E}
    (hw_ref : w_ref ∈ W) (hx_norm_int : ∀ i ∈ s, Integrable (fun ω ↦ ‖x i ω - w_ref‖) μ)
    (hx_F_int : ∀ i ∈ s, Integrable (fun ω ↦ F (x i ω) - F w_ref) μ) :
    Integrable (fun ω ↦ F (∑ i ∈ s, a i • x i ω) - F w_ref) μ := by
  have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ s, a i • x i ω) :=
    Finset.stronglyMeasurable_fun_sum s fun i hi ↦ (hx_sm i hi).const_smul _
  have hsum_mem : ∀ ω, ∑ i ∈ s, a i • x i ω ∈ W := fun ω ↦
    hW_conv.sum_mem ha_nn ha_sum fun i hi ↦ hx_mem i hi ω
  have hnorm_int : Integrable (fun ω ↦ ‖(∑ i ∈ s, a i • x i ω) - w_ref‖) μ := by
    refine (integrable_finsetSum s fun i hi ↦ (hx_norm_int i hi).const_mul (a i)).mono'
      (hsum_sm.sub stronglyMeasurable_const).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),
      show (∑ i ∈ s, a i • x i ω) - w_ref = ∑ i ∈ s, a i • (x i ω - w_ref) by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha_sum, one_smul]]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ by
      rw [norm_smul, Real.norm_of_nonneg (ha_nn i hi)])
  refine ((hnorm_int.const_mul ‖gradF w_ref‖).add (integrable_finsetSum s fun i hi ↦
      (hx_F_int i hi).norm.const_mul (a i))).mono'
    ((stronglyMeasurable_comp_of_continuousOn hW_ne hW_closed hW_conv hF_cont hsum_sm
      hsum_mem).sub stronglyMeasurable_const).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hlb : -(‖gradF w_ref‖ * ‖(∑ i ∈ s, a i • x i ω) - w_ref‖) ≤
      F (∑ i ∈ s, a i • x i ω) - F w_ref :=
    have hcs := abs_real_inner_le_norm (gradF w_ref) ((∑ i ∈ s, a i • x i ω) - w_ref)
    by linarith [hgrad w_ref hw_ref _ (hsum_mem ω), (abs_le.mp hcs).1]
  have hub : F (∑ i ∈ s, a i • x i ω) - F w_ref ≤ ∑ i ∈ s, a i * |F (x i ω) - F w_ref| := by
    have hmap := hF_conv.map_sum_le ha_nn ha_sum fun i hi ↦ hx_mem i hi ω
    refine ((sub_le_sub_right hmap (F w_ref)).trans_eq ?_).trans
      (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (ha_nn i hi))
    conv_lhs => rw [show F w_ref = ∑ i ∈ s, a i * F w_ref by rw [← Finset.sum_mul, ha_sum, one_mul]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring
  have hsum_nn : 0 ≤ ∑ i ∈ s, a i * |F (x i ω) - F w_ref| :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha_nn i hi) (abs_nonneg _)
  simp only [Real.norm_eq_abs, abs_le, Pi.add_apply]; constructor <;>
    linarith [mul_nonneg (norm_nonneg (gradF w_ref)) (norm_nonneg ((∑ i ∈ s, a i • x i ω) - w_ref))]

omit [CompleteSpace E] in
private lemma integrable_inner_sq_dom {f g : Ω → E} (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  refine (hf_sq.add hg_sq).mono'
    ((innerSL ℝ).continuous₂.comp_aestronglyMeasurable₂ hf_meas hg_meas)
    (Eventually.of_forall fun ω ↦ ?_)
  have hcs : ‖⟪f ω, g ω⟫_ℝ‖ ≤ ‖f ω‖ * ‖g ω‖ := by simpa using abs_real_inner_le_norm (f ω) (g ω)
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Single-step expected squared-distance descent relative to an `ℱ t`-measurable `W`-valued `u`. -/
theorem single_step_projected_descent_rv (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t)
    {u : Ω → E} (hu_sm : StronglyMeasurable[ℱ t] u) (hu_mem : ∀ ω, u ω ∈ W)
    (hw_u_int : Integrable (fun ω ↦ ‖w t ω - u ω‖ ^ 2) μ)
    (hu_grad : Integrable (fun ω ↦ ‖gradF (u ω)‖ ^ 2) μ) :
    ∫ ω, ‖w (t + 1) ω - u ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖w t ω - u ω‖ ^ 2 ∂μ - 2 * α t * ∫ ω, (F (w t ω) - F (u ω)) ∂μ + α t ^ 2 * G ^ 2 := by
  have h := isProjSgdTraj_iff.mp htraj; have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  have hw_t_sm := h.2.2.1 t ht; have hghat_sq_int := h.2.2.2.2.1 t ht
  have hgrad_sq_int := htraj.integrable_sq_gradF ht
  have hdiff_sm : StronglyMeasurable[ℱ t] (fun ω ↦ w t ω - u ω) := hw_t_sm.sub hu_sm
  have hinner_ghat_int : Integrable (fun ω ↦ ⟪ghat t ω, w t ω - u ω⟫_ℝ) μ :=
    integrable_inner_sq_dom (h.2.2.2.1 t ht) (hdiff_sm.mono (ℱ.le t)).aestronglyMeasurable
      hghat_sq_int hw_u_int
  have hnext_int : Integrable (fun ω ↦ ‖w (t + 1) ω - u ω‖ ^ 2) μ :=
    ((hw_u_int.const_mul 2).add (hghat_sq_int.const_mul (2 * α t ^ 2))).mono'
      ((((h.2.2.1 (t + 1) (by omega)).mono (ℱ.le (t + 1))).sub
        (hu_sm.mono (ℱ.le t))).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, h.2.1 t ht ω]
        exact metricProj_step_norm_sq_le (hu_mem ω) (α t))
  have hpt (ω : Ω) : ‖w (t + 1) ω - u ω‖ ^ 2 ≤
      ‖w t ω - u ω‖ ^ 2 - 2 * α t * ⟪ghat t ω, w t ω - u ω⟫_ℝ + α t ^ 2 * ‖ghat t ω‖ ^ 2 := by
    have hnorm : ‖w (t + 1) ω - u ω‖ ≤ ‖(w t ω - u ω) - α t • ghat t ω‖ := by
      rw [h.2.1 t ht ω]; exact metricProj_step_norm_le (hu_mem ω) (α t)
    have hsq : ‖w (t + 1) ω - u ω‖ ^ 2 ≤ ‖(w t ω - u ω) - α t • ghat t ω‖ ^ 2 := by gcongr
    rwa [norm_sub_sq_real (w t ω - u ω), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, ← mul_assoc, real_inner_comm (ghat t ω) (w t ω - u ω)] at hsq
  have h12_int : Integrable (fun ω ↦ ‖w t ω - u ω‖ ^ 2 -
      2 * α t * ⟪ghat t ω, w t ω - u ω⟫_ℝ) μ := hw_u_int.sub (hinner_ghat_int.const_mul (2 * α t))
  have hint1 : ∫ ω, ‖w (t + 1) ω - u ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖w t ω - u ω‖ ^ 2 ∂μ -
      2 * α t * ∫ ω, ⟪ghat t ω, w t ω - u ω⟫_ℝ ∂μ + α t ^ 2 * ∫ ω, ‖ghat t ω‖ ^ 2 ∂μ :=
    (integral_mono hnext_int (f := fun ω ↦ ‖w (t + 1) ω - u ω‖ ^ 2)
      (g := fun ω ↦ (‖w t ω - u ω‖ ^ 2 - 2 * α t * ⟪ghat t ω, w t ω - u ω⟫_ℝ) +
        α t ^ 2 * ‖ghat t ω‖ ^ 2) (h12_int.add (hghat_sq_int.const_mul (α t ^ 2))) hpt).trans_eq
      (by rw [integral_add h12_int (hghat_sq_int.const_mul (α t ^ 2)),
        integral_sub hw_u_int (hinner_ghat_int.const_mul (2 * α t)),
        integral_const_mul, integral_const_mul])
  have hce_inner : ∫ ω, ⟪ghat t ω, w t ω - u ω⟫_ℝ ∂μ =
      ∫ ω, ⟪gradF (w t ω), w t ω - u ω⟫_ℝ ∂μ :=
    (integral_condExp (ℱ.le t)).symm.trans ((integral_congr_ae
      (condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) (m := ℱ t) (μ := μ)
        hdiff_sm.aestronglyMeasurable hinner_ghat_int (htraj.integrable_ghat ht))).trans
      (integral_congr_ae ((h.2.2.2.2.2.1 t ht).mono fun ω hω ↦ by dsimp only; rw [hω]; rfl)))
  have hgrad_sm : AEStronglyMeasurable (fun ω ↦ gradF (w t ω)) μ :=
    (stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable.congr (h.2.2.2.2.2.1 t ht)
  have hsubgrad_int : ∫ ω, (F (w t ω) - F (u ω)) ∂μ ≤ ∫ ω, ⟪gradF (w t ω), w t ω - u ω⟫_ℝ ∂μ :=
    integral_mono (integrable_F_sub_of_gradF hW_ne hW_closed hW_conv hF_cont hgrad
      (hw_t_sm.mono (ℱ.le t)) (hu_sm.mono (ℱ.le t)) (hw_mem t ht) hu_mem hgrad_sq_int hu_grad
      hw_u_int) (integrable_inner_sq_dom hgrad_sm (hdiff_sm.mono (ℱ.le t)).aestronglyMeasurable
      hgrad_sq_int hw_u_int) fun ω ↦ by
      have h1 := hgrad (w t ω) (hw_mem t ht ω) (u ω) (hu_mem ω)
      rw [show u ω - w t ω = -(w t ω - u ω) by abel, inner_neg_right] at h1; linarith
  nlinarith [h.2.2.2.2.2.2 t ht, sq_nonneg (α t)]

/-- Single-step expected squared-distance descent relative to `u ∈ W` (`1 ≤ t`, `0 ≤ α t`). -/
theorem single_step_projected_descent (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t)
    {u : E} (hu : u ∈ W) (hw_u_int : Integrable (fun ω ↦ ‖w t ω - u‖ ^ 2) μ) :
    ∫ ω, ‖w (t + 1) ω - u‖ ^ 2 ∂μ ≤
      ∫ ω, ‖w t ω - u‖ ^ 2 ∂μ - 2 * α t * ∫ ω, (F (w t ω) - F u) ∂μ + α t ^ 2 * G ^ 2 :=
  single_step_projected_descent_rv hW_ne hW_closed hW_conv hF_cont hgrad htraj ht hα
    stronglyMeasurable_const (fun _ ↦ hu) hw_u_int (integrable_const _)

/-- Cumulative expected suboptimality bound relative to an `ℱ a`-measurable `W`-valued `u`. -/
theorem sum_Icc_F_sub_rv_le (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) {D : ℝ}
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {a T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T)
    {u : Ω → E} (hu_sm : StronglyMeasurable[ℱ a] u) (hu_mem : ∀ ω, u ω ∈ W)
    (hu_grad : Integrable (fun ω ↦ ‖gradF (u ω)‖ ^ 2) μ) :
    ∑ t ∈ Finset.Icc a T, ∫ ω, (F (w t ω) - F (u ω)) ∂μ ≤
      (∫ ω, ‖w a ω - u ω‖ ^ 2 ∂μ) / (2 * α a) +
        (D ^ 2 / (2 * c)) * (Real.sqrt (T : ℝ) - Real.sqrt (a : ℝ)) +
        (G ^ 2 / 2) * ∑ t ∈ Finset.Icc a T, α t := by
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  have hw_u_int : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖w t ω - u ω‖ ^ 2) μ := fun t ht ↦
    integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj ht (hu_sm.mono (ℱ.le a)) hu_mem
  have hw_u_le : ∀ t, 1 ≤ t → ∫ ω, ‖w t ω - u ω‖ ^ 2 ∂μ ≤ D ^ 2 := fun t ht ↦
    (integral_mono (hw_u_int t ht) (integrable_const (D ^ 2)) fun ω ↦ by
      have h1 := hD (w t ω) (hw_mem t ht ω) (u ω) (hu_mem ω)
      have h2 : 0 ≤ ‖w t ω - u ω‖ := norm_nonneg _; gcongr).trans_eq (by simp)
  let d : ℕ → ℝ := fun t ↦ ∫ ω, ‖w t ω - u ω‖ ^ 2 ∂μ; let b : ℕ → ℝ := fun t ↦ (2 * α t)⁻¹
  have hα_pos : ∀ t, 1 ≤ t → 0 < α t := fun t ht ↦ by
    rw [hα t ht]; exact div_pos hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))
  have hstep : ∀ t ∈ Finset.Icc a T,
      ∫ ω, (F (w t ω) - F (u ω)) ∂μ ≤ b t * (d t - d (t + 1)) + (G ^ 2 / 2) * α t := by
    intro t ht; simp only [Finset.mem_Icc] at ht; have ht1 : 1 ≤ t := by omega
    have hαt := hα_pos t ht1; have h2α : 0 < 2 * α t := by positivity
    have hdesc := single_step_projected_descent_rv hW_ne hW_closed hW_conv hF_cont hgrad htraj
      ht1 hαt.le (hu_sm.mono (ℱ.mono ht.1)) hu_mem (hw_u_int t ht1) hu_grad
    have hdiv := div_le_div_of_nonneg_right
      (show (2 * α t) * ∫ ω, (F (w t ω) - F (u ω)) ∂μ ≤ (d t - d (t + 1)) + α t ^ 2 * G ^ 2
        by dsimp [d]; linarith) h2α.le
    rw [mul_div_cancel_left₀ _ h2α.ne'] at hdiv
    exact hdiv.trans_eq (by dsimp [b]; field_simp [hαt.ne'])
  have hsum := (Finset.sum_le_sum hstep).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
  have habel := abel_sum_Icc_le haT ha b d
    (inv_nonneg.mpr (mul_nonneg zero_le_two (hα_pos T (by omega)).le))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_eq : ∀ t, 1 ≤ t → b t = Real.sqrt (t : ℝ) / (2 * c) := fun t ht ↦ by
    dsimp [b]; rw [hα t ht]; field_simp [hc.ne']
  have htail_le : ∑ t ∈ Finset.Icc (a + 1) T, d t * (b t - b (t - 1)) ≤
      (D ^ 2 / (2 * c)) * (Real.sqrt (T : ℝ) - Real.sqrt (a : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun t ↦ D ^ 2 * (b t - b (t - 1))) fun t ht ↦ ?_).trans_eq ?_
    · simp only [Finset.mem_Icc] at ht; refine mul_le_mul_of_nonneg_right (hw_u_le t (by omega)) ?_
      rw [hb_eq t (by omega), hb_eq (t - 1) (by omega)]; exact sub_nonneg.mpr
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t 1))
          (by positivity))
    · rw [← Finset.mul_sum, Finset.sum_congr rfl (fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht; rw [hb_eq t (by omega), hb_eq (t - 1) (by omega)]),
        sum_Icc_sub_pred_eq haT (fun t ↦ Real.sqrt (t : ℝ) / (2 * c))]; ring
  linarith [show b a * d a = (∫ ω, ‖w a ω - u ω‖ ^ 2 ∂μ) / (2 * α a) by dsimp [b, d]; ring]

/-- Cumulative expected suboptimality bound `(√T / 2) * (D ^ 2 / c + 2 * c * G ^ 2)` on `[a, T]`. -/
theorem sum_Icc_F_sub_wStar_le (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {F : E → ℝ} (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) {D : ℝ}
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {a T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T)
    {wStar : E} (hwStar : wStar ∈ W) :
    ∑ t ∈ Finset.Icc a T, ∫ ω, (F (w t ω) - F wStar) ∂μ ≤
      (Real.sqrt (T : ℝ) / 2) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  have hsum := sum_Icc_F_sub_rv_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα ha haT
    stronglyMeasurable_const (fun _ ↦ hwStar) (integrable_const _)
  have hw_a_le : ∫ ω, ‖w a ω - wStar‖ ^ 2 ∂μ ≤ D ^ 2 :=
    (integral_mono (integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj ha
      stronglyMeasurable_const (fun _ ↦ hwStar)) (integrable_const (D ^ 2)) fun ω ↦ by
      have h1 := hD (w a ω) (hw_mem a ha ω) wStar hwStar
      have h2 : 0 ≤ ‖w a ω - wStar‖ := norm_nonneg _; gcongr).trans_eq (by simp)
  have hαa : 0 < α a := by rw [hα a ha]; exact div_pos hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha))
  have hdiv := (div_le_div_of_nonneg_right hw_a_le (by positivity : 0 ≤ 2 * α a)).trans_eq
    (by rw [hα a ha]; field_simp [hc.ne'] : D ^ 2 / (2 * α a) = (D ^ 2 / (2 * c)) * Real.sqrt a)
  have hα_sum_le : ∑ t ∈ Finset.Icc a T, α t ≤ 2 * c * Real.sqrt (T : ℝ) := by
    rw [show ∑ t ∈ Finset.Icc a T, α t = c * ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ))⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht; rw [hα t (by omega), div_eq_mul_inv]]
    nlinarith [sum_Icc_inv_sqrt_le ha haT]
  nlinarith [sq_nonneg G, show (D ^ 2 / (2 * c)) * Real.sqrt (T : ℝ) +
    (G ^ 2 / 2) * (2 * c * Real.sqrt (T : ℝ)) =
    (Real.sqrt (T : ℝ) / 2) * (D ^ 2 / c + 2 * c * G ^ 2) by ring]

/-- Expected Jensen upper bound for `fwaIterate` over `1 ≤ k ≤ T` when `0 ≤ ρ j` on
`Finset.Icc 1 k` and `∑ j ∈ Finset.Icc 1 k, ρ j = k`. -/
theorem fwa_jensen_integral_le (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) [IsProbabilityMeasure μ]
    (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {T k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T)
    {ρ : ℕ → ℝ} (hρ_nonneg : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j)
    (hρ_sum : ∑ j ∈ Finset.Icc 1 k, ρ j = k) {w_ref : E} (hw_ref : w_ref ∈ W)
    (hw1_int : Integrable (fun ω ↦ ‖w 1 ω - w_ref‖ ^ 2) μ) :
    ∫ ω, (F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref) ∂μ ≤
      ∑ t ∈ Finset.Icc (T - k + 1) T,
        ((k : ℝ)⁻¹ * ρ (t - (T - k))) * ∫ ω, (F (w t ω) - F w_ref) ∂μ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  have hsq_int := htraj.integrable_sq_sub hw_ref hw1_int
  have hF_t_int : ∀ t, 1 ≤ t → Integrable (fun ω ↦ F (w t ω) - F w_ref) μ := fun t ht ↦
    htraj.integrable_F_sub_const hW_ne hW_closed hW_conv hF_cont hgrad hw_ref ht (hsq_int t ht)
  let a : ℕ → ℝ := fun t ↦ (k : ℝ)⁻¹ * ρ (t - (T - k))
  have ha_nn : ∀ t ∈ Finset.Icc (T - k + 1) T, 0 ≤ a t := fun t ht ↦ by
    simp only [Finset.mem_Icc] at ht; exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (hρ_nonneg _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hbij : ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) = ∑ j ∈ Finset.Icc 1 k, ρ j :=
    Finset.sum_bij (fun t _ ↦ t - (T - k))
      (fun _ ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
      (fun _ ht₁ _ ht₂ _ ↦ by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun j hj ↦ ⟨T - k + j, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega,
        by simp only [Finset.mem_Icc] at hj; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have ha_sum : ∑ t ∈ Finset.Icc (T - k + 1) T, a t = 1 := by
    dsimp [a]; rw [← Finset.mul_sum, hbij, hρ_sum, inv_mul_cancel₀ hk_pos.ne']
  have hfwa_eq : ∀ ω, fwaIterate (fun t ↦ w t ω) ρ T k =
      ∑ t ∈ Finset.Icc (T - k + 1) T, a t • w t ω := fun ω ↦ by
    rw [fwaIterate_eq_sum_Icc _ _ hkT, Finset.smul_sum]; simp_rw [smul_smul]; rfl
  have hjensen : ∀ ω, F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref ≤
      ∑ t ∈ Finset.Icc (T - k + 1) T, a t * (F (w t ω) - F w_ref) := fun ω ↦ by
    have hmap := hF_conv.map_sum_le ha_nn ha_sum
      (fun t ht ↦ hw_mem t (by simp only [Finset.mem_Icc] at ht; omega) ω)
    rw [hfwa_eq ω]; refine (sub_le_sub_right hmap (F w_ref)).trans_eq ?_
    conv_lhs => rw [show F w_ref = ∑ t ∈ Finset.Icc (T - k + 1) T, a t * F w_ref by
      rw [← Finset.sum_mul, ha_sum, one_mul]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring
  have hfwa_int : Integrable (fun ω ↦ F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref) μ := by
    rw [show (fun ω ↦ F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref) =
        fun ω ↦ F (∑ t ∈ Finset.Icc (T - k + 1) T, a t • w t ω) - F w_ref from
      funext fun ω ↦ by rw [hfwa_eq ω]]
    refine integrable_convexComb_F_sub hW_ne hW_closed hW_conv hF_conv hF_cont hgrad _ a w ha_nn
      ha_sum (fun t ht ↦ (htraj.stronglyMeasurable_iterate
        (by simp only [Finset.mem_Icc] at ht; omega)).mono (ℱ.le t))
      (fun t ht ↦ hw_mem t (by simp only [Finset.mem_Icc] at ht; omega)) hw_ref (fun t ht ↦ ?_)
      (fun t ht ↦ hF_t_int t (by simp only [Finset.mem_Icc] at ht; omega))
    have ht1 : 1 ≤ t := by simp only [Finset.mem_Icc] at ht; omega
    refine ((integrable_const (1 : ℝ)).add (hsq_int t ht1)).mono'
      (((htraj.stronglyMeasurable_iterate ht1).mono
        (ℱ.le t)).sub stronglyMeasurable_const).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (‖w t ω - w_ref‖ - 1)])
  refine (integral_mono hfwa_int (integrable_finsetSum _ fun t ht ↦
    (hF_t_int t (by simp only [Finset.mem_Icc] at ht; omega)).const_mul _) hjensen).trans_eq ?_
  rw [integral_finsetSum _ fun t ht ↦
    (hF_t_int t (by simp only [Finset.mem_Icc] at ht; omega)).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- General weighted FWA suboptimality bound along a projected SGD trajectory: for convex
continuous `F` on nonempty closed convex `W` with subgradient map `gradF`, `1 < T`, `1 ≤ k ≤ T / 2`,
positive step sizes `α t` (`1 ≤ t`), non-negative weights `0 ≤ ρ j` on `Finset.Icc 1 k` satisfying
`∑ j ∈ Finset.Icc 1 k, ρ j = k`, and `w_ref ∈ W` with `Integrable (fun ω ↦ ‖w 1 ω - w_ref‖ ^ 2) μ`,
the expected suboptimality of `fwaIterate (fun t ↦ w t ω) ρ T k` relative to `w_ref` is bounded by
the boundary distance term, summation-by-parts difference sum, and second-moment variance sum. -/
theorem fwa_projectedSgd_prop_convergence (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {F : E → ℝ} (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) [IsProbabilityMeasure μ]
    {ρ : ℕ → ℝ} (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {T k : ℕ} (hT : 1 < T)
    (hk1 : 1 ≤ k) (hkT : k ≤ T / 2) (hα_pos : ∀ t, 1 ≤ t → 0 < α t)
    (hρ_nonneg : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j) (hρ_sum : ∑ j ∈ Finset.Icc 1 k, ρ j = k)
    {w_ref : E} (hw_ref : w_ref ∈ W) (hw1_int : Integrable (fun ω ↦ ‖w 1 ω - w_ref‖ ^ 2) μ) :
    ∫ ω, (F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref) ∂μ ≤
      (ρ 1 * ∫ ω, ‖w (T - k + 1) ω - w_ref‖ ^ 2 ∂μ) / (2 * (k : ℝ) * α (T - k + 1)) +
        ∑ t ∈ Finset.Icc (T - k + 2) T, (∫ ω, ‖w t ω - w_ref‖ ^ 2 ∂μ) *
          (ρ (t - (T - k)) / (2 * (k : ℝ) * α t) -
            ρ (t - (T - k + 1)) / (2 * (k : ℝ) * α (t - 1))) +
        (G ^ 2 / (2 * (k : ℝ))) * ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * α t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsq_int := htraj.integrable_sq_sub hw_ref hw1_int
  have hint_jensen := fwa_jensen_integral_le hW_ne hW_closed hW_conv hF_conv hF_cont hgrad
    htraj hk1 (by omega : k ≤ T) hρ_nonneg hρ_sum hw_ref hw1_int
  let d : ℕ → ℝ := fun t ↦ ∫ ω, ‖w t ω - w_ref‖ ^ 2 ∂μ
  let c : ℕ → ℝ := fun t ↦ ρ (t - (T - k)) / (2 * (k : ℝ) * α t)
  have hstep : ∀ t ∈ Finset.Icc (T - k + 1) T,
      ((k : ℝ)⁻¹ * ρ (t - (T - k))) * ∫ ω, (F (w t ω) - F w_ref) ∂μ ≤
        c t * (d t - d (t + 1)) + (G ^ 2 / (2 * (k : ℝ))) * (ρ (t - (T - k)) * α t) := by
    intro t ht; have ht1 : 1 ≤ t := by simp only [Finset.mem_Icc] at ht; omega
    have hαt : 0 < α t := hα_pos t ht1; have h2α : 0 < 2 * α t := by positivity
    have hdesc := single_step_projected_descent hW_ne hW_closed hW_conv hF_cont hgrad htraj ht1
      hαt.le hw_ref (hsq_int t ht1)
    have hdiv := div_le_div_of_nonneg_right
      (show (2 * α t) * ∫ ω, (F (w t ω) - F w_ref) ∂μ ≤ (d t - d (t + 1)) + α t ^ 2 * G ^ 2
        by dsimp [d]; linarith) h2α.le
    rw [mul_div_cancel_left₀ _ h2α.ne'] at hdiv
    exact (mul_le_mul_of_nonneg_left hdiv (mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (hρ_nonneg _ (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at ht; omega,
        by simp only [Finset.mem_Icc] at ht; omega⟩)))).trans_eq
      (by dsimp [c]; field_simp [hk_pos.ne', hαt.ne'])
  have hsum_step := (Finset.sum_le_sum hstep).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
  have habel := abel_sum_Icc_le (a := T - k + 1) (b := T) (by omega) (by omega) c d
    (div_nonneg (hρ_nonneg _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (mul_nonneg (mul_nonneg zero_le_two hk_pos.le) (hα_pos T (by omega)).le))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hca : c (T - k + 1) * d (T - k + 1) =
      (ρ 1 * ∫ ω, ‖w (T - k + 1) ω - w_ref‖ ^ 2 ∂μ) / (2 * (k : ℝ) * α (T - k + 1)) := by
    dsimp [c, d]; rw [show T - k + 1 - (T - k) = 1 by omega]; ring
  have htail_eq : ∑ t ∈ Finset.Icc (T - k + 1 + 1) T, d t * (c t - c (t - 1)) =
      ∑ t ∈ Finset.Icc (T - k + 2) T, (∫ ω, ‖w t ω - w_ref‖ ^ 2 ∂μ) *
        (ρ (t - (T - k)) / (2 * (k : ℝ) * α t) -
          ρ (t - (T - k + 1)) / (2 * (k : ℝ) * α (t - 1))) := by
    rw [show T - k + 1 + 1 = T - k + 2 by omega]; exact Finset.sum_congr rfl fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht; dsimp [c, d]
      rw [show t - 1 - (T - k) = t - (T - k + 1) by omega]
  linarith

end ProjectedSgdSetup

private noncomputable def propCounterFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t ≤ 1 then ⊥ else inferInstance
  mono' _ _ _ := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs <;> [exact bot_le; exact le_rfl]

private noncomputable def propCounterPair (α : ℕ → ℝ) : ℕ → Bool → ℝ × ℝ
  | 0, _ => (10, 0)
  | 1, b => (10, if b then 1 else -1)
  | t + 2, b =>
      let wNext := Optimization.metricProj (Set.Icc (9 : ℝ) 11)
        ((propCounterPair α (t + 1) b).1 - α (t + 1) • (propCounterPair α (t + 1) b).2)
      (wNext, wNext - 10)

/-- Non-degenerate stochastic counterexample showing that the inequality of
`fwa_projectedSgd_prop_convergence` fails when `∑ j ∈ Finset.Icc 1 k, ρ j = k` is omitted: on
`Ω = Bool` under `ProbabilityTheory.uniformOn Set.univ`, `W = Set.Icc 9 11` (`D = 2 > 0`),
`F x = (1 / 2) * (x - 10) ^ 2`, `gradF x = x - 10`, `w_ref = 10`, `G = 1`, `α t = 1 / Real.sqrt t`,
`T = 4`, `k = 2`, `ρ j = if j = 2 then 1 else 0`, and a random trajectory (`ghat 1 true ≠
ghat 1 false`, `w 2 true ≠ w 2 false`), the right-hand side is `≤ 5 / 8 < 81 / 8 ≤` left-hand side.
-/
theorem not_fwa_projectedSgd_prop_without_sum_eq :
    ∃ (W : Set ℝ) (F gradF : ℝ → ℝ) (μ : Measure Bool)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (α : ℕ → ℝ)
      (w ghat : ℕ → Bool → ℝ) (ρ : ℕ → ℝ) (D G : ℝ) (T k : ℕ) (w_ref : ℝ),
      IsProbabilityMeasure μ ∧ ghat 1 true ≠ ghat 1 false ∧ w 2 true ≠ w 2 false ∧
      W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ ConvexOn ℝ W F ∧ ContinuousOn F W ∧
      (∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) ∧
      (∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) ∧ 0 < D ∧ 0 < G ∧ IsProjSgdTraj W μ ℱ α w ghat gradF G ∧
      1 < T ∧ 1 ≤ k ∧ k ≤ T / 2 ∧ (∀ t, 1 ≤ t → α t = 1 / Real.sqrt (t : ℝ)) ∧
      (∀ t, 1 ≤ t → 0 < α t) ∧ (∀ j ∈ Finset.Icc 1 k, ρ j = 0 ∨ ρ j = 1) ∧
      (∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j) ∧ w_ref ∈ W ∧ Integrable (fun ω ↦ ‖w 1 ω - w_ref‖ ^ 2) μ ∧
      (ρ 1 * ∫ ω, ‖w (T - k + 1) ω - w_ref‖ ^ 2 ∂μ) / (2 * (k : ℝ) * α (T - k + 1)) +
        ∑ t ∈ Finset.Icc (T - k + 2) T, (∫ ω, ‖w t ω - w_ref‖ ^ 2 ∂μ) *
          (ρ (t - (T - k)) / (2 * (k : ℝ) * α t) -
            ρ (t - (T - k + 1)) / (2 * (k : ℝ) * α (t - 1))) +
        (G ^ 2 / (2 * (k : ℝ))) * ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * α t <
      ∫ ω, (F (fwaIterate (fun t ↦ w t ω) ρ T k) - F w_ref) ∂μ := by
  let W : Set ℝ := Set.Icc 9 11; let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 10) ^ 2
  let gradF : ℝ → ℝ := fun x ↦ x - 10; let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (t : ℝ)
  let μ0 : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hμ0 : IsProbabilityMeasure μ0 := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let w : ℕ → Bool → ℝ := fun t b ↦ (propCounterPair α t b).1
  let ghat : ℕ → Bool → ℝ := fun t b ↦ (propCounterPair α t b).2
  let ρ : ℕ → ℝ := fun j ↦ if j = 2 then 1 else 0
  have h10W : (10 : ℝ) ∈ W := ⟨by norm_num, by norm_num⟩
  have hW_ne : W.Nonempty := ⟨10, h10W⟩; have hW_conv : Convex ℝ W := convex_Icc 9 11
  have htraj : IsProjSgdTraj W μ0 propCounterFiltration α w ghat gradF 1 := by
    rw [isProjSgdTraj_iff]
    refine ⟨fun _ ↦ h10W, fun t ht _ ↦ by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩; rfl,
      ?_, fun _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable,
      fun _ _ ↦ Integrable.of_finite, ?_, ?_⟩
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · exact stronglyMeasurable_const
      · rw [show propCounterFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega)]; exact (Measurable.of_discrete).stronglyMeasurable
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [show propCounterFiltration 1 = ⊥ from rfl, condExp_bot]
        refine Eventually.of_forall fun _ ↦ ?_
        have hmeas_b : ∀ x : Bool, μ0.real {x} = 1 / 2 := fun x ↦ by
          dsimp [μ0]; rw [measureReal_def, ProbabilityTheory.uniformOn_univ]; simp
        rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hmeas_b true, hmeas_b false]
        dsimp [w, ghat, gradF, propCounterPair]; norm_num
      · rw [show propCounterFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega), condExp_of_stronglyMeasurable
          (le_rfl : (inferInstance : MeasurableSpace Bool) ≤ _)
          (Measurable.of_discrete).stronglyMeasurable Integrable.of_finite]
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        exact Eventually.of_forall fun _ ↦ rfl
    · intro t ht
      refine (integral_mono Integrable.of_finite (integrable_const ((1 : ℝ) ^ 2))
        fun b ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      rcases eq_or_lt_of_le ht with rfl | hgt
      · cases b <;> simp [ghat, propCounterPair]
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        have hm : w (s + 2) b ∈ W := Optimization.metricProj_mem hW_ne isClosed_Icc hW_conv _
        have habs : |w (s + 2) b - 10| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        change ‖w (s + 2) b - 10‖ ^ 2 ≤ 1 ^ 2
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (w (s + 2) b - 10)]
  refine ⟨W, F, gradF, μ0, propCounterFiltration, α, w, ghat, ρ, 2, 1, 4, 2, 10, hμ0,
    by dsimp [ghat, propCounterPair]; norm_num, ?_, hW_ne, isClosed_Icc, hW_conv, ?_,
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn,
    fun u _ v _ ↦ by dsimp [F, gradF]; simp only [conj_trivial]; nlinarith [sq_nonneg (v - u)],
    fun u hu v hv ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2],
    by norm_num, zero_lt_one, htraj, by omega, by omega, by omega,
    fun _ _ ↦ rfl, fun t ht ↦ div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)),
    fun j _ ↦ by dsimp [ρ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
    fun j _ ↦ by dsimp [ρ]; split_ifs <;> norm_num, h10W, Integrable.of_finite, ?_⟩
  · have hw2 : ∀ b : Bool, w 2 b = 10 - ghat 1 b := fun b ↦ by
      change Optimization.metricProj W (10 - α 1 • ghat 1 b) = _
      rw [show α 1 = 1 by simp [α], one_smul]; exact Optimization.metricProj_eq_self
        (by cases b <;> simp [W, ghat, propCounterPair] <;> norm_num)
    rw [hw2 true, hw2 false]; dsimp [ghat, propCounterPair]; norm_num
  · refine ⟨hW_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩; dsimp [F]
    rw [show a * x + b * y - 10 = a * x + b * y - (a + b) * 10 by rw [hab, one_mul]]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
      show a * ((1 / 2 : ℝ) * (x - 10) ^ 2) + b * ((1 / 2 : ℝ) * (y - 10) ^ 2) -
        (1 / 2 : ℝ) * (a * x + b * y - (a + b) * 10) ^ 2 =
        (1 / 2 : ℝ) * a * b * ((x - y) ^ 2) +
          (1 / 2 : ℝ) * (1 - a - b) * (a * (x - 10) ^ 2 + b * (y - 10) ^ 2) by ring]
  · have hw4_mem : ∀ b : Bool, w 4 b ∈ W := htraj.mem_W hW_ne isClosed_Icc hW_conv 4 (by omega)
    have hα4 : α 4 = 1 / 2 := by
      dsimp [α]; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hw4_sq : ∫ b, ‖w 4 b - 10‖ ^ 2 ∂μ0 ≤ 1 :=
      (integral_mono Integrable.of_finite (integrable_const (1 : ℝ)) fun b ↦ by
        have habs : |w 4 b - 10| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hw4_mem b).1], by linarith [(hw4_mem b).2]⟩
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (w 4 b - 10)]).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hrhs : (ρ 1 * ∫ b, ‖w (4 - 2 + 1) b - 10‖ ^ 2 ∂μ0) / (2 * (2 : ℝ) * α (4 - 2 + 1)) +
        ∑ t ∈ Finset.Icc (4 - 2 + 2) 4, (∫ b, ‖w t b - 10‖ ^ 2 ∂μ0) *
          (ρ (t - (4 - 2)) / (2 * (2 : ℝ) * α t) -
            ρ (t - (4 - 2 + 1)) / (2 * (2 : ℝ) * α (t - 1))) +
        ((1 : ℝ) ^ 2 / (2 * (2 : ℝ))) * ∑ t ∈ Finset.Icc (4 - 2 + 1) 4, ρ (t - (4 - 2)) * α t ≤
        5 / 8 := by
      rw [show (Finset.Icc (4 - 2 + 2) 4 : Finset ℕ) = {4} by decide, Finset.sum_singleton,
        show (Finset.Icc (4 - 2 + 1) 4 : Finset ℕ) = {3, 4} by decide, Finset.sum_pair (by decide)]
      simp only [show 4 - (4 - 2) = 2 by omega, show 4 - (4 - 2 + 1) = 1 by omega,
        show ρ 1 = 0 by simp [ρ], show ρ 2 = 1 by simp [ρ], zero_mul, zero_div, zero_add,
        sub_zero, hα4]; linarith
    have hlhs : (81 / 8 : ℝ) ≤ ∫ b, (F (fwaIterate (fun t ↦ w t b) ρ 4 2) - F 10) ∂μ0 := by
      refine (le_of_eq (by rw [integral_const, probReal_univ, one_smul])).trans
        (integral_mono (integrable_const (81 / 8 : ℝ)) Integrable.of_finite fun b ↦ ?_)
      rw [show fwaIterate (fun t ↦ w t b) ρ 4 2 = (1 / 2 : ℝ) * w 4 b by
        rw [fwaIterate_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
          Finset.sum_pair (by decide)]; simp [ρ]]
      dsimp [F]; nlinarith [(hw4_mem b).2, sq_nonneg (11 - w 4 b)]
    linarith

end Papers.arxiv_2411_13169
