module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_01959.FiniteSum.Algorithm
public import Papers.arxiv_2406_01959.FiniteSum.Recursion

import PaperLib.Probability.StochasticApproximation.RandomizedStopping
import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Independence.InfinitePi

/-!
# Adaptive Variance Reduction for Non-Convex Finite-Sum Optimization (SAG-STORM)

Lean 4 formalization under standard Lean axioms of Section 5 and Appendix D (absorption lemmas and
Theorem 4) of Wei Jiang, Sifan Yang, Yibo Wang, and Lijun Zhang, *Adaptive Variance Reduction for
Stochastic Optimization under Weaker Assumptions* (`arXiv:2406.01959v2`).

## Main declarations

* `sagStormCubicConst`, `sagStormQuadConst`, `sagStormErrCoeff`, `sagStorm_cubic_absorb`,
  `sagStorm_quad_absorb`, `sagStorm_err_absorb`: Appendix D Young-decoupled absorption lemmas.
* `sagStormC3`, `sagStormRateConst`, `sagStorm_rate_explicit`, `sagStorm_rate`,
  `sagStorm_nonconvex_witness`: Theorem 4 (`thm:main_2`) and concrete non-convex `n = 2` witness.

## Source correspondence

Anchored to `neurips_2024.tex` (`Section 5` / `Appendix D`):
`alg:fs`, `ass:finite`, `asm:stochastic4++`, Lemma `SAG`, absorption lemmas, and Theorem 4
(`thm:main_2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 4. Appendix D adaptive power-sum absorption lemmas -/

section AbsorptionLemmas

/-- Young-decoupled constant for the cubic adaptive power sum `K * ∑ (η_t^3 / β) a_t`. -/
noncomputable def sagStormCubicConst (α K ε : ℝ) : ℝ :=
  ((2 * α) / (1 - α)) * ((1 - 3 * α) / ((1 - α) * ε)) ^ ((1 - 3 * α) / (2 * α)) *
    (K / (1 - 3 * α)) ^ ((1 - α) / (2 * α))
/-- Definitional formula for `sagStormCubicConst`. -/
theorem sagStormCubicConst_def (α K ε : ℝ) : sagStormCubicConst α K ε =
    ((2 * α) / (1 - α)) * ((1 - 3 * α) / ((1 - α) * ε)) ^ ((1 - 3 * α) / (2 * α)) *
      (K / (1 - 3 * α)) ^ ((1 - α) / (2 * α)) := rfl

private lemma sagStormCubicConst_nonneg {α K ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hK : 0 ≤ K) (hε : 0 < ε) : 0 ≤ sagStormCubicConst α K ε := by
  have h1α : 0 < 1 - α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  rw [sagStormCubicConst_def]; positivity

/-- **Appendix D cubic absorption lemma:** for `0 < n`, `0 < α < 1/3`, `0 ≤ K`, `0 < ε`, and
nonnegative `a`, `K * ∑_{t<T} ((η_t^3 / β) * a_t) ≤ C + ε * (n^{-1/2} * ∑_{t<T} a_t)^{1-α}`. -/
theorem sagStorm_cubic_absorb {n : ℕ} (hn : 0 < n) {α K ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hK : 0 ≤ K) (hε : 0 < ε) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    K * ∑ t ∈ Finset.range T,
        ((Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t) ^ 3 / (n : ℝ)⁻¹) * a t ≤
      sagStormCubicConst α K ε +
        ε * ((Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, a t) ^ (1 - α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk3 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 3) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T; push_cast at hk3
  set B : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, a t
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ ha _)
  have h13α : 0 < 1 - 3 * α := by linarith
  have hbound : K * ∑ t ∈ Finset.range T,
      ((Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t) ^ 3 / (n : ℝ)⁻¹) * a t ≤
      (K / (1 - 3 * α)) * B ^ (1 - 3 * α) := by
    rw [show K * ∑ t ∈ Finset.range T, ((Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t)
        ^ 3 / (n : ℝ)⁻¹) * a t = (K * (n : ℝ)) * ∑ t ∈ Finset.range T,
        (Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t) ^ 3 * a t from by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [div_eq_mul_inv, inv_inv]; ring]
    refine (mul_le_mul_of_nonneg_left hk3 (mul_nonneg hK hn_pos.le)).trans_eq ?_
    calc (K * (n : ℝ)) * ((1 / (1 - 3 * α)) * (Real.sqrt (n : ℝ)) ^ (1 - (3 : ℝ)) *
          B ^ (1 - 3 * α)) = (K / (1 - 3 * α)) * ((n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - (3 : ℝ))) *
          B ^ (1 - 3 * α) := by ring
      _ = _ := by rw [show (n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - (3 : ℝ)) = 1 from by
          rw [show (1 - (3 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hM_pos.le, Real.rpow_two,
            Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne'], mul_one]
  have hy := Optimization.mul_rpow_le_young (p := 1 - 3 * α) (q := 1 - α) (K := K / (1 - 3 * α))
    (S := B) h13α (by linarith) hε (div_nonneg hK h13α.le) hB_nn
  rw [show 1 - α - (1 - 3 * α) = 2 * α by ring] at hy
  exact hbound.trans (hy.trans_eq (by rw [sagStormCubicConst_def]))

/-- Young-decoupled constant for the quadratic adaptive power sum `K * ∑ η_t^2 a_t`. -/
noncomputable def sagStormQuadConst (α K ε : ℝ) : ℝ := (α / (1 - α)) *
  ((1 - 2 * α) / ((1 - α) * ε)) ^ ((1 - 2 * α) / α) * (K / (1 - 2 * α)) ^ ((1 - α) / α)
/-- Definitional formula for `sagStormQuadConst`. -/
theorem sagStormQuadConst_def (α K ε : ℝ) : sagStormQuadConst α K ε = (α / (1 - α)) *
    ((1 - 2 * α) / ((1 - α) * ε)) ^ ((1 - 2 * α) / α) * (K / (1 - 2 * α)) ^ ((1 - α) / α) := rfl
private lemma sagStormQuadConst_nonneg {α K ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) : 0 ≤ sagStormQuadConst α K ε := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  rw [sagStormQuadConst_def]; positivity

/-- **Appendix D quadratic absorption lemma:** for `0 < n`, `0 < α < 1/2`, `0 ≤ K`, `0 < ε`, and
nonnegative `a`, `K * ∑_{t<T} (η_t^2 * a_t) ≤ C + ε * (n^{-1/2} * ∑_{t<T} a_t)^{1-α}`. -/
theorem sagStorm_quad_absorb {n : ℕ} (hn : 0 < n) {α K ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    K * ∑ t ∈ Finset.range T, (Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t) ^ 2 *
        a t ≤ sagStormQuadConst α K ε + ε * ((Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T,
          a t) ^ (1 - α) := by
  have hM_ge : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hM_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge
  have hk2 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 2) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T; push_cast at hk2
  set B : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, a t
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ ha _)
  have h12α : 0 < 1 - 2 * α := by linarith
  have hM_inv : (Real.sqrt (n : ℝ)) ^ (1 - (2 : ℝ)) ≤ 1 := by
    rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hM_ge
  have hy := Optimization.mul_rpow_le_young (p := 1 - 2 * α) (q := 1 - α) (K := K / (1 - 2 * α))
    (S := B) h12α (by linarith) hε (div_nonneg hK h12α.le) hB_nn
  rw [show 1 - α - (1 - 2 * α) = α by ring] at hy
  exact ((mul_le_mul_of_nonneg_left hk2 hK).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hM_inv (div_nonneg (Real.rpow_nonneg hB_nn _) h12α.le))
    hK).trans_eq' (by ring) |>.trans_eq (by ring))).trans
    (hy.trans_eq (by rw [sagStormQuadConst_def]))

/-- Explicit `α`-dependent constant in the unweighted error absorption lemma. -/
noncomputable def sagStormErrCoeff (α : ℝ) : ℝ := (α / (1 - α)) *
  ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α) * (14 / (1 - 2 * α)) ^ ((1 - α) / α)
/-- Definitional formula for `sagStormErrCoeff`. -/
theorem sagStormErrCoeff_def (α : ℝ) : sagStormErrCoeff α = (α / (1 - α)) *
    ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α) * (14 / (1 - 2 * α)) ^ ((1 - α) / α) := rfl
private lemma sagStormErrCoeff_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 ≤ sagStormErrCoeff α := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  rw [sagStormErrCoeff_def]; positivity

/-- **Appendix D unweighted error absorption lemma:** for `0 < n`, `0 < α < 1/2`, `0 ≤ L`, and
nonnegative `a`,
`14 * n * L² * ∑_{t<T} η_t² a_t ≤ √n * (C(α) * L^{1/α} + (L / 2) * (n^{-1/2} * ∑ a_t)^{1-α})`.
-/
theorem sagStorm_err_absorb {n : ℕ} (hn : 0 < n) {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hL : 0 ≤ L) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    14 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, (Optimization.adaptivePowerStep (Real.sqrt
        (n : ℝ)) α a t) ^ 2 * a t ≤ Real.sqrt (n : ℝ) * (sagStormErrCoeff α * L ^ (1 / α) +
        (L / 2) * ((Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, a t) ^ (1 - α)) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [one_div, Real.zero_rpow (inv_ne_zero hα0.ne')]; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hM_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hk2 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 2) (by omega) hM_pos hα0
      (by norm_num; linarith) ha T; push_cast at hk2
    set B : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, a t
    have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ ha _)
    have h12α : 0 < 1 - 2 * α := by linarith
    have h1α : 0 < 1 - α := by linarith
    have hy := Optimization.mul_rpow_le_young (p := 1 - 2 * α) (q := 1 - α)
      (K := (14 * L) / (1 - 2 * α)) (S := B) h12α (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) hL) h12α.le) hB_nn
    rw [show 1 - α - (1 - 2 * α) = α by ring, show (1 - 2 * α) / ((1 - α) * (1 / 2 : ℝ)) =
      (2 * (1 - 2 * α)) / (1 - α) by field_simp [h1α.ne']] at hy
    have hpowL : L * ((14 * L) / (1 - 2 * α)) ^ ((1 - α) / α) =
        (14 / (1 - 2 * α)) ^ ((1 - α) / α) * L ^ (1 / α) := by
      rw [show (14 * L) / (1 - 2 * α) = (14 / (1 - 2 * α)) * L by ring,
        Real.mul_rpow (by positivity) hL, mul_left_comm]
      congr 1; conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos, show 1 + (1 - α) / α = 1 / α by field_simp [hα0.ne']; ring]
    have hscaled : (14 * L ^ 2 / (1 - 2 * α)) * B ^ (1 - 2 * α) ≤
        sagStormErrCoeff α * L ^ (1 / α) + (L / 2) * B ^ (1 - α) := by
      refine ((mul_le_mul_of_nonneg_left hy hL).trans_eq' (by ring)).trans_eq ?_
      rw [mul_add, sagStormErrCoeff_def]; congr 1
      · calc L * (α / (1 - α) * ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α) *
              ((14 * L) / (1 - 2 * α)) ^ ((1 - α) / α))
            = (α / (1 - α) * ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α)) *
              (L * ((14 * L) / (1 - 2 * α)) ^ ((1 - α) / α)) := by ring
          _ = _ := by rw [hpowL]; ring
      · ring
    have hnsqrt : (n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - (2 : ℝ)) = Real.sqrt (n : ℝ) := by
      rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      conv_lhs => lhs; rw [← Real.mul_self_sqrt hn_pos.le]
      rw [mul_assoc, mul_inv_cancel₀ hM_pos.ne', mul_one]
    calc 14 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T,
          (Optimization.adaptivePowerStep (Real.sqrt (n : ℝ)) α a t) ^ 2 * a t
        ≤ 14 * (n : ℝ) * L ^ 2 *
            ((1 / (1 - 2 * α)) * (Real.sqrt (n : ℝ)) ^ (1 - (2 : ℝ)) * B ^ (1 - 2 * α)) :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = ((n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - (2 : ℝ))) *
            ((14 * L ^ 2 / (1 - 2 * α)) * B ^ (1 - 2 * α)) := by ring
      _ ≤ Real.sqrt (n : ℝ) * (sagStormErrCoeff α * L ^ (1 / α) + (L / 2) * B ^ (1 - α)) := by
          rw [hnsqrt]; exact mul_le_mul_of_nonneg_left hscaled hM_pos.le

end AbsorptionLemmas

/-! ### 5. SAG-STORM convergence theorems (Theorem 4) -/

section ConvergenceRates

/-- Combined absorption constant `C₃` of Appendix D for `0 < α < 1/3`. -/
noncomputable def sagStormC3 (α L Δ_F : ℝ) : ℝ :=
  2 * Δ_F + sagStormCubicConst α (14 * L ^ 2) (1 / 4) + sagStormQuadConst α L (1 / 4)
/-- Definitional formula for `sagStormC3`. -/
theorem sagStormC3_def (α L Δ_F : ℝ) : sagStormC3 α L Δ_F =
    2 * Δ_F + sagStormCubicConst α (14 * L ^ 2) (1 / 4) + sagStormQuadConst α L (1 / 4) := rfl
private lemma sagStormC3_nonneg {α L Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ_F) : 0 ≤ sagStormC3 α L Δ_F := by
  rw [sagStormC3_def]
  exact add_nonneg (add_nonneg (mul_nonneg zero_le_two hΔ) (sagStormCubicConst_nonneg hα0 hα1
    (by positivity) (by norm_num))) (sagStormQuadConst_nonneg hα0 (by linarith) hL (by norm_num))

/-- Purely `α`-dependent constant in the asymptotic SAG-STORM convergence rate (Theorem 4). -/
noncomputable def sagStormRateConst (α : ℝ) : ℝ :=
  (4 + 2 * (sagStormCubicConst α 14 (1 / 4) + sagStormQuadConst α 1 (1 / 4))) ^
      (1 / (2 * (1 - α))) +
    Real.sqrt (sagStormErrCoeff α + 2 + sagStormCubicConst α 14 (1 / 4) +
      sagStormQuadConst α 1 (1 / 4))
/-- Definitional formula for `sagStormRateConst`. -/
theorem sagStormRateConst_def (α : ℝ) : sagStormRateConst α =
    (4 + 2 * (sagStormCubicConst α 14 (1 / 4) + sagStormQuadConst α 1 (1 / 4))) ^
        (1 / (2 * (1 - α))) +
      Real.sqrt (sagStormErrCoeff α + 2 + sagStormCubicConst α 14 (1 / 4) +
        sagStormQuadConst α 1 (1 / 4)) := rfl

private lemma sagStorm_pow_scale_quarter {T n : ℕ} (hn : 0 < n) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * Real.sqrt (T : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) =
      (n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos, show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by
      norm_num, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Real.rpow_neg hT_pos.le,
    mul_comm, ← div_eq_mul_inv]

private lemma sagStorm_indepFun_grad_norm {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} {n T : ℕ} (hn : 0 < n)
    {α : ℝ} (gradf : Fin n → H → H) (x₀ : H) {idx : ℕ → Ω → Fin n} {τ : Ω → Fin T}
    (hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P) (k : Fin T) : IndepFun τ (fun ω ↦
      ‖TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ (fun m ↦ idx m ω) k.1)‖) P := by
  have hψ_meas : Measurable (fun seq : ℕ → Fin n ↦
      ‖TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ seq k.1)‖) := by
    have h_eq : (fun seq : ℕ → Fin n ↦
        ‖TauCeti.finiteSumGrad gradf (sagStormX gradf α x₀ seq k.1)‖) =
        (fun p : Fin k.1 → Fin n ↦ ‖TauCeti.finiteSumGrad gradf
          (sagStormX gradf α x₀ (sagExtendPrefix hn p) k.1)‖) ∘
          (fun seq : ℕ → Fin n ↦ fun m : Fin k.1 ↦ seq m.1) := by
      ext seq; congr 2
      refine sagStormX_eq_of_lt gradf α x₀ fun m hm ↦ ?_
      exact (sagExtendPrefix_of_lt hn (fun m : Fin k.1 ↦ seq m.1) hm).symm
    rw [h_eq]
    exact (Measurable.of_discrete).comp (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1)
  exact hτ_indep.comp measurable_id hψ_meas

private lemma sagStorm_traj_integrable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [Module ℝ H] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (hn : 0 < n)
    (gradf : Fin n → H → H) (α : ℝ) (x₀ : H) {idx : ℕ → Ω → Fin n}
    (hidx_meas : ∀ t, Measurable (idx t)) {T t : ℕ} (ht : t < T) (G : H → H → ℝ → ℝ) :
    Integrable (fun ω ↦ G (sagStormX gradf α x₀ (fun k ↦ idx k ω) t)
      (sagStormV gradf α x₀ (fun k ↦ idx k ω) t) (sagStormEta gradf α x₀ (fun k ↦ idx k ω) t)) P :=
  sagIntegrable_of_agree_lt hn hidx_meas T (fun seq ↦ G (sagStormX gradf α x₀ seq t)
    (sagStormV gradf α x₀ seq t) (sagStormEta gradf α x₀ seq t)) fun _ _ h ↦ by
      have hk : ∀ k < t, _ = _ := fun k hk ↦ h k (Nat.lt_trans hk ht)
      rw [sagStormX_eq_of_lt _ _ _ hk, sagStormV_eq_of_lt _ _ _ hk,
        sagStormEta_eq_of_lt _ _ _ hk]

/-- **Explicit non-asymptotic SAG-STORM convergence bound (Theorem 4):** for `0 < n`, `1 ≤ T`,
`0 < α < 1/3`, `L`-smooth components `f_i` with global lower bound `f_star ≤ F(y)` and initial
suboptimality `F(x₀) - f_star ≤ Δ_F`, an i.i.d. uniform sampling sequence `idx`, and an independent
uniform stopping index `τ : Ω → Fin T`,
`E[‖∇F(x_τ)‖] ≤ ((2 C₃)^{1/(2(1-α))} + √(C_err(α) L^{1/α} + L C₃)) * n^{1/4} / T^{1/2}`. -/
theorem sagStorm_rate_explicit {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P) :
    ∫ ω, ‖TauCeti.finiteSumGrad gradf
        (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) (τ ω).1)‖ ∂P ≤
      ((2 * sagStormC3 α L Δ_F) ^ (1 / (2 * (1 - α))) +
        Real.sqrt (sagStormErrCoeff α * L ^ (1 / α) + L * sagStormC3 α L Δ_F)) *
        ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1α : 0 < 1 - α := by linarith
  let x : ℕ → Ω → H := fun t ω ↦ sagStormX gradf α x₀ (fun k ↦ idx k ω) t
  let v : ℕ → Ω → H := fun t ω ↦ sagStormV gradf α x₀ (fun k ↦ idx k ω) t
  let η : ℕ → Ω → ℝ := fun t ω ↦ sagStormEta gradf α x₀ (fun k ↦ idx k ω) t
  let B : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2
  let Y : Ω → ℝ := fun ω ↦ (B ω) ^ (1 - α)
  have hB_nn (ω : Ω) : 0 ≤ B ω :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_nn (ω : Ω) : 0 ≤ Y ω := Real.rpow_nonneg (hB_nn ω) _
  have hY_int : Integrable Y P := sagIntegrable_of_agree_lt hn hidx_meas T (fun seq ↦
    ((Real.sqrt (n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ‖sagStormV gradf α x₀ seq t‖ ^ 2) ^ (1 - α))
    fun _ _ h ↦ by
      congr 2; exact Finset.sum_congr rfl fun t ht ↦ by
        rw [sagStormV_eq_of_lt gradf α x₀ fun k hk ↦ h k (hk.trans (Finset.mem_range.mp ht))]
  have hsum_tr (G : H → H → ℝ → ℝ) :
      Integrable (fun ω ↦ ∑ t ∈ Finset.range T, G (x t ω) (v t ω) (η t ω)) P ∧
      ∫ ω, ∑ t ∈ Finset.range T, G (x t ω) (v t ω) (η t ω) ∂P =
        ∑ t ∈ Finset.range T, ∫ ω, G (x t ω) (v t ω) (η t ω) ∂P :=
    ⟨integrable_finsetSum _ fun _ ht ↦
        sagStorm_traj_integrable hn gradf α x₀ hidx_meas (Finset.mem_range.mp ht) G,
      integral_finsetSum _ fun _ ht ↦
        sagStorm_traj_integrable hn gradf α x₀ hidx_meas (Finset.mem_range.mp ht) G⟩
  have hY_add (c r : ℝ) : Integrable (fun ω ↦ c + r * Y ω) P ∧
      ∫ ω, c + r * Y ω ∂P = c + r * ∫ ω, Y ω ∂P :=
    ⟨(integrable_const c).add (hY_int.const_mul r), by
      simpa [Pi.add_apply, integral_const, probReal_univ, one_smul, integral_const_mul] using
        integral_add (integrable_const c) (hY_int.const_mul r)⟩
  have hY_le_C3 : ∫ ω, Y ω ∂P ≤ 2 * sagStormC3 α L Δ_F := by
    obtain ⟨hi1, hsum1⟩ := hsum_tr fun _ vt ηt ↦ ηt * ‖vt‖ ^ 2
    obtain ⟨hi2, hsum2⟩ := hsum_tr fun xt vt ηt ↦ ηt * ‖TauCeti.finiteSumGrad gradf xt - vt‖ ^ 2
    obtain ⟨hi3, hsum3⟩ := hsum_tr fun _ vt ηt ↦ ηt ^ 2 * ‖vt‖ ^ 2
    obtain ⟨hi4, hsum4⟩ := hsum_tr fun _ vt ηt ↦ (ηt ^ 3 / (n : ℝ)⁻¹) * ‖vt‖ ^ 2
    have hi23 : Integrable (fun ω ↦ 2 * Δ_F + ∑ t ∈ Finset.range T,
        η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) P :=
      (integrable_const (2 * Δ_F)).add hi2
    have hi23L : Integrable (fun ω ↦ (2 * Δ_F + ∑ t ∈ Finset.range T,
        η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) +
        L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2) P := hi23.add (hi3.const_mul L)
    have hdesc_mono := integral_mono hi1 hi23L fun ω ↦ by
      have hsd := ProbabilityTheory.smooth_descent_with_error_sum_le hF_smooth
        (x := fun t ↦ sagStormX gradf α x₀ (fun k ↦ idx k ω) t) (v := fun t ↦ v t ω)
        (η := fun t ↦ η t ω) (fun t _ ↦ sagStormX_succ gradf α x₀ _ t)
        (fun t _ ↦ sagStormEta_nonneg gradf α x₀ _ t) hf_min (T := T)
      rw [sagStormX_zero] at hsd; linarith [hsd, hinit]
    have hdesc : ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖v t ω‖ ^ 2 ∂P ≤ 2 * Δ_F +
        (∑ t ∈ Finset.range T,
          ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P) +
        L * ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
      rw [← hsum1]; refine hdesc_mono.trans_eq ?_
      rw [integral_add hi23 (hi3.const_mul L), integral_add (integrable_const (2 * Δ_F)) hi2,
        integral_const, probReal_univ, one_smul, integral_const_mul, hsum2, hsum3]
    have hcub := (integral_mono (hi4.const_mul _) (hY_add (sagStormCubicConst α (14 * L ^ 2)
      (1 / 4)) (1 / 4)).1 fun ω ↦ sagStorm_cubic_absorb hn hα0 hα1 (by positivity)
      (by norm_num) (fun _ ↦ sq_nonneg _) T).trans_eq (hY_add _ _).2
    have hquad := (integral_mono (hi3.const_mul L) (hY_add (sagStormQuadConst α L (1 / 4))
      (1 / 4)).1 fun ω ↦ sagStorm_quad_absorb hn hα0 (by linarith) hL (by norm_num)
      (fun _ ↦ sq_nonneg _) T).trans_eq (hY_add _ _).2
    rw [integral_const_mul, hsum4] at hcub; rw [integral_const_mul, hsum3] at hquad
    rw [sagStormC3_def]
    linarith [hsum1 ▸ integral_mono hY_int hi1 fun ω ↦
      Optimization.sum_range_adaptivePowerStep_mul_ge hM_pos hα0 (by linarith) (fun _ ↦ sq_nonneg _)
        T, sagStorm_weighted_error_le_cubic hn hα0 hsmooth x₀ hidx_meas hidx_indep hidx_law T]
  have htri_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω)‖ ∂P ≤
      ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P +
        ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ∂P := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hi_v := sagStorm_traj_integrable (P := P) hn gradf α x₀ hidx_meas ht' fun _ vt _ ↦ ‖vt‖
    have hi_e := sagStorm_traj_integrable (P := P) hn gradf α x₀ hidx_meas ht' fun xt vt _ ↦
      ‖TauCeti.finiteSumGrad gradf xt - vt‖
    rw [← integral_add hi_v hi_e]
    refine integral_mono (sagStorm_traj_integrable (P := P) hn gradf α x₀ hidx_meas ht'
      fun xt _ _ ↦ ‖TauCeti.finiteSumGrad gradf xt‖) (hi_v.add hi_e) fun ω ↦ by
      dsimp only [Pi.add_apply]
      simpa [add_sub_cancel] using norm_add_le (v t ω) (TauCeti.finiteSumGrad gradf (x t ω) - v t ω)
  have hpieceA : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P ≤
      (2 * sagStormC3 α L Δ_F) ^ (1 / (2 * (1 - α))) *
        ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
    have hjen := ProbabilityTheory.integral_rpow_le_rpow_integral (by positivity : 0 < 1 / (2 *
      (1 - α))) (by rw [div_le_one (by positivity)]; linarith) (Eventually.of_forall hY_nn) hY_int
    obtain ⟨hv_int, hv_eq⟩ := hsum_tr fun _ vt _ ↦ ‖vt‖
    have hm := integral_mono hv_int
      (hjen.1.const_mul (Real.sqrt (T : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))) fun ω ↦
      (ProbabilityTheory.sum_range_norm_le_sqrt_mul_sum_sq (fun t ↦ v t ω) T).trans_eq (by
        rw [show ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2 = Real.sqrt (n : ℝ) * B ω from by
          dsimp only [B]; field_simp [hM_pos.ne'], Real.sqrt_mul hM_pos.le,
          show (Y ω) ^ (1 / (2 * (1 - α))) = Real.sqrt (B ω) from by
            dsimp only [Y]; rw [← Real.rpow_mul (hB_nn ω), Real.sqrt_eq_rpow,
              show (1 - α) * (1 / (2 * (1 - α))) = 1 / 2 by field_simp [h1α.ne']]]; ring)
    rw [hv_eq, integral_const_mul] at hm
    refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left (hjen.2.trans
      (Real.rpow_le_rpow (integral_nonneg hY_nn) hY_le_C3 (by positivity))) (by positivity)))
      (inv_nonneg.mpr hT_pos.le)).trans_eq ?_; rw [← sagStorm_pow_scale_quarter hn hT]; ring
  have hpieceB : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ∂P ≤
      Real.sqrt (sagStormErrCoeff α * L ^ (1 / α) + L * sagStormC3 α L Δ_F) *
        ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
    obtain ⟨he_int, he_eq⟩ := hsum_tr fun xt vt _ ↦ ‖TauCeti.finiteSumGrad gradf xt - vt‖
    obtain ⟨he2_int, he2_eq⟩ := hsum_tr fun xt vt _ ↦ ‖TauCeti.finiteSumGrad gradf xt - vt‖ ^ 2
    have hjen := ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
      (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) he2_int
    have hm := integral_mono he_int (hjen.1.const_mul (Real.sqrt (T : ℝ))) fun ω ↦
      ProbabilityTheory.sum_range_norm_le_sqrt_mul_sum_sq
        (fun t ↦ TauCeti.finiteSumGrad gradf (x t ω) - v t ω) T
    rw [he_eq, integral_const_mul] at hm
    have hcs := hm.trans (mul_le_mul_of_nonneg_left (he2_eq ▸ hjen.2) (Real.sqrt_nonneg _))
    obtain ⟨hi3, hsum3⟩ := hsum_tr fun _ vt ηt ↦ ηt ^ 2 * ‖vt‖ ^ 2
    have herr := integral_mono (hi3.const_mul _) ((hY_add (sagStormErrCoeff α * L ^ (1 / α))
      (L / 2)).1.const_mul (Real.sqrt (n : ℝ))) fun ω ↦ sagStorm_err_absorb hn hα0 (by linarith) hL
      (fun _ ↦ sq_nonneg _) T
    rw [integral_const_mul, integral_const_mul, (hY_add _ _).2, hsum3] at herr
    have hsqrt : Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) -
        v t ω‖ ^ 2 ∂P) ≤ Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (sagStormErrCoeff α * L ^
        (1 / α) + L * sagStormC3 α L Δ_F) :=
      (Real.sqrt_le_sqrt ((sagStorm_unweighted_error_le hn hsmooth x₀ hidx_meas hidx_indep hidx_law
        T).trans (herr.trans (mul_le_mul_of_nonneg_left (by
          have := mul_le_mul_of_nonneg_left hY_le_C3 (by linarith : 0 ≤ L / 2); linarith)
          hM_pos.le)))).trans_eq (Real.sqrt_mul hM_pos.le _)
    refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt
      (Real.sqrt_nonneg _))) (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
    rw [← sagStorm_pow_scale_quarter hn hT]; ring
  rw [ProbabilityTheory.integral_norm_grad_stopping_eq (gradf := TauCeti.finiteSumGrad gradf)
    (x := fun t ω ↦ x t ω) hτ_meas hτ_law (fun t ht ↦ sagStorm_traj_integrable hn gradf α x₀
      hidx_meas ht fun xt _ _ ↦ ‖TauCeti.finiteSumGrad gradf xt‖)
    (fun k ↦ sagStorm_indepFun_grad_norm hn gradf x₀ hτ_indep k)]
  have := (mul_le_mul_of_nonneg_left htri_sum (inv_nonneg.mpr hT_pos.le)).trans_eq (mul_add _ _ _)
  linarith

/-- **Theorem 4 (`thm:main_2`):** under `0 < n`, `1 ≤ T`, `0 < α < 1/3`, `L`-smooth components `f_i`
with global lower bound `f_star ≤ F(y)` and initial suboptimality `F(x₀) - f_star ≤ Δ_F`, an i.i.d.
uniform sampling sequence `idx`, and an independent uniform stopping index `τ : Ω → Fin T`,
`E[‖∇F(x_τ)‖] ≤ sagStormRateConst α * (n^{1/4} / T^{1/2}) * (Δ_F^{1/(2(1-α))} + L^{1/(2α)})`. -/
theorem sagStorm_rate {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (hidx_indep : iIndepFun idx P)
    (hidx_law : ∀ t (i : Fin n), P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P) :
    ∫ ω, ‖TauCeti.finiteSumGrad gradf
        (sagStormX (n := n) gradf α x₀ (fun k ↦ idx k ω) (τ ω).1)‖ ∂P ≤
      sagStormRateConst α * ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) *
        (Δ_F ^ (1 / (2 * (1 - α))) + L ^ (1 / (2 * α))) := by
  have hΔ : 0 ≤ Δ_F := le_trans (sub_nonneg.mpr (hf_min x₀)) hinit
  have hexp := sagStorm_rate_explicit hn hT hα0 hα1 hsmooth hf_min hinit hidx_meas
    hidx_indep hidx_law hτ_meas hτ_law hτ_indep
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  set A : ℝ := Δ_F ^ (1 / (2 * (1 - α))); set B : ℝ := L ^ (1 / (2 * α)); set M : ℝ := A + B
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hΔ _; have hB_nn : 0 ≤ B := Real.rpow_nonneg hL _
  have hM_nn : 0 ≤ M := add_nonneg hA_nn hB_nn
  have hL_eq : L = B ^ (2 * α) := by
    dsimp only [B]; rw [← Real.rpow_mul hL, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hL_pow1 : L ^ ((1 - α) / α) = B ^ (2 * (1 - α)) := by
    rw [hL_eq, ← Real.rpow_mul hB_nn, show (2 * α) * ((1 - α) / α) = 2 * (1 - α) by
      field_simp [hα0.ne']]
  have hL_pow2 : L ^ (1 / α) = B ^ 2 := by
    rw [hL_eq, ← Real.rpow_mul hB_nn, show (2 * α) * (1 / α) = 2 by field_simp [hα0.ne'],
      Real.rpow_two]
  have hcub_scale : sagStormCubicConst α (14 * L ^ 2) (1 / 4) =
      sagStormCubicConst α 14 (1 / 4) * L ^ ((1 - α) / α) := by
    rw [sagStormCubicConst_def, sagStormCubicConst_def, show (14 * L ^ 2) / (1 - 3 * α) =
        (14 / (1 - 3 * α)) * L ^ 2 by ring, Real.mul_rpow (by positivity) (sq_nonneg L),
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL,
      show ((2 : ℕ) : ℝ) * ((1 - α) / (2 * α)) = (1 - α) / α by push_cast; field_simp [hα0.ne']]
    ring
  have hquad_scale : sagStormQuadConst α L (1 / 4) =
      sagStormQuadConst α 1 (1 / 4) * L ^ ((1 - α) / α) := by
    rw [sagStormQuadConst_def, sagStormQuadConst_def, show L / (1 - 2 * α) = (1 / (1 - 2 * α)) * L
      by ring, Real.mul_rpow (by positivity) hL]; ring
  let K := 2 + sagStormCubicConst α 14 (1 / 4) + sagStormQuadConst α 1 (1 / 4)
  have hK_nn : 0 ≤ K := add_nonneg (add_nonneg (by norm_num)
    (sagStormCubicConst_nonneg hα0 hα1 (by norm_num) (by norm_num)))
    (sagStormQuadConst_nonneg hα0 (by linarith) zero_le_one (by norm_num))
  have hC3_le : sagStormC3 α L Δ_F ≤ K * M ^ (2 * (1 - α)) := by
    have hAM := Real.rpow_le_rpow hA_nn (le_add_of_nonneg_right hB_nn) (by positivity : 0 ≤ 2 *
      (1 - α))
    have hBM := Real.rpow_le_rpow hB_nn (le_add_of_nonneg_left hA_nn) (by positivity : 0 ≤ 2 *
      (1 - α))
    rw [sagStormC3_def, hcub_scale, hquad_scale, show Δ_F = A ^ (2 * (1 - α)) from by
        dsimp only [A]; rw [← Real.rpow_mul hΔ, one_div_mul_cancel (by positivity), Real.rpow_one],
      hL_pow1]
    linarith [add_le_add (mul_le_mul_of_nonneg_left hAM zero_le_two) (mul_le_mul_of_nonneg_left hBM
      (add_nonneg (sagStormCubicConst_nonneg (K := 14) (ε := 1 / 4) hα0 hα1 (by norm_num)
        (by norm_num)) (sagStormQuadConst_nonneg (K := 1) (ε := 1 / 4) hα0 (by linarith)
        zero_le_one (by norm_num))))]
  have hterm1 : (2 * sagStormC3 α L Δ_F) ^ (1 / (2 * (1 - α))) ≤ (4 + 2 * (sagStormCubicConst
      α 14 (1 / 4) + sagStormQuadConst α 1 (1 / 4))) ^ (1 / (2 * (1 - α))) * M := by
    have h4_nn : 0 ≤ 4 + 2 * (sagStormCubicConst α 14 (1 / 4) +
        sagStormQuadConst α 1 (1 / 4)) := by
      have := sagStormCubicConst_nonneg hα0 hα1 (by norm_num : (0 : ℝ) ≤ 14)
        (by norm_num : (0 : ℝ) < 1 / 4)
      have := sagStormQuadConst_nonneg hα0 (by linarith : α < 1 / 2) zero_le_one
        (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    refine (Real.rpow_le_rpow (mul_nonneg zero_le_two (sagStormC3_nonneg hα0 hα1 hL hΔ))
      (show 2 * sagStormC3 α L Δ_F ≤ (4 + 2 * (sagStormCubicConst α 14 (1 / 4) +
        sagStormQuadConst α 1 (1 / 4))) * M ^ (2 * (1 - α)) by dsimp only [K] at hC3_le; linarith)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow h4_nn (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
      mul_one_div_cancel (by positivity : 2 * (1 - α) ≠ 0), Real.rpow_one]
  have hterm2 : Real.sqrt (sagStormErrCoeff α * L ^ (1 / α) + L * sagStormC3 α L Δ_F) ≤
      Real.sqrt (sagStormErrCoeff α + K) * M := by
    have hLC3 : L * sagStormC3 α L Δ_F ≤ K * M ^ 2 := by
      calc L * sagStormC3 α L Δ_F ≤ B ^ (2 * α) * (K * M ^ (2 * (1 - α))) :=
            hL_eq ▸ mul_le_mul_of_nonneg_left hC3_le hL
        _ ≤ M ^ (2 * α) * (K * M ^ (2 * (1 - α))) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hB_nn (le_add_of_nonneg_left hA_nn) (by positivity))
            (mul_nonneg hK_nn (Real.rpow_nonneg hM_nn _))
        _ = K * M ^ 2 := by rw [mul_left_comm, ← Real.rpow_add_of_nonneg hM_nn (by positivity)
            (by positivity), show 2 * α + 2 * (1 - α) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    have hB_le := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB_nn (le_add_of_nonneg_left hA_nn) 2)
      (sagStormErrCoeff_nonneg hα0 (by linarith))
    have hsq_rad : sagStormErrCoeff α * L ^ (1 / α) + L * sagStormC3 α L Δ_F ≤
        (sagStormErrCoeff α + K) * M ^ 2 := by rw [hL_pow2]; nlinarith [hB_le]
    exact (Real.sqrt_le_sqrt hsq_rad).trans_eq
      (by rw [Real.sqrt_mul (add_nonneg (sagStormErrCoeff_nonneg hα0 (by linarith)) hK_nn),
        Real.sqrt_sq hM_nn])
  refine hexp.trans ((mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2)
    (by positivity)).trans_eq ?_)
  rw [sagStormRateConst_def]; dsimp only [M, A, B, K]
  rw [show sagStormErrCoeff α + (2 + sagStormCubicConst α 14 (1 / 4) +
      sagStormQuadConst α 1 (1 / 4)) = sagStormErrCoeff α + 2 +
      sagStormCubicConst α 14 (1 / 4) + sagStormQuadConst α 1 (1 / 4) by ring]
  ring

end ConvergenceRates

/-! ### 6. Concrete non-convex finite-sum witness -/

section ConcreteWitness

/-- First component `1 + sin x` of the concrete `n = 2` non-convex finite-sum witness. -/
noncomputable def sagWitnessF : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then 1 + Real.sin x else 1 - Real.cos x
/-- Component gradient `(cos x, sin x)` of `sagWitnessF`. -/
noncomputable def sagWitnessGrad : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then Real.cos x else Real.sin x
private lemma sagWitness_smooth :
    ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (sagWitnessF i) (sagWitnessGrad i) := by
  have hf0 : sagWitnessF 0 = fun x ↦ 1 + Real.sin x := rfl
  have hf1 : sagWitnessF 1 = fun x ↦ 1 - Real.cos x := funext fun x ↦ by simp [sagWitnessF]
  intro i; fin_cases i
  · dsimp only; refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by
      simpa [sagWitnessGrad, dist_eq_norm, one_mul] using Real.lipschitzWith_cos.dist_le_mul x y⟩
    change HasFDerivAt (sagWitnessF 0) (innerSL ℝ (sagWitnessGrad 0 x)) x; rw [hf0]
    exact ((hasDerivAt_const x 1).fun_add (Real.hasDerivAt_sin x)).hasFDerivAt.congr_fderiv
      (by ext; simp [sagWitnessGrad])
  · dsimp only; refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by
      simpa [sagWitnessGrad, dist_eq_norm, one_mul] using Real.lipschitzWith_sin.dist_le_mul x y⟩
    change HasFDerivAt (sagWitnessF 1) (innerSL ℝ (sagWitnessGrad 1 x)) x; rw [hf1]
    exact ((hasDerivAt_const x 1).fun_sub (Real.hasDerivAt_cos x)).hasFDerivAt.congr_fderiv
      (by ext; simp [sagWitnessGrad])

/-- **Concrete non-convex finite-sum witness:** there exist `n = 2`, a genuinely non-convex
`1`-smooth finite-sum objective `F` on `ℝ` (`∇F(0) = 1/2 ≠ 0`), and a probability space carrying
an i.i.d. uniform index stream and independent uniform stopping time `τ` satisfying all hypotheses
and the rate bound of `sagStorm_rate`. -/
theorem sagStorm_nonconvex_witness (T : ℕ) (hT : 1 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (idx : ℕ → Ω → Fin 2) (τ : Ω → Fin T),
      ¬ ConvexOn ℝ Set.univ (TauCeti.finiteSumObj sagWitnessF) ∧
      TauCeti.finiteSumGrad sagWitnessGrad 0 ≠ 0 ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (sagWitnessF i) (sagWitnessGrad i)) ∧
      (∀ y, (0 : ℝ) ≤ TauCeti.finiteSumObj sagWitnessF y) ∧
      TauCeti.finiteSumObj sagWitnessF 0 - 0 ≤ (1 / 2 : ℝ) ∧
      (∀ t, Measurable (idx t)) ∧ iIndepFun idx P ∧
      (∀ t (i : Fin 2), P {ω | idx t ω = i} = ENNReal.ofReal ((2 : ℝ)⁻¹)) ∧
      Measurable τ ∧ (∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹)) ∧
      IndepFun τ (fun ω k ↦ idx k ω) P ∧
      ∫ ω, ‖TauCeti.finiteSumGrad sagWitnessGrad
          (sagStormX (n := 2) sagWitnessGrad (1 / 4) 0 (fun k ↦ idx k ω) (τ ω).1)‖ ∂P ≤
        sagStormRateConst (1 / 4) * ((2 : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) *
          ((1 / 2 : ℝ) ^ (1 / (2 * (1 - (1 / 4 : ℝ)))) + (1 : ℝ) ^ (1 / (2 * (1 / 4 : ℝ)))) := by
  let P₀ : Measure (ℕ → Fin 2) :=
    Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformFinMeasure 2 (by omega))
  let Ω := (ℕ → Fin 2) × Fin T
  let P : Measure Ω := P₀.prod (ProbabilityTheory.uniformFinMeasure T hT)
  let idx : ℕ → Ω → Fin 2 := fun t p ↦ p.1 t; let τ : Ω → Fin T := fun p ↦ p.2
  have hmin : ∀ y, (0 : ℝ) ≤ TauCeti.finiteSumObj sagWitnessF y := fun y ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, sagWitnessF, Fin.isValue, ↓reduceIte,
      one_ne_zero]; linarith [Real.neg_one_le_sin y, Real.cos_le_one y]
  have hinit : TauCeti.finiteSumObj sagWitnessF 0 - 0 ≤ (1 / 2 : ℝ) := by
    simp [TauCeti.finiteSumObj_def, sagWitnessF]
  have hidx_meas : ∀ t, Measurable (idx t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hfst_mp : P.map Prod.fst = P₀ := by simp [P, Measure.map_fst_prod, measure_univ]
  have hidx_indep : iIndepFun idx P := by
    have h0 := TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.uniformFinMeasure 2 (by omega))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h0 ⊢; intro S sets hsets
    have hm : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → Fin 2 ↦ x i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [show (⋂ i ∈ S, idx i ⁻¹' sets i) = Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : ℕ → Fin 2 ↦ x i) ⁻¹'
        sets i) by ext p; simp [idx], ← Measure.map_apply measurable_fst hm, hfst_mp, h0 S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [show idx i ⁻¹' sets i = Prod.fst ⁻¹' ((fun x : ℕ → Fin 2 ↦ x i) ⁻¹' sets i) from rfl,
        ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)), hfst_mp]
  have hidx_law t (i : Fin 2) : P {ω | idx t ω = i} = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [show {ω : Ω | idx t ω = i} = Prod.fst ⁻¹' ((fun x : ℕ → Fin 2 ↦ x t) ⁻¹' {i}) from rfl,
      ← Measure.map_apply measurable_fst ((measurable_pi_apply t) (measurableSet_singleton i)),
      hfst_mp, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton i),
      Measure.infinitePi_map_eval, ProbabilityTheory.uniformFinMeasure_apply_singleton]
    simp [ENNReal.ofReal_inv_of_pos]
  have hτ_law (k : Fin T) : P {ω | τ ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹) := by
    rw [show {ω : Ω | τ ω = k} = Prod.snd ⁻¹' {k} from rfl,
      ← Measure.map_apply measurable_snd (measurableSet_singleton k)]
    simp [P, Measure.map_snd_prod, measure_univ,
      ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hT), ENNReal.ofReal_natCast]
  exact ⟨Ω, inferInstance, P, inferInstance, idx, τ, fun hc ↦ by
      have hmid := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * Real.pi))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, sagWitnessF, Fin.isValue, ↓reduceIte,
        one_ne_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi,
        smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.sin_pi,
        Real.cos_pi] at hmid; norm_num at hmid,
    by simp [TauCeti.finiteSumGrad_def, sagWitnessGrad], sagWitness_smooth, hmin, hinit, hidx_meas,
    hidx_indep, hidx_law, measurable_snd, hτ_law, (indepFun_prod measurable_id measurable_id).symm,
    sagStorm_rate (α := 1 / 4) (by omega) hT (by norm_num) (by norm_num)
      sagWitness_smooth hmin hinit hidx_meas hidx_indep hidx_law measurable_snd hτ_law
      (indepFun_prod measurable_id measurable_id).symm⟩

end ConcreteWitness

end Papers.arxiv_2406_01959
