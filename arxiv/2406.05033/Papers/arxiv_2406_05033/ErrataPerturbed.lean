/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_05033.Errata
public import Papers.arxiv_2406_05033.Losses
public import Papers.arxiv_2406_05033.OneDim
public import Papers.arxiv_2406_05033.OneDimPerturbed
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Perturbed-Objective Counterexamples, Finite-Minimizer Bridges, and Sharp Tail Decay

Formalizes four families of results complementing `Papers.arxiv_2406_05033.Errata` for
`arXiv:2406.05033v3`:

1. **Finite-minimizer vs. non-separability bridges (`1d-case.tex:20`, `setup.tex:16–18`)**:
   Any classification objective (`0 < n`) attaining a global minimizer `wstar` is non-separable
   (`isNonSeparable1D_of_isMinOn`, `isNonSeparable_of_isMinOn`), while the zero-feature example
   `x = ![1, 0]`, `y = ![1, 1]` (`exists_zero_sample_separable_without_minimizer`) shows why
   `IsMinOn ... wstar` (or non-separability on nonzero samples) is the sharp formulation.
2. **2D second-kick kink hyperplane (`lemma:perturbed-T-differentiable-2d`,
   `app-2d-proofs.tex:508–518`)**:
   In 2D, the zero-temperature objective `L(w) + c₁ max (-⟪p, w⟫_ℝ) 0 + c₂ max (-⟪q, w⟫_ℝ) 0`
   is also non-differentiable along `{ε = 0 ∧ ⟪q, w⟫_ℝ = 0}` where `⟪p, w⟫_ℝ > 0`, and its
   zero-temperature GD map `gdStep ... η` has a jump discontinuity of size `η * c₂ • q ≠ 0`
   (`erratum_2d_second_kick_kink_nondiff`).
3. **Third-derivative tail decay (`logisticLoss`, `squareplusLoss`)**:
   Verifies `|z| ^ (5 / 2 : ℝ) * ℓ'''(z) → 0` as `z → -∞` for both canonical losses
   (`logisticLoss_tendsto_rpow_deriv3_atBot`, `squareplusLoss_tendsto_rpow_deriv3_atBot`).
4. **Uniform `C^1` smoothness at `ε = 0` (`lemma:perturbed-T-differentiable`,
   `app-1d-proofs.tex:536–560`; `lemma:perturbed-stepsize-2d`, `app-2d-proofs.tex:432–505`)**:
   Constructs `spikeCurvatureLoss : ℝ → ℝ` satisfying `IndividualLossAssumption` whose third
   derivative has unbounded `|z| ^ (5 / 2 : ℝ) * ℓ'''(z)` along `z_k = -(k + 1) * π`, causing
   `ε ↦ η_ε = γ / L''_ε(w*_ε)` to fail `ContDiffAt ℝ 1 η 0` and the perturbed GD map `ψ` to
   fail `ContDiffOn ℝ 1 ψ {p | p ≠ (0, 0)}` (`erratum_stepsize_not_contDiffAt_zero`).

## Source correspondence

Read against `sections/setup.tex`,
`sections/1d-case.tex`,
`sections/appendix/app-1d-proofs.tex`, and
`sections/appendix/app-2d-proofs.tex` (`arXiv:2406.05033v3`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2406_05033

/-! ### 1. Finite-Minimizer vs. Non-Separability Bridges -/

section FiniteMinimizerBridges

/-- Any 1D empirical classification objective (`0 < n`) attaining a global minimizer `wstar`
comes from non-separable data (`1d-case.tex:20`, `setup.tex:16–18`). -/
theorem isNonSeparable1D_of_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) :
    IsNonSeparable1D x y := by
  by_contra hnot
  rw [isNonSeparable1D_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  have hlt : ∀ i : Fin n,
      ℓ (-y i * ((wstar + u) * x i)) < ℓ (-y i * (wstar * x i)) := fun i ↦ by
    apply hℓ.strictMono
    have hpos : 0 < y i * (u * x i) := hu i
    linarith
  have hsum : (∑ i : Fin n, ℓ (-y i * ((wstar + u) * x i))) <
      ∑ i : Fin n, ℓ (-y i * (wstar * x i)) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hlt i)
  have hloss : classificationLoss1D ℓ x y (wstar + u) < classificationLoss1D ℓ x y wstar := by
    rw [classificationLoss1D_apply, classificationLoss1D_apply]
    exact mul_lt_mul_of_pos_left hsum (inv_pos.2 (Nat.cast_pos.2 hn))
  exact not_lt_of_ge (hmin (Set.mem_univ (wstar + u))) hloss

/-- Any `d`-dimensional empirical classification objective (`0 < n`) attaining a global
minimizer `wstar` comes from non-separable data (`setup.tex:16–18`). -/
theorem isNonSeparable_of_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} (hn : 0 < n)
    {wstar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar) :
    IsNonSeparable x y := by
  by_contra hnot
  rw [isNonSeparable_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  have hlt : ∀ i : Fin n,
      ℓ (-y i * ⟪wstar + u, x i⟫_ℝ) < ℓ (-y i * ⟪wstar, x i⟫_ℝ) := fun i ↦ by
    apply hℓ.strictMono
    rw [inner_add_left]
    have hpos : 0 < y i * ⟪u, x i⟫_ℝ := hu i
    linarith
  have hsum : (∑ i : Fin n, ℓ (-y i * ⟪wstar + u, x i⟫_ℝ)) <
      ∑ i : Fin n, ℓ (-y i * ⟪wstar, x i⟫_ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hlt i)
  have hloss : classificationLoss ℓ x y (wstar + u) < classificationLoss ℓ x y wstar := by
    rw [classificationLoss_apply, classificationLoss_apply]
    exact mul_lt_mul_of_pos_left hsum (inv_pos.2 (Nat.cast_pos.2 hn))
  exact not_lt_of_ge (hmin (Set.mem_univ (wstar + u))) hloss

/-- Concrete 2-sample 1D example `x = ![1, 0]`, `y = ![1, 1]` on `logisticLoss`: satisfies
`IsBinaryLabels y`, `IsNonSeparable1D x y`, and `∃ i, x i ≠ 0`, yet admits no global minimizer.
Justifies `IsMinOn ... wstar` as the sharp formulation of "`w*` is finite" (`1d-case.tex:20`). -/
theorem exists_zero_sample_separable_without_minimizer :
    ∃ (n : ℕ) (x y : Fin n → ℝ), 0 < n ∧ IsBinaryLabels y ∧ IsNonSeparable1D x y ∧
      (∃ i : Fin n, x i ≠ 0) ∧
      ¬ ∃ wstar : ℝ, IsMinOn (classificationLoss1D logisticLoss x y) Set.univ wstar := by
  refine ⟨2, ![1, 0], ![1, 1], by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> left <;> rfl
  · intro w
    refine ⟨1, ?_⟩
    simp
  · refine ⟨0, ?_⟩
    simp
  · rintro ⟨wstar, hmin⟩
    have hdec : logisticLoss (-(wstar + 1)) < logisticLoss (-wstar) :=
      logisticLoss_assumption.strictMono (by linarith)
    have hlt : classificationLoss1D logisticLoss ![1, 0] ![1, 1] (wstar + 1) <
        classificationLoss1D logisticLoss ![1, 0] ![1, 1] wstar := by
      simp only [classificationLoss1D_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        neg_mul, one_mul, neg_zero]
      linarith
    exact not_lt_of_ge (hmin (Set.mem_univ (wstar + 1))) hlt

end FiniteMinimizerBridges

/-! ### 2. Formalization Note 2: Missing Second Kink Hyperplane `{ε = 0 ∧ wᵀ q = 0}` in 2D -/

section TwoDimSecondKickKinkErratum

private lemma hasGradientAt_inner_fin2 (q w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, u⟫_ℝ) q w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) q = innerSL ℝ q := by
    ext v
    simp
  rw [hdual]
  exact (innerSL ℝ q).hasFDerivAt

/-- **Counterexample to `lemma:perturbed-T-differentiable-2d` (`app-2d-proofs.tex:508–518`)**:
For any `C^1` base loss `L : EuclideanSpace ℝ (Fin 2) → ℝ`, `c₁ : ℝ`, `c₂ > 0`, vectors
`p, q` with `q ≠ 0`, and any point `w₀` satisfying `0 < ⟪p, w₀⟫_ℝ` and `⟪q, w₀⟫_ℝ = 0` (so
`(0, w₀)` is strictly off `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}`), the zero-temperature objective
`L₀(w) = L(w) + c₁ max (-⟪p, w⟫_ℝ) 0 + c₂ max (-⟪q, w⟫_ℝ) 0` is NOT differentiable at `w₀`,
and for every `η > 0`, the zero-temperature GD map `gdStep L₀ η` is NOT continuous at `w₀`. -/
theorem erratum_2d_second_kick_kink_nondiff
    {L : EuclideanSpace ℝ (Fin 2) → ℝ} (hL : ContDiff ℝ 1 L)
    (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    {p q w₀ : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0)
    (hpw₀ : 0 < ⟪p, w₀⟫_ℝ) (hqw₀ : ⟪q, w₀⟫_ℝ = 0) {η : ℝ} (hη : 0 < η) :
    let L₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ L u + c₁ * max (-⟪p, u⟫_ℝ) 0 + c₂ * max (-⟪q, u⟫_ℝ) 0
    ¬ DifferentiableAt ℝ L₀ w₀ ∧ ¬ ContinuousAt (gdStep L₀ η) w₀ := by
  intro L₀
  have hL_diff : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hL_grad_cont : Continuous (gradient L) := hL.continuous_gradient one_ne_zero
  have hnorm_sq : ⟪q, q⟫_ℝ = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
  have hnorm_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hq)
  have hp_open : IsOpen {u : EuclideanSpace ℝ (Fin 2) | 0 < ⟪p, u⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hq_pos_open : IsOpen {u : EuclideanSpace ℝ (Fin 2) | 0 < ⟪q, u⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hq_neg_open : IsOpen {u : EuclideanSpace ℝ (Fin 2) | ⟪q, u⟫_ℝ < 0} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hp_nhds : ∀ᶠ t : ℝ in 𝓝 0, 0 < ⟪p, w₀ + t • q⟫_ℝ := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ⟪p, w₀ + t • q⟫_ℝ) 0 :=
      (continuous_const.inner
        (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    have h0 : (0 : ℝ) < ⟪p, w₀ + (0 : ℝ) • q⟫_ℝ := by simpa using hpw₀
    exact hcont.eventually (Ioi_mem_nhds h0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hp_nhds
  refine ⟨?_, ?_⟩
  · intro hdiff
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ max (-⟪q, u⟫_ℝ) 0
    let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ w₀ + t • q
    have hp_ev : ∀ᶠ u in 𝓝 w₀, 0 < ⟪p, u⟫_ℝ := hp_open.mem_nhds hpw₀
    have hφ_ev : φ =ᶠ[𝓝 w₀] fun u ↦ c₂⁻¹ * (L₀ u - L u) := by
      filter_upwards [hp_ev] with u hu
      have hmax0 : max (-⟪p, u⟫_ℝ) 0 = 0 := max_eq_right (by linarith)
      simp only [L₀, φ, hmax0, mul_zero, add_zero]
      field_simp [hc₂.ne']
      ring
    have hφ_diff : DifferentiableAt ℝ φ w₀ := by
      have hrhs : DifferentiableAt ℝ (fun u ↦ c₂⁻¹ * (L₀ u - L u)) w₀ :=
        ((hdiff.sub (hL_diff w₀)).const_mul c₂⁻¹)
      exact hφ_ev.differentiableAt_iff.2 hrhs
    have hline_diff : DifferentiableAt ℝ line 0 :=
      (differentiableAt_id.smul_const q).const_add w₀
    have hcomp : DifferentiableAt ℝ (φ ∘ line) 0 := by
      have h0 : line 0 = w₀ := by simp [line]
      rw [← h0] at hφ_diff
      exact hφ_diff.comp 0 hline_diff
    have hval : ∀ t : ℝ, (φ ∘ line) t = max (-t * ‖q‖ ^ 2) 0 := fun t ↦ by
      simp only [Function.comp_apply, φ, line, inner_add_right, inner_smul_right, hqw₀,
        hnorm_sq, zero_add]
      ring_nf
    have hval0 : (φ ∘ line) 0 = 0 := by rw [hval 0]; simp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hcomp.hasDerivAt
    have hpos0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
    have hpos_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨hpos0, Filter.Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
    have hneg_seq : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using hpos0.neg,
          Filter.Eventually.of_forall fun k ↦ neg_ne_zero.2 (inv_ne_zero (by positivity))⟩
    have hlim_pos : deriv (φ ∘ line) 0 = 0 := by
      have hcomp_pos := hslope.comp hpos_seq
      have hconst : (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)⁻¹ •
          ((φ ∘ line) (0 + ((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) = fun _ ↦ (0 : ℝ) := by
        ext k
        rw [zero_add, hval _, hval0]
        have hle : -((k : ℝ) + 1)⁻¹ * ‖q‖ ^ 2 ≤ 0 := by
          have hinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
          nlinarith [hnorm_pos]
        rw [max_eq_right hle, sub_self, smul_zero]
      change Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)⁻¹ •
        ((φ ∘ line) (0 + ((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) atTop (𝓝 (deriv (φ ∘ line) 0))
        at hcomp_pos
      rw [hconst] at hcomp_pos
      exact tendsto_nhds_unique hcomp_pos tendsto_const_nhds
    have hlim_neg : deriv (φ ∘ line) 0 = -(‖q‖ ^ 2) := by
      have hcomp_neg := hslope.comp hneg_seq
      have hconst : (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹)⁻¹ •
          ((φ ∘ line) (0 + -((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) =
            fun _ ↦ -(‖q‖ ^ 2) := by
        ext k
        rw [zero_add, hval _, hval0]
        have hinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        have hge : 0 ≤ -(-((k : ℝ) + 1)⁻¹) * ‖q‖ ^ 2 := by nlinarith [hnorm_pos]
        rw [max_eq_left hge, sub_zero, smul_eq_mul]
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      change Tendsto (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹)⁻¹ •
        ((φ ∘ line) (0 + -((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) atTop (𝓝 (deriv (φ ∘ line) 0))
        at hcomp_neg
      rw [hconst] at hcomp_neg
      exact tendsto_nhds_unique hcomp_neg tendsto_const_nhds
    linarith
  · intro hcont
    have hline_cont : Continuous (fun t : ℝ ↦ w₀ + t • q) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcomp_cont : ContinuousAt (fun t : ℝ ↦ gdStep L₀ η (w₀ + t • q)) 0 := by
      have h0 : w₀ + (0 : ℝ) • q = w₀ := by simp
      exact (hcont.comp_of_eq hline_cont.continuousAt h0)
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        gdStep L₀ η (w₀ + t • q) = gdStep L η (w₀ + t • q) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
      have hp_t : 0 < ⟪p, w₀ + t • q⟫_ℝ := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2)
      have hq_t : 0 < ⟪q, w₀ + t • q⟫_ℝ := by
        rw [inner_add_right, inner_smul_right, hqw₀, hnorm_sq, zero_add]
        exact mul_pos ht.1 hnorm_pos
      have heq_nhds : L₀ =ᶠ[𝓝 (w₀ + t • q)] L := by
        filter_upwards [hp_open.mem_nhds hp_t, hq_pos_open.mem_nhds hq_t] with u hpu hqu
        simp only [L₀, max_eq_right (by linarith : -⟪p, u⟫_ℝ ≤ 0),
          max_eq_right (by linarith : -⟪q, u⟫_ℝ ≤ 0), mul_zero, add_zero]
      have hgrad : gradient L₀ (w₀ + t • q) = gradient L (w₀ + t • q) := by
        simp only [gradient, heq_nhds.fderiv_eq]
      simp only [gdStep_apply, hgrad]
    have hneg_ev : ∀ᶠ t : ℝ in 𝓝[<] 0,
        gdStep L₀ η (w₀ + t • q) = gdStep L η (w₀ + t • q) + (η * c₂) • q := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ_pos)] with t ht
      have hp_t : 0 < ⟪p, w₀ + t • q⟫_ℝ := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]
        linarith [ht.1])
      have hq_t : ⟪q, w₀ + t • q⟫_ℝ < 0 := by
        rw [inner_add_right, inner_smul_right, hqw₀, hnorm_sq, zero_add]
        exact mul_neg_of_neg_of_pos ht.2 hnorm_pos
      have heq_nhds : L₀ =ᶠ[𝓝 (w₀ + t • q)] fun u ↦ L u - c₂ * ⟪q, u⟫_ℝ := by
        filter_upwards [hp_open.mem_nhds hp_t, hq_neg_open.mem_nhds hq_t] with u hpu hqu
        simp only [L₀, max_eq_right (by linarith : -⟪p, u⟫_ℝ ≤ 0),
          max_eq_left (by linarith : 0 ≤ -⟪q, u⟫_ℝ), mul_zero, add_zero]
        ring
      have hgrad_sub : HasGradientAt (fun u ↦ L u - c₂ * ⟪q, u⟫_ℝ)
          (gradient L (w₀ + t • q) - c₂ • q) (w₀ + t • q) := by
        have h1 : HasFDerivAt L (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (gradient L (w₀ + t • q))) (w₀ + t • q) :=
          hasGradientAt_iff_hasFDerivAt.1 (hL_diff (w₀ + t • q)).hasGradientAt
        have h2 : HasFDerivAt (fun u ↦ c₂ * ⟪q, u⟫_ℝ)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (c₂ • q)) (w₀ + t • q) := by
          have hi := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_inner_fin2 q (w₀ + t • q))
          convert hi.const_smul c₂ using 1
          ext v
          simp [smul_eq_mul]
        exact hasGradientAt_iff_hasFDerivAt.2 (by
          convert h1.fun_sub h2 using 1
          exact map_sub (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) _ _)
      have hgrad : gradient L₀ (w₀ + t • q) = gradient L (w₀ + t • q) - c₂ • q := by
        rw [gradient, heq_nhds.fderiv_eq, ← gradient, hgrad_sub.gradient]
      simp only [gdStep_apply, hgrad, smul_sub, smul_smul]
      abel
    have hT_L_cont : Continuous (fun t : ℝ ↦ gdStep L η (w₀ + t • q)) := by
      simp only [gdStep_apply]
      exact hline_cont.sub
        ((continuous_const (y := η)).smul (hL_grad_cont.comp hline_cont))
    have hlim_pos : Tendsto (fun t : ℝ ↦ gdStep L₀ η (w₀ + t • q)) (𝓝[>] 0)
        (𝓝 (gdStep L η w₀)) := by
      have h1 : Tendsto (fun t : ℝ ↦ gdStep L η (w₀ + t • q)) (𝓝[>] 0)
          (𝓝 (gdStep L η (w₀ + (0 : ℝ) • q))) :=
        hT_L_cont.continuousWithinAt.tendsto
      simp only [zero_smul, add_zero] at h1
      exact h1.congr' (hpos_ev.mono fun _ h ↦ h.symm)
    have hlim_neg : Tendsto (fun t : ℝ ↦ gdStep L₀ η (w₀ + t • q)) (𝓝[<] 0)
        (𝓝 (gdStep L η w₀ + (η * c₂) • q)) := by
      have h1 : Tendsto (fun t : ℝ ↦ gdStep L η (w₀ + t • q) + (η * c₂) • q) (𝓝[<] 0)
          (𝓝 (gdStep L η (w₀ + (0 : ℝ) • q) + (η * c₂) • q)) :=
        (hT_L_cont.add continuous_const).continuousWithinAt.tendsto
      simp only [zero_smul, add_zero] at h1
      exact h1.congr' (hneg_ev.mono fun _ h ↦ h.symm)
    have hlim1 : Tendsto (fun t : ℝ ↦ gdStep L₀ η (w₀ + t • q)) (𝓝[>] 0)
        (𝓝 (gdStep L₀ η w₀)) := by
      simpa using hcomp_cont.continuousWithinAt.tendsto
    have hlim2 : Tendsto (fun t : ℝ ↦ gdStep L₀ η (w₀ + t • q)) (𝓝[<] 0)
        (𝓝 (gdStep L₀ η w₀)) := by
      simpa using hcomp_cont.continuousWithinAt.tendsto
    have heq1 : gdStep L₀ η w₀ = gdStep L η w₀ := tendsto_nhds_unique hlim1 hlim_pos
    have heq2 : gdStep L₀ η w₀ = gdStep L η w₀ + (η * c₂) • q :=
      tendsto_nhds_unique hlim2 hlim_neg
    have hjump : (η * c₂) • q = 0 := by
      rw [← add_right_inj (gdStep L η w₀), add_zero]
      exact (heq1.symm.trans heq2).symm
    rcases smul_eq_zero.1 hjump with hmul | hq0
    · exact (mul_pos hη hc₂).ne' hmul
    · exact hq hq0

/-- Concrete instantiation of `erratum_2d_second_kick_kink_nondiff` on the paper's 2D
perturbation normals `p = (w₁*, -w₂*)ᵀ` and `q = (0, w₂*)ᵀ` (`app-2d-proofs.tex:460`) at
`w₀ = (1, 0)ᵀ`, which lies off `{ε = 0 ∧ ⟪p, w⟫_ℝ = 0}` yet on `{ε = 0 ∧ ⟪q, w⟫_ℝ = 0}`. -/
theorem erratum_2d_second_kick_kink_paper_witness
    {L : EuclideanSpace ℝ (Fin 2) → ℝ} (hL : ContDiff ℝ 1 L)
    {w₁ w₂ c₂ η : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (c₁ : ℝ) (hc₂ : 0 < c₂) (hη : 0 < η) :
    let p := vec2 w₁ (-w₂)
    let q := vec2 0 w₂
    let w₀ := vec2 1 0
    let L₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ L u + c₁ * max (-⟪p, u⟫_ℝ) 0 + c₂ * max (-⟪q, u⟫_ℝ) 0
    0 < ⟪p, w₀⟫_ℝ ∧ ⟪q, w₀⟫_ℝ = 0 ∧
      ¬ DifferentiableAt ℝ L₀ w₀ ∧ ¬ ContinuousAt (gdStep L₀ η) w₀ := by
  have hp : 0 < ⟪vec2 w₁ (-w₂), vec2 1 0⟫_ℝ := by
    rw [inner_vec2]
    linarith
  have hq : ⟪vec2 0 w₂, vec2 1 0⟫_ℝ = 0 := by
    rw [inner_vec2]
    ring
  have hqne : vec2 0 w₂ ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp only [vec2_one, WithLp.ofLp_zero, Pi.zero_apply] at h1
    exact hw₂.ne' h1
  exact ⟨hp, hq, erratum_2d_second_kick_kink_nondiff hL c₁ hc₂ hqne hp hq hη⟩

end TwoDimSecondKickKinkErratum

/-! ### 3. Third-Derivative Tail Decay for `logisticLoss` and `squareplusLoss` -/

section ThirdDerivDecayVerification

/-- Closed-form third derivative of the logistic loss:
`ℓ'''(z) = σ(z) (1 - σ(z)) (1 - 2 σ(z))`. -/
theorem logisticLoss_deriv3 (z : ℝ) :
    deriv (deriv (deriv logisticLoss)) z =
      Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) := by
  have hfun : deriv (deriv logisticLoss) =
      fun t : ℝ ↦ Real.sigmoid t * (1 - Real.sigmoid t) :=
    funext logisticLoss_deriv2
  rw [hfun]
  have h1 : HasDerivAt Real.sigmoid (Real.sigmoid z * (1 - Real.sigmoid z)) z :=
    Real.hasDerivAt_sigmoid z
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.sigmoid t)
      (-(Real.sigmoid z * (1 - Real.sigmoid z))) z := by
    simpa using (hasDerivAt_const z 1).fun_sub h1
  have hmul := h1.mul h2
  convert hmul.deriv using 1
  ring

private lemma abs_logisticLoss_deriv3_le_exp (z : ℝ) :
    |deriv (deriv (deriv logisticLoss)) z| ≤ Real.exp z := by
  rw [logisticLoss_deriv3]
  have hsig_pos : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hsig_lt : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  have hsig_le_exp : Real.sigmoid z ≤ Real.exp z := by
    rw [Real.sigmoid_def]
    have hden_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
    have hden_ge : Real.exp (-z) ≤ 1 + Real.exp (-z) := by linarith
    calc (1 + Real.exp (-z))⁻¹ ≤ (Real.exp (-z))⁻¹ := inv_anti₀ hden_pos hden_ge
      _ = Real.exp z := by rw [Real.exp_neg, inv_inv]
  have h1 : |1 - Real.sigmoid z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |1 - 2 * Real.sigmoid z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)|
      = Real.sigmoid z * |1 - Real.sigmoid z| * |1 - 2 * Real.sigmoid z| := by
          rw [abs_mul, abs_mul, abs_of_pos hsig_pos]
    _ ≤ Real.sigmoid z * 1 * 1 := by gcongr
    _ = Real.sigmoid z := by ring
    _ ≤ Real.exp z := hsig_le_exp

/-- Rapid third-derivative tail decay of `logisticLoss`:
`|z| ^ (5 / 2 : ℝ) * ℓ'''(z) → 0` as `z → -∞`. -/
theorem logisticLoss_tendsto_rpow_deriv3_atBot :
    Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv logisticLoss)) z)
      atBot (𝓝 0) := by
  have hlim_pos : Tendsto (fun t : ℝ ↦ t ^ (5 / 2 : ℝ) * Real.exp (-1 * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2 : ℝ) 1 one_pos
  have hlim : Tendsto (fun z : ℝ ↦ (-z) ^ (5 / 2 : ℝ) * Real.exp z) atBot (𝓝 0) := by
    have hc := hlim_pos.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using hc
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_le_atBot 0] with z hz
  dsimp only [Function.comp_def]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _), abs_of_nonpos hz]
  exact mul_le_mul_of_nonneg_left (abs_logisticLoss_deriv3_le_exp z)
    (Real.rpow_nonneg (neg_nonneg.2 hz) _)

/-- Cubic third-derivative tail decay of `logisticLoss`:
`z ^ 3 * deriv^[3] logisticLoss z → 0` as `z → -∞`. -/
theorem logisticLoss_tendsto_pow3_deriv3_atBot :
    Tendsto (fun z : ℝ ↦ z ^ 3 * deriv^[3] logisticLoss z) atBot (𝓝 0) := by
  have hlim_pos : Tendsto (fun t : ℝ ↦ t ^ 3 * Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have hlim : Tendsto (fun z : ℝ ↦ (-z) ^ 3 * Real.exp z) atBot (𝓝 0) := by
    have hc := hlim_pos.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using hc
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_le_atBot 0] with z hz
  dsimp only [Function.comp_def]
  have h3 : deriv^[3] logisticLoss z = deriv (deriv (deriv logisticLoss)) z := rfl
  rw [h3, abs_mul, abs_pow, abs_of_nonpos hz]
  exact mul_le_mul_of_nonneg_left (abs_logisticLoss_deriv3_le_exp z)
    (pow_nonneg (neg_nonneg.2 hz) 3)

/-- Closed-form third derivative of the squareplus loss:
`ℓ'''(z) = -6 z / (4 + z ^ 2) ^ (5 / 2)`. -/
theorem squareplusLoss_deriv3 (z : ℝ) :
    deriv (deriv (deriv squareplusLoss)) z = -6 * z / (4 + z ^ 2) ^ (5 / 2 : ℝ) := by
  have hpos : ∀ t : ℝ, 0 < 4 + t ^ 2 := fun t ↦ by positivity
  have hfun : deriv (deriv squareplusLoss) =
      fun t : ℝ ↦ 2 * (4 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
    funext t
    rw [squareplusLoss_deriv2, div_eq_mul_inv, ← Real.rpow_neg (hpos t).le]
  rw [hfun]
  have hbase : HasDerivAt (fun t : ℝ ↦ 4 + t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 4
  have hrpow : HasDerivAt (fun t : ℝ ↦ (4 + t ^ 2) ^ (-(3 / 2 : ℝ)))
      (2 * z * (-(3 / 2 : ℝ)) * (4 + z ^ 2) ^ (-(3 / 2 : ℝ) - 1)) z :=
    HasDerivAt.rpow_const hbase (Or.inl (hpos z).ne')
  have hmul := hrpow.const_mul 2
  have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [hmul.deriv, hexp, Real.rpow_neg (hpos z).le]
  ring

/-- Rapid third-derivative tail decay of `squareplusLoss`:
`|z| ^ (5 / 2 : ℝ) * ℓ'''(z) → 0` as `z → -∞`. -/
theorem squareplusLoss_tendsto_rpow_deriv3_atBot :
    Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv squareplusLoss)) z)
      atBot (𝓝 0) := by
  have hlim : Tendsto (fun z : ℝ ↦ 6 / (-z)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_le_atBot (-1)] with z hz
  dsimp only [Function.comp_def]
  have hz_neg : z < 0 := by linarith
  have hnz_ge1 : 1 ≤ -z := by linarith
  have hpos : 0 < 4 + z ^ 2 := by positivity
  have hrpow_pos : 0 < (4 + z ^ 2) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  have h_abs52 : |z| ^ (5 / 2 : ℝ) ≤ |z| ^ 3 := by
    have hle : |z| ^ (5 / 2 : ℝ) ≤ |z| ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by rw [abs_of_neg hz_neg]; exact hnz_ge1) (by norm_num)
    simpa [Real.rpow_natCast] using hle
  have h_den : |z| ^ 5 ≤ (4 + z ^ 2) ^ (5 / 2 : ℝ) := by
    have hsq : |z| ^ 5 = (z ^ 2) ^ (5 / 2 : ℝ) := by
      have hsq2 : z ^ 2 = |z| ^ ((2 : ℕ) : ℝ) := by simp [sq_abs]
      rw [hsq2, ← Real.rpow_mul (abs_nonneg z)]
      have hmul : ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [hmul, Real.rpow_natCast]
    rw [hsq]
    exact Real.rpow_le_rpow (sq_nonneg z) (by linarith) (by norm_num)
  rw [squareplusLoss_deriv3, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),
    abs_div, abs_of_pos hrpow_pos, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hfrac : 6 * |z| / (4 + z ^ 2) ^ (5 / 2 : ℝ) ≤ 6 * |z| / |z| ^ 5 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (abs_pos.2 hz_neg.ne) 5) h_den
  calc |z| ^ (5 / 2 : ℝ) * (6 * |z| / (4 + z ^ 2) ^ (5 / 2 : ℝ))
      ≤ |z| ^ 3 * (6 * |z| / |z| ^ 5) :=
        mul_le_mul h_abs52 hfrac (by positivity) (by positivity)
    _ = 6 / (-z) := by
        rw [abs_of_neg hz_neg]
        field_simp [(by linarith : -z ≠ 0)]

end ThirdDerivDecayVerification

/-!
### 4. Formalization Note 3: `spikeCurvatureLoss` and Non-Differentiability of Perturbed Step Size
-/

section SpikeCurvatureLossConstruction

private def spikeIntegrand (t : ℝ) : ℝ :=
  t ^ 3 / (1 + t ^ 4 + t ^ 16 * Real.sin t ^ 2)

private lemma spikeIntegrand_den_pos (t : ℝ) :
    0 < 1 + t ^ 4 + t ^ 16 * Real.sin t ^ 2 := by
  have : 0 ≤ t ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have : 0 ≤ t ^ 16 * Real.sin t ^ 2 := by rw [show t ^ 16 = (t ^ 8) ^ 2 by ring]; positivity
  linarith

private lemma spikeIntegrand_contDiff : ContDiff ℝ 3 spikeIntegrand := by
  refine (contDiff_id.pow 3).div ?_ fun t ↦ (spikeIntegrand_den_pos t).ne'
  exact (contDiff_const.add (contDiff_id.pow 4)).add
    ((contDiff_id.pow 16).mul (Real.contDiff_sin.pow 2))

private lemma spikeIntegrand_continuous : Continuous spikeIntegrand :=
  spikeIntegrand_contDiff.continuous

private lemma spikeIntegrand_neg (t : ℝ) : spikeIntegrand (-t) = -spikeIntegrand t := by
  simp only [spikeIntegrand, Real.sin_neg]
  ring

private lemma spikeIntegrand_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ spikeIntegrand t :=
  div_nonneg (pow_nonneg ht 3) (spikeIntegrand_den_pos t).le

private lemma spikeIntegrand_pos {t : ℝ} (ht : 0 < t) : 0 < spikeIntegrand t :=
  div_pos (pow_pos ht 3) (spikeIntegrand_den_pos t)

private lemma arctan_half_pi_integral_le {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (1 + (A * u) ^ 2)⁻¹ ≤ Real.pi / (2 * A) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ Real.arctan (A * x) / A) ((1 + (A * u) ^ 2)⁻¹) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ A * x) A u := by simpa using (hasDerivAt_id u).const_mul A
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (A * x)) ((1 + (A * u) ^ 2)⁻¹ * A) u :=
      (Real.hasDerivAt_arctan' (A * u)).comp u h1
    convert h2.div_const A using 1
    field_simp [hA.ne']
  have hcont : Continuous (fun u : ℝ ↦ (1 + (A * u) ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
      (fun u ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [mul_zero, Real.arctan_zero, zero_div, sub_zero]
  calc Real.arctan (A * (Real.pi / 2)) / A ≤ (Real.pi / 2) / A :=
        div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le hA.le
    _ = Real.pi / (2 * A) := by ring

private lemma spikeCube_le_arctan_kernel {k : ℕ} (hk : 1 ≤ k) {t u : ℝ}
    (ht_lo : (k : ℝ) * Real.pi ≤ t) (ht_hi : t ≤ ((k : ℝ) + 1) * Real.pi)
    (hsin : (2 / Real.pi * u) ^ 2 ≤ Real.sin t ^ 2) :
    t ^ 3 * spikeIntegrand t ≤
      (2 * ((k : ℝ) * Real.pi)) ^ 6 *
        (1 + (((k : ℝ) * Real.pi) ^ 8 * (2 / Real.pi) * u) ^ 2)⁻¹ := by
  let a : ℝ := (k : ℝ) * Real.pi
  have ha_pos : 0 < a := mul_pos (Nat.cast_pos.2 hk) Real.pi_pos
  have hk_le : ((k : ℝ) + 1) * Real.pi ≤ 2 * a := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [a]; nlinarith [Real.pi_pos]
  have ht_nonneg : 0 ≤ t := ha_pos.le.trans ht_lo
  have hnum : t ^ 6 ≤ (2 * a) ^ 6 := pow_le_pow_left₀ ht_nonneg (ht_hi.trans hk_le) 6
  have hden_ge : 1 + (a ^ 8 * (2 / Real.pi) * u) ^ 2 ≤
      1 + t ^ 4 + t ^ 16 * Real.sin t ^ 2 := by
    have h2 := mul_le_mul (pow_le_pow_left₀ ha_pos.le ht_lo 16) hsin (sq_nonneg _)
      (pow_nonneg ht_nonneg 16)
    have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht_nonneg 4
    linarith [show (a ^ 8 * (2 / Real.pi) * u) ^ 2 = a ^ 16 * (2 / Real.pi * u) ^ 2 by ring]
  have hden_pos : 0 < 1 + (a ^ 8 * (2 / Real.pi) * u) ^ 2 := by positivity
  rw [show t ^ 3 * spikeIntegrand t = t ^ 6 / (1 + t ^ 4 + t ^ 16 * Real.sin t ^ 2) by
    dsimp only [spikeIntegrand]; ring, div_eq_mul_inv]
  exact mul_le_mul hnum (inv_anti₀ hden_pos hden_ge) (by positivity) (by positivity)

private lemma spikeIntegrand_cube_half_bound {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg_cont : Continuous g)
    (hg_lo : ∀ u ∈ Set.Icc 0 (Real.pi / 2), (k : ℝ) * Real.pi ≤ g u)
    (hg_hi : ∀ u ∈ Set.Icc 0 (Real.pi / 2), g u ≤ ((k : ℝ) + 1) * Real.pi)
    (hg_sin : ∀ u ∈ Set.Icc 0 (Real.pi / 2), (2 / Real.pi * u) ^ 2 ≤ Real.sin (g u) ^ 2) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (g u) ^ 3 * spikeIntegrand (g u) ≤ 16 / (k : ℝ) ^ 2 := by
  let a : ℝ := (k : ℝ) * Real.pi
  let A : ℝ := a ^ 8 * (2 / Real.pi)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have ha_pos : 0 < a := mul_pos hk_pos Real.pi_pos
  have hA_pos : 0 < A := by positivity
  have hf_cont : Continuous (fun u : ℝ ↦ (g u) ^ 3 * spikeIntegrand (g u)) :=
    ((hg_cont.pow 3).mul (spikeIntegrand_continuous.comp hg_cont))
  have hk_cont : Continuous (fun u : ℝ ↦ (2 * a) ^ 6 * (1 + (A * u) ^ 2)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (continuous_const.add
      ((continuous_const.mul continuous_id).pow 2)) (fun u ↦ by positivity))
  have hmono : ∫ u in (0 : ℝ)..(Real.pi / 2), (g u) ^ 3 * spikeIntegrand (g u) ≤
      ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * a) ^ 6 * (1 + (A * u) ^ 2)⁻¹ :=
    intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
      (hf_cont.intervalIntegrable 0 (Real.pi / 2)) (hk_cont.intervalIntegrable 0 (Real.pi / 2))
      fun u hu ↦ spikeCube_le_arctan_kernel hk (hg_lo u hu) (hg_hi u hu) (hg_sin u hu)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hbound : (2 * a) ^ 6 * (Real.pi / (2 * A)) = 16 / (k : ℝ) ^ 2 := by
    dsimp only [A, a]; field_simp [hk_pos.ne', Real.pi_pos.ne']; ring
  calc ∫ u in (0 : ℝ)..(Real.pi / 2), (g u) ^ 3 * spikeIntegrand (g u)
      ≤ (2 * a) ^ 6 * ∫ u in (0 : ℝ)..(Real.pi / 2), (1 + (A * u) ^ 2)⁻¹ := hmono
    _ ≤ (2 * a) ^ 6 * (Real.pi / (2 * A)) :=
        mul_le_mul_of_nonneg_left (arctan_half_pi_integral_le hA_pos) (by positivity)
    _ = 16 / (k : ℝ) ^ 2 := hbound

private lemma spikeIntegrand_cube_piece_bound {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Set.Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi),
      ‖t ^ 3 * spikeIntegrand t‖ ≤ 32 / (k : ℝ) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 * spikeIntegrand t
  let a : ℝ := (k : ℝ) * Real.pi
  let m : ℝ := ((k : ℝ) + 1 / 2) * Real.pi
  let b : ℝ := ((k : ℝ) + 1) * Real.pi
  have ha_pos : 0 < a := mul_pos (Nat.cast_pos.2 hk) Real.pi_pos
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith [Real.pi_pos]
  have hf_cont : Continuous f := (continuous_pow 3).mul spikeIntegrand_continuous
  have hnorm : ∫ t in Set.Icc a b, ‖f t‖ = ∫ t in Set.Icc a b, f t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ha_pos.le.trans ht.1
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 3) (spikeIntegrand_nonneg ht0))
  rw [hnorm, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable a m) (hf_cont.intervalIntegrable m b)]
  have hleft : ∫ t in a..m, f t ≤ 16 / (k : ℝ) ^ 2 := by
    have hc := intervalIntegral.integral_comp_add_right f a (a := 0) (b := Real.pi / 2)
    rw [zero_add, show Real.pi / 2 + a = m by dsimp only [a, m]; ring] at hc
    rw [← hc]
    refine spikeIntegrand_cube_half_bound hk (continuous_id.add continuous_const)
      (fun u hu ↦ by linarith [hu.1]) (fun u hu ↦ by dsimp only [a]; linarith [hu.2, Real.pi_pos])
      (fun u hu ↦ ?_)
    have hs := Real.sin_add_nat_mul_pi u k
    have hsq : Real.sin (u + a) ^ 2 = Real.sin u ^ 2 := by
      change Real.sin (u + (k : ℕ) * Real.pi) ^ 2 = Real.sin u ^ 2
      rw [hs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hsq]
    exact pow_le_pow_left₀ (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) hu.1)
      (Real.mul_le_sin hu.1 hu.2) 2
  have hright : ∫ t in m..b, f t ≤ 16 / (k : ℝ) ^ 2 := by
    have hc := intervalIntegral.integral_comp_sub_left f b (a := 0) (b := Real.pi / 2)
    rw [show b - Real.pi / 2 = m by dsimp only [b, m]; ring, sub_zero] at hc
    rw [← hc]
    refine spikeIntegrand_cube_half_bound hk (continuous_const.sub continuous_id)
      (fun u hu ↦ by dsimp only [a, b]; linarith [hu.2, Real.pi_pos])
      (fun u hu ↦ by linarith [hu.1]) (fun u hu ↦ ?_)
    have hb_eq : b = ((k + 1 : ℕ) : ℝ) * Real.pi := by dsimp only [b]; push_cast; rfl
    have hs := Real.sin_nat_mul_pi_sub u (k + 1)
    have hsq : Real.sin (b - u) ^ 2 = Real.sin u ^ 2 := by
      rw [hb_eq, hs, neg_sq, mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hsq]
    exact pow_le_pow_left₀ (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) hu.1)
      (Real.mul_le_sin hu.1 hu.2) 2
  calc (∫ t in a..m, f t) + ∫ t in m..b, f t
      ≤ 16 / (k : ℝ) ^ 2 + 16 / (k : ℝ) ^ 2 := add_le_add hleft hright
    _ = 32 / (k : ℝ) ^ 2 := by ring

private lemma spikeIntegrand_cube_integrableOn_Ici :
    IntegrableOn (fun t : ℝ ↦ t ^ 3 * spikeIntegrand t) (Set.Ici 0) := by
  let s : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)
  have h_union : Set.Ici (0 : ℝ) = ⋃ k : ℕ, s k := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, s, Set.mem_Icc]
    refine ⟨fun ht ↦ ⟨Nat.floor (t / Real.pi),
      (le_div_iff₀ Real.pi_pos).1 (Nat.floor_le (div_nonneg ht Real.pi_pos.le)),
      by linarith [(div_lt_iff₀ Real.pi_pos).1 (Nat.lt_floor_add_one (t / Real.pi))]⟩,
      fun ⟨k, hk0, _⟩ ↦ le_trans (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le) hk0⟩
  have hf_cont : Continuous (fun t : ℝ ↦ t ^ 3 * spikeIntegrand t) :=
    (continuous_pow 3).mul spikeIntegrand_continuous
  have h_sum_shift :
      Summable (fun k : ℕ ↦ ∫ t in s (k + 1), ‖t ^ 3 * spikeIntegrand t‖) := by
    have h_p : Summable (fun k : ℕ ↦ 32 * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := (-2 : ℝ))).2
        (by norm_num))).mul_left 32
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) h_p
    have hrw : 32 / ((k + 1 : ℕ) : ℝ) ^ 2 = 32 * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast, div_eq_mul_inv]
    simpa [s, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, ← hrw] using
      spikeIntegrand_cube_piece_bound (Nat.succ_le_succ (Nat.zero_le k))
  rw [h_union]
  exact MeasureTheory.integrableOn_iUnion_of_summable_integral_norm
    (fun _ ↦ hf_cont.integrableOn_Icc) ((summable_nat_add_iff 1).1 h_sum_shift)

private lemma spikeIntegrand_integrableOn_Ioi :
    IntegrableOn spikeIntegrand (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union
    (spikeIntegrand_continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
  refine Integrable.mono'
    (spikeIntegrand_cube_integrableOn_Ici.mono_set fun t ht ↦ zero_le_one.trans (le_of_lt ht))
    spikeIntegrand_continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1.le
  rw [Real.norm_of_nonneg (spikeIntegrand_nonneg ht0)]
  exact le_mul_of_one_le_left (spikeIntegrand_nonneg ht0) (one_le_pow₀ ht1.le)

private lemma setIntegral_Ioc_pos_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : Continuous f) (hpos : ∀ t ∈ Set.Icc a b, 0 < f t) :
    0 < ∫ t in Set.Ioc a b, f t := by
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 hab.le) hf_cont.continuousOn
  have hm_pos : 0 < (b - a) * f t₀ := mul_pos (sub_pos.2 hab) (hpos t₀ ht₀_mem)
  have hconst : (b - a) * f t₀ = ∫ _t in a..b, f t₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hmono : ∫ _t in a..b, f t₀ ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hf_cont.intervalIntegrable a b) fun t ht ↦ ht₀_min ht
  rw [← intervalIntegral.integral_of_le hab.le]
  exact lt_of_lt_of_le hm_pos (hconst.trans_le hmono)

private lemma integrableOn_Iio_neg_of_Ioi {f : ℝ → ℝ} {a : ℝ}
    (h : IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Ioi a)) :
    IntegrableOn f (Set.Iio (-a)) := by
  have hcomp := ((MeasureTheory.Measure.measurePreserving_neg
    (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h
  rw [show (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) by ext x; simp] at hcomp
  simpa [Function.comp_def, neg_neg] using hcomp

private lemma integrableOn_Ioi_neg_of_Iic {f : ℝ → ℝ} {z : ℝ}
    (h : IntegrableOn f (Set.Iic z)) :
    IntegrableOn (fun r : ℝ ↦ f (-r)) (Set.Ioi (-z)) := by
  have hcomp := ((MeasureTheory.Measure.measurePreserving_neg
    (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h
  rw [show (fun x : ℝ ↦ -x) ⁻¹' Set.Iic z = Set.Ici (-z) by ext r; simp] at hcomp
  exact hcomp.mono_set Set.Ioi_subset_Ici_self

private lemma hasDerivAt_integral_Iic {f : ℝ → ℝ}
    (hf_int : ∀ z : ℝ, IntegrableOn f (Set.Iic z)) (hf_cont : Continuous f) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in Set.Iic t, f u) (f z) z := by
  have hadd : (fun t : ℝ ↦ ∫ u in Set.Iic t, f u) =
      fun t : ℝ ↦ (∫ u in Set.Iic 0, f u) + ∫ u in (0 : ℝ)..t, f u := by
    ext t
    rcases le_total 0 t with ht | ht
    · have h_union : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t := (Set.Iic_union_Ioc_eq_Iic ht).symm
      rw [h_union, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (hf_int 0) ((hf_int t).mono_set Set.Ioc_subset_Iic_self),
        ← intervalIntegral.integral_of_le ht]
    · have h_union : Set.Iic (0 : ℝ) = Set.Iic t ∪ Set.Ioc t 0 :=
        (Set.Iic_union_Ioc_eq_Iic ht).symm
      have h0 : ∫ u in Set.Iic 0, f u =
          (∫ u in Set.Iic t, f u) + ∫ u in Set.Ioc t 0, f u := by
        rw [h_union, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc (hf_int t) ((hf_int 0).mono_set Set.Ioc_subset_Iic_self)]
      rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_symm 0 t] at h0
      linarith
  rw [hadd]
  have hi := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 z)
    (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  simpa using (hasDerivAt_const z (∫ u in Set.Iic 0, f u)).fun_add hi

private def spikeTail (z : ℝ) : ℝ :=
  (∫ t in Set.Ioi 0, spikeIntegrand t) - ∫ t in (0 : ℝ)..z, spikeIntegrand t

private lemma spikeTail_hasDerivAt (z : ℝ) :
    HasDerivAt spikeTail (-spikeIntegrand z) z := by
  change HasDerivAt
    (fun x : ℝ ↦ (∫ t in Set.Ioi 0, spikeIntegrand t) - ∫ t in (0 : ℝ)..x, spikeIntegrand t) _ z
  have hi := intervalIntegral.integral_hasDerivAt_right
    (spikeIntegrand_continuous.intervalIntegrable 0 z)
    (spikeIntegrand_continuous.stronglyMeasurableAtFilter _ _)
    spikeIntegrand_continuous.continuousAt
  simpa using (hasDerivAt_const z (∫ t in Set.Ioi 0, spikeIntegrand t)).fun_sub hi

private lemma spikeTail_contDiff : ContDiff ℝ 4 spikeTail := by
  have h3 : (4 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h3, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (spikeTail_hasDerivAt z).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
  rw [show deriv spikeTail = fun z : ℝ ↦ -spikeIntegrand z from
    funext fun z ↦ (spikeTail_hasDerivAt z).deriv]
  exact spikeIntegrand_contDiff.neg

private lemma spikeTail_neg (z : ℝ) : spikeTail (-z) = spikeTail z := by
  have hc := intervalIntegral.integral_comp_neg spikeIntegrand (a := 0) (b := z)
  simp_rw [spikeIntegrand_neg, intervalIntegral.integral_neg, neg_zero,
    intervalIntegral.integral_symm 0 (-z)] at hc
  simp only [spikeTail, show ∫ x in (0 : ℝ)..(-z), spikeIntegrand x =
    ∫ x in (0 : ℝ)..z, spikeIntegrand x by linarith]

private lemma spikeTail_eq_integral_Ioi {z : ℝ} (hz : 0 ≤ z) :
    spikeTail z = ∫ t in Set.Ioi z, spikeIntegrand t := by
  have hadd : ∫ t in Set.Ioi 0, spikeIntegrand t =
      (∫ t in Set.Ioc 0 z, spikeIntegrand t) + ∫ t in Set.Ioi z, spikeIntegrand t := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hz).symm]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (spikeIntegrand_integrableOn_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (spikeIntegrand_integrableOn_Ioi.mono_set (Set.Ioi_subset_Ioi hz))
  rw [spikeTail, hadd, intervalIntegral.integral_of_le hz]
  ring

private lemma spikeTail_pos (z : ℝ) : 0 < spikeTail z := by
  suffices hnonneg : ∀ w : ℝ, 0 ≤ w → 0 < spikeTail w by
    rcases le_total 0 z with hz | hz
    · exact hnonneg z hz
    · rw [← spikeTail_neg z]
      exact hnonneg (-z) (neg_nonneg.2 hz)
  intro w hw
  rw [spikeTail_eq_integral_Ioi hw]
  have hbox : 0 < ∫ t in Set.Ioc (w + 1) (w + 2), spikeIntegrand t :=
    setIntegral_Ioc_pos_of_pos (by linarith) spikeIntegrand_continuous
      fun t ht ↦ spikeIntegrand_pos (by linarith [ht.1])
  refine lt_of_lt_of_le hbox (MeasureTheory.setIntegral_mono_set
    (spikeIntegrand_integrableOn_Ioi.mono_set (Set.Ioi_subset_Ioi hw)) ?_
    (Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc (w + 1) (w + 2)) ↦
      show w < t by linarith [ht.1]))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact spikeIntegrand_nonneg (hw.trans (le_of_lt ht))

private lemma spikeTail_monoOn_Iic : MonotoneOn spikeTail (Set.Iic 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Iic 0) spikeTail_contDiff.continuous.continuousOn
    (spikeTail_contDiff.differentiable (by norm_num)).differentiableOn fun z hz ↦ ?_
  rw [(spikeTail_hasDerivAt z).deriv, ← neg_neg z, spikeIntegrand_neg, neg_neg]
  exact spikeIntegrand_nonneg (neg_nonneg.2 (interior_subset hz : z ≤ 0))

private lemma spikeTail_antitoneOn_Ici : AntitoneOn spikeTail (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) spikeTail_contDiff.continuous.continuousOn
    (spikeTail_contDiff.differentiable (by norm_num)).differentiableOn fun z hz ↦ ?_
  rw [(spikeTail_hasDerivAt z).deriv]
  exact neg_nonpos.2 (spikeIntegrand_nonneg (interior_subset hz : 0 ≤ z))

private def spikeCubeMass : ℝ :=
  ∫ t in Set.Ioi 0, t ^ 3 * spikeIntegrand t

private lemma spikeTail_le_cube_bound {z : ℝ} (hz : 0 < z) :
    spikeTail z ≤ spikeCubeMass * z ^ (-3 : ℝ) := by
  have hz3 : z ^ 3 * spikeTail z ≤ spikeCubeMass := by
    rw [spikeTail_eq_integral_Ioi hz.le, ← MeasureTheory.integral_const_mul]
    have h1 : ∫ t in Set.Ioi z, z ^ 3 * spikeIntegrand t ≤
        ∫ t in Set.Ioi z, t ^ 3 * spikeIntegrand t :=
      MeasureTheory.setIntegral_mono_on
        ((spikeIntegrand_integrableOn_Ioi.mono_set (Set.Ioi_subset_Ioi hz.le)).const_mul (z ^ 3))
        (spikeIntegrand_cube_integrableOn_Ici.mono_set (fun t ht ↦ hz.le.trans ht.le))
        measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hz.le (le_of_lt ht) 3) (spikeIntegrand_nonneg (hz.le.trans ht.le))
    have h2 : ∫ t in Set.Ioi z, t ^ 3 * spikeIntegrand t ≤ spikeCubeMass := by
      refine MeasureTheory.setIntegral_mono_set
        (spikeIntegrand_cube_integrableOn_Ici.mono_set Set.Ioi_subset_Ici_self) ?_
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hz.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (pow_nonneg (le_of_lt ht) 3) (spikeIntegrand_nonneg (le_of_lt ht))
    exact h1.trans h2
  have hz3_pos : 0 < z ^ 3 := pow_pos hz 3
  have hrpow : (z ^ 3)⁻¹ = z ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast]
  calc spikeTail z = (z ^ 3 * spikeTail z) * (z ^ 3)⁻¹ := by field_simp [hz3_pos.ne']
    _ ≤ spikeCubeMass * (z ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hz3 (inv_pos.2 hz3_pos).le
    _ = spikeCubeMass * z ^ (-3 : ℝ) := by rw [hrpow]

private lemma spikeTail_integrable : Integrable spikeTail := by
  have hIoi1 : IntegrableOn spikeTail (Set.Ioi 1) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul
        spikeCubeMass)
      spikeTail_contDiff.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (spikeTail_pos z).le]
    exact spikeTail_le_cube_bound (zero_lt_one.trans hz)
  have hIio1 : IntegrableOn spikeTail (Set.Iio (-1)) :=
    integrableOn_Iio_neg_of_Ioi (by simpa [spikeTail_neg] using hIoi1)
  have h_univ : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt x 1 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ, h_univ]
  exact hIio1.union (spikeTail_contDiff.continuous.integrableOn_Icc.union hIoi1)

private def spikeTotalMass : ℝ := ∫ u : ℝ, spikeTail u

private lemma spikeTotalMass_pos : 0 < spikeTotalMass := by
  have hbox : 0 < ∫ u in Set.Ioc (0 : ℝ) 1, spikeTail u :=
    setIntegral_Ioc_pos_of_pos zero_lt_one spikeTail_contDiff.continuous fun u _ ↦ spikeTail_pos u
  exact lt_of_lt_of_le hbox (MeasureTheory.setIntegral_le_integral spikeTail_integrable
    (Filter.Eventually.of_forall fun u ↦ (spikeTail_pos u).le))

private def spikeNormTail (z : ℝ) : ℝ :=
  spikeTail z / spikeTotalMass

private lemma spikeNormTail_hasDerivAt (z : ℝ) :
    HasDerivAt spikeNormTail (-spikeIntegrand z / spikeTotalMass) z := by
  change HasDerivAt (fun x : ℝ ↦ spikeTail x / spikeTotalMass) _ z
  simpa [neg_div] using (spikeTail_hasDerivAt z).div_const spikeTotalMass

private lemma spikeNormTail_contDiff : ContDiff ℝ 4 spikeNormTail :=
  spikeTail_contDiff.div_const spikeTotalMass

private lemma spikeNormTail_pos (z : ℝ) : 0 < spikeNormTail z :=
  div_pos (spikeTail_pos z) spikeTotalMass_pos

private lemma spikeNormTail_neg (z : ℝ) : spikeNormTail (-z) = spikeNormTail z := by
  simp [spikeNormTail, spikeTail_neg]

private lemma spikeNormTail_integrable : Integrable spikeNormTail :=
  spikeTail_integrable.div_const spikeTotalMass

private lemma spikeNormTail_integral_eq_one : ∫ u : ℝ, spikeNormTail u = 1 := by
  change ∫ u : ℝ, spikeTail u / spikeTotalMass = 1
  rw [MeasureTheory.integral_div]
  exact div_self spikeTotalMass_pos.ne'

private lemma spikeNormTail_le_cube_bound {z : ℝ} (hz : 0 < z) :
    spikeNormTail z ≤ (spikeCubeMass / spikeTotalMass) * z ^ (-3 : ℝ) := by
  dsimp only [spikeNormTail]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (spikeTail_le_cube_bound hz)
    (inv_pos.2 spikeTotalMass_pos).le

private lemma setIntegral_Ioi_spikeNormTail_le {z : ℝ} (hz : 0 < z) :
    ∫ r in Set.Ioi z, spikeNormTail r ≤
      (spikeCubeMass / (2 * spikeTotalMass)) * z ^ (-2 : ℝ) := by
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ (spikeCubeMass / spikeTotalMass) * r ^ (-3 : ℝ))
      (Set.Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hz).const_mul _
  have hle : ∫ r in Set.Ioi z, spikeNormTail r ≤
      ∫ r in Set.Ioi z, (spikeCubeMass / spikeTotalMass) * r ^ (-3 : ℝ) :=
    MeasureTheory.setIntegral_mono_on spikeNormTail_integrable.integrableOn hrpow_int
      measurableSet_Ioi fun r hr ↦ spikeNormTail_le_cube_bound (hz.trans hr)
  rw [MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hz] at hle
  exact hle.trans_eq (by rw [show (-3 + 1 : ℝ) = -2 by norm_num]; ring)

private def spikeCDF (z : ℝ) : ℝ :=
  ∫ u in Set.Iic z, spikeNormTail u

private lemma spikeCDF_hasDerivAt (z : ℝ) : HasDerivAt spikeCDF (spikeNormTail z) z :=
  hasDerivAt_integral_Iic (fun _ ↦ spikeNormTail_integrable.integrableOn)
    spikeNormTail_contDiff.continuous z

private lemma spikeCDF_contDiff : ContDiff ℝ 3 spikeCDF := by
  have h2 : (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (spikeCDF_hasDerivAt z).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
  rw [show deriv spikeCDF = spikeNormTail from funext fun z ↦ (spikeCDF_hasDerivAt z).deriv]
  exact spikeNormTail_contDiff.of_le (by norm_num)

private lemma spikeCDF_pos (z : ℝ) : 0 < spikeCDF z := by
  have hbox : 0 < ∫ u in Set.Ioc (z - 1) z, spikeNormTail u :=
    setIntegral_Ioc_pos_of_pos (by linarith) spikeNormTail_contDiff.continuous
      fun u _ ↦ spikeNormTail_pos u
  exact lt_of_lt_of_le hbox (MeasureTheory.setIntegral_mono_set
    spikeNormTail_integrable.integrableOn
    (Filter.Eventually.of_forall fun u ↦ (spikeNormTail_pos u).le)
    (Filter.Eventually.of_forall fun _ hu ↦ hu.2))

private lemma spikeCDF_le_div_sq {z : ℝ} (hz : z ≤ -1) :
    spikeCDF z ≤ (spikeCubeMass / (2 * spikeTotalMass)) * (-z) ^ (-2 : ℝ) := by
  have heq : spikeCDF z = ∫ r in Set.Ioi (-z), spikeNormTail r := by
    calc spikeCDF z = ∫ x in Set.Iic z, spikeNormTail (-x) := by
          simp only [spikeCDF, spikeNormTail_neg]
      _ = ∫ r in Set.Ioi (-z), spikeNormTail r := integral_comp_neg_Iic z spikeNormTail
  rw [heq]
  exact setIntegral_Ioi_spikeNormTail_le (by linarith)

private lemma spikeCDF_tendsto_atBot : Tendsto spikeCDF atBot (𝓝 0) := by
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_neg_atBot_atTop
  have hlim : Tendsto (fun z : ℝ ↦ (spikeCubeMass / (2 * spikeTotalMass)) * (-z) ^ (-2 : ℝ))
      atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := spikeCubeMass / (2 * spikeTotalMass))).mul hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun z ↦ (spikeCDF_pos z).le) ?_
  filter_upwards [eventually_le_atBot (-1)] with z hz
  exact spikeCDF_le_div_sq hz

private lemma spikeCDF_tendsto_atTop : Tendsto spikeCDF atTop (𝓝 1) := by
  have hadd : ∀ z : ℝ, spikeCDF z + ∫ u in Set.Ioi z, spikeNormTail u = 1 := fun z ↦ by
    rw [spikeCDF, ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi spikeNormTail_integrable.integrableOn
      spikeNormTail_integrable.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    exact spikeNormTail_integral_eq_one
  have hr := (tendsto_const_nhds (x := spikeCubeMass / (2 * spikeTotalMass))).mul
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  rw [mul_zero] at hr
  have htail_lim : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioi z, spikeNormTail u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun z ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioi
        fun u _ ↦ (spikeNormTail_pos u).le) ?_
    filter_upwards [eventually_ge_atTop 1] with z hz
    exact setIntegral_Ioi_spikeNormTail_le (lt_of_lt_of_le zero_lt_one hz)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub htail_lim
  rw [sub_zero] at h1
  exact h1.congr fun z ↦ by linarith [hadd z]

private lemma spikeCDF_integrableOn_Iic (z : ℝ) : IntegrableOn spikeCDF (Set.Iic z) := by
  have hIoi1 : IntegrableOn (fun r : ℝ ↦ spikeCDF (-r)) (Set.Ioi 1) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (spikeCubeMass / (2 * spikeTotalMass)))
      (spikeCDF_contDiff.continuous.comp continuous_neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (spikeCDF_pos (-r)).le]
    simpa [neg_neg] using spikeCDF_le_div_sq (z := -r) (by linarith [hr.out])
  have hIio1 : IntegrableOn spikeCDF (Set.Iio (-1)) := integrableOn_Iio_neg_of_Ioi hIoi1
  have hsub : Set.Iic z ⊆ Set.Iio (-1) ∪ Set.Icc (-1) (max z (-1)) := fun x hx ↦ by
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, le_trans hx (le_max_left z (-1))⟩
  exact (hIio1.union spikeCDF_contDiff.continuous.integrableOn_Icc).mono_set hsub

/-- Smooth individual loss `spikeCurvatureLoss : ℝ → ℝ` satisfying `IndividualLossAssumption`
whose third derivative violates `|z| ^ (5 / 2 : ℝ) * ℓ'''(z) → 0` along `z_k = -(k + 1) * π`. -/
def spikeCurvatureLoss (z : ℝ) : ℝ :=
  ∫ v in Set.Iic z, spikeCDF v

private lemma spikeCurvatureLoss_hasDerivAt (z : ℝ) :
    HasDerivAt spikeCurvatureLoss (spikeCDF z) z :=
  hasDerivAt_integral_Iic spikeCDF_integrableOn_Iic spikeCDF_contDiff.continuous z

private lemma spikeCurvatureLoss_deriv (z : ℝ) : deriv spikeCurvatureLoss z = spikeCDF z :=
  (spikeCurvatureLoss_hasDerivAt z).deriv

private lemma spikeCurvatureLoss_deriv2 (z : ℝ) :
    deriv (deriv spikeCurvatureLoss) z = spikeNormTail z := by
  rw [show deriv spikeCurvatureLoss = spikeCDF from funext spikeCurvatureLoss_deriv]
  exact (spikeCDF_hasDerivAt z).deriv

private lemma spikeCurvatureLoss_deriv3 (z : ℝ) :
    deriv (deriv (deriv spikeCurvatureLoss)) z = -spikeIntegrand z / spikeTotalMass := by
  rw [show deriv (deriv spikeCurvatureLoss) = spikeNormTail from
    funext spikeCurvatureLoss_deriv2]
  exact (spikeNormTail_hasDerivAt z).deriv

private lemma spikeCurvatureLoss_contDiff : ContDiff ℝ 3 spikeCurvatureLoss := by
  have h2 : (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (spikeCurvatureLoss_hasDerivAt z).differentiableAt,
    fun htop ↦ absurd htop (by simp), ?_⟩
  rw [funext spikeCurvatureLoss_deriv]
  exact spikeCDF_contDiff.of_le (by norm_num)

private lemma spikeCurvatureLoss_tendsto_atBot : Tendsto spikeCurvatureLoss atBot (𝓝 0) := by
  have hbound : ∀ z : ℝ, z ≤ -1 →
      spikeCurvatureLoss z ≤ (spikeCubeMass / (2 * spikeTotalMass)) * (-z) ^ (-1 : ℝ) := by
    intro z hz
    have hnz : 0 < -z := by linarith
    have heq : spikeCurvatureLoss z = ∫ r in Set.Ioi (-z), spikeCDF (-r) := by
      calc spikeCurvatureLoss z = ∫ v in Set.Iic z, spikeCDF (-(-v)) := by
            simp [spikeCurvatureLoss]
        _ = ∫ r in Set.Ioi (-z), spikeCDF (-r) :=
            integral_comp_neg_Iic z (fun r ↦ spikeCDF (-r))
    rw [heq]
    have hint_neg : IntegrableOn (fun r : ℝ ↦ spikeCDF (-r)) (Set.Ioi (-z)) :=
      integrableOn_Ioi_neg_of_Iic (spikeCDF_integrableOn_Iic z)
    have hrpow_int : IntegrableOn
        (fun r : ℝ ↦ (spikeCubeMass / (2 * spikeTotalMass)) * r ^ (-2 : ℝ)) (Set.Ioi (-z)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hnz).const_mul _
    have hle : ∫ r in Set.Ioi (-z), spikeCDF (-r) ≤
        ∫ r in Set.Ioi (-z), (spikeCubeMass / (2 * spikeTotalMass)) * r ^ (-2 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on hint_neg hrpow_int measurableSet_Ioi fun r hr ↦ ?_
      simpa [neg_neg] using spikeCDF_le_div_sq (z := -r) (by linarith [hr.out])
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hnz] at hle
    exact hle.trans_eq (by rw [show (-2 + 1 : ℝ) = -1 by norm_num]; ring)
  have hlim : Tendsto
      (fun z : ℝ ↦ (spikeCubeMass / (2 * spikeTotalMass)) * (-z) ^ (-1 : ℝ)) atBot (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := spikeCubeMass / (2 * spikeTotalMass))).mul hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun z ↦ MeasureTheory.setIntegral_nonneg measurableSet_Iic
      fun _ _ ↦ (spikeCDF_pos _).le) ?_
  filter_upwards [eventually_le_atBot (-1)] with z hz
  exact hbound z hz

/-- `spikeCurvatureLoss` satisfies every structural condition of `IndividualLossAssumption`. -/
theorem spikeCurvatureLoss_assumption : IndividualLossAssumption spikeCurvatureLoss where
  nonneg z := MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (spikeCDF_pos _).le
  contDiff := spikeCurvatureLoss_contDiff
  strictConvex := by
    refine strictConvexOn_univ_of_deriv2_pos spikeCurvatureLoss_contDiff.continuous fun z ↦ ?_
    change 0 < deriv (deriv spikeCurvatureLoss) z
    rw [spikeCurvatureLoss_deriv2]
    exact spikeNormTail_pos z
  tendsto_atBot := spikeCurvatureLoss_tendsto_atBot
  tendsto_deriv_atBot := by
    rw [funext spikeCurvatureLoss_deriv]
    exact spikeCDF_tendsto_atBot
  tendsto_deriv_atTop := by
    rw [funext spikeCurvatureLoss_deriv]
    exact spikeCDF_tendsto_atTop
  deriv2_monoOn_Iic := fun a ha b hb hab ↦ by
    rw [spikeCurvatureLoss_deriv2, spikeCurvatureLoss_deriv2]
    exact div_le_div_of_nonneg_right (spikeTail_monoOn_Iic ha hb hab) spikeTotalMass_pos.le
  deriv2_antitoneOn_Ici := fun a ha b hb hab ↦ by
    rw [spikeCurvatureLoss_deriv2, spikeCurvatureLoss_deriv2]
    exact div_le_div_of_nonneg_right (spikeTail_antitoneOn_Ici ha hb hab) spikeTotalMass_pos.le
  tendsto_inv_sq_mul_deriv2 := by
    simp_rw [spikeCurvatureLoss_deriv2]
    have hlim : Tendsto (fun ε : ℝ ↦ (spikeCubeMass / spikeTotalMass) * |ε|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ (spikeCubeMass / spikeTotalMass) * |ε|) :=
        continuous_const.mul continuous_abs
      simpa using hc.continuousWithinAt.tendsto (s := ({(0 : ℝ)}ᶜ : Set ℝ)) (x := (0 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun ε ↦ mul_nonneg (by positivity) (spikeNormTail_pos _).le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hnorm_tail : spikeNormTail ε⁻¹ ≤
        (spikeCubeMass / spikeTotalMass) * |ε⁻¹| ^ (-3 : ℝ) := by
      rcases lt_or_gt_of_ne hε with hlt | hgt
      · have hneg : 0 < -ε⁻¹ := neg_pos.2 (inv_lt_zero.2 hlt)
        rw [← spikeNormTail_neg ε⁻¹, abs_of_neg (inv_lt_zero.2 hlt)]
        exact spikeNormTail_le_cube_bound hneg
      · rw [abs_of_pos (inv_pos.2 hgt)]
        exact spikeNormTail_le_cube_bound (inv_pos.2 hgt)
    have hpow_eq : (ε ^ 2)⁻¹ * |ε⁻¹| ^ (-3 : ℝ) = |ε| := by
      have ha : |ε| ≠ 0 := abs_ne_zero.2 hε
      have hinv : |ε⁻¹| ^ (-3 : ℝ) = |ε| ^ 3 := by
        rw [abs_inv, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (inv_pos.2 (abs_pos.2 hε)).le, Real.rpow_natCast, inv_pow, inv_inv]
      rw [hinv, ← sq_abs ε]
      field_simp [ha]
    calc (ε ^ 2)⁻¹ * spikeNormTail ε⁻¹
        ≤ (ε ^ 2)⁻¹ * ((spikeCubeMass / spikeTotalMass) * |ε⁻¹| ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_tail (by positivity)
      _ = (spikeCubeMass / spikeTotalMass) * ((ε ^ 2)⁻¹ * |ε⁻¹| ^ (-3 : ℝ)) := by ring
      _ = (spikeCubeMass / spikeTotalMass) * |ε| := by rw [hpow_eq]

/-- Unbounded third-derivative spikes of `spikeCurvatureLoss` along `z_k = -(k + 1) * π`:
`|z_k| ^ (5 / 2 : ℝ) * ℓ'''(z_k) → +∞` as `k → ∞`. -/
theorem spikeCurvatureLoss_tendsto_rpow_deriv3_unbounded :
    Tendsto (fun k : ℕ ↦
      |-((k + 1 : ℝ) * Real.pi)| ^ (5 / 2 : ℝ) *
        deriv (deriv (deriv spikeCurvatureLoss)) (-((k + 1 : ℝ) * Real.pi)))
      atTop atTop := by
  have hpi_gt1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hlin : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) * Real.pi) / (2 * spikeTotalMass))
      atTop atTop := by
    have hadd :=
      ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        (div_pos Real.pi_pos (mul_pos two_pos spikeTotalMass_pos))
    exact hadd.congr fun k ↦ by ring
  refine tendsto_atTop_mono (fun k ↦ ?_) hlin
  let u : ℝ := (k + 1 : ℝ) * Real.pi
  have hu1 : 1 ≤ u :=
    one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hpi_gt1
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hsin0 : Real.sin (-u) = 0 := by
    have hu' : u = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; rfl
    rw [Real.sin_neg, hu', Real.sin_nat_mul_pi, neg_zero]
  have hderiv3 : deriv (deriv (deriv spikeCurvatureLoss)) (-u) =
      u ^ 3 / (spikeTotalMass * (1 + u ^ 4)) := by
    rw [spikeCurvatureLoss_deriv3]
    dsimp only [spikeIntegrand]
    rw [hsin0, show (-u) ^ 3 = -(u ^ 3) by ring, show (-u) ^ 4 = u ^ 4 by ring]
    field_simp [spikeTotalMass_pos.ne']
    ring
  have habs_u : |-u| = u := by rw [abs_neg, abs_of_pos hu_pos]
  have hu2_le : u ^ 2 ≤ u ^ (5 / 2 : ℝ) := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (2 : ℝ) ≤ 5 / 2)
  have hden : 1 + u ^ 4 ≤ 2 * u ^ 4 := by linarith [one_le_pow₀ (n := 4) hu1]
  have hfrac : 1 / (2 * u) ≤ u ^ 3 / (1 + u ^ 4) := by
    rw [div_le_div_iff₀ (mul_pos two_pos hu_pos) (by positivity)]
    linarith [show 2 * u ^ 4 = u ^ 3 * (2 * u) by ring]
  rw [show -((k + 1 : ℝ) * Real.pi) = -u from rfl, habs_u, hderiv3]
  calc u / (2 * spikeTotalMass) = u ^ 2 * (1 / (2 * u)) / spikeTotalMass := by
        field_simp [hu_pos.ne', spikeTotalMass_pos.ne']
    _ ≤ u ^ 2 * (u ^ 3 / (1 + u ^ 4)) / spikeTotalMass := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac (sq_nonneg u)) spikeTotalMass_pos.le
    _ ≤ u ^ (5 / 2 : ℝ) * (u ^ 3 / (1 + u ^ 4)) / spikeTotalMass := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hu2_le (by positivity)) spikeTotalMass_pos.le
    _ = u ^ (5 / 2 : ℝ) * (u ^ 3 / (spikeTotalMass * (1 + u ^ 4))) := by
        field_simp [spikeTotalMass_pos.ne']

end SpikeCurvatureLossConstruction

section StepsizeNonContDiffErratum

private lemma spikeLoss3_deriv (w : ℝ) :
    deriv (classificationLoss1D spikeCurvatureLoss (oneDimCountsDataset 1 2) (fun _ ↦ 1)) w =
      (1 / 3 : ℝ) * (spikeCDF w - 2 * spikeCDF (-w)) := by
  rw [classificationLoss1D_deriv spikeCurvatureLoss_assumption]
  simp [Fin.sum_univ_three, oneDimCountsDataset_apply, spikeCurvatureLoss_deriv]; ring

private lemma spikeLoss3_deriv2 (w : ℝ) :
    deriv (deriv (classificationLoss1D spikeCurvatureLoss
      (oneDimCountsDataset 1 2) (fun _ ↦ 1))) w = spikeNormTail w := by
  rw [classificationLoss1D_deriv2 spikeCurvatureLoss_assumption]
  simp [Fin.sum_univ_three, oneDimCountsDataset_apply, spikeCurvatureLoss_deriv2,
    spikeNormTail_neg]; ring

/-- **Counterexample to `lemma:perturbed-T-differentiable` and `lemma:perturbed-stepsize-2d`**:
For `x = oneDimCountsDataset 1 2`, `y = 1`, `spikeCurvatureLoss`, `c = 1`, `γ = 3 / 2`, the
minimizer `w*_ε > 0` of `L_ε = L + ellEps1D` gives `ContinuousAt ηFn 0`, while
`¬ ContDiffAt ℝ 1 ηFn 0` and `¬ ContDiffOn ℝ 1 ψ {p | p ≠ (0, 0)}`. -/
theorem erratum_stepsize_not_contDiffAt_zero :
    let x : Fin 3 → ℝ := oneDimCountsDataset 1 2
    let y : Fin 3 → ℝ := fun _ ↦ 1
    let L : ℝ → ℝ := classificationLoss1D spikeCurvatureLoss x y
    let L_eps : ℝ → ℝ → ℝ := fun ε w ↦ L w + ellEps1D spikeCurvatureLoss ε w
    let γ : ℝ := 3 / 2
    ∃ (I : Set ℝ) (wstarFn : ℝ → ℝ),
      IsOpen I ∧ (0 : ℝ) ∈ I ∧
      (∀ ε ∈ I, 0 < wstarFn ε ∧ IsMinOn (L_eps ε) Set.univ (wstarFn ε) ∧
        (∀ w : ℝ, IsMinOn (L_eps ε) Set.univ w → w = wstarFn ε)) ∧
      let ηFn : ℝ → ℝ := fun ε ↦
        γ / (deriv (deriv L) (wstarFn ε) + ellEpsDerivWW spikeCurvatureLoss ε (wstarFn ε))
      let ψ : ℝ × ℝ → ℝ := fun p ↦
        p.2 - ηFn p.1 * (deriv L p.2 + ellEpsDerivW spikeCurvatureLoss p.1 p.2)
      (∀ ε ∈ I, ηFn ε = γ / deriv (deriv (L_eps ε)) (wstarFn ε)) ∧
      ContinuousAt ηFn 0 ∧ ¬ ContDiffAt ℝ 1 ηFn 0 ∧
      ¬ ContDiffOn ℝ 1 ψ {p : ℝ × ℝ | p ≠ (0, 0)} := by
  intro x y L L_eps γ
  obtain ⟨wstar0, hw0_pos, hw0_zero⟩ : ∃ wstar0 > 0, deriv L wstar0 = 0 := by
    have hlim : Tendsto (fun w ↦ spikeCDF w - 2 * spikeCDF (-w)) atTop (𝓝 1) := by
      simpa using spikeCDF_tendsto_atTop.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (spikeCDF_tendsto_atBot.comp tendsto_neg_atTop_atBot))
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (Ioi_mem_nhds zero_lt_one))
    have h0 : deriv L 0 < 0 := by rw [spikeLoss3_deriv, neg_zero]; linarith [spikeCDF_pos 0]
    obtain ⟨w0, hm, hz⟩ := intermediate_value_Icc (le_max_right B 0)
      (classificationLoss1D_continuous_deriv spikeCurvatureLoss_assumption _ _).continuousOn
      ⟨h0.le, by rw [spikeLoss3_deriv]; linarith [hB (max B 0) (le_max_left _ _)]⟩
    exact ⟨w0, lt_of_le_of_ne hm.1 fun e ↦ by rw [← e] at hz; linarith, hz⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ deriv L p.2 + ellEpsDerivW spikeCurvatureLoss p.1 p.2
  have hL' : ContDiff ℝ 1 (deriv L) := (contDiff_succ_iff_deriv.1
    ((classificationLoss1D_contDiff spikeCurvatureLoss_assumption x y).of_le
      (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 3))).2.2
  have hGd : deriv (fun w : ℝ ↦ G (0, w)) wstar0 ≠ 0 := by
    have hev : EventuallyEq (𝓝 wstar0) (fun w ↦ G (0, w)) (deriv L) := Filter.eventually_of_mem
      (Ioi_mem_nhds hw0_pos) fun w (hw : 0 < w) ↦ by simp [G, not_lt.2 hw.le]
    rw [hev.deriv_eq, spikeLoss3_deriv2]; exact (spikeNormTail_pos wstar0).ne'
  obtain ⟨I₁, _, _, wstarFn, hI₁_open, h0I₁, _, _, hw_0, hw_cd, hw_sol, _⟩ :=
    implicit_function_theorem isOpen_ne (by simp [hw0_pos.ne'])
      ((hL'.comp contDiff_snd).contDiffOn.add (ellEpsDerivW_contDiffOn
        spikeCurvatureLoss_assumption)) (by simp [not_lt.2 hw0_pos.le, hw0_zero]) hGd
  have hw_cd0 := hw_cd.contDiffAt (hI₁_open.mem_nhds h0I₁)
  have hw_cont0 := hw_cd0.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (by
    have h1 := hw_cont0.eventually (Ioo_mem_nhds (a := wstar0 / 2) (b := 2 * wstar0)
      (by rw [hw_0]; linarith) (by rw [hw_0]; linarith))
    have h2 := ((hw_cont0.const_mul 2).fun_sub (continuousAt_id.fun_mul
      ((hw_cd0.continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := (1 : ℝ)))))).eventually
      (Ioi_mem_nhds (a := wstar0 / 2) (by simp [hw_0]; linarith))
    filter_upwards [hI₁_open.mem_nhds h0I₁, h1, h2] with ε hI h1 h2
    rw [fderiv_apply_one_eq_deriv] at h2
    exact ⟨hI, h1.1.le, h1.2.le, h2.le⟩ :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I₁ ∧ wstar0 / 2 ≤ wstarFn ε ∧ wstarFn ε ≤ 2 * wstar0 ∧
      wstar0 / 2 ≤ 2 * wstarFn ε - ε * deriv wstarFn ε)
  have hL_eps_deriv {ε : ℝ} (hε0 : ε ≠ 0) (w : ℝ) :=
    (((classificationLoss1D_contDiff spikeCurvatureLoss_assumption x y).differentiable
      (by norm_num) w).hasDerivAt).fun_add
      (ellEps1D_hasDerivAt_w spikeCurvatureLoss_assumption (p := (ε, w)) (by simp [hε0]))
  let denom : ℝ → ℝ := fun ε ↦
    deriv (deriv L) (wstarFn ε) + ellEpsDerivWW spikeCurvatureLoss ε (wstarFn ε)
  have hdenom0 : denom 0 ≠ 0 := by
    dsimp only [denom]; rw [hw_0, spikeLoss3_deriv2, ellEpsDerivWW_zero, add_zero]
    exact (spikeNormTail_pos wstar0).ne'
  have hdenom_cont0 : ContinuousAt denom 0 :=
    ((classificationLoss1D_continuous_deriv2 spikeCurvatureLoss_assumption x y).continuousAt.comp
      hw_cont0).add (((ellEpsDerivWW_continuousOn spikeCurvatureLoss_assumption).continuousAt
      (isOpen_ne.mem_nhds (by simp [hw_0, hw0_pos.ne']))).comp (continuousAt_id.prodMk hw_cont0))
  have hη_not_cd : ¬ ContDiffAt ℝ 1 (fun ε : ℝ ↦ γ / denom ε) 0 := by
    intro hη_cd
    let gW : ℝ → ℝ := fun ε ↦ ellEpsDerivWW spikeCurvatureLoss ε (wstarFn ε)
    have hgW_cd : ContDiffAt ℝ 1 gW 0 :=
      (((contDiffAt_const (c := γ)).fun_div hη_cd (div_ne_zero (by norm_num) hdenom0) :
        ContDiffAt ℝ 1 (fun ε ↦ γ / (γ / denom ε)) 0).sub ((spikeNormTail_contDiff.of_le
        (by norm_num)).contDiffAt.comp 0 hw_cd0)).congr_of_eventuallyEq
        ((hdenom_cont0.eventually_ne hdenom0).mono fun ε _ ↦ by
          dsimp only [gW, denom, γ, Function.comp_def]
          rw [spikeLoss3_deriv2, div_div_cancel₀ (by norm_num), add_sub_cancel_left])
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1
      (((hgW_cd.continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := (1 : ℝ)))).eventually (Iio_mem_nhds (a := deriv gW 0 + 1)
          (by dsimp only; rw [fderiv_apply_one_eq_deriv]; exact lt_add_one _)))
    let δ' := min δ δ₁; let c₀ := wstar0 / (8 * spikeTotalMass)
    let A := max (deriv gW 0 + 1) 1
    let M := max (max 1 (2 * wstar0 / δ' ^ 2))
      (max (32 * spikeCubeMass) (A * (2 * wstar0) ^ 2 * δ' / c₀))
    obtain ⟨k, hk⟩ := exists_nat_gt M; let u : ℝ := (k : ℝ) * Real.pi
    have hδ' : 0 < δ' := lt_min hδ_pos hδ₁_pos
    have hc₀ : 0 < c₀ := div_pos hw0_pos (mul_pos (by norm_num) spikeTotalMass_pos)
    have hMu : M < u := by
      have : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [u]; nlinarith [Real.pi_gt_three]
    have hu1 : 1 ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hMu.le
    have hu : 0 < u := zero_lt_one.trans_le hu1
    have hb_lt : Real.sqrt (2 * wstar0 / u) < δ' := (Real.sqrt_lt' hδ').2 <|
      (div_lt_comm₀ (sq_pos_of_pos hδ') hu).1 <|
        (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hMu
    have hmem {t} (ht : t ∈ Set.Icc 0 (Real.sqrt (2 * wstar0 / u))) : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact (ht.2.trans_lt hb_lt).trans_le (min_le_left _ _)
    obtain ⟨ε, hεI, hzeq⟩ := intermediate_value_Icc' (Real.sqrt_nonneg _)
      ((hw_cd.continuousOn.mono fun _ h ↦ (hδ (hmem h)).1).fun_sub
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ u) _).fun_mul (continuousOn_pow 2)))
      (⟨by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hu.ne']
           linarith [(hδ (hmem (right_mem_Icc.2 (Real.sqrt_nonneg _)))).2.2.1],
        by simp [hw_0, hw0_pos.le]⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    have hε : 0 < ε := lt_of_le_of_ne hεI.1 fun h0 ↦ by
      dsimp only at hzeq; rw [← h0, hw_0] at hzeq; linarith
    have hε_lt : ε < δ' := hεI.2.trans_lt hb_lt
    have hε_sq : ε ^ 2 ≤ 2 * wstar0 / u :=
      (pow_le_pow_left₀ hε.le hεI.2 2).trans_eq (Real.sq_sqrt (by positivity))
    have hz_eq : -wstarFn ε / ε ^ 2 = -u := by dsimp only at hzeq; field_simp [hε.ne']; linarith
    have heq : deriv gW ε * (ε ^ 5 * u) = -(2 * (ε ^ 2 * u) * spikeNormTail (-u)) +
        (2 * wstarFn ε - ε * deriv wstarFn ε) * u *
          deriv (deriv (deriv spikeCurvatureLoss)) (-u) := by
      have hw_d := ((hw_cd.contDiffAt (hI₁_open.mem_nhds (hδ (hmem hεI)).1)).differentiableAt
        one_ne_zero).hasDerivAt
      have h1 := ((hasDerivAt_pow 2 ε).fun_inv (pow_ne_zero 2 hε.ne')).fun_mul
        ((spikeNormTail_hasDerivAt (-wstarFn ε / ε ^ 2)).comp ε
          (hw_d.fun_neg.fun_div (hasDerivAt_pow 2 ε) (pow_ne_zero 2 hε.ne')))
      have hev : EventuallyEq (𝓝 ε) gW (fun i ↦ (i ^ 2)⁻¹ * spikeNormTail (-wstarFn i / i ^ 2)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hε.ne') fun t ht ↦ by
          dsimp only [gW]; rw [ellEpsDerivWW_of_ne_zero _ ht, spikeCurvatureLoss_deriv2]
      rw [(h1.congr_of_eventuallyEq hev).deriv, ← spikeCurvatureLoss_deriv3]
      dsimp only [Function.comp_def]; rw [hz_eq]; field_simp [hε.ne']; ring
    have hneg : 2 * (ε ^ 2 * u) * spikeNormTail (-u) ≤ c₀ := by
      have hnt : spikeNormTail (-u) ≤ (spikeCubeMass / spikeTotalMass) * u⁻¹ := by
        rw [spikeNormTail_neg, ← Real.rpow_neg_one u]
        exact (spikeNormTail_le_cube_bound hu).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
          ((spikeNormTail_pos 1).le.trans (by
            simpa using spikeNormTail_le_cube_bound zero_lt_one)))
      calc 2 * (ε ^ 2 * u) * spikeNormTail (-u)
          ≤ 2 * (2 * wstar0) * ((spikeCubeMass / spikeTotalMass) * u⁻¹) := mul_le_mul
            (mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).1 hε_sq) two_pos.le)
            hnt (spikeNormTail_pos _).le (by linarith)
        _ = c₀ * (32 * spikeCubeMass / u) := by
            dsimp only [c₀]; field_simp [hu.ne', spikeTotalMass_pos.ne']; ring
        _ ≤ c₀ := mul_le_of_le_one_right hc₀.le
            ((div_le_one hu).2 (((le_max_left _ _).trans (le_max_right _ _)).trans hMu.le))
    have hpos : 2 * c₀ ≤ (2 * wstarFn ε - ε * deriv wstarFn ε) * u *
        deriv (deriv (deriv spikeCurvatureLoss)) (-u) := by
      have hd3 : 1 / (2 * spikeTotalMass * u) ≤
          deriv (deriv (deriv spikeCurvatureLoss)) (-u) := by
        rw [spikeCurvatureLoss_deriv3, spikeIntegrand_neg, neg_neg]; dsimp only [spikeIntegrand]
        rw [Real.sin_nat_mul_pi, zero_pow two_ne_zero, mul_zero, add_zero, div_div,
          div_le_div_iff₀ (mul_pos (mul_pos two_pos spikeTotalMass_pos) hu)
            (mul_pos (by positivity) spikeTotalMass_pos)]
        nlinarith [one_le_pow₀ (n := 4) hu1, spikeTotalMass_pos]
      calc 2 * c₀ = (wstar0 / 2 * u) * (1 / (2 * spikeTotalMass * u)) := by
            dsimp only [c₀]; field_simp [hu.ne', spikeTotalMass_pos.ne']; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hδ (hmem hεI)).2.2.2 hu.le) hd3
            (div_nonneg zero_le_one (mul_pos (mul_pos two_pos spikeTotalMass_pos) hu).le)
            (mul_nonneg (by linarith [(hδ (hmem hεI)).2.2.2]) hu.le)
    have hA : deriv gW ε < A := (fderiv_apply_one_eq_deriv (f := gW) ▸ hδ₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact hε_lt.trans_le (min_le_right _ _))).trans_le (le_max_left _ _)
    have hε5 : ε ^ 5 * u ≤ (2 * wstar0 / u) ^ 2 * δ' * u := by
      rw [show ε ^ 5 * u = (ε ^ 2) ^ 2 * ε * u by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hε_sq 2)
        hε_lt.le hε.le (by positivity)) hu.le
    have hup : deriv gW ε * (ε ^ 5 * u) < c₀ := calc
      deriv gW ε * (ε ^ 5 * u) < A * (ε ^ 5 * u) :=
          mul_lt_mul_of_pos_right hA (mul_pos (pow_pos hε 5) hu)
      _ ≤ A * ((2 * wstar0 / u) ^ 2 * δ' * u) :=
          mul_le_mul_of_nonneg_left hε5 (le_trans zero_le_one (le_max_right _ _))
      _ = A * (2 * wstar0) ^ 2 * δ' / u := by field_simp [hu.ne']
      _ ≤ c₀ := (div_le_iff₀ hu).2 ((div_le_iff₀' hc₀).1
          ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hMu.le))
    linarith
  refine ⟨Metric.ball 0 δ, wstarFn, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos,
    fun ε hε ↦ ?_, ?_, continuousAt_const.div hdenom_cont0 hdenom0, hη_not_cd, ?_⟩
  · have hb := hδ (Metric.mem_ball.1 hε)
    have hstrict := (classificationLoss1D_strictConvex spikeCurvatureLoss_assumption (n := 3)
      (by norm_num) (fun _ ↦ Or.inl rfl) (oneDimCountsDataset_exists_ne_zero (m := 2)
        zero_lt_one)).add_convexOn (ellEps1D_convexOn_w spikeCurvatureLoss_assumption ε)
    have hmin : IsMinOn (L_eps ε) Set.univ (wstarFn ε) := by
      by_cases hε0 : ε = 0
      · subst hε0; intro w _; rw [show L_eps 0 (wstarFn 0) = L wstar0 by
          simp [L_eps, hw_0, max_eq_right (neg_nonpos.2 hw0_pos.le)]]
        exact le_add_of_le_of_nonneg ((classificationLoss1D_isMinOn_iff_deriv_eq_zero
          spikeCurvatureLoss_assumption x y wstar0).2 hw0_zero (Set.mem_univ w))
          (ellEps1D_nonneg spikeCurvatureLoss_assumption 0 w)
      · exact (isMinOn_iff_gradient_eq_zero_of_convexOn hstrict.convexOn
          (fun w ↦ (hL_eps_deriv hε0 w).hasGradientAt') _).2 (hw_sol ε hb.1).2
    exact ⟨by linarith [hb.2.1], hmin,
      fun w hw ↦ hstrict.eq_of_isMinOn hw hmin (Set.mem_univ w) (Set.mem_univ _)⟩
  · intro ε hε; by_cases hε0 : ε = 0
    · subst hε0; dsimp only
      have hev : EventuallyEq (𝓝 (wstarFn 0)) (L_eps 0) L := Filter.eventually_of_mem
        (Ioi_mem_nhds (by linarith [(hδ (Metric.mem_ball.1 hε)).2.1]))
        fun w (hw : 0 < w) ↦ by simp [L_eps, max_eq_right (neg_nonpos.2 hw.le)]
      rw [hev.deriv.deriv_eq, ellEpsDerivWW_zero, add_zero]
    · rw [show deriv (L_eps ε) = fun w ↦ deriv L w + ellEpsDerivW spikeCurvatureLoss ε w from
        funext fun w ↦ (hL_eps_deriv hε0 w).deriv,
        ((classificationLoss1D_hasDerivAt_deriv spikeCurvatureLoss_assumption x y
          (wstarFn ε)).fun_add (ellEpsDerivW_hasDerivAt_w spikeCurvatureLoss_assumption
            (p := (ε, wstarFn ε)) (by simp [hε0]))).deriv,
        ← classificationLoss1D_deriv2 spikeCurvatureLoss_assumption]
  · intro hψ
    let ι : ℝ → ℝ × ℝ := fun ε ↦ (ε, -1)
    let g : ℝ → ℝ := fun ε ↦ deriv L (-1) + ellEpsDerivW spikeCurvatureLoss ε (-1)
    have hι : ContDiffAt ℝ 1 ι 0 := (contDiff_id.prodMk contDiff_const).contDiffAt
    have hg_cd : ContDiffAt ℝ 1 g 0 := contDiffAt_const.add (((ellEpsDerivW_contDiffOn
      spikeCurvatureLoss_assumption).contDiffAt (isOpen_ne.mem_nhds (by simp [ι]))).comp 0 hι)
    have hg0 : g 0 ≠ 0 := by
      dsimp only [g]; rw [spikeLoss3_deriv (-1), ellEpsDerivW_zero,
        ite_eq_left (by norm_num : (-1 : ℝ) < 0)]
      linarith [spikeCDF_pos 1,
        (spikeCurvatureLoss_deriv (-1)) ▸ spikeCurvatureLoss_assumption.deriv_lt_one (-1)]
    exact hη_not_cd ((((contDiffAt_const (c := (-1 : ℝ))).sub ((hψ.contDiffAt
      (isOpen_ne.mem_nhds (by simp [ι]))).comp (0 : ℝ) hι)).div hg_cd hg0).congr_of_eventuallyEq
      ((hg_cd.continuousAt.eventually_ne hg0).mono fun ε hε ↦ by
        simp only [Pi.div_apply, g, ι, Function.comp_def, denom]
        rw [sub_sub_cancel, mul_div_cancel_right₀ _ hε]))

end StepsizeNonContDiffErratum

end Papers.arxiv_2406_05033
