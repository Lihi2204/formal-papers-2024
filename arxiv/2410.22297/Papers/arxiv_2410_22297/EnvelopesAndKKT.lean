/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.NLEnvelopes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Positivity
import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.Differentiability

/-!
# Nonconvex-Strongly Concave (NC) Envelopes and KKT Reductions

Formalizes the Danskin envelope smoothness for the `(NC)` setting and the stationary-point to
approximate-KKT reductions of Tran-Dinh, Tran, and Nguyen, *"Shuffling Gradient-Based Methods
for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0) on
finite-dimensional Euclidean spaces $W = \mathbb{R}^p$, $U = \mathbb{R}^q$, $V = \mathbb{R}^m$.

## Main declarations

- **NC standing assumption & Danskin smoothness**:
  `AssumptionA3_NC`, `MinimaxProblem.psiLower_inGamma0`,
  `MinimaxProblem.psiLower_isStronglyConvexWith`, `MinimaxProblem.existsUnique_isLowerArgmax`,
  `MinimaxProblem.u0Star`, `MinimaxProblem.u0Star_lipschitz`,
  `MinimaxProblem.Phi0Real_hasFDerivAt`, `MinimaxProblem.Phi0Real_hasLipschitzGrad`.
- **KKT & stationary-point reductions**:
  `MinimaxProblem.isKKTPoint_iff_isStationaryPoint`,
  `MinimaxProblem.isEpsKKTPoint_of_norm_gradMapping_le_NC`,
  `NLSetup.isEpsKKTPoint_of_norm_gradMapping_le_NL`, `approxStationaryMin`,
  `expected_norm_gradMapping_uniform`, `expected_norm_gradMapping_uniform_sum_eq`.

## Source correspondence

- `sections/SGM_main_paper_prelim.tex`: `Assumption~\ref{as:A3_SGM2}`,
  `Lemma~\ref{le:property_of_Phi0}`, `\eqref{eq:approx_stationary_point}`,
  `Lemma~\ref{le:kkt_point}`.
- `suppdocs/SGM_supp_docs_part1.tex`: `Lemma~\ref{le:property_of_Phi0_details}`, proof of
  `Lemma~\ref{le:kkt_point}`.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- `Lemma~\ref{le:property_of_Phi0}` holds unconditionally as stated: by mixed-partial symmetry
  (Fubini/MVT around rectangles), $\|\nabla_u \mathcal{H}_i(w_1, u) - \nabla_u \mathcal{H}_i(w_2,
  u)\| \le L_u \|w_1 - w_2\|$ and $\|\nabla_w \mathcal{H}_i(w, u_1) - \nabla_w
  \mathcal{H}_i(w, u_2)\| \le L_w \|u_1 - u_2\|$.
- `Lemma~\ref{le:kkt_point}`(c) proof (`suppdocs/SGM_supp_docs_part1.tex` lines 174 & 193) has
  typographical slips writing $u_\gamma^*(\overline{w}_T)$ and $K^\top F(\overline{u}_T)$ instead
  of $u_\gamma^*(F(\overline{w}_T))$ and $K^\top F(\overline{w}_T)$, and the combined squared norm
  $\|[r_w, r_u]\|^2 = \|r_w\|^2 + \|r_u\|^2$ is bounded by $(1 + L_{\Phi_\gamma}\eta)^2
  \varepsilon^2 + \gamma^2 D_b^2$, not $\max\{(1 + L_{\Phi_\gamma}\eta)\varepsilon, \gamma
  D_b\}^2$ (up to $\sqrt{2}$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

section NCEnvelopeAndDanskin

/-- **Assumption A.3 (NC setting)** (`\ref{as:A3_SGM2}`): each $\mathcal{H}_i(w, \cdot)$ is
$\mu_H$-strongly concave in $u$, $\nabla \mathcal{H}_i$ is $(L_w, L_u)$-Lipschitz continuous on
$\mathbb{R}^p \times \mathbb{R}^q$, and component gradients satisfy bounded relative variance
`\eqref{eq:bounded_variance2}`–`\eqref{eq:bounded_variance2b}`. -/
structure AssumptionA3_NC {p q n : ℕ} (P : MinimaxProblem p q n)
    (gradW : Fin n → Euc p → Euc q → Euc p) (gradU : Fin n → Euc p → Euc q → Euc q)
    (μH Lw Lu Θw σw Θu σu : ℝ) : Prop where
  muH_nonneg : 0 ≤ μH
  Lw_nonneg : 0 ≤ Lw
  Lu_nonneg : 0 ≤ Lu
  thetaW_nonneg : 0 ≤ Θw
  sigmaW_nonneg : 0 ≤ σw
  thetaU_nonneg : 0 ≤ Θu
  sigmaU_nonneg : 0 ≤ σu
  strongConcave_u : ∀ i w, StrongConcaveOn univ μH (fun u ↦ P.HComp i w u)
  lipschitz_grad : ∀ i w₁ u₁ w₂ u₂,
    ‖gradW i w₁ u₁ - gradW i w₂ u₂‖ ^ 2 + ‖gradU i w₁ u₁ - gradU i w₂ u₂‖ ^ 2 ≤
      Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2
  variance_w : ∀ w u,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradW i w u - MinimaxProblem.gradWAvg gradW w u‖ ^ 2 ≤
      Θw * ‖MinimaxProblem.gradWAvg gradW w u‖ ^ 2 + σw ^ 2
  variance_u : ∀ w u,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradU i w u - MinimaxProblem.gradUAvg gradU w u‖ ^ 2 ≤
      Θu * ‖MinimaxProblem.gradUAvg gradU w u‖ ^ 2 + σu ^ 2

namespace AssumptionA3_NC

variable {p q n : ℕ} {P : MinimaxProblem p q n}
  {gradW : Fin n → Euc p → Euc q → Euc p} {gradU : Fin n → Euc p → Euc q → Euc q}
  {μH Lw Lu Θw σw Θu σu : ℝ}

theorem strongConcave_HAvg_u (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w : Euc p) : StrongConcaveOn univ μH (fun u ↦ P.HAvg w u) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [MinimaxProblem.HAvg_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, (a * P.HComp i w u₁ + b * P.HComp i w u₂ +
      a * b * (μH / 2 * ‖u₁ - u₂‖ ^ 2)) ≤
      ∑ i : Fin n, P.HComp i w (a • u₁ + b • u₂) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [smul_eq_mul] using
      (hNC.strongConcave_u i w).2 (mem_univ u₁) (mem_univ u₂) ha hb hab
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_left hsum hinv
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
  calc a * ((n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w u₁) +
        b * ((n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w u₂) + a * b * (μH / 2 * ‖u₁ - u₂‖ ^ 2)
      = (n : ℝ)⁻¹ * (a * ∑ i : Fin n, P.HComp i w u₁ + b * ∑ i : Fin n, P.HComp i w u₂ +
          n * (a * b * (μH / 2 * ‖u₁ - u₂‖ ^ 2))) := by
          field_simp [hn0]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, P.HComp i w (a • u₁ + b • u₂) := hmul

theorem gradW_lipschitz_w (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w₁ w₂ : Euc p) (u : Euc q) :
    ‖gradW i w₁ u - gradW i w₂ u‖ ≤ Lw * ‖w₁ - w₂‖ := by
  have h := hNC.lipschitz_grad i w₁ u w₂ u
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hsq : ‖gradW i w₁ u - gradW i w₂ u‖ ^ 2 ≤ (Lw * ‖w₁ - w₂‖) ^ 2 := by
    nlinarith [sq_nonneg ‖gradU i w₁ u - gradU i w₂ u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hNC.Lw_nonneg (norm_nonneg _))).mp hsq

theorem gradW_lipschitz_u (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w : Euc p) (u₁ u₂ : Euc q) :
    ‖gradW i w u₁ - gradW i w u₂‖ ≤ Lu * ‖u₁ - u₂‖ := by
  have h := hNC.lipschitz_grad i w u₁ w u₂
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h
  have hsq : ‖gradW i w u₁ - gradW i w u₂‖ ^ 2 ≤ (Lu * ‖u₁ - u₂‖) ^ 2 := by
    nlinarith [sq_nonneg ‖gradU i w u₁ - gradU i w u₂‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hNC.Lu_nonneg (norm_nonneg _))).mp hsq

theorem gradU_lipschitz_w (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w₁ w₂ : Euc p) (u : Euc q) :
    ‖gradU i w₁ u - gradU i w₂ u‖ ≤ Lw * ‖w₁ - w₂‖ := by
  have h := hNC.lipschitz_grad i w₁ u w₂ u
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  have hsq : ‖gradU i w₁ u - gradU i w₂ u‖ ^ 2 ≤ (Lw * ‖w₁ - w₂‖) ^ 2 := by
    nlinarith [sq_nonneg ‖gradW i w₁ u - gradW i w₂ u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hNC.Lw_nonneg (norm_nonneg _))).mp hsq

theorem gradU_lipschitz_u (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w : Euc p) (u₁ u₂ : Euc q) :
    ‖gradU i w u₁ - gradU i w u₂‖ ≤ Lu * ‖u₁ - u₂‖ := by
  have h := hNC.lipschitz_grad i w u₁ w u₂
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h
  have hsq : ‖gradU i w u₁ - gradU i w u₂‖ ^ 2 ≤ (Lu * ‖u₁ - u₂‖) ^ 2 := by
    nlinarith [sq_nonneg ‖gradW i w u₁ - gradW i w u₂‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hNC.Lu_nonneg (norm_nonneg _))).mp hsq

theorem gradW_lipschitz_joint (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w₁ w₂ : Euc p) (u₁ u₂ : Euc q) :
    ‖gradW i w₁ u₁ - gradW i w₂ u₂‖ ^ 2 ≤ Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2 :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hNC.lipschitz_grad i w₁ u₁ w₂ u₂)

theorem gradWAvg_lipschitz_joint (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w₁ w₂ : Euc p) (u₁ u₂ : Euc q) :
    ‖MinimaxProblem.gradWAvg gradW w₁ u₁ - MinimaxProblem.gradWAvg gradW w₂ u₂‖ ^ 2 ≤
      Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
  rw [MinimaxProblem.gradWAvg_apply, MinimaxProblem.gradWAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n ↦ ‖gradW i w₁ u₁ - gradW i w₂ u₂‖)
  have hnorm_le : ‖∑ i : Fin n, (gradW i w₁ u₁ - gradW i w₂ u₂)‖ ^ 2 ≤
      (∑ i : Fin n, ‖gradW i w₁ u₁ - gradW i w₂ u₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hsum_sq : ∑ i : Fin n, ‖gradW i w₁ u₁ - gradW i w₂ u₂‖ ^ 2 ≤
      (n : ℝ) * (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2) := by
    calc ∑ i : Fin n, ‖gradW i w₁ u₁ - gradW i w₂ u₂‖ ^ 2
        ≤ ∑ _i : Fin n, (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hNC.gradW_lipschitz_joint i w₁ w₂ u₁ u₂
      _ = (n : ℝ) * (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hmul : (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, (gradW i w₁ u₁ - gradW i w₂ u₂)‖ ^ 2 ≤
      (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ((n : ℝ) *
        (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left (hnorm_le.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum_sq
      (Nat.cast_nonneg n)))) (sq_nonneg _)
  have hsimp : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ((n : ℝ) *
      (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2))) =
      Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
    field_simp [hn0]
  linarith

theorem gradUAvg_lipschitz_w (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w₁ w₂ : Euc p) (u : Euc q) :
    ‖MinimaxProblem.gradUAvg gradU w₁ u - MinimaxProblem.gradUAvg gradU w₂ u‖ ≤ Lw * ‖w₁ - w₂‖ := by
  rw [MinimaxProblem.gradUAvg_apply, MinimaxProblem.gradUAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradU i w₁ u - gradU i w₂ u)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradU i w₁ u - gradU i w₂ u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Lw * ‖w₁ - w₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          hNC.gradU_lipschitz_w i w₁ w₂ u) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lw * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
        field_simp [hn0]

theorem gradUAvg_lipschitz_u (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w : Euc p) (u₁ u₂ : Euc q) :
    ‖MinimaxProblem.gradUAvg gradU w u₁ - MinimaxProblem.gradUAvg gradU w u₂‖ ≤ Lu * ‖u₁ - u₂‖ := by
  rw [MinimaxProblem.gradUAvg_apply, MinimaxProblem.gradUAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradU i w u₁ - gradU i w u₂)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradU i w u₁ - gradU i w u₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Lu * ‖u₁ - u₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          hNC.gradU_lipschitz_u i w u₁ u₂) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lu * ‖u₁ - u₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
        field_simp [hn0]

theorem gradWAvg_lipschitz_w (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w₁ w₂ : Euc p) (u : Euc q) :
    ‖MinimaxProblem.gradWAvg gradW w₁ u - MinimaxProblem.gradWAvg gradW w₂ u‖ ≤ Lw * ‖w₁ - w₂‖ := by
  rw [MinimaxProblem.gradWAvg_apply, MinimaxProblem.gradWAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradW i w₁ u - gradW i w₂ u)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradW i w₁ u - gradW i w₂ u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Lw * ‖w₁ - w₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          hNC.gradW_lipschitz_w i w₁ w₂ u) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lw * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
        field_simp [hn0]

/-- Mixed-partial symmetry via MVT on rectangles:
$\|\nabla_u \mathcal{H}_i(w_1, u) - \nabla_u \mathcal{H}_i(w_2, u)\| \le L_u \|w_1 - w_2\|$. -/
theorem gradU_lipschitz_w_le_Lu (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w₁ w₂ : Euc p) (u : Euc q) :
    ‖gradU i w₁ u - gradU i w₂ u‖ ≤ Lu * ‖w₁ - w₂‖ := by
  have hinner : ∀ v : Euc q, |⟪gradU i w₁ u - gradU i w₂ u, v⟫| ≤ Lu * ‖v‖ * ‖w₁ - w₂‖ := by
    intro v
    let φ : ℝ → ℝ := fun t ↦ P.HComp i w₁ (u + t • v) - P.HComp i w₂ (u + t • v)
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hd1 : HasDerivAt (fun t : ℝ ↦ P.HComp i w₁ (u + t • v)) ⟪gradU i w₁ u, v⟫ 0 := by
      have h0 : HasFDerivAt (fun u' ↦ P.HComp i w₁ u') (innerSL ℝ (gradU i w₁ u))
          (u + (0 : ℝ) • v) := by
        simpa using hA0.hasFDerivAt_u i w₁ u
      simpa [Function.comp_def, innerSL_apply_apply] using h0.comp_hasDerivAt (0 : ℝ) hline
    have hd2 : HasDerivAt (fun t : ℝ ↦ P.HComp i w₂ (u + t • v)) ⟪gradU i w₂ u, v⟫ 0 := by
      have h0 : HasFDerivAt (fun u' ↦ P.HComp i w₂ u') (innerSL ℝ (gradU i w₂ u))
          (u + (0 : ℝ) • v) := by
        simpa using hA0.hasFDerivAt_u i w₂ u
      simpa [Function.comp_def, innerSL_apply_apply] using h0.comp_hasDerivAt (0 : ℝ) hline
    have hdφ : HasDerivAt φ ⟪gradU i w₁ u - gradU i w₂ u, v⟫ 0 := by
      rw [inner_sub_left]
      exact hd1.sub hd2
    have htend : Tendsto (fun t : ℝ ↦ |(φ t - φ 0) / t|) (𝓝[>] (0 : ℝ))
        (𝓝 |⟪gradU i w₁ u - gradU i w₂ u, v⟫|) := by
      have ht := hdφ.tendsto_slope_zero_right.abs
      simpa [slope_def_field, div_eq_inv_mul] using ht
    refine le_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    let g : Euc p → ℝ := fun w ↦ P.HComp i w (u + t • v) - P.HComp i w u
    have hg : ∀ w : Euc p, HasFDerivAt g (innerSL ℝ (gradW i w (u + t • v) - gradW i w u)) w := by
      intro w
      refine ((hA0.hasFDerivAt_w i w (u + t • v)).sub (hA0.hasFDerivAt_w i w u)).congr_fderiv ?_
      ext z
      simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply, inner_sub_left]
    have hbd : ∀ w ∈ univ,
        ‖innerSL ℝ (gradW i w (u + t • v) - gradW i w u)‖ ≤ t * Lu * ‖v‖ := by
      intro w _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hNC.Lu_nonneg]) fun z ↦ ?_
      simp only [innerSL_apply_apply, Real.norm_eq_abs]
      calc |⟪gradW i w (u + t • v) - gradW i w u, z⟫|
          ≤ ‖gradW i w (u + t • v) - gradW i w u‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (Lu * ‖(u + t • v) - u‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (hNC.gradW_lipschitz_u i w (u + t • v) u) (norm_nonneg _)
        _ = (t * Lu * ‖v‖) * ‖z‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
            ring
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ ↦ (hg w).hasFDerivWithinAt) hbd (mem_univ w₂) (mem_univ w₁)
    have hdiff_eq : g w₁ - g w₂ = φ t - φ 0 := by
      simp only [g, φ, zero_smul, add_zero]
      ring
    rw [Real.norm_eq_abs, hdiff_eq] at hmv
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    linarith
  set d := gradU i w₁ u - gradU i w₂ u
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; exact mul_nonneg hNC.Lu_nonneg (norm_nonneg _)
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hi := hinner d
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖d‖)] at hi
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Mixed-partial symmetry via MVT on rectangles:
$\|\nabla_w \mathcal{H}_i(w, u_1) - \nabla_w \mathcal{H}_i(w, u_2)\| \le L_w \|u_1 - u_2\|$. -/
theorem gradW_lipschitz_u_le_Lw (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w : Euc p) (u₁ u₂ : Euc q) :
    ‖gradW i w u₁ - gradW i w u₂‖ ≤ Lw * ‖u₁ - u₂‖ := by
  have hinner : ∀ z : Euc p, |⟪gradW i w u₁ - gradW i w u₂, z⟫| ≤ Lw * ‖z‖ * ‖u₁ - u₂‖ := by
    intro z
    let φ : ℝ → ℝ := fun t ↦ P.HComp i (w + t • z) u₁ - P.HComp i (w + t • z) u₂
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add w
    have hd1 : HasDerivAt (fun t : ℝ ↦ P.HComp i (w + t • z) u₁) ⟪gradW i w u₁, z⟫ 0 := by
      have h0 : HasFDerivAt (fun w' ↦ P.HComp i w' u₁) (innerSL ℝ (gradW i w u₁))
          (w + (0 : ℝ) • z) := by
        simpa using hA0.hasFDerivAt_w i w u₁
      simpa [Function.comp_def, innerSL_apply_apply] using h0.comp_hasDerivAt (0 : ℝ) hline
    have hd2 : HasDerivAt (fun t : ℝ ↦ P.HComp i (w + t • z) u₂) ⟪gradW i w u₂, z⟫ 0 := by
      have h0 : HasFDerivAt (fun w' ↦ P.HComp i w' u₂) (innerSL ℝ (gradW i w u₂))
          (w + (0 : ℝ) • z) := by
        simpa using hA0.hasFDerivAt_w i w u₂
      simpa [Function.comp_def, innerSL_apply_apply] using h0.comp_hasDerivAt (0 : ℝ) hline
    have hdφ : HasDerivAt φ ⟪gradW i w u₁ - gradW i w u₂, z⟫ 0 := by
      rw [inner_sub_left]
      exact hd1.sub hd2
    have htend : Tendsto (fun t : ℝ ↦ |(φ t - φ 0) / t|) (𝓝[>] (0 : ℝ))
        (𝓝 |⟪gradW i w u₁ - gradW i w u₂, z⟫|) := by
      have ht := hdφ.tendsto_slope_zero_right.abs
      simpa [slope_def_field, div_eq_inv_mul] using ht
    refine le_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    let g : Euc q → ℝ := fun u ↦ P.HComp i (w + t • z) u - P.HComp i w u
    have hg : ∀ u : Euc q, HasFDerivAt g (innerSL ℝ (gradU i (w + t • z) u - gradU i w u)) u := by
      intro u
      refine ((hA0.hasFDerivAt_u i (w + t • z) u).sub (hA0.hasFDerivAt_u i w u)).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply, inner_sub_left]
    have hbd : ∀ u ∈ univ,
        ‖innerSL ℝ (gradU i (w + t • z) u - gradU i w u)‖ ≤ t * Lw * ‖z‖ := by
      intro u _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hNC.Lw_nonneg]) fun v ↦ ?_
      simp only [innerSL_apply_apply, Real.norm_eq_abs]
      calc |⟪gradU i (w + t • z) u - gradU i w u, v⟫|
          ≤ ‖gradU i (w + t • z) u - gradU i w u‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (Lw * ‖(w + t • z) - w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hNC.gradU_lipschitz_w i (w + t • z) w u) (norm_nonneg _)
        _ = (t * Lw * ‖z‖) * ‖v‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
            ring
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ (hg u).hasFDerivWithinAt) hbd (mem_univ u₂) (mem_univ u₁)
    have hdiff_eq : g u₁ - g u₂ = φ t - φ 0 := by
      simp only [g, φ, zero_smul, add_zero]
      ring
    rw [Real.norm_eq_abs, hdiff_eq] at hmv
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    linarith
  set d := gradW i w u₁ - gradW i w u₂
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; exact mul_nonneg hNC.Lw_nonneg (norm_nonneg _)
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hi := hinner d
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖d‖)] at hi
    exact le_of_mul_le_mul_right (by nlinarith) hpos

theorem gradUAvg_lipschitz_w_le_Lu (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w₁ w₂ : Euc p) (u : Euc q) :
    ‖MinimaxProblem.gradUAvg gradU w₁ u - MinimaxProblem.gradUAvg gradU w₂ u‖ ≤ Lu * ‖w₁ - w₂‖ := by
  rw [MinimaxProblem.gradUAvg_apply, MinimaxProblem.gradUAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradU i w₁ u - gradU i w₂ u)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradU i w₁ u - gradU i w₂ u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Lu * ‖w₁ - w₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          hNC.gradU_lipschitz_w_le_Lu hA0 i w₁ w₂ u) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lu * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
        field_simp [hn0]

theorem gradWAvg_lipschitz_u_le_Lw (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w : Euc p) (u₁ u₂ : Euc q) :
    ‖MinimaxProblem.gradWAvg gradW w u₁ - MinimaxProblem.gradWAvg gradW w u₂‖ ≤ Lw * ‖u₁ - u₂‖ := by
  rw [MinimaxProblem.gradWAvg_apply, MinimaxProblem.gradWAvg_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradW i w u₁ - gradW i w u₂)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradW i w u₁ - gradW i w u₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Lw * ‖u₁ - u₂‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          hNC.gradW_lipschitz_u_le_Lw hA0 i w u₁ u₂) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lw * ‖u₁ - u₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn.ne'
        field_simp [hn0]

theorem hasLipschitzGrad_neg_HAvg_u (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu) (w : Euc p) :
    TauCeti.HasLipschitzGrad Lu (fun u ↦ -P.HAvg w u)
      (fun u ↦ -MinimaxProblem.gradUAvg gradU w u) := by
  refine ⟨hNC.Lu_nonneg, fun u ↦ ?_, fun u₁ u₂ ↦ ?_⟩
  · exact ((MinimaxProblem.AssumptionA0.hasFDerivAt_HAvg_u P hA0 w u).neg).congr_fderiv (by simp)
  · rw [neg_sub_neg, norm_sub_rev]
    exact hNC.gradUAvg_lipschitz_u w u₁ u₂

theorem hasLipschitzGrad_HAvg_u (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu) (w : Euc p) :
    TauCeti.HasLipschitzGrad Lu (fun u ↦ P.HAvg w u)
      (fun u ↦ MinimaxProblem.gradUAvg gradU w u) := by
  refine ⟨hNC.Lu_nonneg, fun u ↦ MinimaxProblem.AssumptionA0.hasFDerivAt_HAvg_u P hA0 w u,
    fun u₁ u₂ ↦ hNC.gradUAvg_lipschitz_u w u₁ u₂⟩

end AssumptionA3_NC

end NCEnvelopeAndDanskin

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-- Lower-level minimization objective $\psi(w, u) = -\mathcal{H}(w, u) + h(u)$ belongs to
$\Gamma_0(\mathbb{R}^q)$. -/
theorem psiLower_inGamma0 {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q}
    (hA0 : P.AssumptionA0 gradW gradU) (w : Euc p) :
    InGamma0 (P.psiLower w) := by
  have hneg_cont : Continuous (fun u ↦ -P.HAvg w u) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hA0.hasFDerivAt_HAvg_u P w u).neg.continuousAt
  have hneg_conv : ConvexOn ℝ univ (fun u ↦ -P.HAvg w u) :=
    (hA0.concave_HAvg_u P w).neg
  have h_in : InGamma0 (fun u : Euc q ↦ ((-P.HAvg w u : ℝ) : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      EReal.continuous_coe_iff.mpr hneg_cont |>.lowerSemicontinuous, ?_⟩
    convert hneg_conv.convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Set.mem_univ, true_and]
  obtain ⟨u₀, hu₀⟩ := P.hh.exists_ne_top
  have hadd := h_in.add_of_exists_ne_top P.hh ⟨u₀, EReal.coe_ne_top _, hu₀⟩
  have heq : (fun u : Euc q ↦ ((-P.HAvg w u : ℝ) : EReal) + P.h u) = P.psiLower w := by
    ext u
    simp [psiLower_apply, EReal.coe_neg]
  rwa [← heq]

/-- Lower-level minimization objective $\psi(w, u) = -\mathcal{H}(w, u) + h(u)$ is
$(\mu_H + \mu_h)$-strongly convex in $u$ when $\mathcal{H}$ is $\mu_H$-strongly concave in $u$ and
$h$ is $\mu_h$-strongly convex. -/
theorem psiLower_isStronglyConvexWith {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (w : Euc p) :
    IsStronglyConvexWith (μH + μh) (P.psiLower w) := by
  have hneg : StrongConvexOn univ μH (fun u ↦ -P.HAvg w u) :=
    UniformConcaveOn.neg (hNC.strongConcave_HAvg_u w)
  have hsc_h := (isStronglyConvexWith_iff_strongConvexOn P.hh.ne_bot).mp hμh
  have hbot : ∀ u, P.psiLower w u ≠ ⊥ := fun u ↦ (P.psiLower_inGamma0 hA0 w).ne_bot u
  rw [isStronglyConvexWith_iff_strongConvexOn hbot]
  have hdom : {u : Euc q | P.psiLower w u ≠ ⊤} = {u : Euc q | P.h u ≠ ⊤} := by
    ext u
    simp only [Set.mem_ofPred_eq, psiLower_apply]
    exact EReal.add_ne_top_iff_ne_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [hdom]
  refine ⟨hsc_h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hm : P.h (a • x + b • y) ≠ ⊤ := hsc_h.1 hx hy ha hb hab
  have htoReal : ∀ z, P.h z ≠ ⊤ → (P.psiLower w z).toReal = -P.HAvg w z + (P.h z).toReal := by
    intro z hz
    simp only [psiLower_apply]
    rw [← EReal.coe_toReal hz (P.hh.ne_bot z), ← EReal.coe_neg (P.HAvg w z), ← EReal.coe_add]
    exact EReal.toReal_coe _
  change (P.psiLower w (a • x + b • y)).toReal ≤
    a • (P.psiLower w x).toReal + b • (P.psiLower w y).toReal -
      a * b * ((μH + μh) / 2 * ‖x - y‖ ^ 2)
  rw [htoReal _ hm, htoReal _ hx, htoReal _ hy]
  have h1 := hneg.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hsc_h.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

theorem isLowerArgmax_iff_zero_mem_subdifferential {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (w : Euc p) (uStar : Euc q) :
    P.IsLowerArgmax w uStar ↔
      (0 : Euc q) ∈ TauCeti.subdifferential (innerₗ (Euc q)) (P.psiLower w) uStar := by
  have hpsi := P.psiLower_inGamma0 hA0 w
  rw [zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc q)) hpsi.isProperPotential,
    isMinOn_univ_iff, isLowerArgmax_iff]
  refine forall_congr' fun u ↦ ?_
  rw [psiLower_apply, psiLower_apply]
  have hneg : ∀ (a : ℝ) (b : EReal), b ≠ ⊥ →
      ((-a : ℝ) : EReal) + b = -(((a : ℝ) : EReal) - b) := by
    intro a b hb
    induction b with
    | bot => exact absurd rfl hb
    | top => simp [EReal.sub_top]
    | coe r =>
      simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  have hcoe : ∀ r : ℝ, -(r : EReal) = ((-r : ℝ) : EReal) := fun r ↦ (EReal.coe_neg r).symm
  rw [hcoe (P.HAvg w uStar), hcoe (P.HAvg w u),
    hneg (P.HAvg w uStar) (P.h uStar) (P.hh.ne_bot uStar),
    hneg (P.HAvg w u) (P.h u) (P.hh.ne_bot u)]
  exact EReal.neg_le_neg_iff.symm

/-- Fact `[F₃]` (`\eqref{eq:lower_level_max_opt_cond}`):
$u^\star \in \arg\max_u \{\mathcal{H}(w, u) - h(u)\}$ iff
$\nabla_u \mathcal{H}(w, u^\star) \in \partial h(u^\star)$. -/
theorem isLowerArgmax_iff_gradU_mem_subdifferential {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (w : Euc p) (uStar : Euc q) :
    P.IsLowerArgmax w uStar ↔
      gradUAvg gradU w uStar ∈ TauCeti.subdifferential (innerₗ (Euc q)) P.h uStar := by
  constructor
  · intro hmax
    have hu_top : P.h uStar ≠ ⊤ := by
      obtain ⟨u₀, hu₀⟩ := P.hh.exists_ne_top
      have h0 := hmax u₀
      by_contra htop
      rw [htop, EReal.sub_top] at h0
      have hne : ((P.HAvg w u₀ : ℝ) : EReal) - P.h u₀ ≠ ⊥ := by
        rw [← EReal.coe_toReal hu₀ (P.hh.ne_bot u₀), ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
      exact hne (le_bot_iff.mp h0)
    exact grad_lower_mem_subdifferential_of_isMaxOn P.hh.ne_bot P.hh.convex_epigraph
      (hA0.concave_HAvg_u P w) (hA0.hasFDerivAt_HAvg_u P w uStar) hu_top hmax
  · intro hmem u
    rcases eq_or_ne (P.h u) ⊤ with hut | hut
    · simp [hut]
    · have hu_top : P.h uStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hmem
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc q)) hmem hut
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      have hconc := ((hA0.concave_HAvg_u P w).neg).add_inner_le_of_hasFDerivAt
        (g := fun u' ↦ -gradUAvg gradU w u')
        ((hA0.hasFDerivAt_HAvg_u P w uStar).neg.congr_fderiv (by ext; simp)) u
      simp only [inner_neg_left] at hconc
      have hconc' : -P.HAvg w uStar - ⟪gradUAvg gradU w uStar, u - uStar⟫ ≤ -P.HAvg w u := hconc
      rw [← EReal.coe_toReal hut (P.hh.ne_bot u), ← EReal.coe_toReal hu_top (P.hh.ne_bot uStar),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- Under $\mu_H + \mu_h > 0$, for every $w \in \mathbb{R}^p$ the lower-level maximization problem
has a **unique** maximizer $u_0^*(w) \in \mathrm{dom}(h)$. -/
theorem existsUnique_isLowerArgmax {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    ∃! uStar : Euc q, P.IsLowerArgmax w uStar := by
  have hpsi := P.psiLower_inGamma0 hA0 w
  have hsc := P.psiLower_isStronglyConvexWith hA0 hNC hμh w
  have hex := existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
    (MonotoneOperator.isMaximalMonotone_subdifferential hpsi.isProperPotential
      hpsi.convex_epigraph hpsi.lowerSemicontinuous)
    hpos hsc.isSetStronglyMonotone_subdifferential (0 : Euc q)
  obtain ⟨u₀, hu₀, huniq⟩ := hex
  refine ⟨u₀, (P.isLowerArgmax_iff_zero_mem_subdifferential hA0 w u₀).mpr hu₀, fun y hy ↦ ?_⟩
  exact huniq y ((P.isLowerArgmax_iff_zero_mem_subdifferential hA0 w y).mp hy)

/-- Unique lower-level argmax selection $u_0^*(w)$ (`\eqref{eq:lower_level_max}`). -/
@[expose] def u0Star (w : Euc p) : Euc q :=
  Classical.epsilon fun uStar : Euc q ↦ P.IsLowerArgmax w uStar

theorem isLowerArgmax_u0Star {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    P.IsLowerArgmax w (P.u0Star w) := by
  obtain ⟨u, hu, _⟩ := P.existsUnique_isLowerArgmax hA0 hNC hμh hpos w
  exact Classical.epsilon_spec ⟨u, hu⟩

theorem u0Star_eq_of_isLowerArgmax {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) {w : Euc p} {u : Euc q}
    (hu : P.IsLowerArgmax w u) : P.u0Star w = u := by
  obtain ⟨u₀, _, huniq⟩ := P.existsUnique_isLowerArgmax hA0 hNC hμh hpos w
  exact (huniq (P.u0Star w) (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w)).trans
    (huniq u hu).symm

theorem h_u0Star_ne_top {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    P.h (P.u0Star w) ≠ ⊤ := by
  have hmem := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w (P.u0Star w)).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w)
  exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc q)) hmem

theorem Phi0_ne_bot (w : Euc p) : P.Phi0 w ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := P.hh.exists_ne_top
  rw [Phi0_apply]
  intro hbot
  have hle : ((P.HAvg w u₀ : ℝ) : EReal) - P.h u₀ ≤ ⊥ :=
    hbot ▸ le_iSup (fun u ↦ ((P.HAvg w u : ℝ) : EReal) - P.h u) u₀
  rw [← EReal.coe_toReal hu₀ (P.hh.ne_bot u₀), ← EReal.coe_sub] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

theorem Phi0_ne_top {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    P.Phi0 w ≠ ⊤ := by
  rw [P.Phi0_eq_of_isLowerArgmax (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w),
    ← EReal.coe_toReal (P.h_u0Star_ne_top hA0 hNC hμh hpos w) (P.hh.ne_bot _), ← EReal.coe_sub]
  exact EReal.coe_ne_top _

/-- Real-valued lower-level value function $\Phi_0(w) \in \mathbb{R}$. -/
@[expose] def Phi0Real (w : Euc p) : ℝ := (P.Phi0 w).toReal

theorem Phi0Real_eq {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w : Euc p) :
    P.Phi0Real w = P.HAvg w (P.u0Star w) - (P.h (P.u0Star w)).toReal := by
  rw [Phi0Real, P.Phi0_eq_of_isLowerArgmax (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w),
    ← EReal.coe_toReal (P.h_u0Star_ne_top hA0 hNC hμh hpos w) (P.hh.ne_bot _), ← EReal.coe_sub]
  exact EReal.toReal_coe _

/-- Fixed-point proximal characterization of $u_0^*(w)$:
$u_0^*(w) = \mathrm{prox}_{\hat{\eta} h}(u_0^*(w) + \hat{\eta} \nabla_u \mathcal{H}(w, u_0^*(w)))$
for any $\hat{\eta} > 0$. -/
theorem u0Star_eq_proximalOp {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {ηHat : ℝ≥0} (hη : 0 < ηHat) (w : Euc p) :
    P.u0Star w =
      proximalOp P.h ηHat (P.u0Star w + (ηHat : ℝ) • gradUAvg gradU w (P.u0Star w)) := by
  refine ((eq_proximalOp_iff_mem_subdifferential P.hh.isProperPotential P.hh.convex_epigraph
    P.hh.lowerSemicontinuous hη).mpr ?_)
  have hmem := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w (P.u0Star w)).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w)
  have hη0 : (ηHat : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
  have hid : (ηHat : ℝ)⁻¹ •
      (P.u0Star w + (ηHat : ℝ) • gradUAvg gradU w (P.u0Star w) - P.u0Star w) =
      gradUAvg gradU w (P.u0Star w) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hη0, one_smul]
  rwa [hid]

/-- **Lemma 2 / Lemma A.3 (`le:property_of_Phi0`)** part 1 (using $L_w$):
$u_0^*$ is $\frac{L_w}{\mu_H + \mu_h}$-Lipschitz continuous. -/
theorem u0Star_lipschitz_Lw {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w₁ w₂ : Euc p) :
    ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ (Lw / (μH + μh)) * ‖w₁ - w₂‖ := by
  set u₁ := P.u0Star w₁
  set u₂ := P.u0Star w₂
  have hm₁ := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w₁ u₁).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w₁)
  have hm₂ := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w₂ u₂).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w₂)
  have h_sm : μh * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₁ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ := by
    simpa only [innerₗ_apply_apply, real_inner_comm (u₁ - u₂)] using
      hμh.isSetStronglyMonotone_subdifferential hm₁ hm₂
  have h_H_mono : μH * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ := by
    have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
      (hNC.strongConcave_HAvg_u w₁) (mem_univ u₁) (mem_univ u₂)
      (hA0.hasFDerivAt_HAvg_u P w₁ u₁) (hA0.hasFDerivAt_HAvg_u P w₁ u₂)
    rw [norm_sub_rev u₂ u₁] at ham
    have heq : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ =
        -⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₂ - u₁⟫ := by
      rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right, neg_neg]
    linarith
  have h_diff_id : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ =
      ⟪gradUAvg gradU w₁ u₁ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ +
        ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ := by
    simp only [inner_sub_left]
    ring
  have hsum_ineq : (μH + μh) * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ := by
    linarith
  have hcs : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ ≤
      ‖gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂‖ * ‖u₁ - u₂‖ :=
    real_inner_le_norm _ _
  have hlip := hNC.gradUAvg_lipschitz_w w₁ w₂ u₂
  by_cases heq : u₁ = u₂
  · simp [heq, mul_nonneg (div_nonneg hNC.Lw_nonneg hpos.le) (norm_nonneg (w₁ - w₂))]
  · have hunorm : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hmul : (μH + μh) * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ (Lw * ‖w₁ - w₂‖) * ‖u₁ - u₂‖ := by
      have h1 : (μH + μh) * ‖u₁ - u₂‖ ^ 2 ≤ Lw * ‖w₁ - w₂‖ * ‖u₁ - u₂‖ :=
        hsum_ineq.trans (hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)))
      simpa only [sq, mul_assoc] using h1
    have hdiv : (μH + μh) * ‖u₁ - u₂‖ ≤ Lw * ‖w₁ - w₂‖ := le_of_mul_le_mul_right hmul hunorm
    calc ‖u₁ - u₂‖ = (μH + μh)⁻¹ * ((μH + μh) * ‖u₁ - u₂‖) := by
          field_simp [hpos.ne']
      _ ≤ (μH + μh)⁻¹ * (Lw * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hpos.le)
      _ = (Lw / (μH + μh)) * ‖w₁ - w₂‖ := by ring

/-- **Lemma 2 / Lemma A.3 (`le:property_of_Phi0`, `le:property_of_Phi0_details`)** part 1:
$u_0^*$ is $\kappa$-Lipschitz continuous with $\kappa := \frac{L_u}{\mu_H + \mu_h}$
(unconditionally, using mixed-partial Lipschitzness `gradUAvg_lipschitz_w_le_Lu`). -/
theorem u0Star_lipschitz {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w₁ w₂ : Euc p) :
    ‖P.u0Star w₁ - P.u0Star w₂‖ ≤ (Lu / (μH + μh)) * ‖w₁ - w₂‖ := by
  set u₁ := P.u0Star w₁
  set u₂ := P.u0Star w₂
  have hm₁ := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w₁ u₁).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w₁)
  have hm₂ := (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 w₂ u₂).mp
    (P.isLowerArgmax_u0Star hA0 hNC hμh hpos w₂)
  have h_sm : μh * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₁ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ := by
    simpa only [innerₗ_apply_apply, real_inner_comm (u₁ - u₂)] using
      hμh.isSetStronglyMonotone_subdifferential hm₁ hm₂
  have h_H_mono : μH * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ := by
    have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
      (hNC.strongConcave_HAvg_u w₁) (mem_univ u₁) (mem_univ u₂)
      (hA0.hasFDerivAt_HAvg_u P w₁ u₁) (hA0.hasFDerivAt_HAvg_u P w₁ u₂)
    rw [norm_sub_rev u₂ u₁] at ham
    have heq : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ =
        -⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₂ - u₁⟫ := by
      rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right, neg_neg]
    linarith
  have h_diff_id : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ =
      ⟪gradUAvg gradU w₁ u₁ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ +
        ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₁ u₁, u₁ - u₂⟫ := by
    simp only [inner_sub_left]
    ring
  have hsum_ineq : (μH + μh) * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ := by
    linarith
  have hcs : ⟪gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂, u₁ - u₂⟫ ≤
      ‖gradUAvg gradU w₁ u₂ - gradUAvg gradU w₂ u₂‖ * ‖u₁ - u₂‖ :=
    real_inner_le_norm _ _
  have hlip := hNC.gradUAvg_lipschitz_w_le_Lu hA0 w₁ w₂ u₂
  by_cases heq : u₁ = u₂
  · simp [heq, mul_nonneg (div_nonneg hNC.Lu_nonneg hpos.le) (norm_nonneg (w₁ - w₂))]
  · have hunorm : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hmul : (μH + μh) * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ (Lu * ‖w₁ - w₂‖) * ‖u₁ - u₂‖ := by
      have h1 : (μH + μh) * ‖u₁ - u₂‖ ^ 2 ≤ Lu * ‖w₁ - w₂‖ * ‖u₁ - u₂‖ :=
        hsum_ineq.trans (hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)))
      simpa only [sq, mul_assoc] using h1
    have hdiv : (μH + μh) * ‖u₁ - u₂‖ ≤ Lu * ‖w₁ - w₂‖ := le_of_mul_le_mul_right hmul hunorm
    calc ‖u₁ - u₂‖ = (μH + μh)⁻¹ * ((μH + μh) * ‖u₁ - u₂‖) := by
          field_simp [hpos.ne']
      _ ≤ (μH + μh)⁻¹ * (Lu * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hpos.le)
      _ = (Lu / (μH + μh)) * ‖w₁ - w₂‖ := by ring

/-- Exact hyper-gradient formula (`\eqref{eq:exact_grad_phi}`) in the NC setting:
$\nabla \Phi_0(w) = \nabla_w \mathcal{H}(w, u_0^*(w))$. -/
@[expose] def gradPhi0 (gradW : Fin n → Euc p → Euc q → Euc p) (w : Euc p) : Euc p :=
  gradWAvg gradW w (P.u0Star w)

theorem gradPhi0_apply (gradW : Fin n → Euc p → Euc q → Euc p) (w : Euc p) :
    P.gradPhi0 gradW w = gradWAvg gradW w (P.u0Star w) := by rfl

/-- Danskin theorem for the NC lower-level envelope (`\eqref{eq:exact_grad_phi}`):
`HasFDerivAt P.Phi0Real (innerSL ℝ (P.gradPhi0 gradW w₀)) w₀`. -/
theorem Phi0Real_hasFDerivAt {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) (w₀ : Euc p) :
    HasFDerivAt P.Phi0Real (innerSL ℝ (P.gradPhi0 gradW w₀)) w₀ := by
  let ψ : Euc p → Euc q → ℝ := fun w u ↦ P.HAvg w u - (P.h u).toReal
  let C : Set (Euc q) := {u : Euc q | P.h u ≠ ⊤}
  have hu_max : ∀ w : Euc p, P.u0Star w ∈ C ∧ IsMaxOn (ψ w) C (P.u0Star w) := by
    intro w
    refine ⟨P.h_u0Star_ne_top hA0 hNC hμh hpos w, fun u hu ↦ ?_⟩
    have hmax := P.isLowerArgmax_u0Star hA0 hNC hμh hpos w u
    have hne : P.h u ≠ ⊤ := hu
    have hnes : P.h (P.u0Star w) ≠ ⊤ := P.h_u0Star_ne_top hA0 hNC hμh hpos w
    rw [← EReal.coe_toReal hne (P.hh.ne_bot u), ← EReal.coe_toReal hnes (P.hh.ne_bot _),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmax
    exact hmax
  have hu_cont : ContinuousAt P.u0Star w₀ := by
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    set K : ℝ := Lu / (μH + μh)
    have hK0 : 0 ≤ K := div_nonneg hNC.Lu_nonneg hpos.le
    refine ⟨ε / (K + 1), by positivity, fun {w} hw ↦ ?_⟩
    calc ‖P.u0Star w - P.u0Star w₀‖
        ≤ K * ‖w - w₀‖ := P.u0Star_lipschitz hA0 hNC hμh hpos w w₀
      _ ≤ (K + 1) * ‖w - w₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hw) (by positivity)
      _ = ε := by field_simp [show K + 1 ≠ 0 by positivity]
  have hφ : ∀ pt : Euc p × Euc q,
      HasFDerivAt (fun w ↦ ψ w pt.2) (innerSL ℝ (gradWAvg gradW pt.1 pt.2)) pt.1 := fun pt ↦ by
    simpa only [ψ] using (hA0.hasFDerivAt_HAvg_w P pt.1 pt.2).sub_const ((P.h pt.2).toReal)
  have hgx_cont : ContinuousAt (fun pt : Euc p × Euc q ↦ gradWAvg gradW pt.1 pt.2)
      (w₀, P.u0Star w₀) := by
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    set L : ℝ := Lw + Lu + 1
    have hL0 : 0 < L := by linarith [hNC.Lw_nonneg, hNC.Lu_nonneg]
    refine ⟨ε / L, by positivity, fun {pt} hp ↦ ?_⟩
    have hdist : ‖pt.1 - w₀‖ ≤ dist pt (w₀, P.u0Star w₀) ∧
        ‖pt.2 - P.u0Star w₀‖ ≤ dist pt (w₀, P.u0Star w₀) := by
      simp only [dist_eq_norm]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    have hjoint := hNC.gradWAvg_lipschitz_joint pt.1 w₀ pt.2 (P.u0Star w₀)
    have hsq : ‖gradWAvg gradW pt.1 pt.2 - gradWAvg gradW w₀ (P.u0Star w₀)‖ ^ 2 ≤
        ((Lw + Lu) * dist pt (w₀, P.u0Star w₀)) ^ 2 := by
      have h1 : Lw ^ 2 * ‖pt.1 - w₀‖ ^ 2 + Lu ^ 2 * ‖pt.2 - P.u0Star w₀‖ ^ 2 ≤
          Lw ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2 + Lu ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2 := by
        gcongr <;> [exact hdist.1; exact hdist.2]
      have h2 : Lw ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2 +
            Lu ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2 ≤
          ((Lw + Lu) * dist pt (w₀, P.u0Star w₀)) ^ 2 := by
        have : ((Lw + Lu) * dist pt (w₀, P.u0Star w₀)) ^ 2 -
            (Lw ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2 +
              Lu ^ 2 * dist pt (w₀, P.u0Star w₀) ^ 2) =
            2 * Lw * Lu * dist pt (w₀, P.u0Star w₀) ^ 2 := by ring
        nlinarith [mul_nonneg hNC.Lw_nonneg hNC.Lu_nonneg, sq_nonneg (dist pt (w₀, P.u0Star w₀))]
      linarith
    have hnorm : ‖gradWAvg gradW pt.1 pt.2 - gradWAvg gradW w₀ (P.u0Star w₀)‖ ≤
        (Lw + Lu) * dist pt (w₀, P.u0Star w₀) :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hNC.Lw_nonneg hNC.Lu_nonneg)
        dist_nonneg)).mp hsq
    calc dist (gradWAvg gradW pt.1 pt.2) (gradWAvg gradW w₀ (P.u0Star w₀))
        = ‖gradWAvg gradW pt.1 pt.2 - gradWAvg gradW w₀ (P.u0Star w₀)‖ := dist_eq_norm _ _
      _ ≤ (Lw + Lu) * dist pt (w₀, P.u0Star w₀) := hnorm
      _ ≤ L * dist pt (w₀, P.u0Star w₀) :=
          mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hp hL0
      _ = ε := by field_simp [hL0.ne']
  have hdanskin := Optimization.hasFDerivAt_eval_innerSL_of_isMaxOn
    (Eventually.of_forall hu_max) hu_cont (Eventually.of_forall hφ) hgx_cont
  have heq : (fun w ↦ ψ w (P.u0Star w)) = P.Phi0Real := by
    ext w
    exact (P.Phi0Real_eq hA0 hNC hμh hpos w).symm
  rw [heq] at hdanskin
  exact hdanskin

/-- **Lemma 2 / Lemma A.3 (`le:property_of_Phi0`, `le:property_of_Phi0_details`)** part 2:
$\nabla \Phi_0$ is $L_{\Phi_0}$-Lipschitz continuous with
$L_{\Phi_0} := (1 + \kappa) L_w = \bigl(1 + \frac{L_u}{\mu_H + \mu_h}\bigr) L_w$. -/
theorem Phi0Real_hasLipschitzGrad {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh) :
    TauCeti.HasLipschitzGrad ((1 + Lu / (μH + μh)) * Lw) P.Phi0Real (P.gradPhi0 gradW) := by
  set LPhi : ℝ := (1 + Lu / (μH + μh)) * Lw
  have hLw0 := hNC.Lw_nonneg
  have hLu0 := hNC.Lu_nonneg
  have hLPhi0 : 0 ≤ LPhi := by positivity
  refine ⟨hLPhi0, fun w ↦ P.Phi0Real_hasFDerivAt hA0 hNC hμh hpos w, fun w₁ w₂ ↦ ?_⟩
  have hjoint := hNC.gradWAvg_lipschitz_joint w₁ w₂ (P.u0Star w₁) (P.u0Star w₂)
  have hu := P.u0Star_lipschitz_Lw hA0 hNC hμh hpos w₁ w₂
  have hsq : ‖P.gradPhi0 gradW w₁ - P.gradPhi0 gradW w₂‖ ^ 2 ≤ (LPhi * ‖w₁ - w₂‖) ^ 2 := by
    have h1 : Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ‖P.u0Star w₁ - P.u0Star w₂‖ ^ 2 ≤
        Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ((Lw / (μH + μh)) * ‖w₁ - w₂‖) ^ 2 := by
      gcongr
    have h2 : Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ((Lw / (μH + μh)) * ‖w₁ - w₂‖) ^ 2 ≤
        (LPhi * ‖w₁ - w₂‖) ^ 2 := by
      have : (LPhi * ‖w₁ - w₂‖) ^ 2 -
          (Lw ^ 2 * ‖w₁ - w₂‖ ^ 2 + Lu ^ 2 * ((Lw / (μH + μh)) * ‖w₁ - w₂‖) ^ 2) =
          2 * Lw * (Lu * (Lw / (μH + μh))) * ‖w₁ - w₂‖ ^ 2 := by
        dsimp only [LPhi]
        ring
      nlinarith [mul_nonneg hLw0 (mul_nonneg hLu0 (div_nonneg hLw0 hpos.le)),
        sq_nonneg ‖w₁ - w₂‖]
    exact hjoint.trans (h1.trans h2)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLPhi0 (norm_nonneg _))).mp hsq

end MinimaxProblem

section KKTReductions

/-- **Option 1** (`\eqref{eq:approx_stationary_point}`): deterministic index minimizing
$\|\mathcal{G}_\eta(\widetilde{w}_t)\|$ over $t \in \{0, \dots, T\}$. -/
@[expose] def approxStationaryMin {p q n : ℕ} (P : MinimaxProblem p q n)
    (gradPhi : Euc p → Euc p) (η : ℝ≥0) (wSeq : ℕ → Euc p) (T : ℕ) : Euc p :=
  wSeq (Finset.exists_min_image (Finset.univ : Finset (Fin (T + 1)))
    (fun t : Fin (T + 1) ↦ ‖P.gradMapping gradPhi η (wSeq t)‖) Finset.univ_nonempty).choose

theorem norm_gradMapping_approxStationaryMin_le {p q n : ℕ} (P : MinimaxProblem p q n)
    (gradPhi : Euc p → Euc p) (η : ℝ≥0) (wSeq : ℕ → Euc p) (T : ℕ) :
    ‖P.gradMapping gradPhi η (approxStationaryMin P gradPhi η wSeq T)‖ ^ 2 ≤
      ((T + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq t)‖ ^ 2 := by
  set hex := Finset.exists_min_image (Finset.univ : Finset (Fin (T + 1)))
    (fun t : Fin (T + 1) ↦ ‖P.gradMapping gradPhi η (wSeq t)‖) Finset.univ_nonempty
  set tMin := hex.choose
  have htMin : ∀ t ∈ (Finset.univ : Finset (Fin (T + 1))),
      ‖P.gradMapping gradPhi η (wSeq tMin)‖ ≤ ‖P.gradMapping gradPhi η (wSeq t)‖ :=
    hex.choose_spec.2
  have hsq : ∀ t : Fin (T + 1),
      ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2 ≤ ‖P.gradMapping gradPhi η (wSeq t)‖ ^ 2 :=
    fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (htMin t (Finset.mem_univ t)) 2
  have hsum : ((T + 1 : ℕ) : ℝ) * ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2 ≤
      ∑ t : Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq t)‖ ^ 2 := by
    calc ((T + 1 : ℕ) : ℝ) * ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2
        = ∑ _t : Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2 := by
            simp [Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ t : Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq t)‖ ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hsq t
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
  have heq : ((T + 1 : ℕ) : ℝ)⁻¹ * (((T + 1 : ℕ) : ℝ) *
      ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2) =
      ‖P.gradMapping gradPhi η (wSeq tMin)‖ ^ 2 := by
    field_simp [hTpos.ne']
  simpa only [approxStationaryMin, heq] using hmul

/-- **Option 2** (`\eqref{eq:approx_stationary_point}`): expected squared gradient-mapping norm
when selecting $\widehat{w}_T := \widetilde{w}_{t_*}$ with an independent uniform random index
$t_* \in \{0, \dots, T\}$ distributed according to
`(PMF.ofFintype (fun _ : Fin (T + 1) ↦ ((T + 1 : ℕ) : ℝ≥0∞)⁻¹) _).toMeasure`:
$$\mathbb{E}_{\omega, t_*}\bigl[\|\mathcal{G}_\eta(\widetilde{w}_{t_*}(\omega))\|^2\bigr]
= \frac{1}{T+1}\sum_{t=0}^T
\mathbb{E}_\omega\bigl[\|\mathcal{G}_\eta(\widetilde{w}_t(\omega))\|^2\bigr].$$
-/
theorem expected_norm_gradMapping_uniform {p q n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [SFinite (volume : Measure Ω)]
    (P : MinimaxProblem p q n) (gradPhi : Euc p → Euc p) (η : ℝ≥0)
    (wSeq : ℕ → Ω → Euc p) (T : ℕ)
    (h_int : ∀ t : Fin (T + 1),
      Integrable (fun ω ↦ ‖P.gradMapping gradPhi η (wSeq t ω)‖ ^ 2)) :
    ∫ z : Ω × Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq z.2 z.1)‖ ^ 2
        ∂((volume : Measure Ω).prod
          (PMF.ofFintype (fun _ : Fin (T + 1) ↦ ((T + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T))
                (ENNReal.natCast_ne_top _)])).toMeasure) =
      ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ∫ ω, ‖P.gradMapping gradPhi η (wSeq t ω)‖ ^ 2 := by
  let unifPMF : PMF (Fin (T + 1)) :=
    PMF.ofFintype (fun _ : Fin (T + 1) ↦ ((T + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T))
          (ENNReal.natCast_ne_top _)])
  let f : Ω × Fin (T + 1) → ℝ := fun z ↦ ‖P.gradMapping gradPhi η (wSeq z.2 z.1)‖ ^ 2
  have hf_eq : f = fun z ↦ ∑ t : Fin (T + 1),
      Set.indicator {q : Ω × Fin (T + 1) | q.2 = t}
        (fun q ↦ ‖P.gradMapping gradPhi η (wSeq t q.1)‖ ^ 2) z := by
    ext z
    rw [Finset.sum_eq_single z.2]
    · simp [f]
    · intro t _ ht
      simp [Set.indicator_of_notMem, Ne.symm ht]
    · intro hz
      exact absurd (Finset.mem_univ z.2) hz
  have hf_meas : AEStronglyMeasurable f ((volume : Measure Ω).prod unifPMF.toMeasure) := by
    rw [hf_eq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun t _ ↦ ?_
    exact ((h_int t).aestronglyMeasurable.comp_fst (ν := unifPMF.toMeasure)).indicator
      (measurable_snd (measurableSet_singleton t))
  have hf_int : Integrable f ((volume : Measure Ω).prod unifPMF.toMeasure) := by
    refine (integrable_prod_iff' hf_meas).mpr ⟨Eventually.of_forall h_int, ?_⟩
    exact Integrable.of_finite
  change ∫ z : Ω × Fin (T + 1), f z ∂((volume : Measure Ω).prod unifPMF.toMeasure) = _
  rw [integral_prod_symm f hf_int, PMF.integral_eq_sum]
  have hwt : ∀ t : Fin (T + 1), (unifPMF t).toReal = ((T + 1 : ℕ) : ℝ)⁻¹ := fun t ↦ by
    dsimp only [unifPMF]
    rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hwt, smul_eq_mul, ← Finset.mul_sum]
  rfl

/-- Sum-integral interchange corollary for the uniform average of squared gradient-mapping norms
over $t \in \{0, \dots, T\}$. -/
theorem expected_norm_gradMapping_uniform_sum_eq {p q n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : MinimaxProblem p q n) (gradPhi : Euc p → Euc p) (η : ℝ≥0)
    (wSeq : ℕ → Ω → Euc p) (T : ℕ)
    (h_int : ∀ t : Fin (T + 1),
      Integrable (fun ω ↦ ‖P.gradMapping gradPhi η (wSeq t ω)‖ ^ 2)) :
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1), ∫ ω, ‖P.gradMapping gradPhi η (wSeq t ω)‖ ^ 2 =
      ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∫ ω, ∑ t : Fin (T + 1), ‖P.gradMapping gradPhi η (wSeq t ω)‖ ^ 2 := by
  rw [integral_finsetSum (s := (Finset.univ : Finset (Fin (T + 1))))
    (fun t _ ↦ h_int t)]

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-- **Lemma 3.1 (`le:kkt_point`) (a)**: If $(w^\star, u^\star)$ is a KKT point of
`\eqref{eq:minimax_prob}` (under unique lower-level maximizer $u_0^*$), then $w^\star$ is a
stationary point of `\eqref{eq:upper_level_min}`; conversely if $w^\star$ is stationary then
$(w^\star, u_0^*(w^\star))$ is a KKT point. -/
theorem isKKTPoint_iff_isStationaryPoint {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {wStar : Euc p} {uStar : Euc q} :
    P.IsKKTPoint (gradWAvg gradW) (gradUAvg gradU) wStar uStar ↔
      P.IsStationaryPoint (P.gradPhi0 gradW) wStar ∧ uStar = P.u0Star wStar := by
  constructor
  · rintro ⟨hw, hu⟩
    have hmax : P.IsLowerArgmax wStar uStar :=
      (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 wStar uStar).mpr hu
    have hu_eq : uStar = P.u0Star wStar :=
      (P.u0Star_eq_of_isLowerArgmax hA0 hNC hμh hpos hmax).symm
    refine ⟨?_, hu_eq⟩
    rw [isStationaryPoint_iff, gradPhi0, ← hu_eq]
    exact hw
  · rintro ⟨hw, rfl⟩
    have hw' : -(gradWAvg gradW wStar (P.u0Star wStar)) ∈
        TauCeti.subdifferential (innerₗ (Euc p)) P.f wStar := by
      simpa only [isStationaryPoint_iff, gradPhi0_apply] using hw
    refine ⟨hw', (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 wStar (P.u0Star wStar)).mp
      (P.isLowerArgmax_u0Star hA0 hNC hμh hpos wStar)⟩

/-- **Lemma 3.1 (`le:kkt_point`) (b)** (pointwise residual form):
if $\|\mathcal{G}_\eta(\widehat{w}_T)\| \le r$ and $\nabla\Phi_0$ is $L_{\Phi_0}$-Lipschitz,
then $(\overline{w}_T, \overline{u}_T)$ with
$\overline{w}_T := \mathrm{prox}_{\eta f}(\widehat{w}_T - \eta\nabla\Phi_0(\widehat{w}_T))$ and
$\overline{u}_T := u_0^*(\overline{w}_T)$ is a $(1 + L_{\Phi_0}\eta)r$-KKT point. -/
theorem isEpsKKTPoint_of_norm_gradMapping_le_NC {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh LPhi r : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    (hLPhi : TauCeti.HasLipschitzGrad LPhi P.Phi0Real (P.gradPhi0 gradW))
    {η : ℝ≥0} (hη : 0 < η) {wHat : Euc p}
    (hr : ‖P.gradMapping (P.gradPhi0 gradW) η wHat‖ ≤ r) :
    let wBar := proximalOp P.f η (wHat - (η : ℝ) • P.gradPhi0 gradW wHat)
    let uBar := P.u0Star wBar
    P.IsEpsKKTPoint (gradWAvg gradW) (gradUAvg gradU) ((1 + LPhi * (η : ℝ)) * r) wBar uBar := by
  intro wBar uBar
  set gT : Euc p := P.gradMapping (P.gradPhi0 gradW) η wHat
  set eT : Euc p := gT + P.gradPhi0 gradW wBar - P.gradPhi0 gradW wHat
  have hgT_def : wHat - wBar = (η : ℝ) • gT := by
    have hη0 : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
    simp only [gT, gradMapping_apply, wBar, smul_smul, mul_inv_cancel₀ hη0, one_smul]
  have hw_sub : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • P.gradPhi0 gradW wHat - wBar) ∈
      TauCeti.subdifferential (innerₗ (Euc p)) P.f wBar :=
    smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential P.hf.convex_epigraph
      P.hf.lowerSemicontinuous hη _
  have heT_eq : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • P.gradPhi0 gradW wHat - wBar) =
      eT - P.gradPhi0 gradW wBar := by
    have hη0 : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
    rw [show wHat - (η : ℝ) • P.gradPhi0 gradW wHat - wBar =
        (wHat - wBar) - (η : ℝ) • P.gradPhi0 gradW wHat by abel,
      smul_sub, hgT_def, smul_smul, smul_smul, inv_mul_cancel₀ hη0, one_smul]
    simp only [eT, one_smul]
    abel
  rw [heT_eq] at hw_sub
  have hu_sub : gradUAvg gradU wBar uBar ∈ TauCeti.subdifferential (innerₗ (Euc q)) P.h uBar :=
    (P.isLowerArgmax_iff_gradU_mem_subdifferential hA0 wBar uBar).mp
      (P.isLowerArgmax_u0Star hA0 hNC hμh hpos wBar)
  have heT_norm : ‖eT‖ ≤ (1 + LPhi * (η : ℝ)) * r := by
    have h1 : eT = gT + (P.gradPhi0 gradW wBar - P.gradPhi0 gradW wHat) := by
      simp only [eT]; abel
    have hlip := hLPhi.lipschitz wBar wHat
    have hdist : ‖wBar - wHat‖ = (η : ℝ) * ‖gT‖ := by
      rw [norm_sub_rev, hgT_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η)]
    calc ‖eT‖ ≤ ‖gT‖ + ‖P.gradPhi0 gradW wBar - P.gradPhi0 gradW wHat‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ ‖gT‖ + LPhi * ‖wBar - wHat‖ := add_le_add le_rfl hlip
      _ = (1 + LPhi * (η : ℝ)) * ‖gT‖ := by rw [hdist]; ring
      _ ≤ (1 + LPhi * (η : ℝ)) * r := by
          gcongr; exact add_nonneg zero_le_one (mul_nonneg hLPhi.nonneg (NNReal.coe_nonneg η))
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans hr
  refine ⟨eT, 0, ?_, ?_, heT_norm, ?_⟩
  · simpa only [gradPhi0, uBar] using hw_sub
  · simpa only [zero_add] using hu_sub
  · rw [norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hLPhi.nonneg (NNReal.coe_nonneg η))) hr_nn

end MinimaxProblem

namespace NLSetup

variable {p q m n : ℕ} (S : NLSetup p q m n)

/-- **Lemma 3.1 (`le:kkt_point`) (c)** (pointwise residual form):
if $\|\mathcal{G}_\eta(\widehat{w}_T)\| \le r$ for the smoothed problem $\Psi_\gamma$ ($\gamma > 0$)
and $\|\nabla b(u)\| \le D_b$ on $\mathrm{dom}(h)$, then $(\overline{w}_T, \overline{u}_T)$ with
$\overline{w}_T := \mathrm{prox}_{\eta f}(\widehat{w}_T - \eta \nabla\Phi_\gamma(\widehat{w}_T))$
and $\overline{u}_T := u_\gamma^*(F(\overline{w}_T))$ satisfies KKT residuals bounded by
$\|r_w\| \le (1 + L_{\Phi_\gamma}\eta) r$ and $\|r_u\| \le \gamma D_b$. -/
theorem isEpsKKTPoint_of_norm_gradMapping_le_NL
    {JComp : Fin n → Euc p → (Euc p →L[ℝ] Euc m)}
    {μh γ LPhi Db r : ℝ}
    (hμh : IsStronglyConvexWith μh S.h) (hγ : 0 ≤ γ) (hpos : 0 < μh + γ)
    (hDb : ∀ u : Euc q, S.h u ≠ ⊤ → ‖S.gradB u‖ ≤ Db)
    (hLPhi : TauCeti.HasLipschitzGrad LPhi (S.PhiGamma γ) (S.gradPhiGammaUpper JComp γ))
    {η : ℝ≥0} (hη : 0 < η) {wHat : Euc p}
    (hr : ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wHat‖ ≤ r) :
    let wBar := proximalOp S.f η (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp γ wHat)
    let uBar := S.uStarGamma γ (S.FAvg wBar)
    ∃ (rw : Euc p) (ru : Euc q),
      (rw - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar) ∈
        TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar ∧
      (ru - (-(S.K.adjoint (S.FAvg wBar)))) ∈
        TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar ∧
      ‖rw‖ ≤ (1 + LPhi * (η : ℝ)) * r ∧
      ‖ru‖ ≤ γ * Db := by
  intro wBar uBar
  set gT := S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp γ) η wHat
  set rw : Euc p := gT + S.gradPhiGammaUpper JComp γ wBar - S.gradPhiGammaUpper JComp γ wHat
  set ru : Euc q := (-γ) • S.gradB uBar
  have hgT_def : wHat - wBar = (η : ℝ) • gT := by
    have hη0 : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
    simp only [gT, MinimaxProblem.gradMapping_apply, toMinimaxProblem_f, wBar, smul_smul,
      mul_inv_cancel₀ hη0, one_smul]
  have hw_sub : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp γ wHat - wBar) ∈
      TauCeti.subdifferential (innerₗ (Euc p)) S.f wBar :=
    smul_sub_proximalOp_mem_subdifferential S.hf.isProperPotential S.hf.convex_epigraph
      S.hf.lowerSemicontinuous hη _
  have hrw_eq : (η : ℝ)⁻¹ • (wHat - (η : ℝ) • S.gradPhiGammaUpper JComp γ wHat - wBar) =
      rw - S.gradPhiGammaUpper JComp γ wBar := by
    have hη0 : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
    rw [show wHat - (η : ℝ) • S.gradPhiGammaUpper JComp γ wHat - wBar =
        (wHat - wBar) - (η : ℝ) • S.gradPhiGammaUpper JComp γ wHat by abel,
      smul_sub, hgT_def, smul_smul, smul_smul, inv_mul_cancel₀ hη0, one_smul]
    simp only [rw, one_smul]
    abel
  rw [hrw_eq] at hw_sub
  have hgrad_w_eq :
      MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar =
        S.gradPhiGammaUpper JComp γ wBar := by
    simp only [MinimaxProblem.gradWAvg_apply, gradPhiGammaUpper_apply, gradPhiGamma_apply,
      AssumptionA1.JAvg_apply, uBar]
    ext k
    simp only [map_smul, map_sum, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply]
  have hmax := S.uStarGamma_isMax hμh hγ hpos (S.FAvg wBar)
  have hmem_sm : S.K.adjoint (S.FAvg wBar) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) (S.hSmoothed γ) uBar := hmax.2.2.2
  have hu_sub : ru - (-(S.K.adjoint (S.FAvg wBar))) ∈
      TauCeti.subdifferential (innerₗ (Euc q)) S.h uBar := by
    have hb_conv : ConvexOn ℝ univ S.b := strongConvexOn_zero.mp (S.hb_strong.mono zero_le_one)
    have hb_cont : Continuous S.b :=
      continuous_iff_continuousAt.mpr fun u ↦ (S.hb_deriv u).continuousAt
    let g : Euc q → EReal := fun u ↦ ((γ * S.b u : ℝ) : EReal)
    have hg_conv : Convex ℝ {p : Euc q × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      convert (hb_conv.smul hγ).convex_epigraph using 1
      ext ⟨u, t⟩
      simp only [g, Set.mem_ofPred_eq, smul_eq_mul, EReal.coe_le_coe_iff, Set.mem_univ, true_and]
    have hqual : ∃ x₀ : Euc q, S.h x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M := by
      refine ⟨uBar, hmax.1, EReal.coe_ne_top _, γ * S.b uBar + 1, ?_⟩
      have hcont_at : ContinuousAt (fun u ↦ γ * S.b u) uBar :=
        (continuous_const.mul hb_cont).continuousAt
      exact (hcont_at.eventually (isOpen_Iio.mem_nhds (lt_add_one (γ * S.b uBar)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
    have hsum_eq := TauCeti.subdifferential_innerₗ_add_eq S.hh.convex_epigraph hg_conv
      S.hh.ne_bot (fun u ↦ EReal.coe_ne_bot _) hqual uBar
    have hs_eq : S.hSmoothed γ = S.h + g := by
      ext u; exact S.hSmoothed_apply γ u
    rw [hs_eq, hsum_eq, Set.mem_add] at hmem_sm
    rcases hmem_sm with ⟨y₁, hy₁, y₂, hy₂, hsum⟩
    have hy₂_eq : y₂ = γ • S.gradB uBar := by
      have hg_deriv : HasFDerivAt (fun u ↦ (g u).toReal) (innerSL ℝ (γ • S.gradB uBar)) uBar := by
        have h1 : (fun u ↦ (g u).toReal) = fun u ↦ γ * S.b u := by
          ext u; exact EReal.toReal_coe _
        rw [h1]
        have hd := (S.hb_deriv uBar).const_mul γ
        refine hd.congr_fderiv ?_
        ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          real_inner_smul_left, smul_eq_mul]
      refine ext_inner_right ℝ fun v ↦ ?_
      have hf1 := TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential (innerₗ (Euc q)) hy₂
        (Eventually.of_forall fun u ↦ EReal.coe_ne_top _) hg_deriv v
      simp only [innerSL_apply_apply, innerₗ_apply_apply] at hf1
      exact (real_inner_comm v y₂).trans hf1.symm
    have hy₁_eq : ru - (-(S.K.adjoint (S.FAvg wBar))) = y₁ := by
      rw [← hsum, hy₂_eq]
      simp only [ru, neg_smul, sub_neg_eq_add]
      abel
    rwa [hy₁_eq]
  have hrw_norm : ‖rw‖ ≤ (1 + LPhi * (η : ℝ)) * r := by
    have h1 : rw = gT + (S.gradPhiGammaUpper JComp γ wBar - S.gradPhiGammaUpper JComp γ wHat) := by
      simp only [rw]; abel
    have hlip := hLPhi.lipschitz wBar wHat
    have hdist : ‖wBar - wHat‖ = (η : ℝ) * ‖gT‖ := by
      rw [norm_sub_rev, hgT_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η)]
    calc ‖rw‖ ≤ ‖gT‖ + ‖S.gradPhiGammaUpper JComp γ wBar - S.gradPhiGammaUpper JComp γ wHat‖ := by
          rw [h1]; exact norm_add_le _ _
      _ ≤ ‖gT‖ + LPhi * ‖wBar - wHat‖ := add_le_add le_rfl hlip
      _ = (1 + LPhi * (η : ℝ)) * ‖gT‖ := by rw [hdist]; ring
      _ ≤ (1 + LPhi * (η : ℝ)) * r := by
          gcongr; exact add_nonneg zero_le_one (mul_nonneg hLPhi.nonneg (NNReal.coe_nonneg η))
  have hru_norm : ‖ru‖ ≤ γ * Db := by
    rw [show ru = (-γ) • S.gradB uBar from rfl, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (hDb uBar hmax.1) hγ
  exact ⟨rw, ru, hgrad_w_eq ▸ hw_sub, hu_sub, hrw_norm, hru_norm⟩

end NLSetup

end KKTReductions

end Papers.arxiv_2410_22297
