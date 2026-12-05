module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01979.AcceleratedPDHG
public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic

/-!
# Auto-Conditioned Accelerated PDHG: Adaptive Rates and Linearly Constrained Problems

Formalization of the adaptive convergence corollary in Section 4.1 and the linearly constrained
specialization in Section 4.2 of Lan and Li (`arXiv:2410.01979v1`):

1. **Adaptive stepsize rates for AC-APDHG (Section 4.1)**: lower bound
   `acApdhg_adaptive_eta_lower_bound`, adaptive primal-dual gap bound
   `acApdhg_adaptive_gap_bound` and its un-guarded nonnegative-bracket corollary
   `acApdhg_adaptive_gap_bound_of_nonneg`, verbatim bounded-domain primal-dual gap guarantees
   `acApdhg_bounded_primal_dual_gap` and `acApdhg_bounded_primal_dual_gap_sSup`, explicit
   optimal iteration complexity `acApdhg_bounded_complexity`, and the unbounded-domain
   perturbed-gap bound `acApdhg_unbounded_perturbed_gap_bound`.
2. **Linearly constrained smooth optimization (Section 4.2)**: general step-condition bounds
   `acApdhg_linear_constrained_bounds`, shared adaptive rate and complexity conversion lemmas
   `acApdhg_adaptive_rate_sharp_and_paper` and `acApdhg_complexity_of_adaptive_rate`, adaptive
   convergence bounds `acApdhg_linear_constrained_adaptive_bounds`, general `(\epsilon_1,
   \epsilon_2)` iteration complexity `acApdhg_linear_constrained_complexity`, and the balanced
   `(\epsilon, \epsilon / D_y)` specialization `acApdhg_linear_constrained_complexity_balanced`.

## Source correspondence

- Section 4.1:
  `acApdhg_adaptive_eta_lower_bound`, `acApdhg_adaptive_gap_bound`,
  `acApdhg_adaptive_gap_bound_of_nonneg`, `acApdhg_bounded_primal_dual_gap`,
  `acApdhg_bounded_primal_dual_gap_sSup`, `acApdhg_bounded_complexity`, and
  `acApdhg_unbounded_perturbed_gap_bound`.
- Section 4.2: `acApdhg_linear_constrained_bounds`,
  `acApdhg_linear_constrained_adaptive_bounds`, `acApdhg_linear_constrained_complexity`, and
  `acApdhg_linear_constrained_complexity_balanced`.

## Formalization Notes

Adaptive corollaries that replace `shiftedStepSum η k` by its quadratic lower bound guard the
numerator bracket with `max (...) 0` (while `acApdhg_adaptive_gap_bound_of_nonneg` recovers the
un-guarded inequality whenever the bracket is nonnegative, and `acApdhg_bounded_primal_dual_gap`
and `acApdhg_adaptive_eta_lower_bound` hold verbatim as stated). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Adaptive Stepsize Rates and Complexity for AC-APDHG -/

section AcApdhgAdaptive

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma alpha_mul_sq_le_six_mul_add (α : ℝ) (hα1 : α ≤ 1) (k : ℕ) :
    α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma acApdhg_adaptive_setup {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hμ : 0 < μ_d) (hβ0 : 0 < β₀)
    (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    β₀ < 1 ∧ (∀ s, xTilde s ∈ X) ∧ (∀ t, 0 ≤ M t) ∧
      IsAcApdhgStepCond f gradf A μ_d β₀ (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) xTilde y := by
  intro M
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le (by linarith)
  have hxTilde_mem : ∀ s, xTilde s ∈ X :=
    adaptive_xTilde_mem_of_smooth hSmooth A hμ hβ1 hα0 hα1 hη₁ hTraj.x_mem hTraj.2.2.1
      fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1
  have hM_nn : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde_mem y
  have hStep := acApdhg_adaptive_satisfies_stepCond hSmooth A hμ hβ0 hβ_le hα0 hα1 hη₁
    hxTilde_mem y
  exact ⟨hβ1, hxTilde_mem, hM_nn, hStep⟩

/-- Adaptive primal stepsize lower bound `\eta_t \ge (3 + \alpha (t - 3)) / (12 \widehat L_{t-1})`
for AC-APDHG (`t ≥ 2`). -/
theorem acApdhg_adaptive_eta_lower_bound {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {μ_d β₀ α η₁ : ℝ}
    (hμ : 0 < μ_d) (hβ1 : β₀ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    {xTilde : ℕ → E} (hxTilde : ∀ s, xTilde s ∈ X) (y : ℕ → F) {t : ℕ} (ht : 2 ≤ t) :
    (3 + α * ((t : ℝ) - 3)) / (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y (t - 1)) ≤
      adaptiveEta μ_d β₀ α η₁ (acApdhgCombinedEst f gradf A μ_d xTilde y) t := by
  rw [acApdhgMaxEst_def]
  exact adaptiveEta_ge hμ hβ1 hα0 hα1 hη₁
    (acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde y) t ht

/-- Adaptive ergodic primal-dual gap bound for AC-APDHG. -/
theorem acApdhg_adaptive_gap_bound {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let τ := adaptiveTau μ_d β₀ α η₁ M
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        max ((‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
          η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
            5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) 0 := by
  intro M η τ
  obtain ⟨hβ1, _, hM_nn, hStep⟩ := acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hmain := acApdhg_main_gap_bound hSmooth hg hTraj hStep hk hz
  have hsum_pos : 0 < shiftedStepSum η k := by
    have hpos := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
    exact shiftedStepSum_pos hk fun t ht ↦ hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  set B := (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
    η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
      5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2
  have hnum_le : ‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
      ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) ≤
      max B 0 / 2 := by
    have hη1_eq : η 1 = η₁ := adaptiveEta_one μ_d β₀ α η₁ M
    have hB_half : ‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
        ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) = B / 2 := by
      dsimp only [B]; rw [hη1_eq]; ring
    have hnn : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 := by positivity
    linarith [le_max_left B 0]
  have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁ hM_nn hk
    (by positivity : 0 ≤ max B 0 / 2)
  calc primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2
      ≤ (shiftedStepSum η k)⁻¹ * (max B 0 / 2) :=
        hmain.trans (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.2 hsum_pos.le))
    _ = (max B 0 / 2) / shiftedStepSum η k := (div_eq_inv_mul _ _).symm
    _ ≤ (24 * adaptiveMaxEst β₀ η₁ M k / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
          (max B 0 / 2) := hdiv
    _ = (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * max B 0 := by
        rw [acApdhgMaxEst_def]; ring

/-- Un-guarded corollary of `acApdhg_adaptive_gap_bound` when the bracketed numerator is
nonnegative. -/
theorem acApdhg_adaptive_gap_bound_of_nonneg {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y)
    (hB_nn :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      let η := adaptiveEta μ_d β₀ α η₁ M
      0 ≤ (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
        η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let τ := adaptiveTau μ_d β₀ α η₁ M
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z -
        (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - z.2‖ ^ 2 ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / β₀ +
          η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
            5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) := by
  simpa only [max_eq_left hB_nn] using
    acApdhg_adaptive_gap_bound hSmooth hg hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hk hz

/-- Bounded-domain primal-dual gap rate for AC-APDHG: when `∀ u ∈ X, ‖u - x 0‖ ^ 2 ≤ D_X ^ 2`
and `∀ v ∈ Y, ‖v - yTilde₀‖ ^ 2 ≤ D_Y ^ 2`,
`Q(\widehat z_k, z) ≤ (12 \widehat L_k / (6k + \alpha k (k - 3))) (1/\beta_0 + 5/8) D_X^2 +
(\mu_d / 2) D_Y^2`. -/
theorem acApdhg_bounded_primal_dual_gap {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ D_X D_Y : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    (hDX : ∀ u ∈ X, ‖u - x 0‖ ^ 2 ≤ D_X ^ 2)
    (hDY : ∀ v ∈ Y, ‖v - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        (1 / β₀ + 5 / 8) * D_X ^ 2 + (μ_d / 2) * D_Y ^ 2 := by
  intro M η
  obtain ⟨hβ1, _, hM_nn, hStep⟩ := acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hmain := acApdhg_main_gap_bound hSmooth hg hTraj hStep hk hz
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hpos.1 (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hcap2 : 4 * M 1 * η 2 ≤ 1 :=
    (adaptive_satisfies_step_conditions hμ hβ_le hα0 hα1 hη₁ hM_nn).2.2.1
  have h5_16 : (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
      5 * η 2 * localSmoothEst f gradf xTilde 1 / 4) * ‖x 1 - x 0‖ ^ 2 ≤
      (5 / 16) * D_X ^ 2 := by
    have hM1_eq : 5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 = (5 / 4) * (M 1 * η 2) := by
      dsimp only [M]; rw [acApdhgCombinedEst_def, Nat.sub_self]; ring
    rw [hM1_eq]
    have hx1_le : ‖x 1 - x 0‖ ^ 2 ≤ D_X ^ 2 := hDX (x 1) (hTraj.x_mem 1)
    have hnn_coef : 0 ≤ (5 / 4) * (M 1 * η 2) :=
      mul_nonneg (by norm_num) (mul_nonneg (hM_nn 1) (hpos.1 2 (by omega)).le)
    calc (5 / 4) * (M 1 * η 2) * ‖x 1 - x 0‖ ^ 2
        ≤ (5 / 4) * (M 1 * η 2) * D_X ^ 2 := mul_le_mul_of_nonneg_left hx1_le hnn_coef
      _ ≤ (5 / 16) * D_X ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D_X)
  have hz1_le : ‖x 0 - z.1‖ ^ 2 / (2 * β₀) ≤ (1 / (2 * β₀)) * D_X ^ 2 := by
    rw [norm_sub_rev (x 0) z.1, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (hDX z.1 hz.1) (by positivity)
  have hnum_le : ‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
      ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) ≤
      (1 / (2 * β₀) + 5 / 16) * D_X ^ 2 := by
    have hdrop1 : 0 ≤ (η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 :=
      mul_nonneg (div_nonneg (hpos.1 2 (by omega)).le
        (mul_nonneg zero_le_two (hpos.1 1 le_rfl).le)) (sq_nonneg _)
    have hdrop2 : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 + ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) := by
      positivity
    linarith
  have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁ hM_nn hk
    (by positivity : 0 ≤ (1 / (2 * β₀) + 5 / 16) * D_X ^ 2)
  have hnn_dual : 0 ≤ (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 +
      (μ_d / 2) * ‖dualTildeIterate μ_d η (adaptiveTau μ_d β₀ α η₁ M) y k - z.2‖ ^ 2 := by
    positivity
  have hle_inv : (shiftedStepSum η k)⁻¹ * ((1 / (2 * β₀) + 5 / 16) * D_X ^ 2) ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * (1 / β₀ + 5 / 8) * D_X ^ 2 := by
    rw [← div_eq_inv_mul]
    refine hdiv.trans_eq ?_
    rw [acApdhgMaxEst_def]; ring
  have hy_le : (μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 ≤ (μ_d / 2) * D_Y ^ 2 := by
    rw [norm_sub_rev yTilde₀ z.2]
    exact mul_le_mul_of_nonneg_left (hDY z.2 hz.2) (by positivity)
  linarith [hmain.trans (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.2 hsum_pos.le))]

/-- Supremum form of `acApdhg_bounded_primal_dual_gap` over `X ×ˢ Y`. -/
theorem acApdhg_bounded_primal_dual_gap_sSup {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ D_X D_Y : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    (hDX : ∀ u ∈ X, ‖u - x 0‖ ^ 2 ≤ D_X ^ 2)
    (hDY : ∀ v ∈ Y, ‖v - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    sSup ((fun z ↦ primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z) ''
      (X ×ˢ Y)) ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        (1 / β₀ + 5 / 8) * D_X ^ 2 + (μ_d / 2) * D_Y ^ 2 := by
  refine csSup_le ((Set.Nonempty.prod ⟨x 0, hTraj.x_mem 0⟩ ⟨yTilde₀, hTraj.yTilde₀_mem⟩).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact acApdhg_bounded_primal_dual_gap hSmooth hg hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hDX hDY hk hz

/-- Explicit single-oracle iteration complexity for AC-APDHG on bounded `X × Y`: choosing
`μ_d = ε / D_Y ^ 2` ensures `Q(\widehat z_k, z) ≤ ε` for all `z ∈ X ×ˢ Y` (with
`\widehat z_k ∈ X ×ˢ Y`) once `k` exceeds the `O(√(L_f D_X^2 / ε) + ‖A‖ D_X D_Y / ε)` threshold. -/
theorem acApdhg_bounded_complexity {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {β₀ α η₁ D_X D_Y ε : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDX_nn : 0 ≤ D_X) (hDY_pos : 0 < D_Y) (hε : 0 < ε)
    (hDX : ∀ u ∈ X, ‖u - x 0‖ ^ 2 ≤ D_X ^ 2)
    (hDY : ∀ v ∈ Y, ‖v - yTilde₀‖ ^ 2 ≤ D_Y ^ 2)
    (hTraj :
      let μ_d := ε / D_Y ^ 2
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      Real.sqrt (24 * (1 / β₀ + 5 / 8) / α) *
        (Real.sqrt (D_X ^ 2 / (4 * (1 - β₀) * η₁ * ε)) +
          Real.sqrt (Lf * D_X ^ 2 / ε) + ‖A‖ * D_X * D_Y / ε) ≤ (k : ℝ)) :
    let μ_d := ε / D_Y ^ 2
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    ergodicIterate η x k ∈ X ∧ ergodicIterate η y k ∈ Y ∧
      ∀ z ∈ X ×ˢ Y, primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z ≤ ε := by
  intro μ_d M η
  have hμ : 0 < μ_d := div_pos hε (sq_pos_of_pos hDY_pos)
  obtain ⟨hβ1, hxTilde_mem, hM_nn, _⟩ :=
    acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hη_pos := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
  have hη_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ η (t + 1) :=
    fun t ht ↦ (hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk1 fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  refine ⟨ergodicIterate_mem hSmooth.convex hη_nn hsum_pos fun t _ ↦ hTraj.x_mem t,
    ergodicIterate_mem hg.1 hη_nn hsum_pos fun t _ ↦ hTraj.y_mem t, fun z hz ↦ ?_⟩
  have hgap := acApdhg_bounded_primal_dual_gap hSmooth hg hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj hDX hDY
    hk1 hz
  have h1β_pos : 0 < 1 - β₀ := by linarith
  have hLhat_le : acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k ≤
      1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε := by
    have hmax := acApdhgMaxEst_le hSmooth A hμ β₀ η₁ hxTilde_mem y k
    have hμ_eq : ‖A‖ ^ 2 / μ_d = ‖A‖ ^ 2 * D_Y ^ 2 / ε := by
      dsimp only [μ_d]; field_simp [hε.ne', hDY_pos.ne']
    rw [hμ_eq] at hmax
    have hnn1 : 0 ≤ 1 / (4 * (1 - β₀) * η₁) := by positivity
    have hnn2 : 0 ≤ Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε := by have := hSmooth.pos; positivity
    exact hmax.trans (max_le (by linarith) (by linarith))
  have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hden_ge := alpha_mul_sq_le_six_mul_add α hα1 k
  set Cβ := 24 * (1 / β₀ + 5 / 8) / α
  have hCβ_pos : 0 < Cβ := by dsimp only [Cβ]; positivity
  set s1 := Real.sqrt (D_X ^ 2 / (4 * (1 - β₀) * η₁ * ε))
  set s2 := Real.sqrt (Lf * D_X ^ 2 / ε)
  set s3 := ‖A‖ * D_X * D_Y / ε
  have hs_nn : 0 ≤ s1 ∧ 0 ≤ s2 ∧ 0 ≤ s3 := ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, by positivity⟩
  have hsum_sq : (1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) * D_X ^ 2 / ε ≤
      (s1 + s2 + s3) ^ 2 := by
    have h1_sq : s1 ^ 2 = D_X ^ 2 / (4 * (1 - β₀) * η₁ * ε) := Real.sq_sqrt (by positivity)
    have h2_sq : s2 ^ 2 = Lf * D_X ^ 2 / ε := Real.sq_sqrt (by have := hSmooth.pos; positivity)
    have h3_sq : s3 ^ 2 = (‖A‖ ^ 2 * D_Y ^ 2 / ε) * D_X ^ 2 / ε := by
      dsimp only [s3]; ring
    have hexp : (1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) * D_X ^ 2 / ε =
        s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
      rw [h1_sq, h2_sq, h3_sq]; field_simp [h1β_pos.ne', hη₁.ne', hε.ne']
    rw [hexp]; nlinarith [hs_nn.1, hs_nn.2.1, hs_nn.2.2]
  have hk_sq : Cβ * ((1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) * D_X ^ 2 / ε) ≤
      (k : ℝ) ^ 2 := by
    have h1 : Real.sqrt Cβ ^ 2 * (s1 + s2 + s3) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : 0 ≤ Real.sqrt Cβ * (s1 + s2 + s3) := by positivity [hs_nn.1, hs_nn.2.1, hs_nn.2.2]
      nlinarith [hk_rate]
    rw [Real.sq_sqrt hCβ_pos.le] at h1
    exact (mul_le_mul_of_nonneg_left hsum_sq hCβ_pos.le).trans h1
  have hfirst_term : (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      (1 / β₀ + 5 / 8) * D_X ^ 2 ≤ ε / 2 := by
    have hLhat_nn : 0 ≤ acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k := by
      rw [acApdhgMaxEst_def]; exact (adaptiveMaxEst_pos hβ1 hη₁ M k).le
    have hdiv_le : 12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) ≤
        12 * (1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) / (α * (k : ℝ) ^ 2) :=
      (div_le_div_of_nonneg_right (by linarith) hden_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hden_ge)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) (sq_nonneg D_X)).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < α * (k : ℝ) ^ 2)]
    have hmul_ε := mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ α * ε / 2)
    have hsimp : (α * ε / 2) *
        (Cβ * ((1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) * D_X ^ 2 / ε)) =
        12 * (1 / (4 * (1 - β₀) * η₁) + Lf + ‖A‖ ^ 2 * D_Y ^ 2 / ε) *
          (1 / β₀ + 5 / 8) * D_X ^ 2 := by
      dsimp only [Cβ]; field_simp [hα0.ne', hε.ne']; ring
    linarith
  have hsecond_term : (μ_d / 2) * D_Y ^ 2 = ε / 2 := by
    dsimp only [μ_d]; field_simp [hDY_pos.ne']
  linarith

/-- Perturbed primal-dual gap guarantee for AC-APDHG on potentially unbounded feasible sets
`X ×ˢ Y` under the first-step regularity condition
`5 * L_{A,1}^2 / (2 * μ_d) + 5 * L_{f,1} / 2 ≤ 1 / η₁`. -/
theorem acApdhg_unbounded_perturbed_gap_bound {X : Set E} {Y : Set F} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {g : F → ℝ} {A : E →L[ℝ] F} {yTilde₀ : F} {μ_d β₀ α η₁ : ℝ}
    {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (hg : ConvexOn ℝ Y g)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    (hInit : 5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
      5 * localSmoothEst f gradf xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk : 1 ≤ k) {z : E × F} (hz : z ∈ X ×ˢ Y) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let τ := adaptiveTau μ_d β₀ α η₁ M
    primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z +
        ⟪(β₀ * shiftedStepSum η k)⁻¹ • (x 0 - xBar (k + 1)), z.1⟫_ℝ +
        ⟪μ_d • (yTilde₀ - dualTildeIterate μ_d η τ y k), z.2⟫_ℝ ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
          (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) * ‖x 0‖ ^ 2 +
        (μ_d / 2) * ‖yTilde₀‖ ^ 2 := by
  intro M η τ
  obtain ⟨hβ1, _, hM_nn, hStep⟩ := acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hmain := acApdhg_main_gap_bound hSmooth hg hTraj hStep hk hz
  have hpos := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
  have hS_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hη1_val : η 1 = η₁ := adaptiveEta_one μ_d β₀ α η₁ M
  have hstep1_nonpos : (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
      5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤ 0 := by
    have hfac : 5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1) =
        (η 2 / 2) * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) := by rw [hη1_val]; ring
    rw [hfac]
    have hη2_nn : 0 ≤ η 2 / 2 := div_nonneg (hpos 2 (by omega)).le zero_le_two
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη2_nn (by linarith))
      (sq_nonneg _)
  have hx_diff : ‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2 =
      ‖x 0‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2 - 2 * ⟪x 0 - xBar (k + 1), z.1⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  set yTilde := dualTildeIterate μ_d η τ y k
  have hy_eq : -(μ_d / 2) * ‖yTilde₀ - z.2‖ ^ 2 + (μ_d / 2) * ‖yTilde - z.2‖ ^ 2 =
      -(μ_d / 2) * ‖yTilde₀‖ ^ 2 + (μ_d / 2) * ‖yTilde‖ ^ 2 + μ_d * ⟪yTilde₀ - yTilde, z.2⟫_ℝ := by
    have hy_diff : ‖yTilde₀ - z.2‖ ^ 2 - ‖yTilde - z.2‖ ^ 2 =
        ‖yTilde₀‖ ^ 2 - ‖yTilde‖ ^ 2 - 2 * ⟪yTilde₀ - yTilde, z.2⟫_ℝ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
    linarith [congrArg (fun u ↦ -(μ_d / 2) * u) hy_diff]
  have hraw : primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z +
      ⟪(β₀ * shiftedStepSum η k)⁻¹ • (x 0 - xBar (k + 1)), z.1⟫_ℝ +
      ⟪μ_d • (yTilde₀ - yTilde), z.2⟫_ℝ ≤
      (‖x 0‖ ^ 2 / (2 * β₀)) / shiftedStepSum η k + (μ_d / 2) * ‖yTilde₀‖ ^ 2 := by
    have hdrop1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hS_pos.le) hstep1_nonpos
    have halg : (shiftedStepSum η k)⁻¹ *
        (‖x 0 - z.1‖ ^ 2 / (2 * β₀) - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀)) =
        (‖x 0‖ ^ 2 / (2 * β₀)) / shiftedStepSum η k -
          (shiftedStepSum η k)⁻¹ * (‖xBar (k + 1)‖ ^ 2 / (2 * β₀)) -
          (β₀ * shiftedStepSum η k)⁻¹ * ⟪x 0 - xBar (k + 1), z.1⟫_ℝ := by
      have hsub : ‖x 0 - z.1‖ ^ 2 / (2 * β₀) - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀) =
          (‖x 0 - z.1‖ ^ 2 - ‖xBar (k + 1) - z.1‖ ^ 2) / (2 * β₀) := by ring
      rw [hsub, hx_diff]; field_simp [hβ0.ne', hS_pos.ne']
    have hmul_exp : (shiftedStepSum η k)⁻¹ *
        (‖x 0 - z.1‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀)) =
        (shiftedStepSum η k)⁻¹ *
            (‖x 0 - z.1‖ ^ 2 / (2 * β₀) - ‖xBar (k + 1) - z.1‖ ^ 2 / (2 * β₀)) +
          (shiftedStepSum η k)⁻¹ *
            ((5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
              5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
              ‖x 1 - x 0‖ ^ 2) -
          (shiftedStepSum η k)⁻¹ * (‖x (k + 1) - xBar k‖ ^ 2 / 4) := by ring
    rw [real_inner_smul_left, real_inner_smul_left]
    linarith [show 0 ≤ (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y k‖ ^ 2 by positivity,
      show 0 ≤ (μ_d / 2) * ‖yTilde‖ ^ 2 by positivity,
      show 0 ≤ (shiftedStepSum η k)⁻¹ * (‖xBar (k + 1)‖ ^ 2 / (2 * β₀)) by positivity,
      show 0 ≤ (shiftedStepSum η k)⁻¹ * (‖x (k + 1) - xBar k‖ ^ 2 / 4) by positivity]
  have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁ hM_nn hk
    (by positivity : 0 ≤ ‖x 0‖ ^ 2 / (2 * β₀))
  have hdiv' : (‖x 0‖ ^ 2 / (2 * β₀)) / shiftedStepSum η k ≤
      (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (β₀ * (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)))) * ‖x 0‖ ^ 2 := by
    refine hdiv.trans_eq ?_
    have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk
    rw [acApdhgMaxEst_def]; field_simp [hβ0.ne', hden_pos.ne']; ring
  linarith

end AcApdhgAdaptive

/-! ### 2. AC-APDHG for Linearly Constrained Smooth Problems -/

section LinearConstrainedAcApdhg

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- General step-condition optimality-gap and constraint-violation bounds for AC-APDHG on the
linearly constrained problem `\min_{x \in X} \{f(x) : A x = b\}`. -/
theorem acApdhg_linear_constrained_bounds {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F} {μ_d β₀ : ℝ}
    {β η τ τTilde : ℕ → ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hTraj : IsAcApdhgTraj X Set.univ gradf (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d β η τ τTilde
      x xBar xTilde y)
    (hStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y)
    {k : ℕ} (hk : 1 ≤ k) :
    let R := (shiftedStepSum η k)⁻¹ *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2)
    A (ergodicIterate η x k) - b = μ_d • dualTildeIterate μ_d η τ y k ∧
      f (ergodicIterate η x k) - f xStar ≤ R ∧
      ‖A (ergodicIterate η x k) - b‖ = μ_d * ‖dualTildeIterate μ_d η τ y k‖ ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
  intro R
  have hstep_copy := hStep
  rw [isAcApdhgStepCond_iff] at hstep_copy
  obtain ⟨hμ, hβ0, _, _, _, _, _, hη_pos, _⟩ := hstep_copy
  have hg_conv : ConvexOn ℝ Set.univ (fun u : F ↦ ⟪b, u⟫_ℝ) :=
    (innerSL ℝ b).toLinearMap.convexOn convex_univ
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hxHat_mem : ergodicIterate η x k ∈ X :=
    ergodicIterate_mem hSmooth.convex
      (fun t ht ↦ (hη_pos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le)
      hsum_pos (fun t _ ↦ hTraj.x_mem t)
  have hreg : ∀ u : F,
      (f (ergodicIterate η x k) - f xStar) + ⟪A (ergodicIterate η x k) - b, u⟫_ℝ -
        (μ_d / 2) * ‖u‖ ^ 2 + (μ_d / 2) * ‖ergodicIterate η y k‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y k - u‖ ^ 2 ≤ R := by
    intro u
    have hmain := acApdhg_main_gap_bound hSmooth hg_conv hTraj hStep hk
      (z := (xStar, u)) ⟨hSaddle.mem, mem_univ u⟩
    rw [primalDualGap_linearConstrained] at hmain
    dsimp only at hmain
    rw [hSaddle.eq_rhs, sub_self, inner_zero_left, add_zero, zero_sub, norm_neg, zero_sub,
      norm_neg] at hmain
    have hdrop : (shiftedStepSum η k)⁻¹ *
        (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 -
          ‖x (k + 1) - xBar k‖ ^ 2 / 4 - ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀)) ≤ R := by
      dsimp only [R]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hsum_pos.le)
      have hnn : 0 ≤ ‖x (k + 1) - xBar k‖ ^ 2 / 4 + ‖xBar (k + 1) - xStar‖ ^ 2 / (2 * β₀) := by
        positivity
      linarith
    linarith
  have hsad_lb : 0 ≤ (f (ergodicIterate η x k) - f xStar) +
      ⟪A (ergodicIterate η x k) - b, yStar⟫_ℝ := by linarith [hSaddle.lagrangian_le hxHat_mem]
  have hres := gap_and_violation_of_forall_reg_lagrangian_le hμ hreg hsad_lb
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Adaptive `1 / k^2` rate conversion from a general shifted-step-sum optimality-gap and
constraint-residual bound to both the sharper `- η 2 / η₁` and looser `- η 2 / (2 * η₁)`
forms. -/
theorem acApdhg_adaptive_rate_sharp_and_paper {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {xStar : E} {yStar : F}
    {μ_d β₀ α η₁ gapVal resNorm : ℝ} {x xTilde : ℕ → E} {y : ℕ → F}
    (hμ : 0 < μ_d) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) (hxTilde : ∀ s, xTilde s ∈ X) {k : ℕ} (hk : 1 ≤ k)
    (hgen :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      let η := adaptiveEta μ_d β₀ α η₁ M
      let R := (shiftedStepSum η k)⁻¹ *
        (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2)
      gapVal ≤ R ∧ resNorm ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0)) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k
    let R_sharp := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0
    let R_paper := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) 0
    gapVal ≤ R_sharp ∧ resNorm ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_sharp) ∧
      gapVal ≤ R_paper ∧ resNorm ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_paper) := by
  intro M η Lhat R_sharp R_paper
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le (by linarith)
  have hM_nn : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde y
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk fun t ht ↦ hpos.1 (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  set B_sharp := ‖x 0 - xStar‖ ^ 2 / β₀ +
    (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
      5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2
  have hη1_eq : η 1 = η₁ := adaptiveEta_one μ_d β₀ α η₁ M
  have hR_le_sharp : (shiftedStepSum η k)⁻¹ *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2) ≤
      R_sharp := by
    have hnum_le : ‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤
        max B_sharp 0 / 2 := by
      have heq : ‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 =
          B_sharp / 2 := by dsimp only [B_sharp]; rw [hη1_eq]; ring
      linarith [le_max_left B_sharp 0]
    have hdiv := div_shiftedStepSum_adaptiveEta_le hμ hβ1 hα0 hα1 hη₁ hM_nn hk
      (by positivity : 0 ≤ max B_sharp 0 / 2)
    calc (shiftedStepSum η k)⁻¹ * _
        ≤ (shiftedStepSum η k)⁻¹ * (max B_sharp 0 / 2) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.2 hsum_pos.le)
      _ = (max B_sharp 0 / 2) / shiftedStepSum η k := (div_eq_inv_mul _ _).symm
      _ ≤ (24 * adaptiveMaxEst β₀ η₁ M k / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
            (max B_sharp 0 / 2) := hdiv
      _ = R_sharp := by dsimp only [R_sharp, Lhat]; rw [acApdhgMaxEst_def]; ring
  have hsharp_le_paper : R_sharp ≤ R_paper := by
    dsimp only [R_sharp, R_paper]
    have hLhat_nn : 0 ≤ Lhat := by
      dsimp only [Lhat]; rw [acApdhgMaxEst_def]; exact (adaptiveMaxEst_pos hβ1 hη₁ M k).le
    have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk
    refine mul_le_mul_of_nonneg_left (max_le_max_right 0 ?_) (by positivity)
    have hη2_pos : 0 < η 2 := hpos.1 2 (by omega)
    have hsub : η 2 / (2 * η₁) ≤ η 2 / η₁ := by
      have : 0 < η 2 / (2 * η₁) := by positivity
      have heq : η 2 / η₁ = 2 * (η 2 / (2 * η₁)) := by ring
      linarith
    have hdiff : 5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁ ≤
        5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁) := by linarith
    linarith [mul_le_mul_of_nonneg_right hdiff (sq_nonneg ‖x 1 - x 0‖)]
  have hgap_sharp : gapVal ≤ R_sharp := hgen.1.trans hR_le_sharp
  have hR_sharp_nn : 0 ≤ R_sharp := by
    dsimp only [R_sharp, Lhat]
    rw [acApdhgMaxEst_def]
    have hLhat_pos := adaptiveMaxEst_pos hβ1 hη₁ M k
    have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk
    exact mul_nonneg (by positivity) (le_max_right _ _)
  have hmax_le : max (μ_d * ((shiftedStepSum η k)⁻¹ *
      (‖x 0 - xStar‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2))) 0 ≤ μ_d * R_sharp :=
    max_le (mul_le_mul_of_nonneg_left hR_le_sharp hμ.le) (mul_nonneg hμ.le hR_sharp_nn)
  have hvio_sharp : resNorm ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_sharp) :=
    hgen.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hmax_le) zero_le_two))
  exact ⟨hgap_sharp, hvio_sharp, hgap_sharp.trans hsharp_le_paper,
    hvio_sharp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsharp_le_paper hμ.le)) zero_le_two))⟩

/-- Conversion from the adaptive `1 / k^2` optimality-gap and constraint-residual rate to
explicit `(\epsilon_1, \epsilon_2)` accuracy under `μ_d = ε₂ / (4 * D_y)` and the first-step
regularity condition. -/
theorem acApdhg_complexity_of_adaptive_rate {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) (A : E →L[ℝ] F) {xStar : E} {yStar : F}
    {β₀ α η₁ D_x D_y ε₁ ε₂ gapVal resNorm : ℝ} {x xTilde : ℕ → E} {y : ℕ → F}
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDy_pos : 0 < D_y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) (hDy : ‖yStar‖ ≤ D_y) (hxTilde : ∀ s, xTilde s ∈ X)
    (hInit :
      let μ_d := ε₂ / (4 * D_y)
      5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * localSmoothEst f gradf xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      let μ_d := ε₂ / (4 * D_y)
      let Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf)
      Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2)) ≤ (k : ℝ))
    (hadapt :
      let μ_d := ε₂ / (4 * D_y)
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      let η := adaptiveEta μ_d β₀ α η₁ M
      let Lhat := acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k
      let R_sharp := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        max (‖x 0 - xStar‖ ^ 2 / β₀ +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0
      gapVal ≤ R_sharp ∧ resNorm ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_sharp)) :
    gapVal ≤ ε₁ ∧ resNorm ≤ ε₂ := by
  set μ_d := ε₂ / (4 * D_y)
  have hμ : 0 < μ_d := div_pos hε₂ (by positivity)
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have hβ1 : β₀ < 1 := lt_of_le_of_lt hβ_le (by linarith)
  let M := acApdhgCombinedEst f gradf A μ_d xTilde y
  let η := adaptiveEta μ_d β₀ α η₁ M
  have hM_nn : ∀ t, 0 ≤ M t := acApdhgCombinedEst_nonneg hSmooth A hμ hxTilde y
  have hpos := adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn
  set Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf)
  have h1β_pos : 0 < 1 - β₀ := by linarith
  have hLbound_pos : 0 < Lbound :=
    lt_of_lt_of_le (show 0 < 1 / (4 * (1 - β₀) * η₁) by positivity) (le_max_left _ _)
  have hLhat_le : acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k ≤ Lbound :=
    acApdhgMaxEst_le hSmooth A hμ β₀ η₁ hxTilde y k
  have hden_pos := six_mul_add_alpha_mul_pos hα0 hα1 hk1
  have hden_ge := alpha_mul_sq_le_six_mul_add α hα1 k
  have hbracket_le : max (‖x 0 - xStar‖ ^ 2 / β₀ +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0 ≤
      D_x ^ 2 / β₀ := by
    refine max_le ?_ (by positivity)
    have hη2_nn : 0 ≤ η 2 := (hpos.1 2 (by omega)).le
    have hinit_mul : (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2 ≤ 0 := by
      have hfac : 5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁ =
          η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
            5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη2_nn (by linarith [hInit])) (sq_nonneg _)
    have hDx_sq : ‖x 0 - xStar‖ ^ 2 ≤ D_x ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x 0 - xStar)]) hDx
    linarith [div_le_div_of_nonneg_right hDx_sq hβ0.le]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hR_le : (12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0 ≤
      12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2) := by
    have h1 : 12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k /
        (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) ≤ 12 * Lbound / (α * (k : ℝ) ^ 2) :=
      (div_le_div_of_nonneg_right (by linarith) hden_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    calc _ ≤ (12 * Lbound / (α * (k : ℝ) ^ 2)) * (D_x ^ 2 / β₀) :=
          mul_le_mul h1 hbracket_le (le_max_right _ _) (by positivity)
      _ = 12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2) := by ring
  have hk_ge1 : Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁)) ≤ (k : ℝ) := by
    linarith [hk_rate, Real.sqrt_nonneg (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2))]
  have hk_ge2 : Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2)) ≤ (k : ℝ) := by
    linarith [hk_rate, Real.sqrt_nonneg (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁))]
  have hopt_le : 12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2) ≤ ε₁ := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁) ≤ (k : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁))]
      nlinarith [Real.sqrt_nonneg (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁))]
    linarith [(div_le_iff₀ (by positivity : 0 < α * β₀ * ε₁)).1 hsq]
  have hvio_sq_le : μ_d * (12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2)) ≤ (ε₂ / 4) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < α * β₀ * (k : ℝ) ^ 2)]
    have hsq : 192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2) ≤ (k : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2))]
      nlinarith [Real.sqrt_nonneg (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2))]
    linarith [(div_le_iff₀ (by positivity : 0 < α * β₀ * ε₂ ^ 2)).1 hsq]
  have h1 : 2 * μ_d * ‖yStar‖ ≤ ε₂ / 2 := by
    calc 2 * μ_d * ‖yStar‖ ≤ 2 * μ_d * D_y := mul_le_mul_of_nonneg_left hDy (by positivity)
      _ = ε₂ / 2 := by dsimp only [μ_d]; field_simp [hDy_pos.ne']; ring
  have h2 : 2 * Real.sqrt (μ_d * (12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2))) ≤ ε₂ / 2 := by
    have hsqrt_le : Real.sqrt (μ_d * (12 * Lbound * D_x ^ 2 / (α * β₀ * (k : ℝ) ^ 2))) ≤
        ε₂ / 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε₂ / 4)]; exact Real.sqrt_le_sqrt hvio_sq_le
    linarith
  exact ⟨hadapt.1.trans (hR_le.trans hopt_le),
    (hadapt.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR_le hμ.le)) zero_le_two))).trans
      (by linarith)⟩

/-- Adaptive optimality-gap and constraint-violation bounds for AC-APDHG on linearly constrained
smooth problems, proving both the sharper `- η 2 / η₁` coefficient and the looser
`- η 2 / (2 * η₁)` coefficient guarded with `max (...) 0`. -/
theorem acApdhg_linear_constrained_adaptive_bounds {X : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    {μ_d β₀ α η₁ : ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Set.univ gradf (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    {k : ℕ} (hk : 1 ≤ k) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k
    let R_sharp := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / η₁) * ‖x 1 - x 0‖ ^ 2) 0
    let R_paper := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      max (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) 0
    f (ergodicIterate η x k) - f xStar ≤ R_sharp ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_sharp) ∧
      f (ergodicIterate η x k) - f xStar ≤ R_paper ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_paper) := by
  obtain ⟨_, hxTilde, _, hStep⟩ := acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hgen := acApdhg_linear_constrained_bounds hSmooth hSaddle hTraj hStep hk
  exact acApdhg_adaptive_rate_sharp_and_paper hSmooth A hμ hβ_le hα0 hα1 hη₁ hxTilde hk
    ⟨hgen.2.1, hgen.2.2.2⟩

/-- Unclamped Proposition 4.4 recovery for linearly constrained AC-APDHG when the literal
bracket numerator is nonnegative. -/
theorem acApdhg_linear_constrained_adaptive_bounds_of_nonneg {X : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    {μ_d β₀ α η₁ : ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hμ : 0 < μ_d) (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hTraj :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Set.univ gradf (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_nn :
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      let η := adaptiveEta μ_d β₀ α η₁ M
      0 ≤ ‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) :
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    let Lhat := acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y k
    let R_paper := (12 * Lhat / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
      (‖x 0 - xStar‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
          5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2)
    f (ergodicIterate η x k) - f xStar ≤ R_paper ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (μ_d * R_paper) := by
  intro M η Lhat R_paper
  have hb := acApdhg_linear_constrained_adaptive_bounds hSmooth hSaddle hμ hβ0 hβ_le hα0 hα1
    hη₁ hTraj hk
  dsimp only at hB_nn hb
  have h1 := hb.2.2.1; have h2 := hb.2.2.2
  rw [max_eq_left hB_nn] at h1 h2
  exact ⟨h1, h2⟩

/-- Explicit `(\epsilon_1, \epsilon_2)` iteration complexity for linearly constrained AC-APDHG
when `μ_d = ε₂ / (4 * D_y)` (`‖yStar‖ ≤ D_y`, `‖x 0 - xStar‖ ≤ D_x`) and the first-step
regularity condition `5 * L_{A,1}^2 / (2 * μ_d) + 5 * L_{f,1} / 2 ≤ 1 / η₁` holds. -/
theorem acApdhg_linear_constrained_complexity {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    {β₀ α η₁ D_x D_y ε₁ ε₂ : ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDy_pos : 0 < D_y) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) (hDy : ‖yStar‖ ≤ D_y)
    (hTraj :
      let μ_d := ε₂ / (4 * D_y)
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Set.univ gradf (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    (hInit :
      let μ_d := ε₂ / (4 * D_y)
      5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * localSmoothEst f gradf xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      let μ_d := ε₂ / (4 * D_y)
      let Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf)
      Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε₁)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * ε₂ ^ 2)) ≤ (k : ℝ)) :
    let μ_d := ε₂ / (4 * D_y)
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    ergodicIterate η x k ∈ X ∧
      f (ergodicIterate η x k) - f xStar ≤ ε₁ ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ ε₂ := by
  intro μ_d M η
  have hμ : 0 < μ_d := div_pos hε₂ (by positivity)
  obtain ⟨hβ1, hxTilde, hM_nn, _⟩ :=
    acApdhg_adaptive_setup hSmooth hμ hβ0 hβ_le hα0 hα1 hη₁ hTraj
  have hpos := (adaptive_pos_and_tau_bounds hμ hβ1 hα0 hα1 hη₁ hM_nn).1
  have hsum_pos : 0 < shiftedStepSum η k :=
    shiftedStepSum_pos hk1 fun t ht ↦ hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)
  have hadapt := acApdhg_linear_constrained_adaptive_bounds hSmooth hSaddle hμ hβ0 hβ_le hα0 hα1
    hη₁ hTraj hk1
  have hc := acApdhg_complexity_of_adaptive_rate hSmooth A hβ0 hβ_le hα0 hα1 hη₁ hDy_pos hε₁ hε₂
    hDx hDy hxTilde hInit hk1 hk_rate ⟨hadapt.1, hadapt.2.1⟩
  exact ⟨ergodicIterate_mem hSmooth.convex
    (fun t ht ↦ (hpos (t + 1) (by have := (Finset.mem_Icc.1 ht).1; omega)).le) hsum_pos
    (fun t _ ↦ hTraj.x_mem t), hc.1, hc.2⟩

/-- Balanced `(\epsilon, \epsilon / D_y)` specialization of
`acApdhg_linear_constrained_complexity`: choosing `μ_d = ε / (4 * D_y ^ 2)` achieves
`f(\widehat x_k) - f(x^*) ≤ ε` and `‖A \widehat x_k - b‖ ≤ ε / D_y` in
`O(√(L_f D_x^2 / ε) + ‖A‖ D_x D_y / ε)` iterations. -/
theorem acApdhg_linear_constrained_complexity_balanced {X : Set E} {Lf : ℝ} {f : E → ℝ}
    {gradf : E → E} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    {β₀ α η₁ D_x D_y ε : ℝ} {x xBar xTilde : ℕ → E} {y : ℕ → F}
    (hSmooth : IsSmoothConvexOn X Lf f gradf)
    (hSaddle : IsLinearConstrainedSaddlePoint X f A b xStar yStar)
    (hβ0 : 0 < β₀) (hβ_le : β₀ ≤ 1 - Real.sqrt 6 / 3)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁)
    (hDy_pos : 0 < D_y) (hε : 0 < ε)
    (hDx : ‖x 0 - xStar‖ ≤ D_x) (hDy : ‖yStar‖ ≤ D_y)
    (hTraj :
      let μ_d := ε / (4 * D_y ^ 2)
      let M := acApdhgCombinedEst f gradf A μ_d xTilde y
      IsAcApdhgTraj X Set.univ gradf (fun u ↦ ⟪b, u⟫_ℝ) A 0 μ_d (acApdhgBeta β₀)
        (adaptiveEta μ_d β₀ α η₁ M) (adaptiveTau μ_d β₀ α η₁ M)
        (adaptiveTauTilde μ_d β₀ α η₁ M) x xBar xTilde y)
    (hInit :
      let μ_d := ε / (4 * D_y ^ 2)
      5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
        5 * localSmoothEst f gradf xTilde 1 / 2 ≤ 1 / η₁)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_rate :
      6 * Real.sqrt (3 / (α * β₀)) *
        (Real.sqrt (D_x ^ 2 / (4 * (1 - β₀) * η₁ * ε)) +
          Real.sqrt (Lf * D_x ^ 2 / ε) + 2 * ‖A‖ * D_x * D_y / ε) ≤ (k : ℝ)) :
    let μ_d := ε / (4 * D_y ^ 2)
    let M := acApdhgCombinedEst f gradf A μ_d xTilde y
    let η := adaptiveEta μ_d β₀ α η₁ M
    ergodicIterate η x k ∈ X ∧
      f (ergodicIterate η x k) - f xStar ≤ ε ∧
      ‖A (ergodicIterate η x k) - b‖ ≤ ε / D_y := by
  have hμ_eq : ε / D_y / (4 * D_y) = ε / (4 * D_y ^ 2) := by
    rw [div_div, show D_y * (4 * D_y) = 4 * D_y ^ 2 by ring]
  have hDx_nn : 0 ≤ D_x := (norm_nonneg _).trans hDx
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)
  have h1β_pos : 0 < 1 - β₀ := by linarith
  have hrate :
      let μ_d := ε / D_y / (4 * D_y)
      let Lbound := max (1 / (4 * (1 - β₀) * η₁)) (‖A‖ ^ 2 / μ_d + Lf)
      Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2)) ≤ (k : ℝ) := by
    intro μ_d Lbound
    have hμ_val : μ_d = ε / (4 * D_y ^ 2) := hμ_eq
    have hLbound_nn : 0 ≤ Lbound :=
      le_trans (by positivity : 0 ≤ 1 / (4 * (1 - β₀) * η₁)) (le_max_left _ _)
    have h192 : 192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2) =
        4 * (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) := by
      rw [hμ_val]; field_simp [hDy_pos.ne', hε.ne', hα0.ne', hβ0.ne']; ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h12 : 12 * Lbound * D_x ^ 2 / (α * β₀ * ε) =
        4 * ((3 / (α * β₀)) * (Lbound * D_x ^ 2 / ε)) := by ring
    have hlhs : Real.sqrt (12 * Lbound * D_x ^ 2 / (α * β₀ * ε)) +
        Real.sqrt (192 * μ_d * Lbound * D_x ^ 2 / (α * β₀ * (ε / D_y) ^ 2)) =
        6 * Real.sqrt (3 / (α * β₀)) * Real.sqrt (Lbound * D_x ^ 2 / ε) := by
      rw [h192, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4, h12,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
        Real.sqrt_mul (by positivity : 0 ≤ 3 / (α * β₀))]
      ring
    have hLbound_le : Lbound ≤ 1 / (4 * (1 - β₀) * η₁) + Lf + 4 * ‖A‖ ^ 2 * D_y ^ 2 / ε := by
      dsimp only [Lbound]
      rw [hμ_val]
      have hA_eq : ‖A‖ ^ 2 / (ε / (4 * D_y ^ 2)) = 4 * ‖A‖ ^ 2 * D_y ^ 2 / ε := by
        field_simp [hDy_pos.ne', hε.ne']
      rw [hA_eq]
      have hnn1 : 0 ≤ 1 / (4 * (1 - β₀) * η₁) := by positivity
      have hnn2 : 0 ≤ Lf + 4 * ‖A‖ ^ 2 * D_y ^ 2 / ε := by have := hSmooth.pos; positivity
      exact max_le (by linarith) (by linarith)
    set s1 := Real.sqrt (D_x ^ 2 / (4 * (1 - β₀) * η₁ * ε))
    set s2 := Real.sqrt (Lf * D_x ^ 2 / ε)
    set s3 := 2 * ‖A‖ * D_x * D_y / ε
    have hs_nn : 0 ≤ s1 ∧ 0 ≤ s2 ∧ 0 ≤ s3 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, by positivity⟩
    have hL_sq : Lbound * D_x ^ 2 / ε ≤ (s1 + s2 + s3) ^ 2 := by
      have h1_sq : s1 ^ 2 = D_x ^ 2 / (4 * (1 - β₀) * η₁ * ε) := Real.sq_sqrt (by positivity)
      have h2_sq : s2 ^ 2 = Lf * D_x ^ 2 / ε := Real.sq_sqrt (by have := hSmooth.pos; positivity)
      have h3_sq : s3 ^ 2 = (4 * ‖A‖ ^ 2 * D_y ^ 2 / ε) * D_x ^ 2 / ε := by
        dsimp only [s3]; ring
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLbound_le (sq_nonneg D_x)) hε.le
      have hexp : (1 / (4 * (1 - β₀) * η₁) + Lf + 4 * ‖A‖ ^ 2 * D_y ^ 2 / ε) * D_x ^ 2 / ε =
          s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
        rw [h1_sq, h2_sq, h3_sq]; field_simp [h1β_pos.ne', hη₁.ne', hε.ne']
      rw [hexp] at hmul
      nlinarith [hs_nn.1, hs_nn.2.1, hs_nn.2.2]
    have hsqrt_le : Real.sqrt (Lbound * D_x ^ 2 / ε) ≤ s1 + s2 + s3 :=
      Real.sqrt_le_iff.2 ⟨by linarith [hs_nn.1, hs_nn.2.1, hs_nn.2.2], hL_sq⟩
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans hk_rate
  have hres := acApdhg_linear_constrained_complexity hSmooth hSaddle hβ0 hβ_le hα0 hα1 hη₁
    hDy_pos hε (div_pos hε hDy_pos) hDx hDy (by simpa only [hμ_eq] using hTraj)
    (by simpa only [hμ_eq] using hInit) hk1 hrate
  simpa only [hμ_eq] using hres

end LinearConstrainedAcApdhg

end Papers.arxiv_2410_01979
