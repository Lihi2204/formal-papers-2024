module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.AppendixTheorems
public import Papers.arxiv_2403_00140.SampleMoments

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Consistency of the Optimal-Transport Minimum-Distance Estimator

This module formalizes consistency in probability of optimal-transport minimum-distance estimators
on compact parameter sets via an unconditional $1/2$-Hölder modulus on
`otLoss` and Newey–McFadden uniform convergence (Lemma 2.9 and Theorem 2.1) for Polina Arsenteva,
Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear regression between
variables that are never jointly observed: application in in vivo experiments"*,
`arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.abs_sqrt_sub_sqrt_le`,
  `Papers.arxiv_2403_00140.otHolderModulus`,
  `Papers.arxiv_2403_00140.continuous_otHolderModulus`,
  `Papers.arxiv_2403_00140.abs_otLoss_sub_otLoss_le`: unconditional $1/2$-Hölder bound on
  `otLoss` over norm-bounded subsets of $\mathbb{R}^{d+2}$.
- `Papers.arxiv_2403_00140.ae_tendsto_otEmpiricalLoss_ptwise`,
  `Papers.arxiv_2403_00140.tendsto_prob_otEmpiricalLoss_ptwise`,
  `Papers.arxiv_2403_00140.tendsto_prob_sSup_otEmpiricalLoss`,
  `Papers.arxiv_2403_00140.exists_isOtEstimator`,
  `Papers.arxiv_2403_00140.lem_ot_consist`: pointwise and uniform convergence in probability,
  minimizer existence, and estimator consistency.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{lem:ot_consist}` (`Vivo_LR_11-24.tex:243-248, 575-632`): `abs_sqrt_sub_sqrt_le`,
  `otHolderModulus`, `abs_otLoss_sub_otLoss_le`, `tendsto_prob_otEmpiricalLoss_ptwise`,
  `tendsto_prob_sSup_otEmpiricalLoss`, `exists_isOtEstimator`, `lem_ot_consist`.

## Formalization Notes

In `\label{lem:ot_consist}` (`Vivo_LR_11-24.tex:244-248, 614-618`), the source requires
$0 \notin \Theta$ and differentiates $\sqrt{\cdot}$ on $(0, \infty)$ to derive a Lipschitz bound
on $\varphi_n$. Using $|\sqrt{a} - \sqrt{b}| \le \sqrt{|a - b|}$, `lem_ot_consist` holds over any
compact $\Theta \subseteq \{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$ containing
$(\boldsymbol{\beta}, \sigma_\epsilon^2)$, without $0 \notin \Theta$ or $\sigma_\epsilon^2 > 0$.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section HolderAndConsistency

/-- Unconditional $1/2$-Hölder bound for `Real.sqrt`: for all `a b : ℝ`,
`|√a - √b| ≤ √|a - b|`. -/
theorem abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| :=
  Real.abs_sqrt_sub_sqrt_le a b

private lemma norm_paramBeta_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖paramBeta θ‖ ≤ ‖θ‖ := by
  have hsq : ‖paramBeta θ‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [paramBeta_apply]]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma norm_slopeVec_le {d : ℕ} (γ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖slopeVec γ‖ ≤ ‖γ‖ := by
  have hsq : ‖slopeVec γ‖ ^ 2 ≤ ‖γ‖ ^ 2 := by
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [slopeVec_apply]]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma norm_slopeVec_paramBeta_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖slopeVec (paramBeta θ)‖ ≤ ‖θ‖ :=
  (norm_slopeVec_le (paramBeta θ)).trans (norm_paramBeta_le θ)

private lemma paramBeta_sub {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramBeta (θ₁ - θ₂) = paramBeta θ₁ - paramBeta θ₂ := by
  ext i; simp [paramBeta_apply]

private lemma slopeVec_sub {d : ℕ} (γ₁ γ₂ : EuclideanSpace ℝ (Fin (d + 1))) :
    slopeVec (γ₁ - γ₂) = slopeVec γ₁ - slopeVec γ₂ := by
  ext j; simp [slopeVec_apply]

private lemma paramSigmaSq_sub {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramSigmaSq (θ₁ - θ₂) = paramSigmaSq θ₁ - paramSigmaSq θ₂ := by
  simp [paramSigmaSq_apply]

private lemma abs_paramBeta_zero_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    |(paramBeta θ) 0| ≤ ‖θ‖ :=
  ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 0)).trans (norm_paramBeta_le θ)

private lemma abs_paramSigmaSq_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    |paramSigmaSq θ| ≤ ‖θ‖ := by
  rw [paramSigmaSq_apply, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le θ (Fin.last (d + 1))

private lemma quadFormSymm_eq_sum' {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadFormSymm A v = ∑ r : Fin d, ∑ c : Fin d, v r * v c * A r c := by
  rw [quadFormSymm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma abs_quadFormSymm_le_entrySum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    |quadFormSymm A v| ≤ (∑ r : Fin d, ∑ c : Fin d, |A r c|) * ‖v‖ ^ 2 := by
  rw [quadFormSymm_eq_sum', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  have hr : |v r| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v r)
  have hc : |v c| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v c)
  rw [abs_mul, abs_mul]
  calc |v r| * |v c| * |A r c|
      ≤ ‖v‖ * ‖v‖ * |A r c| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hr hc (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = |A r c| * ‖v‖ ^ 2 := by ring

private lemma abs_quadFormSymm_sub_le_entrySum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    |quadFormSymm A v₁ - quadFormSymm A v₂| ≤
      (∑ r : Fin d, ∑ c : Fin d, |A r c|) * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
  rw [quadFormSymm_eq_sum', quadFormSymm_eq_sum', ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  have h1r : |v₁ r| ≤ ‖v₁‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v₁ r)
  have h2c : |v₂ c| ≤ ‖v₂‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v₂ c)
  have hdr : |v₁ r - v₂ r| ≤ ‖v₁ - v₂‖ :=
    (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) r)
  have hdc : |v₁ c - v₂ c| ≤ ‖v₁ - v₂‖ :=
    (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) c)
  rw [show v₁ r * v₁ c * A r c - v₂ r * v₂ c * A r c =
    (v₁ r * (v₁ c - v₂ c) + (v₁ r - v₂ r) * v₂ c) * A r c by ring, abs_mul]
  calc |v₁ r * (v₁ c - v₂ c) + (v₁ r - v₂ r) * v₂ c| * |A r c|
      ≤ (|v₁ r| * |v₁ c - v₂ c| + |v₁ r - v₂ r| * |v₂ c|) * |A r c| :=
        mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
          (abs_nonneg _)
    _ ≤ (‖v₁‖ * ‖v₁ - v₂‖ + ‖v₁ - v₂‖ * ‖v₂‖) * |A r c| :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul h1r hdc (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hdr h2c (abs_nonneg _) (norm_nonneg _))) (abs_nonneg _)
    _ = |A r c| * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by ring

/-- Explicit $1/2$-Hölder modulus for `otLoss` on a norm-`R` ball in $\mathbb{R}^{d+2}$. -/
noncomputable def otHolderModulus {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) : ℝ :=
  ∑ k : Fin K, |π k| *
    (2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) +
      2 * (|σY k| + √((∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R ^ 2 + R)) *
        √(2 * (∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R + 1))

/-- Defining formula for `otHolderModulus`. -/
lemma otHolderModulus_def {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) :
    otHolderModulus π μX μY σY ΓX R = ∑ k : Fin K, |π k| *
      (2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) +
        2 * (|σY k| + √((∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R ^ 2 + R)) *
          √(2 * (∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R + 1)) := by rfl

/-- Evaluation lemma for `otHolderModulus`. -/
@[simp]
lemma otHolderModulus_apply {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) :
    otHolderModulus π μX μY σY ΓX R = ∑ k : Fin K, |π k| *
      (2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) +
        2 * (|σY k| + √((∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R ^ 2 + R)) *
          √(2 * (∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R + 1)) := by rfl

/-- Continuity of `otHolderModulus` in the moments `(μX, μY, σY, ΓX)`. -/
theorem continuous_otHolderModulus {d K : ℕ} (π : Fin K → ℝ) (R : ℝ) :
    Continuous (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      otHolderModulus π p.1 p.2.1 p.2.2.1 p.2.2.2 R) := by
  simp_rw [otHolderModulus_def]
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  have hμX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ ‖p.1 k‖ :=
    continuous_norm.comp ((continuous_apply k).comp continuous_fst)
  have hμY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ |p.2.1 k| :=
    continuous_abs.comp ((continuous_apply k).comp (continuous_fst.comp continuous_snd))
  have hσY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ |p.2.2.1 k| :=
    continuous_abs.comp
      ((continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hΓX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      ∑ r : Fin d, ∑ c : Fin d, |p.2.2.2 k r c| :=
    continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum Finset.univ fun c _ ↦
      continuous_abs.comp ((continuous_apply c).comp ((continuous_apply r).comp
        ((continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  exact ((((continuous_const.add hμX).const_mul 2).mul
      (hμY.add ((continuous_const.add hμX).mul continuous_const))).mul continuous_const).add
    (((hσY.add ((hΓX.mul continuous_const).add continuous_const).sqrt).const_mul 2).mul
      (((hΓX.const_mul 2).mul continuous_const).add continuous_const).sqrt)

/-- Deterministic $1/2$-Hölder bound on `otLoss` over any norm-bounded set `Θ`, requiring no
positivity or nonsingularity assumption on `σ²` or `ΓX`. -/
theorem abs_otLoss_sub_otLoss_le {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} {R : ℝ}
    (hR : ∀ θ ∈ Θ, ‖θ‖ ≤ R) {θ₁ θ₂ : EuclideanSpace ℝ (Fin (d + 2))} (hθ₁ : θ₁ ∈ Θ)
    (hθ₂ : θ₂ ∈ Θ) :
    |otLoss π μX μY σY ΓX θ₁ - otLoss π μX μY σY ΓX θ₂| ≤
      otHolderModulus π μX μY σY ΓX R * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
  have hR₁ : ‖θ₁‖ ≤ R := hR θ₁ hθ₁
  have hR₂ : ‖θ₂‖ ≤ R := hR θ₂ hθ₂
  have hR_nn : 0 ≤ R := (norm_nonneg θ₁).trans hR₁
  have hdiff_le : ‖θ₁ - θ₂‖ ≤ 2 * R := (norm_sub_le θ₁ θ₂).trans (by linarith)
  have hnorm_rpow : ‖θ₁ - θ₂‖ ≤ √(2 * R) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
    calc ‖θ₁ - θ₂‖ = √‖θ₁ - θ₂‖ * √‖θ₁ - θ₂‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ √(2 * R) * √‖θ₁ - θ₂‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff_le) (Real.sqrt_nonneg _)
      _ = √(2 * R) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow ‖θ₁ - θ₂‖, one_div]
  let a : Fin K → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun k θ ↦
    μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ
  let q : Fin K → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun k θ ↦
    quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ
  let b : Fin K → EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun k θ ↦ σY k - √(q k θ)
  let G (k : Fin K) : ℝ := ∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|
  have hG_nn (k : Fin K) : 0 ≤ G k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha_le (θ : EuclideanSpace ℝ (Fin (d + 2))) (hθ : ‖θ‖ ≤ R) (k : Fin K) :
      |a k θ| ≤ |μY k| + (1 + ‖μX k‖) * R := by
    have h1 : |(paramBeta θ) 0| ≤ R := (abs_paramBeta_zero_le θ).trans hθ
    have h2 : |⟪slopeVec (paramBeta θ), μX k⟫_ℝ| ≤ ‖μX k‖ * R :=
      (abs_real_inner_le_norm _ _).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((norm_slopeVec_paramBeta_le θ).trans hθ) (norm_nonneg _)
    dsimp only [a]
    calc |μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ|
        ≤ |μY k - (paramBeta θ) 0| + |⟪slopeVec (paramBeta θ), μX k⟫_ℝ| := abs_sub _ _
      _ ≤ (|μY k| + |(paramBeta θ) 0|) + |⟪slopeVec (paramBeta θ), μX k⟫_ℝ| := by
          linarith [abs_sub (μY k) ((paramBeta θ) 0)]
      _ ≤ (|μY k| + R) + ‖μX k‖ * R := by linarith
      _ = |μY k| + (1 + ‖μX k‖) * R := by ring
  have ha_diff (k : Fin K) : |a k θ₁ - a k θ₂| ≤ (1 + ‖μX k‖) * ‖θ₁ - θ₂‖ := by
    have heq : a k θ₁ - a k θ₂ =
        -(paramBeta (θ₁ - θ₂)) 0 - ⟪slopeVec (paramBeta (θ₁ - θ₂)), μX k⟫_ℝ := by
      dsimp only [a]; rw [paramBeta_sub, slopeVec_sub, PiLp.sub_apply, inner_sub_left]; ring
    have h1 : |-(paramBeta (θ₁ - θ₂)) 0| ≤ ‖θ₁ - θ₂‖ :=
      (abs_neg _).trans_le (abs_paramBeta_zero_le (θ₁ - θ₂))
    have h2 : |⟪slopeVec (paramBeta (θ₁ - θ₂)), μX k⟫_ℝ| ≤ ‖μX k‖ * ‖θ₁ - θ₂‖ :=
      (abs_real_inner_le_norm _ _).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_slopeVec_paramBeta_le _) (norm_nonneg _)
    rw [heq]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have ha_sq (k : Fin K) : |a k θ₁ ^ 2 - a k θ₂ ^ 2| ≤
      2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
    have hsum_le : |a k θ₁ + a k θ₂| ≤ 2 * (|μY k| + (1 + ‖μX k‖) * R) :=
      (abs_add_le _ _).trans (by linarith [ha_le θ₁ hR₁ k, ha_le θ₂ hR₂ k])
    rw [sq_sub_sq, abs_mul, mul_comm]
    calc |a k θ₁ - a k θ₂| * |a k θ₁ + a k θ₂|
        ≤ ((1 + ‖μX k‖) * ‖θ₁ - θ₂‖) * (2 * (|μY k| + (1 + ‖μX k‖) * R)) :=
          mul_le_mul (ha_diff k) hsum_le (abs_nonneg _) (by positivity)
      _ = 2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * ‖θ₁ - θ₂‖ := by ring
      _ ≤ 2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) *
            (√(2 * R) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_rpow (by positivity)
      _ = 2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) *
            ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by ring
  have hq_le (θ : EuclideanSpace ℝ (Fin (d + 2))) (hθ : ‖θ‖ ≤ R) (k : Fin K) :
      q k θ ≤ G k * R ^ 2 + R := by
    have hq1 : |quadFormSymm (ΓX k) (slopeVec (paramBeta θ))| ≤ G k * R ^ 2 :=
      (abs_quadFormSymm_le_entrySum _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_slopeVec_paramBeta_le θ).trans hθ) 2) (hG_nn k))
    dsimp only [q]; linarith [le_abs_self (quadFormSymm (ΓX k) (slopeVec (paramBeta θ))),
      le_abs_self (paramSigmaSq θ), (abs_paramSigmaSq_le θ).trans hθ]
  have hq_diff (k : Fin K) : |q k θ₁ - q k θ₂| ≤ (2 * G k * R + 1) * ‖θ₁ - θ₂‖ := by
    have heq : q k θ₁ - q k θ₂ = (quadFormSymm (ΓX k) (slopeVec (paramBeta θ₁)) -
        quadFormSymm (ΓX k) (slopeVec (paramBeta θ₂))) + paramSigmaSq (θ₁ - θ₂) := by
      dsimp only [q]; rw [paramSigmaSq_sub]; ring
    have hnorm_diff : ‖slopeVec (paramBeta θ₁) - slopeVec (paramBeta θ₂)‖ ≤ ‖θ₁ - θ₂‖ := by
      rw [← slopeVec_sub, ← paramBeta_sub]; exact norm_slopeVec_paramBeta_le (θ₁ - θ₂)
    have hnorm_sum : ‖slopeVec (paramBeta θ₁)‖ + ‖slopeVec (paramBeta θ₂)‖ ≤ 2 * R := by
      linarith [(norm_slopeVec_paramBeta_le θ₁).trans hR₁,
        (norm_slopeVec_paramBeta_le θ₂).trans hR₂]
    have h1 : |quadFormSymm (ΓX k) (slopeVec (paramBeta θ₁)) -
        quadFormSymm (ΓX k) (slopeVec (paramBeta θ₂))| ≤ 2 * G k * R * ‖θ₁ - θ₂‖ := by
      calc |quadFormSymm (ΓX k) (slopeVec (paramBeta θ₁)) -
              quadFormSymm (ΓX k) (slopeVec (paramBeta θ₂))|
          ≤ G k * (‖slopeVec (paramBeta θ₁)‖ + ‖slopeVec (paramBeta θ₂)‖) *
              ‖slopeVec (paramBeta θ₁) - slopeVec (paramBeta θ₂)‖ :=
            abs_quadFormSymm_sub_le_entrySum (ΓX k) _ _
        _ ≤ G k * (2 * R) * ‖θ₁ - θ₂‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm_sum (hG_nn k)) hnorm_diff
              (norm_nonneg _) (by positivity)
        _ = 2 * G k * R * ‖θ₁ - θ₂‖ := by ring
    rw [heq]; linarith [abs_add_le (quadFormSymm (ΓX k) (slopeVec (paramBeta θ₁)) -
      quadFormSymm (ΓX k) (slopeVec (paramBeta θ₂))) (paramSigmaSq (θ₁ - θ₂)),
      abs_paramSigmaSq_le (θ₁ - θ₂)]
  have hb_sq (k : Fin K) : |b k θ₁ ^ 2 - b k θ₂ ^ 2| ≤
      2 * (|σY k| + √(G k * R ^ 2 + R)) * √(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
    have hb_le (θ : EuclideanSpace ℝ (Fin (d + 2))) (hθ : ‖θ‖ ≤ R) :
        |b k θ| ≤ |σY k| + √(G k * R ^ 2 + R) := by
      dsimp only [b]; linarith [abs_sub (σY k) √(q k θ),
        abs_of_nonneg (Real.sqrt_nonneg (q k θ)), Real.sqrt_le_sqrt (hq_le θ hθ k)]
    have hb_sum : |b k θ₁ + b k θ₂| ≤ 2 * (|σY k| + √(G k * R ^ 2 + R)) :=
      (abs_add_le _ _).trans (by linarith [hb_le θ₁ hR₁, hb_le θ₂ hR₂])
    have hb_diff : |b k θ₁ - b k θ₂| ≤ √(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
      rw [show b k θ₁ - b k θ₂ = √(q k θ₂) - √(q k θ₁) by dsimp only [b]; ring]
      calc |√(q k θ₂) - √(q k θ₁)| ≤ √|q k θ₂ - q k θ₁| := abs_sqrt_sub_sqrt_le _ _
        _ = √|q k θ₁ - q k θ₂| := by rw [abs_sub_comm]
        _ ≤ √((2 * G k * R + 1) * ‖θ₁ - θ₂‖) := Real.sqrt_le_sqrt (hq_diff k)
        _ = √(2 * G k * R + 1) * √‖θ₁ - θ₂‖ := Real.sqrt_mul (by positivity) _
        _ = √(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow ‖θ₁ - θ₂‖, one_div]
    rw [sq_sub_sq, abs_mul, mul_comm]
    calc |b k θ₁ - b k θ₂| * |b k θ₁ + b k θ₂|
        ≤ (√(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ)) *
            (2 * (|σY k| + √(G k * R ^ 2 + R))) :=
          mul_le_mul hb_diff hb_sum (abs_nonneg _) (by positivity)
      _ = 2 * (|σY k| + √(G k * R ^ 2 + R)) * √(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
          ring
  rw [otLoss_apply, otLoss_apply, ← Finset.sum_sub_distrib, otHolderModulus_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [show π k * (a k θ₁ ^ 2 + b k θ₁ ^ 2) - π k * (a k θ₂ ^ 2 + b k θ₂ ^ 2) =
    π k * ((a k θ₁ ^ 2 - a k θ₂ ^ 2) + (b k θ₁ ^ 2 - b k θ₂ ^ 2)) by ring, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [add_mul]
  calc |a k θ₁ ^ 2 - a k θ₂ ^ 2| + |b k θ₁ ^ 2 - b k θ₂ ^ 2|
      ≤ 2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) +
          2 * (|σY k| + √(G k * R ^ 2 + R)) * √(2 * G k * R + 1) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) :=
        add_le_add (ha_sq k) (hb_sq k)
    _ = (2 * (1 + ‖μX k‖) * (|μY k| + (1 + ‖μX k‖) * R) * √(2 * R)) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) +
          (2 * (|σY k| + √((∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R ^ 2 + R)) *
            √(2 * (∑ r : Fin d, ∑ c : Fin d, |ΓX k r c|) * R + 1)) * ‖θ₁ - θ₂‖ ^ (1 / 2 : ℝ) := by
        simp only [G, mul_assoc]

private theorem continuous_otLoss_moments {d K : ℕ} (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Continuous (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      otLoss π p.1 p.2.1 p.2.2.1 p.2.2.2 θ) := by
  simp_rw [otLoss_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  have hμX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.1 k :=
    (continuous_apply k).comp continuous_fst
  have hμY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.2.1 k :=
    (continuous_apply k).comp (continuous_fst.comp continuous_snd)
  have hσY : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ p.2.2.1 k :=
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hΓX : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → ℝ) × (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦
      quadFormSymm (p.2.2.2 k) (slopeVec (paramBeta θ)) := by
    simp_rw [quadFormSymm_eq_sum']
    refine continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul ((continuous_apply c).comp ((continuous_apply r).comp
        ((continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  exact (((hμY.sub continuous_const).sub (continuous_const.inner hμX)).pow 2).add
    ((hσY.sub (hΓX.add continuous_const).sqrt).pow 2)

/-- Pointwise almost-sure convergence of `otEmpiricalLoss` to `otLoss` as `minSampleSize → ∞`. -/
theorem ae_tendsto_otEmpiricalLoss_ptwise {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (π : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ otEmpiricalLoss π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) θ)
      atTop (𝓝 (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G) θ)) := by
  have hX_int : Integrable X P := hX.integrable one_le_two
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX_int hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX_int hsamp hmin,
    ae_tendsto_sampleGroupStdY h hX hsamp hmin,
    ae_tendsto_sampleGroupCovX h hX hsamp hmin] with ω hμX hμY hσY hΓX
  have hprod : Tendsto (fun m ↦ (sampleGroupMeanX (prefixX Xs (nx m) ω),
      sampleGroupMeanY (prefixY Ys (ny m) ω), sampleGroupStdY (prefixY Ys (ny m) ω),
      sampleGroupCovX (prefixX Xs (nx m) ω))) atTop
      (𝓝 (condMeanX P X G, condMeanY P Y G, condStdY P Y G, condCovX P X G)) := by
    rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hμX.prodMk (hμY.prodMk (hσY.prodMk hΓX))
  have hcomp := (continuous_otLoss_moments π θ).continuousAt.tendsto.comp hprod
  rw [Function.comp_def] at hcomp
  simpa only [otEmpiricalLoss_apply] using hcomp

/-- Pointwise convergence in probability of `otEmpiricalLoss` to `otLoss` as
`minSampleSize → ∞`. -/
theorem tendsto_prob_otEmpiricalLoss_ptwise {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (π : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m ↦ Ps.real {ω | η ≤ |otEmpiricalLoss π (prefixX Xs (nx m) ω)
        (prefixY Ys (ny m) ω) θ -
      otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ|})
      atTop (𝓝 0) := by
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have htm : TendstoInMeasure Ps
      (fun m ω ↦ otEmpiricalLoss π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) θ)
      atTop (fun _ ↦ otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G) θ) :=
    tendstoInMeasure_of_tendsto_ae
      (fun m ↦
        (measurable_otEmpiricalLoss_prefix hs.1 hs.2.1 π (nx m) (ny m) θ).aestronglyMeasurable)
      (ae_tendsto_otEmpiricalLoss_ptwise h hX hsamp hmin π θ)
  have ht0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (htm (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη))
  refine ht0.congr' (Eventually.of_forall fun m ↦ ?_)
  simp only [Measure.real, edist_dist, Real.dist_eq, Function.comp_apply]
  congr 2; ext ω; exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

private lemma measurable_otHolderModulus_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_m : ∀ k i, Measurable (Xs k i)) (hY_m : ∀ k i, Measurable (Ys k i))
    (π : Fin K → ℝ) (nx ny : Fin K → ℕ) (R : ℝ) :
    Measurable fun ω ↦ otHolderModulus π (sampleGroupMeanX (prefixX Xs nx ω))
      (sampleGroupMeanY (prefixY Ys ny ω)) (sampleGroupStdY (prefixY Ys ny ω))
      (sampleGroupCovX (prefixX Xs nx ω)) R := by
  simp_rw [otHolderModulus_def]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.const_mul ?_ _
  have hmX : Measurable fun ω ↦ ‖sampleGroupMeanX (prefixX Xs nx ω) k‖ :=
    continuous_norm.measurable.comp ((measurable_pi_apply k).comp
      (measurable_sampleGroupMeanX_prefix hX_m nx))
  have hmY : Measurable fun ω ↦ |sampleGroupMeanY (prefixY Ys ny ω) k| :=
    continuous_abs.measurable.comp ((measurable_pi_apply k).comp
      (measurable_sampleGroupMeanY_prefix hY_m ny))
  have hsY : Measurable fun ω ↦ |sampleGroupStdY (prefixY Ys ny ω) k| :=
    continuous_abs.measurable.comp ((measurable_pi_apply k).comp
      (measurable_sampleGroupStdY_prefix hY_m ny))
  have hΓX : Measurable fun ω ↦ ∑ r : Fin d, ∑ c : Fin d,
      |sampleGroupCovX (prefixX Xs nx ω) k r c| :=
    Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦
      continuous_abs.measurable.comp (((measurable_pi_apply k).comp
        (measurable_sampleGroupCovX_prefix hX_m nx)).eval_matrix)
  exact ((((measurable_const.add hmX).const_mul 2).mul
    (hmY.add ((measurable_const.add hmX).mul_const R))).mul_const √(2 * R)).add
    (((hsY.add ((hΓX.mul_const (R ^ 2)).add_const R).sqrt).const_mul 2).mul
      (((hΓX.const_mul 2).mul_const R).add_const 1).sqrt)

private lemma ae_tendsto_otHolderModulus {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (π : Fin K → ℝ) (R : ℝ) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ otHolderModulus π (sampleGroupMeanX (prefixX Xs (nx m) ω))
        (sampleGroupMeanY (prefixY Ys (ny m) ω)) (sampleGroupStdY (prefixY Ys (ny m) ω))
        (sampleGroupCovX (prefixX Xs (nx m) ω)) R)
      atTop (𝓝 (otHolderModulus π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G) R)) := by
  have hX_int : Integrable X P := hX.integrable one_le_two
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX_int hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX_int hsamp hmin,
    ae_tendsto_sampleGroupStdY h hX hsamp hmin,
    ae_tendsto_sampleGroupCovX h hX hsamp hmin] with ω hμX hμY hσY hΓX
  have hprod : Tendsto (fun m ↦ (sampleGroupMeanX (prefixX Xs (nx m) ω),
      sampleGroupMeanY (prefixY Ys (ny m) ω), sampleGroupStdY (prefixY Ys (ny m) ω),
      sampleGroupCovX (prefixX Xs (nx m) ω))) atTop
      (𝓝 (condMeanX P X G, condMeanY P Y G, condStdY P Y G, condCovX P X G)) := by
    rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hμX.prodMk (hμY.prodMk (hσY.prodMk hΓX))
  have hcomp := (continuous_otHolderModulus π R).continuousAt.tendsto.comp hprod
  rw [Function.comp_def] at hcomp
  exact hcomp

/-- Uniform convergence in probability of `otEmpiricalLoss` to `otLoss` over any compact set
`Θ ⊆ EuclideanSpace ℝ (Fin (d + 2))` as `minSampleSize → ∞`. -/
theorem tendsto_prob_sSup_otEmpiricalLoss {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (π : Fin K → ℝ) {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ : IsCompact Θ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m ↦ Ps.real {ω | η ≤ sSup ((fun θ ↦ |otEmpiricalLoss π (prefixX Xs (nx m) ω)
        (prefixY Ys (ny m) ω) θ -
      otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G) θ|) '' Θ)})
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΘ.isBounded
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have hB_tight : IsTightInProb atTop (fun _ ↦ Ps) (fun m ω ↦ otHolderModulus π
      (sampleGroupMeanX (prefixX Xs (nx m) ω)) (sampleGroupMeanY (prefixY Ys (ny m) ω))
      (sampleGroupStdY (prefixY Ys (ny m) ω)) (sampleGroupCovX (prefixX Xs (nx m) ω)) R) :=
    IsTightInProb.of_tendstoInMeasure
      (tendstoInMeasure_of_tendsto_ae
        (fun m ↦
          (measurable_otHolderModulus_prefix hs.1 hs.2.1 π (nx m) (ny m) R).aestronglyMeasurable)
        (ae_tendsto_otHolderModulus h hX hsamp hmin π R))
      aemeasurable_const
  refine the_newey_macfadden_1 (α := (1 / 2 : ℝ)) hΘ (continuous_otLoss π _ _ _ _).continuousOn
    (fun θ _ δ hδ ↦ tendsto_prob_otEmpiricalLoss_ptwise h hX hsamp hmin π θ hδ)
    (by norm_num) hB_tight (fun m ω θ₁ hθ₁ θ₂ hθ₂ ↦ ?_) hη
  simp only [otEmpiricalLoss_apply]
  exact abs_otLoss_sub_otLoss_le π _ _ _ _ hR hθ₁ hθ₂

/-- Existence of an empirical optimal-transport minimizer on any nonempty compact parameter set
`Θ`. -/
theorem exists_isOtEstimator {d K : ℕ} {nx ny : Fin K → ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (π : Fin K → ℝ) (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    ∃ θHat, IsOtEstimator Θ π xSample ySample θHat := by
  obtain ⟨θHat, hθHat_mem, hθHat_min⟩ :=
    hΘ_compact.exists_isMinOn hΘ_ne (continuous_otEmpiricalLoss π xSample ySample).continuousOn
  exact ⟨θHat, isOtEstimator_iff.mpr ⟨hθHat_mem, fun θ hθ ↦ hθHat_min hθ⟩⟩

/-- **Consistency of the optimal-transport estimator**:
under the grouped linear regression model, $\mathbf{H}_1$, square-integrable covariates,
strictly positive weights $\pi_k > 0$, two-cohort sampling with $n_{\min} \to \infty$, and a
compact feasible set $\Theta \subseteq \{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$ containing
$(\boldsymbol{\beta}, \sigma_\epsilon^2)$, any sequence of `otEmpiricalLoss` minimizers over
$\Theta$ converges in probability to $(\boldsymbol{\beta}, \sigma_\epsilon^2)$. -/
theorem lem_ot_consist {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ}
    (hπ : ∀ k, 0 < π k) {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_mem : joinParam β (Var[ε; P]) ∈ Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    {θHat : (m : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    (hmin_est : ∀ᶠ m in atTop, ∀ ω,
      IsOtEstimator Θ π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) (θHat m ω))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ Ps.real {ω | δ ≤ ‖θHat m ω - joinParam β (Var[ε; P])‖}) atTop (𝓝 0) := by
  let θ₀ := joinParam β (Var[ε; P])
  let Q₀ := otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)
  have huniq : ∀ θ ∈ Θ, θ ≠ θ₀ → Q₀ θ₀ < Q₀ θ := by
    intro θ hθ hne
    have h0 : Q₀ θ₀ = 0 := ot_ident_zero h hX π
    have hnn : 0 ≤ Q₀ θ := otLoss_nonneg (fun k ↦ (hπ k).le) _ _ _ _ θ
    have hne0 : Q₀ θ ≠ 0 := fun hz ↦ hne ((otLoss_eq_zero_iff h hX hRank hπ (hΘ_sub hθ)).mp hz)
    exact h0.symm ▸ lt_of_le_of_ne hnn hne0.symm
  refine the_newey_macfadden_2_min hΘ_compact hΘ_mem (continuous_otLoss π _ _ _ _).continuousOn
    huniq (Eventually.of_forall fun m ω ↦ (continuous_otEmpiricalLoss π _ _).continuousOn)
    (fun ε' hε' ↦ tendsto_prob_sSup_otEmpiricalLoss h hX hsamp hmin π hΘ_compact hε')
    (hmin_est.mono fun m hm ω ↦ isOtEstimator_iff.mp (hm ω)) hδ

end HolderAndConsistency

end Papers.arxiv_2403_00140
