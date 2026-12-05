module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03395.APGAQuadraticModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Section IV-B Beamforming Gradient Bounds and Lipschitz Estimates

This module formalizes uniform Euclidean norm bounds and uniform Lipschitz constants on the closed
unit ball `Metric.closedBall 0 1` for the beamforming gradient `gradWFeasibility` of `(P3.5)`
(Corollary 1, Eq. (35)).

## Main declarations

- `Papers.arxiv_2404_03395.gradWFeasibilityBound`,
  `Papers.arxiv_2404_03395.gradWFeasibilityBound_nonneg`,
  `Papers.arxiv_2404_03395.norm_gradWFeasibility_le`: uniform norm bound independent of antenna
  positions `x` over `‖w‖ ≤ 1`.
- `Papers.arxiv_2404_03395.gradWFeasibilityLip`,
  `Papers.arxiv_2404_03395.lipschitzOnWith_apgaInnerLM_gradWFeasibility`: uniform Lipschitz
  constant for `w' ↦ apgaInnerLM (gradWFeasibility ... w' x)` over `Metric.closedBall 0 1`.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV-B, Corollary 1, Eq. (35) and Algorithm 2 convergence support: uniform boundedness
    and Lipschitz smoothness of $\nabla_{\mathbf{w}} f_3(\mathbf{w}, \mathbf{x})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_03395

open InnerProductSpace Real Set
open scoped BigOperators NNReal

/-- Uniform Euclidean norm bound on `gradWFeasibility` over `‖w‖ ≤ 1` (independent of `x`). -/
def gradWFeasibilityBound (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 : ℝ)
    (K beta : Fin M → ℝ) : ℝ :=
  (|beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|) *
      (∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)) +
    ((∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)) / (2 : ℝ) ^ Rs) *
      (|beta0| * (N : ℝ)) +
    2 * |kappa| * (∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)) *
      (∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)) +
    2 * |rho| * (∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (N : ℝ))

/-- Nonnegativity of `gradWFeasibilityBound`. -/
theorem gradWFeasibilityBound_nonneg (N : ℕ) {M : ℕ}
    (kappa rho Pa sigmaSq Rs beta0 : ℝ) (K beta : Fin M → ℝ) :
    0 ≤ gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta := by
  rw [gradWFeasibilityBound]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ Rs := (Real.rpow_pos_of_pos two_pos Rs).le
  positivity

/-- Uniform norm bound `‖gradWFeasibility ... w x‖ ≤ gradWFeasibilityBound ...` on
`Metric.closedBall 0 1`. -/
theorem norm_gradWFeasibility_le {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa) (hsig : 0 < sigmaSq)
    (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x‖ ≤
      gradWFeasibilityBound N kappa rho Pa sigmaSq Rs beta0 K beta := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  have hwsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hGi : ∀ i : Fin M, beamGain (steeringVec lam (theta i) x) w ≤ (N : ℝ) := fun i ↦ by
    calc beamGain (steeringVec lam (theta i) x) w ≤ (N : ℝ) * ‖w‖ ^ 2 :=
          beamGain_steeringVec_le lam (theta i) x w
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hwsq (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  have hG0 : beamGain (mainChannel beta0 lam theta0 x) w ≤ |beta0| * (N : ℝ) := by
    calc beamGain (mainChannel beta0 lam theta0 x) w
        ≤ (∑ n : Fin N, ‖mainChannel beta0 lam theta0 x n‖ ^ 2) * ‖w‖ ^ 2 :=
          beamGain_le_sum_normSq_mul_normSq _ w
      _ ≤ (|beta0| * (N : ℝ)) * 1 := mul_le_mul (sum_normSq_mainChannel_le beta0 lam theta0 x)
          hwsq (sq_nonneg _) (by positivity)
      _ = |beta0| * (N : ℝ) := mul_one _
  have hA : |∑ i : Fin M, beta i / (K i + 1) *
        (K i * beamGain (steeringVec lam (theta i) x) w + 1)| ≤
      ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |K i * beamGain (steeringVec lam (theta i) x) w + 1|
        ≤ |K i * beamGain (steeringVec lam (theta i) x) w| + 1 := by
          simpa only [abs_one] using
            abs_add_le (K i * beamGain (steeringVec lam (theta i) x) w) (1 : ℝ)
      _ = |K i| * beamGain (steeringVec lam (theta i) x) w + 1 := by
          rw [abs_mul, abs_of_nonneg (beamGain_nonneg _ _)]
      _ ≤ |K i| * (N : ℝ) + 1 := by
          gcongr; exact hGi i
  have hT : |outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x| ≤
      |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1| := by
    rw [outageThreshold_eq_simp hPa.ne' hsig.ne']
    refine (abs_add_le (beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs)
      (sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1))).trans (add_le_add ?_ (by rw [abs_mul]))
    rw [abs_div, abs_of_nonneg (beamGain_nonneg _ _), abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right hG0 h2pos.le
  have hSumG : ‖∑ i : Fin M, (beta i / (K i + 1) * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w‖ ≤
      ∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hgw := norm_gradWBeamGain_le (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) w
    exact mul_le_mul_of_nonneg_left
      (hgw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) hw)) (abs_nonneg _)
  have hSumH : ‖∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w‖ ≤
      ∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (N : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hgw := norm_gradWBeamGain_le (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) w
    exact mul_le_mul_of_nonneg_left
      (hgw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) hw)) (abs_nonneg _)
  have hgw0 : ‖gradWBeamGain (mainChannel beta0 lam theta0 x) w‖ ≤ |beta0| * (N : ℝ) := by
    have h := norm_gradWBeamGain_le (sum_normSq_mainChannel_le beta0 lam theta0 x) w
    exact h.trans (mul_le_of_le_one_right (by positivity) hw)
  rw [gradWFeasibility_def]
  have h1 : ‖outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x •
      ∑ i : Fin M, (beta i / (K i + 1) * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w‖ ≤
      (|beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|) *
        (∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hT hSumG (norm_nonneg _) (by positivity)
  have h2 : ‖((∑ i : Fin M, beta i / (K i + 1) *
        (K i * beamGain (steeringVec lam (theta i) x) w + 1)) / (2 : ℝ) ^ Rs) •
      gradWBeamGain (mainChannel beta0 lam theta0 x) w‖ ≤
      ((∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)) / (2 : ℝ) ^ Rs) *
        (|beta0| * (N : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h2pos]
    exact mul_le_mul (div_le_div_of_nonneg_right hA h2pos.le) hgw0 (norm_nonneg _) (by positivity)
  have h3 : ‖(2 * kappa * ∑ i : Fin M, beta i / (K i + 1) *
        (K i * beamGain (steeringVec lam (theta i) x) w + 1)) •
      ∑ i : Fin M, (beta i / (K i + 1) * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w‖ ≤
      2 * |kappa| * (∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)) *
        (∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hscal : 2 * |kappa| * |∑ i : Fin M, beta i / (K i + 1) *
          (K i * beamGain (steeringVec lam (theta i) x) w + 1)| ≤
        2 * |kappa| * ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    exact mul_le_mul hscal hSumG (norm_nonneg _) (by positivity)
  have h4 : ‖(2 * rho) • ∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
        gradWBeamGain (steeringVec lam (theta i) x) w‖ ≤
      2 * |rho| * (∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (N : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hSumH (by positivity)
  have htri := (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)) h4)
  simpa only [gradWFeasibilityBound] using htri

/-- Explicit uniform Lipschitz constant for `w' ↦ apgaInnerLM (gradWFeasibility ... w' x)` on
`Metric.closedBall 0 1` (independent of `x`). -/
def gradWFeasibilityLip (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 : ℝ)
    (K beta : Fin M → ℝ) : ℝ≥0 :=
  let bA := ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)
  let lA := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (2 * (N : ℝ))
  let bT := |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|
  let lT := 2 * |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs
  let bG := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)
  let bg0 := |beta0| * (N : ℝ)
  let bH := ∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (N : ℝ)
  (2 * ((lT * bG + bT * bG) + (lA / (2 : ℝ) ^ Rs * bg0 + bA / (2 : ℝ) ^ Rs * bg0) +
    2 * |kappa| * (lA * bG + bA * bG) + 2 * |rho| * bH)).toNNReal

/-- Explicit uniform `LipschitzOnWith` bound for `w' ↦ apgaInnerLM (gradWFeasibility ... w' x)`
on `Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1`. -/
theorem lipschitzOnWith_apgaInnerLM_gradWFeasibility {N M : ℕ} {Pa sigmaSq : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (kappa rho Rs beta0 theta0 lam : ℝ) (K beta theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    LipschitzOnWith (gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta)
      (fun w' ↦ apgaInnerLM (gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam
        K beta theta w' x))
      (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro w₁ hw₁ w₂ hw₂
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  set bA := ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)
  set lA := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (2 * (N : ℝ))
  set bT := |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|
  set lT := 2 * |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs
  set bG := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (N : ℝ)
  set bg0 := |beta0| * (N : ℝ)
  set bH := ∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (N : ℝ)
  let A := fun w : EuclideanSpace ℂ (Fin N) ↦
    ∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)
  let G := fun w : EuclideanSpace ℂ (Fin N) ↦
    ∑ i : Fin M, (beta i / (K i + 1) * K i) • gradWBeamGain (steeringVec lam (theta i) x) w
  let H := fun w : EuclideanSpace ℂ (Fin N) ↦
    ∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) •
      gradWBeamGain (steeringVec lam (theta i) x) w
  let T := fun w : EuclideanSpace ℂ (Fin N) ↦ outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x
  have hA_bd : ∀ w, ‖w‖ ≤ 1 → |A w| ≤ bA := fun w hw ↦ by
    have hwsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hgi : beamGain (steeringVec lam (theta i) x) w ≤ (N : ℝ) :=
      (beamGain_steeringVec_le _ _ _ _).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg N) hwsq)
    calc |K i * beamGain (steeringVec lam (theta i) x) w + 1|
        ≤ |K i| * beamGain (steeringVec lam (theta i) x) w + 1 := by
          simpa only [abs_mul, abs_of_nonneg (beamGain_nonneg _ _), abs_one] using
            abs_add_le (K i * beamGain (steeringVec lam (theta i) x) w) (1 : ℝ)
      _ ≤ |K i| * (N : ℝ) + 1 := by gcongr
  have hA_lip : |A w₁ - A w₂| ≤ lA * ‖w₁ - w₂‖ := by
    simp only [A, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w₁ + 1) -
          beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w₂ + 1) =
        (beta i / (K i + 1) * K i) * (beamGain (steeringVec lam (theta i) x) w₁ -
          beamGain (steeringVec lam (theta i) x) w₂) := by ring
    rw [hsub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_beamGain_sub_beamGain_le
      (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) hw₁ hw₂) (abs_nonneg _)
  have hT_bd : ∀ w, ‖w‖ ≤ 1 → |T w| ≤ bT := fun w hw ↦ by
    have hwsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    simp only [T, outageThreshold_eq_simp hPa.ne' hsig.ne']
    refine (abs_add_le (beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs)
      (sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1))).trans (add_le_add ?_ (by rw [abs_mul]))
    rw [abs_div, abs_of_nonneg (beamGain_nonneg _ _), abs_of_pos h2pos]
    have hg0 : beamGain (mainChannel beta0 lam theta0 x) w ≤ bg0 :=
      (beamGain_le_sum_normSq_mul_normSq _ w).trans ((mul_le_mul
        (sum_normSq_mainChannel_le beta0 lam theta0 x) hwsq
        (sq_nonneg _) (by positivity)).trans_eq (mul_one _))
    exact div_le_div_of_nonneg_right hg0 h2pos.le
  have hT_lip : |T w₁ - T w₂| ≤ lT * ‖w₁ - w₂‖ := by
    simp only [T, outageThreshold_eq_simp hPa.ne' hsig.ne']
    have hsub : beamGain (mainChannel beta0 lam theta0 x) w₁ / (2 : ℝ) ^ Rs +
          sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1) -
          (beamGain (mainChannel beta0 lam theta0 x) w₂ / (2 : ℝ) ^ Rs +
            sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1)) =
        (beamGain (mainChannel beta0 lam theta0 x) w₁ -
          beamGain (mainChannel beta0 lam theta0 x) w₂) / (2 : ℝ) ^ Rs := by ring
    rw [hsub, abs_div, abs_of_pos h2pos]
    exact (div_le_div_of_nonneg_right (abs_beamGain_sub_beamGain_le
      (sum_normSq_mainChannel_le beta0 lam theta0 x) hw₁ hw₂) h2pos.le).trans_eq
      (by dsimp only [lT]; ring)
  have hG_bd : ‖G w₁‖ ≤ bG := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_gradWBeamGain_le
      (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) w₁).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg N) hw₁)) (abs_nonneg _)
  have hG_lip : ‖G w₁ - G w₂‖ ≤ bG * ‖w₁ - w₂‖ := by
    simp only [G, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gradWBeamGain_sub_le
      (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) w₁ w₂) (abs_nonneg _)
  have hg0_bd : ‖gradWBeamGain (mainChannel beta0 lam theta0 x) w₁‖ ≤ bg0 :=
    (norm_gradWBeamGain_le (sum_normSq_mainChannel_le beta0 lam theta0 x) w₁).trans
      (mul_le_of_le_one_right (by positivity) hw₁)
  have hg0_lip : ‖gradWBeamGain (mainChannel beta0 lam theta0 x) w₁ -
      gradWBeamGain (mainChannel beta0 lam theta0 x) w₂‖ ≤ bg0 * ‖w₁ - w₂‖ :=
    norm_gradWBeamGain_sub_le (sum_normSq_mainChannel_le beta0 lam theta0 x) w₁ w₂
  have hH_lip : ‖H w₁ - H w₂‖ ≤ bH * ‖w₁ - w₂‖ := by
    simp only [H, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gradWBeamGain_sub_le
      (le_of_eq (sum_normSq_steeringVec lam (theta i) x)) w₁ w₂) (abs_nonneg _)
  have ht1 : ‖T w₁ • G w₁ - T w₂ • G w₂‖ ≤ (lT * bG + bT * bG) * ‖w₁ - w₂‖ :=
    norm_smul_sub_smul_le (by positivity) (by positivity) (norm_nonneg _)
      (hT_bd w₂ hw₂) hT_lip hG_bd hG_lip
  have ht2 : ‖(A w₁ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₁ -
        (A w₂ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₂‖ ≤
      (lA / (2 : ℝ) ^ Rs * bg0 + bA / (2 : ℝ) ^ Rs * bg0) * ‖w₁ - w₂‖ :=
    norm_smul_sub_smul_le (by positivity) (by positivity) (norm_nonneg _)
      (by
        rw [abs_div, abs_of_pos h2pos]
        exact div_le_div_of_nonneg_right (hA_bd w₂ hw₂) h2pos.le)
      (by
        rw [← sub_div, abs_div, abs_of_pos h2pos]
        exact (div_le_div_of_nonneg_right hA_lip h2pos.le).trans_eq (by ring))
      hg0_bd hg0_lip
  have ht3 : ‖(2 * kappa * A w₁) • G w₁ - (2 * kappa * A w₂) • G w₂‖ ≤
      (2 * |kappa| * (lA * bG + bA * bG)) * ‖w₁ - w₂‖ := by
    have h := norm_smul_sub_smul_le (a := 2 * kappa * A w₁) (b := 2 * kappa * A w₂)
      (Ma := 2 * |kappa| * bA) (La := 2 * |kappa| * lA) (Mv := bG) (Lv := bG)
      (by positivity) (by positivity) (norm_nonneg _)
      (by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left (hA_bd w₂ hw₂)
          (mul_nonneg two_pos.le (abs_nonneg kappa))).trans_eq (by ring))
      (by
        rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left hA_lip
          (mul_nonneg two_pos.le (abs_nonneg kappa))).trans_eq (by ring))
      hG_bd hG_lip
    refine h.trans_eq (by ring)
  have ht4 : ‖(2 * rho) • H w₁ - (2 * rho) • H w₂‖ ≤ (2 * |rho| * bH) * ‖w₁ - w₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hH_lip
      (mul_nonneg two_pos.le (abs_nonneg rho))).trans_eq (by ring)
  have hgrad_diff : ‖gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w₁ x -
        gradWFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w₂ x‖ ≤
      ((lT * bG + bT * bG) + (lA / (2 : ℝ) ^ Rs * bg0 + bA / (2 : ℝ) ^ Rs * bg0) +
        2 * |kappa| * (lA * bG + bA * bG) + 2 * |rho| * bH) * ‖w₁ - w₂‖ := by
    simp only [gradWFeasibility_def]
    change ‖(T w₁ • G w₁ +
          (A w₁ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₁ -
        (2 * kappa * A w₁) • G w₁ - (2 * rho) • H w₁) -
      (T w₂ • G w₂ + (A w₂ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₂ -
        (2 * kappa * A w₂) • G w₂ - (2 * rho) • H w₂)‖ ≤ _
    have hsplit : (T w₁ • G w₁ +
          (A w₁ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₁ -
          (2 * kappa * A w₁) • G w₁ - (2 * rho) • H w₁) -
        (T w₂ • G w₂ +
          (A w₂ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₂ -
          (2 * kappa * A w₂) • G w₂ - (2 * rho) • H w₂) =
        ((T w₁ • G w₁ - T w₂ • G w₂) +
          ((A w₁ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₁ -
            (A w₂ / (2 : ℝ) ^ Rs) • gradWBeamGain (mainChannel beta0 lam theta0 x) w₂)) -
          ((2 * kappa * A w₁) • G w₁ - (2 * kappa * A w₂) • G w₂) -
          ((2 * rho) • H w₁ - (2 * rho) • H w₂) := by abel
    rw [hsplit]
    have hbd := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
    exact hbd.trans_eq (by ring)
  rw [← apgaInnerLM_sub]
  have hclm := (norm_apgaInnerLM_le _).trans (mul_le_mul_of_nonneg_left hgrad_diff (by norm_num))
  have hcoe : ((gradWFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 K beta : ℝ≥0) : ℝ) =
      2 * ((lT * bG + bT * bG) + (lA / (2 : ℝ) ^ Rs * bg0 + bA / (2 : ℝ) ^ Rs * bg0) +
        2 * |kappa| * (lA * bG + bA * bG) + 2 * |rho| * bH) := by
    rw [gradWFeasibilityLip]
    exact Real.coe_toNNReal _ (by positivity)
  rw [hcoe]
  exact hclm.trans_eq (by ring)

end Papers.arxiv_2404_03395

end

end
