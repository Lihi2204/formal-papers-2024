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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Section IV-B Antenna-Position Gradient Bounds and Lipschitz Estimates

This module formalizes uniform Euclidean norm and Lipschitz bounds on the antenna-position gradient
`gradXFeasibility` of `(P3.5)` (Corollary 1, Eq. (36)) over `movingRegion L dMin` and all unit-ball
beamformers `‖w‖ ≤ 1`.

## Main declarations

- `Papers.arxiv_2404_03395.gradXFeasibilityLip`,
  `Papers.arxiv_2404_03395.lipschitzOnWith_gradXFeasibility`: explicit uniform Lipschitz
  constant for `x' ↦ gradXFeasibility ... w x'` over `movingRegion L dMin` whenever `‖w‖ ≤ 1`.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV-B, Corollary 1, Eq. (36) and Algorithm 2 convergence support: uniform Lipschitz
    smoothness of $\nabla_{\mathbf{x}} f_3(\mathbf{w}, \mathbf{x})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_03395

open InnerProductSpace Matrix Real Set
open scoped BigOperators NNReal

private theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + (-b)| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le a (-b)
    _ = |a| + |b| := by rw [abs_neg]

private theorem abs_reVec_le {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    |reVec w n| ≤ ‖w‖ :=
  (Complex.abs_re_le_norm (w n)).trans (PiLp.norm_apply_le w n)

private theorem abs_imVec_le {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    |imVec w n| ≤ ‖w‖ :=
  (Complex.abs_im_le_norm (w n)).trans (PiLp.norm_apply_le w n)

private theorem abs_symMatC_le {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1)
    (m k : Fin N) : |symMatC w m k| ≤ 2 := by
  rw [symMatC_apply]
  have hu1 := (abs_reVec_le w m).trans hw
  have hu2 := (abs_reVec_le w k).trans hw
  have hz1 := (abs_imVec_le w m).trans hw
  have hz2 := (abs_imVec_le w k).trans hw
  calc |reVec w m * reVec w k + imVec w m * imVec w k|
      ≤ |reVec w m| * |reVec w k| + |imVec w m| * |imVec w k| := by
        simpa only [abs_mul] using abs_add_le (reVec w m * reVec w k) (imVec w m * imVec w k)
    _ ≤ 1 * 1 + 1 * 1 := add_le_add
        (mul_le_mul hu1 hu2 (abs_nonneg _) zero_le_one)
        (mul_le_mul hz1 hz2 (abs_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private theorem abs_skewMatD_le {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1)
    (m k : Fin N) : |skewMatD w m k| ≤ 2 := by
  rw [skewMatD_apply]
  have hu1 := (abs_reVec_le w m).trans hw
  have hz2 := (abs_imVec_le w k).trans hw
  have hz1 := (abs_imVec_le w m).trans hw
  have hu2 := (abs_reVec_le w k).trans hw
  calc |reVec w m * imVec w k - imVec w m * reVec w k|
      ≤ |reVec w m| * |imVec w k| + |imVec w m| * |reVec w k| := by
        simpa only [abs_mul] using
          abs_sub_le_abs_add_abs (reVec w m * imVec w k) (imVec w m * reVec w k)
    _ ≤ 1 * 1 + 1 * 1 := add_le_add
        (mul_le_mul hu1 hz2 (abs_nonneg _) zero_le_one)
        (mul_le_mul hz1 hu2 (abs_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private theorem norm_gradXBeamGain_le {N : ℕ} (lam angle : ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradXBeamGain lam angle w x‖ ≤
      16 * (N : ℝ) ^ 2 * |2 * Real.pi / lam * Real.sin angle| := by
  set α := 2 * Real.pi / lam * Real.sin angle
  have hcoord : ∀ n : Fin N, |gradXBeamGain lam angle w x n| ≤ 16 * (N : ℝ) * |α| := fun n ↦ by
    have hmul_bd : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ),
        (∀ m k, |A m k| ≤ 2) → (∀ k, |u k| ≤ 1) → |(A *ᵥ u) n| ≤ 2 * (N : ℝ) :=
      fun A u hA hu ↦ by
        rw [Matrix.mulVec, dotProduct]
        calc |∑ k : Fin N, A n k * u k|
            ≤ ∑ k : Fin N, |A n k| * |u k| := by
              simpa only [abs_mul] using
                Finset.abs_sum_le_sum_abs (fun k : Fin N ↦ A n k * u k) Finset.univ
          _ ≤ ∑ _ : Fin N, 2 * 1 := Finset.sum_le_sum fun k _ ↦
              mul_le_mul (hA n k) (hu k) (abs_nonneg _) (by norm_num)
          _ = 2 * (N : ℝ) := by simp [mul_comm]
    have hCg := hmul_bd (symMatC w) (cosSteeringVec lam angle x) (abs_symMatC_le hw)
      fun k ↦ by simpa only [cosSteeringVec_apply] using Real.abs_cos_le_one _
    have hDq := hmul_bd (skewMatD w) (negSinSteeringVec lam angle x) (abs_skewMatD_le hw)
      fun k ↦ by simpa only [negSinSteeringVec_apply, abs_neg] using Real.abs_sin_le_one _
    have hCq := hmul_bd (symMatC w) (negSinSteeringVec lam angle x) (abs_symMatC_le hw)
      fun k ↦ by simpa only [negSinSteeringVec_apply, abs_neg] using Real.abs_sin_le_one _
    have hDg := hmul_bd (skewMatD w) (cosSteeringVec lam angle x) (abs_skewMatD_le hw)
      fun k ↦ by simpa only [cosSteeringVec_apply] using Real.abs_cos_le_one _
    rw [gradXBeamGain_apply]
    have h1 : |2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
          2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n| ≤ 8 * (N : ℝ) := by
      calc |2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
            2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n|
          ≤ 2 * |(symMatC w *ᵥ cosSteeringVec lam angle x) n| +
            2 * |(skewMatD w *ᵥ negSinSteeringVec lam angle x) n| := by
            simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
              abs_add_le (2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n)
                (2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n)
        _ ≤ 2 * (2 * (N : ℝ)) + 2 * (2 * (N : ℝ)) := by gcongr
        _ = 8 * (N : ℝ) := by ring
    have h2 : |2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
          2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n| ≤ 8 * (N : ℝ) := by
      calc |2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
            2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n|
          ≤ 2 * |(symMatC w *ᵥ negSinSteeringVec lam angle x) n| +
            2 * |(skewMatD w *ᵥ cosSteeringVec lam angle x) n| := by
            simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
              abs_sub_le_abs_add_abs (2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n)
                (2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n)
        _ ≤ 2 * (2 * (N : ℝ)) + 2 * (2 * (N : ℝ)) := by gcongr
        _ = 8 * (N : ℝ) := by ring
    have hs1 : |-(α * Real.sin (2 * Real.pi / lam * x n * Real.sin angle))| ≤ |α| := by
      rw [abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hs2 : |α * Real.cos (2 * Real.pi / lam * x n * Real.sin angle)| ≤ |α| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    calc |-(α * Real.sin (2 * Real.pi / lam * x n * Real.sin angle)) *
            (2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
              2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n) -
          (α * Real.cos (2 * Real.pi / lam * x n * Real.sin angle)) *
            (2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
              2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n)|
        ≤ |-(α * Real.sin (2 * Real.pi / lam * x n * Real.sin angle)) *
              (2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
                2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n)| +
          |(α * Real.cos (2 * Real.pi / lam * x n * Real.sin angle)) *
              (2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
                2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n)| :=
          abs_sub_le_abs_add_abs _ _
      _ = |-(α * Real.sin (2 * Real.pi / lam * x n * Real.sin angle))| *
            |2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
              2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n| +
          |α * Real.cos (2 * Real.pi / lam * x n * Real.sin angle)| *
            |2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
              2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n| := by
          rw [abs_mul, abs_mul]
      _ ≤ |α| * (8 * (N : ℝ)) + |α| * (8 * (N : ℝ)) := add_le_add
          (mul_le_mul hs1 h1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hs2 h2 (abs_nonneg _) (abs_nonneg _))
      _ = 16 * (N : ℝ) * |α| := by ring
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N
  have hsq : ‖gradXBeamGain lam angle w x‖ ^ 2 ≤ (16 * (N : ℝ) ^ 2 * |α|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ n : Fin N, gradXBeamGain lam angle w x n ^ 2
        ≤ ∑ _ : Fin N, (16 * (N : ℝ) * |α|) ^ 2 := Finset.sum_le_sum fun n _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord n) 2
      _ = (N : ℝ) * (16 * (N : ℝ) * |α|) ^ 2 := by simp [mul_comm]
      _ ≤ (N : ℝ) ^ 2 * (16 * (N : ℝ) * |α|) ^ 2 :=
          mul_le_mul_of_nonneg_right hN_sq (sq_nonneg _)
      _ = (16 * (N : ℝ) ^ 2 * |α|) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private theorem norm_gradXBeamGain_sub_le {N : ℕ} (lam angle : ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) (x₁ x₂ : EuclideanSpace ℝ (Fin N)) :
    ‖gradXBeamGain lam angle w x₁ - gradXBeamGain lam angle w x₂‖ ≤
      32 * (N : ℝ) ^ 2 * (2 * Real.pi / lam * Real.sin angle) ^ 2 * ‖x₁ - x₂‖ := by
  set α := 2 * Real.pi / lam * Real.sin angle
  have htrig_diff : ∀ k : Fin N,
      |cosSteeringVec lam angle x₁ k - cosSteeringVec lam angle x₂ k| ≤ |α| * ‖x₁ - x₂‖ ∧
        |negSinSteeringVec lam angle x₁ k - negSinSteeringVec lam angle x₂ k| ≤
          |α| * ‖x₁ - x₂‖ := fun k ↦ by
    have hk : |x₁ k - x₂ k| ≤ ‖x₁ - x₂‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) k
    have harg : |2 * Real.pi / lam * x₁ k * Real.sin angle -
          2 * Real.pi / lam * x₂ k * Real.sin angle| ≤ |α| * ‖x₁ - x₂‖ := by
      have heq : 2 * Real.pi / lam * x₁ k * Real.sin angle -
            2 * Real.pi / lam * x₂ k * Real.sin angle = α * (x₁ k - x₂ k) := by
        simp only [α]; ring
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    refine ⟨(Real.abs_cos_sub_cos_le _ _).trans harg, ?_⟩
    simp only [negSinSteeringVec_apply, neg_sub_neg]
    rw [abs_sub_comm]
    exact (Real.abs_sin_sub_sin_le _ _).trans harg
  have hcoord : ∀ n : Fin N,
      |gradXBeamGain lam angle w x₁ n - gradXBeamGain lam angle w x₂ n| ≤
        32 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := fun n ↦ by
    have hmat_bd : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N) → Fin N → ℝ),
        (∀ m k, |A m k| ≤ 2) → (∀ x k, |u x k| ≤ 1) →
        (∀ k, |u x₁ k - u x₂ k| ≤ |α| * ‖x₁ - x₂‖) →
        |(A *ᵥ u x₁) n| ≤ 2 * (N : ℝ) ∧ |(A *ᵥ u x₂) n| ≤ 2 * (N : ℝ) ∧
          |(A *ᵥ u x₁) n - (A *ᵥ u x₂) n| ≤ 2 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by
      intro A u hA hu hdu
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs (fun k : Fin N ↦ A n k * u x₁ k) Finset.univ).trans (by
          calc ∑ k : Fin N, |A n k * u x₁ k|
              ≤ ∑ _ : Fin N, 2 * 1 := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul]; exact mul_le_mul (hA n k) (hu x₁ k) (abs_nonneg _) (by norm_num)
            _ = 2 * (N : ℝ) := by simp [mul_comm])
      · rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs (fun k : Fin N ↦ A n k * u x₂ k) Finset.univ).trans (by
          calc ∑ k : Fin N, |A n k * u x₂ k|
              ≤ ∑ _ : Fin N, 2 * 1 := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul]; exact mul_le_mul (hA n k) (hu x₂ k) (abs_nonneg _) (by norm_num)
            _ = 2 * (N : ℝ) := by simp [mul_comm])
      · simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs
            (fun k : Fin N ↦ A n k * u x₁ k - A n k * u x₂ k) Finset.univ).trans (by
          calc ∑ k : Fin N, |A n k * u x₁ k - A n k * u x₂ k|
              ≤ ∑ _ : Fin N, 2 * (|α| * ‖x₁ - x₂‖) := Finset.sum_le_sum fun k _ ↦ by
                rw [← mul_sub, abs_mul]
                exact mul_le_mul (hA n k) (hdu k) (abs_nonneg _) (by norm_num)
            _ = 2 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by simp [mul_assoc, mul_comm])
    have hCg := hmat_bd (symMatC w) (cosSteeringVec lam angle) (abs_symMatC_le hw)
      (fun x k ↦ by simpa only [cosSteeringVec_apply] using Real.abs_cos_le_one _)
      fun k ↦ (htrig_diff k).1
    have hDq := hmat_bd (skewMatD w) (negSinSteeringVec lam angle) (abs_skewMatD_le hw)
      (fun x k ↦ by simpa only [negSinSteeringVec_apply, abs_neg] using Real.abs_sin_le_one _)
      fun k ↦ (htrig_diff k).2
    have hCq := hmat_bd (symMatC w) (negSinSteeringVec lam angle) (abs_symMatC_le hw)
      (fun x k ↦ by simpa only [negSinSteeringVec_apply, abs_neg] using Real.abs_sin_le_one _)
      fun k ↦ (htrig_diff k).2
    have hDg := hmat_bd (skewMatD w) (cosSteeringVec lam angle) (abs_skewMatD_le hw)
      (fun x k ↦ by simpa only [cosSteeringVec_apply] using Real.abs_cos_le_one _)
      fun k ↦ (htrig_diff k).1
    let a1 := fun x : EuclideanSpace ℝ (Fin N) ↦
      α * Real.sin (2 * Real.pi / lam * x n * Real.sin angle)
    let a2 := fun x : EuclideanSpace ℝ (Fin N) ↦
      α * Real.cos (2 * Real.pi / lam * x n * Real.sin angle)
    let b1 := fun x : EuclideanSpace ℝ (Fin N) ↦
      2 * (symMatC w *ᵥ cosSteeringVec lam angle x) n +
        2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x) n
    let b2 := fun x : EuclideanSpace ℝ (Fin N) ↦
      2 * (symMatC w *ᵥ negSinSteeringVec lam angle x) n -
        2 * (skewMatD w *ᵥ cosSteeringVec lam angle x) n
    have ha1_bd : ∀ x, |a1 x| ≤ |α| := fun x ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have ha2_bd : ∀ x, |a2 x| ≤ |α| := fun x ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have ha1_lip : |a1 x₁ - a1 x₂| ≤ α ^ 2 * ‖x₁ - x₂‖ := by
      simp only [a1, ← mul_sub, abs_mul]
      have hd : |Real.sin (2 * Real.pi / lam * x₁ n * Real.sin angle) -
            Real.sin (2 * Real.pi / lam * x₂ n * Real.sin angle)| ≤ |α| * ‖x₁ - x₂‖ := by
        have h := Real.abs_sin_sub_sin_le (2 * Real.pi / lam * x₁ n * Real.sin angle)
          (2 * Real.pi / lam * x₂ n * Real.sin angle)
        have heq : 2 * Real.pi / lam * x₁ n * Real.sin angle -
              2 * Real.pi / lam * x₂ n * Real.sin angle = α * (x₁ n - x₂ n) := by
          simp only [α]; ring
        have hn : |x₁ n - x₂ n| ≤ ‖x₁ - x₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) n
        calc _ ≤ |α * (x₁ n - x₂ n)| := by rwa [heq] at h
          _ = |α| * |x₁ n - x₂ n| := abs_mul _ _
          _ ≤ |α| * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      calc |α| * |Real.sin _ - Real.sin _| ≤ |α| * (|α| * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = α ^ 2 * ‖x₁ - x₂‖ := by rw [← mul_assoc, ← sq, sq_abs]
    have ha2_lip : |a2 x₁ - a2 x₂| ≤ α ^ 2 * ‖x₁ - x₂‖ := by
      simp only [a2, ← mul_sub, abs_mul]
      have hd : |Real.cos (2 * Real.pi / lam * x₁ n * Real.sin angle) -
            Real.cos (2 * Real.pi / lam * x₂ n * Real.sin angle)| ≤ |α| * ‖x₁ - x₂‖ := by
        have h := Real.abs_cos_sub_cos_le (2 * Real.pi / lam * x₁ n * Real.sin angle)
          (2 * Real.pi / lam * x₂ n * Real.sin angle)
        have heq : 2 * Real.pi / lam * x₁ n * Real.sin angle -
              2 * Real.pi / lam * x₂ n * Real.sin angle = α * (x₁ n - x₂ n) := by
          simp only [α]; ring
        have hn : |x₁ n - x₂ n| ≤ ‖x₁ - x₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) n
        calc _ ≤ |α * (x₁ n - x₂ n)| := by rwa [heq] at h
          _ = |α| * |x₁ n - x₂ n| := abs_mul _ _
          _ ≤ |α| * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      calc |α| * |Real.cos _ - Real.cos _| ≤ |α| * (|α| * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = α ^ 2 * ‖x₁ - x₂‖ := by rw [← mul_assoc, ← sq, sq_abs]
    have hb1_x1 : |b1 x₁| ≤ 8 * (N : ℝ) := by
      calc |b1 x₁| ≤ 2 * |(symMatC w *ᵥ cosSteeringVec lam angle x₁) n| +
            2 * |(skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n| := by
              simpa only [b1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
                abs_add_le (2 * (symMatC w *ᵥ cosSteeringVec lam angle x₁) n)
                  (2 * (skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n)
        _ ≤ 2 * (2 * (N : ℝ)) + 2 * (2 * (N : ℝ)) := by gcongr; exacts [hCg.1, hDq.1]
        _ = 8 * (N : ℝ) := by ring
    have hb2_x1 : |b2 x₁| ≤ 8 * (N : ℝ) := by
      calc |b2 x₁| ≤ 2 * |(symMatC w *ᵥ negSinSteeringVec lam angle x₁) n| +
            2 * |(skewMatD w *ᵥ cosSteeringVec lam angle x₁) n| := by
              simpa only [b2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
                abs_sub_le_abs_add_abs (2 * (symMatC w *ᵥ negSinSteeringVec lam angle x₁) n)
                  (2 * (skewMatD w *ᵥ cosSteeringVec lam angle x₁) n)
        _ ≤ 2 * (2 * (N : ℝ)) + 2 * (2 * (N : ℝ)) := by gcongr; exacts [hCq.1, hDg.1]
        _ = 8 * (N : ℝ) := by ring
    have hb1_lip : |b1 x₁ - b1 x₂| ≤ 8 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by
      have heq : b1 x₁ - b1 x₂ =
          2 * ((symMatC w *ᵥ cosSteeringVec lam angle x₁) n -
            (symMatC w *ᵥ cosSteeringVec lam angle x₂) n) +
          2 * ((skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n -
            (skewMatD w *ᵥ negSinSteeringVec lam angle x₂) n) := by simp only [b1]; ring
      rw [heq]
      calc |2 * ((symMatC w *ᵥ cosSteeringVec lam angle x₁) n -
              (symMatC w *ᵥ cosSteeringVec lam angle x₂) n) +
            2 * ((skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n -
              (skewMatD w *ᵥ negSinSteeringVec lam angle x₂) n)|
          ≤ 2 * |(symMatC w *ᵥ cosSteeringVec lam angle x₁) n -
              (symMatC w *ᵥ cosSteeringVec lam angle x₂) n| +
            2 * |(skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n -
              (skewMatD w *ᵥ negSinSteeringVec lam angle x₂) n| := by
            simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
              abs_add_le
                (2 * ((symMatC w *ᵥ cosSteeringVec lam angle x₁) n -
                  (symMatC w *ᵥ cosSteeringVec lam angle x₂) n))
                (2 * ((skewMatD w *ᵥ negSinSteeringVec lam angle x₁) n -
                  (skewMatD w *ᵥ negSinSteeringVec lam angle x₂) n))
        _ ≤ 2 * (2 * (N : ℝ) * |α| * ‖x₁ - x₂‖) +
            2 * (2 * (N : ℝ) * |α| * ‖x₁ - x₂‖) := by gcongr; exacts [hCg.2.2, hDq.2.2]
        _ = 8 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by ring
    have hb2_lip : |b2 x₁ - b2 x₂| ≤ 8 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by
      have heq : b2 x₁ - b2 x₂ =
          2 * ((symMatC w *ᵥ negSinSteeringVec lam angle x₁) n -
            (symMatC w *ᵥ negSinSteeringVec lam angle x₂) n) -
          2 * ((skewMatD w *ᵥ cosSteeringVec lam angle x₁) n -
            (skewMatD w *ᵥ cosSteeringVec lam angle x₂) n) := by simp only [b2]; ring
      rw [heq]
      calc |2 * ((symMatC w *ᵥ negSinSteeringVec lam angle x₁) n -
              (symMatC w *ᵥ negSinSteeringVec lam angle x₂) n) -
            2 * ((skewMatD w *ᵥ cosSteeringVec lam angle x₁) n -
              (skewMatD w *ᵥ cosSteeringVec lam angle x₂) n)|
          ≤ 2 * |(symMatC w *ᵥ negSinSteeringVec lam angle x₁) n -
              (symMatC w *ᵥ negSinSteeringVec lam angle x₂) n| +
            2 * |(skewMatD w *ᵥ cosSteeringVec lam angle x₁) n -
              (skewMatD w *ᵥ cosSteeringVec lam angle x₂) n| := by
            simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
              abs_sub_le_abs_add_abs
                (2 * ((symMatC w *ᵥ negSinSteeringVec lam angle x₁) n -
                  (symMatC w *ᵥ negSinSteeringVec lam angle x₂) n))
                (2 * ((skewMatD w *ᵥ cosSteeringVec lam angle x₁) n -
                  (skewMatD w *ᵥ cosSteeringVec lam angle x₂) n))
        _ ≤ 2 * (2 * (N : ℝ) * |α| * ‖x₁ - x₂‖) +
            2 * (2 * (N : ℝ) * |α| * ‖x₁ - x₂‖) := by gcongr; exacts [hCq.2.2, hDg.2.2]
        _ = 8 * (N : ℝ) * |α| * ‖x₁ - x₂‖ := by ring
    have hp1 : |a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂| ≤ 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := by
      have h := norm_smul_sub_smul_le (a := a1 x₁) (b := a1 x₂) (u := b1 x₁) (v := b1 x₂)
        (Ma := |α|) (La := α ^ 2) (Mv := 8 * (N : ℝ)) (Lv := 8 * (N : ℝ) * |α|)
        (by positivity) (by positivity) (norm_nonneg _)
        (ha1_bd x₂) ha1_lip
        (by simpa only [Real.norm_eq_abs] using hb1_x1)
        (by simpa only [Real.norm_eq_abs] using hb1_lip)
      simp only [smul_eq_mul, Real.norm_eq_abs] at h
      calc |a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂|
          ≤ (α ^ 2 * (8 * (N : ℝ)) + |α| * (8 * (N : ℝ)) * |α|) * ‖x₁ - x₂‖ :=
            h.trans_eq (by ring)
        _ = 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := by
          rw [mul_right_comm |α|, ← sq, sq_abs]; ring
    have hp2 : |a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂| ≤ 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := by
      have h := norm_smul_sub_smul_le (a := a2 x₁) (b := a2 x₂) (u := b2 x₁) (v := b2 x₂)
        (Ma := |α|) (La := α ^ 2) (Mv := 8 * (N : ℝ)) (Lv := 8 * (N : ℝ) * |α|)
        (by positivity) (by positivity) (norm_nonneg _)
        (ha2_bd x₂) ha2_lip
        (by simpa only [Real.norm_eq_abs] using hb2_x1)
        (by simpa only [Real.norm_eq_abs] using hb2_lip)
      simp only [smul_eq_mul, Real.norm_eq_abs] at h
      calc |a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂|
          ≤ (α ^ 2 * (8 * (N : ℝ)) + |α| * (8 * (N : ℝ)) * |α|) * ‖x₁ - x₂‖ :=
            h.trans_eq (by ring)
        _ = 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := by
          rw [mul_right_comm |α|, ← sq, sq_abs]; ring
    rw [gradXBeamGain_apply, gradXBeamGain_apply]
    have heq : (-a1 x₁ * b1 x₁ - a2 x₁ * b2 x₁) - (-a1 x₂ * b1 x₂ - a2 x₂ * b2 x₂) =
        -(a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂) - (a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂) := by ring
    change |(-a1 x₁ * b1 x₁ - a2 x₁ * b2 x₁) - (-a1 x₂ * b1 x₂ - a2 x₂ * b2 x₂)| ≤ _
    rw [heq]
    calc |-(a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂) - (a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂)|
        ≤ |a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂| + |a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂| := by
          simpa only [abs_neg] using
            abs_sub_le_abs_add_abs (-(a1 x₁ * b1 x₁ - a1 x₂ * b1 x₂))
              (a2 x₁ * b2 x₁ - a2 x₂ * b2 x₂)
      _ ≤ 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ + 16 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ :=
          add_le_add hp1 hp2
      _ = 32 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖ := by ring
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N
  have hsq : ‖gradXBeamGain lam angle w x₁ - gradXBeamGain lam angle w x₂‖ ^ 2 ≤
      (32 * (N : ℝ) ^ 2 * α ^ 2 * ‖x₁ - x₂‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ n : Fin N, (gradXBeamGain lam angle w x₁ n - gradXBeamGain lam angle w x₂ n) ^ 2
        ≤ ∑ _ : Fin N, (32 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ by
            simpa only [PiLp.sub_apply, sq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) (hcoord n) 2
      _ = (N : ℝ) * (32 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖) ^ 2 := by simp [mul_comm]
      _ ≤ (N : ℝ) ^ 2 * (32 * (N : ℝ) * α ^ 2 * ‖x₁ - x₂‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hN_sq (sq_nonneg _)
      _ = (32 * (N : ℝ) ^ 2 * α ^ 2 * ‖x₁ - x₂‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private theorem abs_beamGain_steeringVec_sub_le {N : ℕ} (lam angle : ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) (x₁ x₂ : EuclideanSpace ℝ (Fin N)) :
    |beamGain (steeringVec lam angle x₁) w - beamGain (steeringVec lam angle x₂) w| ≤
      16 * (N : ℝ) ^ 2 * |2 * Real.pi / lam * Real.sin angle| * ‖x₁ - x₂‖ := by
  let C : ℝ≥0 := (16 * (N : ℝ) ^ 2 * |2 * Real.pi / lam * Real.sin angle|).toNNReal
  have hC : (C : ℝ) = 16 * (N : ℝ) ^ 2 * |2 * Real.pi / lam * Real.sin angle| :=
    Real.coe_toNNReal _ (by positivity)
  have hlip : LipschitzOnWith C (fun x ↦ beamGain (steeringVec lam angle x) w) Set.univ := by
    refine convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (fun x _ ↦
      (hasGradientAt_beamGain_steeringVec_x lam angle w x).hasFDerivAt.hasFDerivWithinAt)
      fun x _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (toDual ℝ (EuclideanSpace ℝ (Fin N))).norm_map, hC]
    exact norm_gradXBeamGain_le lam angle hw x
  have h := (lipschitzOnWith_iff_norm_sub_le.mp hlip) (mem_univ x₁) (mem_univ x₂)
  simpa only [Real.norm_eq_abs, hC] using h

/-- Explicit uniform Lipschitz constant for `x' ↦ gradXFeasibility ... w x'` over `movingRegion`
and all `‖w‖ ≤ 1`. -/
def gradXFeasibilityLip (N : ℕ) {M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) : ℝ≥0 :=
  let a0 := 2 * Real.pi / lam * Real.sin theta0
  let ai : Fin M → ℝ := fun i ↦ 2 * Real.pi / lam * Real.sin (theta i)
  let bA := ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)
  let lA := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (16 * (N : ℝ) ^ 2 * |ai i|)
  let bT := |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|
  let lT := |beta0| * (16 * (N : ℝ) ^ 2 * |a0|) / (2 : ℝ) ^ Rs
  let bGX := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (16 * (N : ℝ) ^ 2 * |ai i|)
  let lGX := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (32 * (N : ℝ) ^ 2 * (ai i) ^ 2)
  let bgx0 := 16 * (N : ℝ) ^ 2 * |a0|
  let lgx0 := 32 * (N : ℝ) ^ 2 * a0 ^ 2
  let lHX := ∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (32 * (N : ℝ) ^ 2 * (ai i) ^ 2)
  ((lT * bGX + bT * lGX) + (lA * |beta0| / (2 : ℝ) ^ Rs * bgx0 +
    bA * |beta0| / (2 : ℝ) ^ Rs * lgx0) +
    2 * |kappa| * (lA * bGX + bA * lGX) + 2 * |rho| * lHX).toNNReal

/-- Explicit uniform `LipschitzOnWith` bound for `x' ↦ gradXFeasibility ... w x'` on
`movingRegion L dMin` whenever `‖w‖ = 1` (in fact whenever `‖w‖ ≤ 1`). -/
theorem lipschitzOnWith_gradXFeasibility {N M : ℕ} {Pa sigmaSq beta0 : ℝ} (hPa : 0 < Pa)
    (hsig : 0 < sigmaSq) (hb0 : 0 ≤ beta0) (L dMin kappa rho Rs theta0 lam : ℝ)
    (K beta theta : Fin M → ℝ) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) :
    LipschitzOnWith (gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta)
      (fun x' ↦ gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x')
      (movingRegion L dMin) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x₁ _ x₂ _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Rs := Real.rpow_pos_of_pos two_pos Rs
  have hwsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  set a0 := 2 * Real.pi / lam * Real.sin theta0
  set ai : Fin M → ℝ := fun i ↦ 2 * Real.pi / lam * Real.sin (theta i)
  set bA := ∑ i : Fin M, |beta i / (K i + 1)| * (|K i| * (N : ℝ) + 1)
  set lA := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (16 * (N : ℝ) ^ 2 * |ai i|)
  set bT := |beta0| * (N : ℝ) / (2 : ℝ) ^ Rs + |sigmaSq / Pa| * |1 / (2 : ℝ) ^ Rs - 1|
  set lT := |beta0| * (16 * (N : ℝ) ^ 2 * |a0|) / (2 : ℝ) ^ Rs
  set bGX := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (16 * (N : ℝ) ^ 2 * |ai i|)
  set lGX := ∑ i : Fin M, |beta i / (K i + 1) * K i| * (32 * (N : ℝ) ^ 2 * (ai i) ^ 2)
  set bgx0 := 16 * (N : ℝ) ^ 2 * |a0|
  set lgx0 := 32 * (N : ℝ) ^ 2 * a0 ^ 2
  set lHX := ∑ i : Fin M, |(beta i / (K i + 1)) ^ 2 * K i| * (32 * (N : ℝ) ^ 2 * (ai i) ^ 2)
  let A := fun x : EuclideanSpace ℝ (Fin N) ↦
    ∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)
  let GX := fun x : EuclideanSpace ℝ (Fin N) ↦
    ∑ i : Fin M, (beta i / (K i + 1) * K i) • gradXBeamGain lam (theta i) w x
  let HX := fun x : EuclideanSpace ℝ (Fin N) ↦
    ∑ i : Fin M, ((beta i / (K i + 1)) ^ 2 * K i) • gradXBeamGain lam (theta i) w x
  let T := fun x : EuclideanSpace ℝ (Fin N) ↦ outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x
  have hA_bd : ∀ x, |A x| ≤ bA := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)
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
  have hA_lip : |A x₁ - A x₂| ≤ lA * ‖x₁ - x₂‖ := by
    simp only [A, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x₁) w + 1) -
          beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x₂) w + 1) =
        (beta i / (K i + 1) * K i) * (beamGain (steeringVec lam (theta i) x₁) w -
          beamGain (steeringVec lam (theta i) x₂) w) := by ring
    rw [hsub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_beamGain_steeringVec_sub_le lam (theta i) hw x₁ x₂)
      (abs_nonneg _)
  have hT_bd : ∀ x, |T x| ≤ bT := fun x ↦ by
    simp only [T, outageThreshold_eq_simp hPa.ne' hsig.ne']
    refine (abs_add_le (beamGain (mainChannel beta0 lam theta0 x) w / (2 : ℝ) ^ Rs)
      (sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1))).trans (add_le_add ?_ (by rw [abs_mul]))
    rw [abs_div, abs_of_nonneg (beamGain_nonneg _ _), abs_of_pos h2pos]
    have hg0 : beamGain (mainChannel beta0 lam theta0 x) w ≤ |beta0| * (N : ℝ) :=
      (beamGain_le_sum_normSq_mul_normSq _ w).trans ((mul_le_mul
        (sum_normSq_mainChannel_le beta0 lam theta0 x) hwsq
        (sq_nonneg _) (by positivity)).trans_eq (mul_one _))
    exact div_le_div_of_nonneg_right hg0 h2pos.le
  have hT_lip : |T x₁ - T x₂| ≤ lT * ‖x₁ - x₂‖ := by
    simp only [T, outageThreshold_eq_simp hPa.ne' hsig.ne']
    have hsub : beamGain (mainChannel beta0 lam theta0 x₁) w / (2 : ℝ) ^ Rs +
          sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1) -
          (beamGain (mainChannel beta0 lam theta0 x₂) w / (2 : ℝ) ^ Rs +
            sigmaSq / Pa * (1 / (2 : ℝ) ^ Rs - 1)) =
        beta0 * (beamGain (steeringVec lam theta0 x₁) w -
          beamGain (steeringVec lam theta0 x₂) w) / (2 : ℝ) ^ Rs := by
      rw [beamGain_mainChannel_eq hb0, beamGain_mainChannel_eq hb0]; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos h2pos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_beamGain_steeringVec_sub_le lam theta0 hw x₁ x₂) (abs_nonneg _)) h2pos.le).trans_eq
      (by dsimp only [lT]; ring)
  have hGX_bd : ‖GX x₁‖ ≤ bGX := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_gradXBeamGain_le lam (theta i) hw x₁) (abs_nonneg _)
  have hGX_lip : ‖GX x₁ - GX x₂‖ ≤ lGX * ‖x₁ - x₂‖ := by
    simp only [GX, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gradXBeamGain_sub_le lam (theta i) hw x₁ x₂)
      (abs_nonneg _)
  have hHX_lip : ‖HX x₁ - HX x₂‖ ≤ lHX * ‖x₁ - x₂‖ := by
    simp only [HX, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gradXBeamGain_sub_le lam (theta i) hw x₁ x₂)
      (abs_nonneg _)
  have ht1 : ‖T x₁ • GX x₁ - T x₂ • GX x₂‖ ≤ (lT * bGX + bT * lGX) * ‖x₁ - x₂‖ :=
    norm_smul_sub_smul_le (by positivity) (by positivity) (norm_nonneg _)
      (hT_bd x₂) hT_lip hGX_bd hGX_lip
  have ht2 : ‖(A x₁ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₁ -
        (A x₂ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₂‖ ≤
      (lA * |beta0| / (2 : ℝ) ^ Rs * bgx0 + bA * |beta0| / (2 : ℝ) ^ Rs * lgx0) *
        ‖x₁ - x₂‖ :=
    norm_smul_sub_smul_le (by positivity) (by positivity) (norm_nonneg _)
      (by
        rw [abs_div, abs_mul, abs_of_pos h2pos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hA_bd x₂) (abs_nonneg beta0)) h2pos.le)
      (by
        have heq : A x₁ * beta0 / (2 : ℝ) ^ Rs - A x₂ * beta0 / (2 : ℝ) ^ Rs =
            (A x₁ - A x₂) * beta0 / (2 : ℝ) ^ Rs := by ring
        rw [heq, abs_div, abs_mul, abs_of_pos h2pos]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_lip (abs_nonneg beta0)) h2pos.le).trans_eq (by ring))
      (norm_gradXBeamGain_le lam theta0 hw x₁) (norm_gradXBeamGain_sub_le lam theta0 hw x₁ x₂)
  have ht3 : ‖(2 * kappa * A x₁) • GX x₁ - (2 * kappa * A x₂) • GX x₂‖ ≤
      (2 * |kappa| * (lA * bGX + bA * lGX)) * ‖x₁ - x₂‖ := by
    have h := norm_smul_sub_smul_le (a := 2 * kappa * A x₁) (b := 2 * kappa * A x₂)
      (Ma := 2 * |kappa| * bA) (La := 2 * |kappa| * lA) (Mv := bGX) (Lv := lGX)
      (by positivity) (by positivity) (norm_nonneg _)
      (by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left (hA_bd x₂)
          (mul_nonneg two_pos.le (abs_nonneg kappa))).trans_eq (by ring))
      (by
        rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left hA_lip
          (mul_nonneg two_pos.le (abs_nonneg kappa))).trans_eq (by ring))
      hGX_bd hGX_lip
    refine h.trans_eq (by ring)
  have ht4 : ‖(2 * rho) • HX x₁ - (2 * rho) • HX x₂‖ ≤ (2 * |rho| * lHX) * ‖x₁ - x₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hHX_lip
      (mul_nonneg two_pos.le (abs_nonneg rho))).trans_eq (by ring)
  have hgrad_diff : ‖gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x₁ -
        gradXFeasibility kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x₂‖ ≤
      ((lT * bGX + bT * lGX) + (lA * |beta0| / (2 : ℝ) ^ Rs * bgx0 +
          bA * |beta0| / (2 : ℝ) ^ Rs * lgx0) +
        2 * |kappa| * (lA * bGX + bA * lGX) + 2 * |rho| * lHX) * ‖x₁ - x₂‖ := by
    simp only [gradXFeasibility_def]
    change ‖(T x₁ • GX x₁ + (A x₁ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₁ -
        (2 * kappa * A x₁) • GX x₁ - (2 * rho) • HX x₁) -
      (T x₂ • GX x₂ + (A x₂ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₂ -
        (2 * kappa * A x₂) • GX x₂ - (2 * rho) • HX x₂)‖ ≤ _
    have hsplit : (T x₁ • GX x₁ +
          (A x₁ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₁ -
          (2 * kappa * A x₁) • GX x₁ - (2 * rho) • HX x₁) -
        (T x₂ • GX x₂ +
          (A x₂ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₂ -
          (2 * kappa * A x₂) • GX x₂ - (2 * rho) • HX x₂) =
        ((T x₁ • GX x₁ - T x₂ • GX x₂) +
          ((A x₁ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₁ -
            (A x₂ * beta0 / (2 : ℝ) ^ Rs) • gradXBeamGain lam theta0 w x₂)) -
          ((2 * kappa * A x₁) • GX x₁ - (2 * kappa * A x₂) • GX x₂) -
          ((2 * rho) • HX x₁ - (2 * rho) • HX x₂) := by abel
    rw [hsplit]
    have hbd := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
    exact hbd.trans_eq (by ring)
  have hcoe : ((gradXFeasibilityLip N kappa rho Pa sigmaSq Rs beta0 theta0 lam
        K beta theta : ℝ≥0) : ℝ) =
      (lT * bGX + bT * lGX) + (lA * |beta0| / (2 : ℝ) ^ Rs * bgx0 +
          bA * |beta0| / (2 : ℝ) ^ Rs * lgx0) +
        2 * |kappa| * (lA * bGX + bA * lGX) + 2 * |rho| * lHX := by
    rw [gradXFeasibilityLip]
    exact Real.coe_toNNReal _ (by positivity)
  rw [hcoe]
  exact hgrad_diff

end Papers.arxiv_2404_03395

end

end
