/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.InnerSVRGMeasures
public import Papers.arxiv_2402_02356.InnerSVRGTrace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# SVRG Inner-Loop Consensus Energy and Geometric Recurrence (`arXiv:2402.02356v1`)

Proves the expected estimator-difference bound (`expected_v_diff_sq_le`), the coupled consensus
recurrence `innerConsensusStep_le`, and the geometric-epoch consensus lemmas (`inner_lemma_1`,
`inner_exit_consensus_le`).

## Main declarations

* `expected_v_diff_sq_le`: expected squared increment `𝔼[‖v^{t+1} - v^t‖²]` bounded with `P.ℓ₂²`
  off consensus and `P.ℓ₁ * P.ℓ₂` on average-iterate differences `w̄^k - w̄^0`.
* `innerConsensusErr`, `innerConsensusErr_def`, `innerConsensusErr_nonneg`,
  `innerConsensusErr_zero_le`, `innerConsensusStep_le`: coupled consensus potential
  `Z t = 𝔼[‖w^t - 1 w̄^t‖² + η² ‖s^t - 1 s̄^t‖²]` and `1 / 2`-contractive recurrence.
* `inner_lemma_1`: geometric-horizon consensus bound without `1 - p` division (valid at `p = 1`).
* `inner_exit_consensus_le`: expected exit iterate consensus bound `𝔼[‖w^{T+1} - 1 w̄^{T+1}‖²]`.

## Source correspondence

* `appendix.tex:171-216`: `expected_v_diff_sq_le`.
* `appendix.tex:218-278, 281-344`: `innerConsensusStep_le`,
  `inner_lemma_1`.
* `appendix.tex:690-693, 1244-1250`: `inner_exit_consensus_le`.

## Formalization Notes

* `appendix.tex:205-215`: replaces invalid off-consensus `ℓ₁ ℓ₂` by `P.ℓ₂²`, retaining
  `P.ℓ₁ * P.ℓ₂` on average iterates `w̄^k - w̄^0`.
* `appendix.tex:17, 278, 336-341`: eliminates `1 - p` in denominators so `inner_lemma_1` holds
  for all `p ∈ (0, 1]` including `p = 1`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section ConsensusRecurrence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma norm_add_three_sq_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma expected_gradEst_sub_mu_sq_le (P : ProblemSpec H m n) {b : ℕ} (hb : 0 < b)
    (muVec w0 w1 : PiLp 2 fun _ : Fin m ↦ H) :
    ∫ B, ‖innerGradEst P b muVec w0 w1 B - muVec‖ ^ 2 ∂unifBatchMeasure m b n ≤
      3 * P.ℓ₂ ^ 2 * ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w1)‖ ^ 2 +
        3 * P.ℓ₁ * P.ℓ₂ * m * ‖TauCeti.finiteMean ℝ w1 - TauCeti.finiteMean ℝ w0‖ ^ 2 +
        3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 := by
  set w1Bar := TauCeti.finiteMean ℝ w1
  set w0Bar := TauCeti.finiteMean ℝ w0
  have hnorm : ∀ B : Fin m → Fin b → Fin n,
      ‖innerGradEst P b muVec w0 w1 B - muVec‖ ^ 2 =
        ∑ i : Fin m,
          ‖(b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp i (B i r) (w1 i) - P.gComp i (B i r) (w0 i))‖ ^ 2 :=
    fun B ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [innerGradEst_apply]
  simp_rw [hnorm]
  have h1 := integral_unifBatchMeasure_agent_sq_le hb P.hn
    (fun i j ↦ P.gComp i j (w1 i) - P.gComp i j (w0 i))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hpt : ∀ i : Fin m, ∀ j : Fin n,
      ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
        3 * ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 +
          3 * ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2 +
          3 * ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 := fun i j ↦ by
    have hsplit : P.gComp i j (w1 i) - P.gComp i j (w0 i) =
        (P.gComp i j (w1 i) - P.gComp i j w1Bar) +
          (P.gComp i j w1Bar - P.gComp i j w0Bar) +
          (P.gComp i j w0Bar - P.gComp i j (w0 i)) := by abel
    rw [hsplit]
    exact norm_add_three_sq_le _ _ _
  have hsum_ij :
      ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
      3 * P.ℓ₂ ^ 2 * ∑ i : Fin m, ‖w1 i - w1Bar‖ ^ 2 +
        3 * m * ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2) +
        3 * P.ℓ₂ ^ 2 * ∑ i : Fin m, ‖w0 i - w0Bar‖ ^ 2 := by
    have hle : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖P.gComp i j (w1 i) - P.gComp i j (w0 i)‖ ^ 2 ≤
        ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          (3 * ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 +
            3 * ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2 +
            3 * ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt i j)
          (inv_nonneg.mpr hn_pos.le)
    have hsplit_sum : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          (3 * ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 +
            3 * ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2 +
            3 * ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2) =
        3 * (∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2) +
          3 * (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖P.gComp i j w1Bar - P.gComp i j w0Bar‖ ^ 2) +
          3 * (∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
      field_simp [hm_pos.ne']
    have h1_lip : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 ≤
        P.ℓ₂ ^ 2 * ∑ i : Fin m, ‖w1 i - w1Bar‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcomp : ∑ j : Fin n, ‖P.gComp i j (w1 i) - P.gComp i j w1Bar‖ ^ 2 ≤
          ∑ _j : Fin n, (P.ℓ₂ * ‖w1 i - w1Bar‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((P.hcomp_smooth i j).norm_grad_sub_le P.hℓ₁_le_ℓ₂ (w1 i) w1Bar) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow] at hcomp
      have hmul := mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hn_pos.le)
      refine hmul.trans_eq ?_
      field_simp [hn_pos.ne']
    have h0_lip : ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n,
          ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 ≤
        P.ℓ₂ ^ 2 * ∑ i : Fin m, ‖w0 i - w0Bar‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcomp : ∑ j : Fin n, ‖P.gComp i j w0Bar - P.gComp i j (w0 i)‖ ^ 2 ≤
          ∑ _j : Fin n, (P.ℓ₂ * ‖w0 i - w0Bar‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [norm_sub_rev (w0 i) w0Bar]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((P.hcomp_smooth i j).norm_grad_sub_le P.hℓ₁_le_ℓ₂ w0Bar (w0 i)) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow] at hcomp
      have hmul := mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hn_pos.le)
      refine hmul.trans_eq ?_
      field_simp [hn_pos.ne']
    linarith [hle, hsplit_sum, h1_lip, h0_lip]
  have havg := avg_sq_norm_compGrad_sub_le P w1Bar w0Bar
  have hw1_norm :
      ‖w1 - WithLp.toLp 2 (fun _ : Fin m ↦ w1Bar)‖ ^ 2 = ∑ i : Fin m, ‖w1 i - w1Bar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hw0_norm :
      ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 = ∑ i : Fin m, ‖w0 i - w0Bar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [hw1_norm, hw0_norm]
  nlinarith [h1, hsum_ij, havg]

/-- **Expected gradient-estimator increment (`appendix.tex:171-216`)**:
`𝔼[‖v^{t+1} - v^t‖²]` bounded with `P.ℓ₂²` on consensus errors and `P.ℓ₁ * P.ℓ₂ * m` on
`w̄^t - w̄^0` and `w̄^{t+1} - w̄^0`. -/
theorem expected_v_diff_sq_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (M : ℕ) {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) :
    let ρ := fastMixRate P.hW_gm M
    let w := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ)
    let s := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ)
    let wBar := fun k ξ ↦ TauCeti.finiteMean ℝ (w ξ k)
    let w0Bar := TauCeti.finiteMean ℝ w0
    ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t‖ ^ 2
        ∂unifTapeMeasure (t + 2) m b n ≤
      6 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) *
          ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
        48 * P.ℓ₂ ^ 2 * ρ ^ 2 * η ^ 2 *
          ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖s ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s ξ t))‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
        12 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 +
        6 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
            (‖wBar t ξ - w0Bar‖ ^ 2 + ‖wBar (t + 1) ξ - w0Bar‖ ^ 2)
            ∂unifTapeMeasure (t + 1) m b n := by
  intro ρ w s wBar w0Bar
  have := isProbabilityMeasure_unifTapeMeasure (t + 2) m b P.hn
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hsplit_pt : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
      ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t‖ ^ 2 ≤
        2 * ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec‖ ^ 2 +
          2 * ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec‖ ^ 2 := fun ξ ↦ by
    have heq : innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t =
        (innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec) -
          (innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec) := by abel
    rw [heq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec)
      (innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec)) 2
    nlinarith [sq_nonneg (‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec‖ -
      ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec‖)]
  have h_int_split :
      ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
            innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t‖ ^ 2
          ∂unifTapeMeasure (t + 2) m b n ≤
        2 * ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n +
          2 * ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n := by
    have hm1 := integral_mono (μ := unifTapeMeasure (t + 2) m b n)
      Integrable.of_finite Integrable.of_finite hsplit_pt
    rwa [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul] at hm1
  have hterm1 :
      ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) - muVec‖ ^ 2
          ∂unifTapeMeasure (t + 2) m b n ≤
        3 * P.ℓ₂ ^ 2 * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖w ξ₀ (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1) ξ₀)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
          3 * P.ℓ₁ * P.ℓ₂ * m * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖wBar (t + 1) ξ₀ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
    rw [integral_unifTapeMeasure_succ (t + 1) m b P.hn]
    have hinner : ∀ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ∫ B, ‖innerV P η hη.le M b w0 sInit muVec
              (padTape P.hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B)) (t + 1) -
            muVec‖ ^ 2 ∂unifBatchMeasure m b n ≤
          3 * P.ℓ₂ ^ 2 * ‖w ξ₀ (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1) ξ₀)‖ ^ 2 +
            3 * P.ℓ₁ * P.ℓ₂ * m * ‖wBar (t + 1) ξ₀ - w0Bar‖ ^ 2 +
            3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := fun ξ₀ ↦ by
      have heq_v : ∀ B : Fin m → Fin b → Fin n,
          innerV P η hη.le M b w0 sInit muVec
              (padTape P.hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B)) (t + 1) =
            innerGradEst P b muVec w0 (w ξ₀ (t + 1)) B := fun B ↦ by
        rw [innerV_succ, padTape_snoc_last,
          (innerState_padTape_snoc P η hη.le M b w0 sInit muVec ξ₀ B).1]
      simp_rw [heq_v]
      exact expected_gradEst_sub_mu_sq_le P hb muVec w0 (w ξ₀ (t + 1))
    have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
      Integrable.of_finite Integrable.of_finite hinner
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hterm2 :
      ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec‖ ^ 2
          ∂unifTapeMeasure (t + 2) m b n ≤
        3 * P.ℓ₂ ^ 2 * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖w ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ₀)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
          3 * P.ℓ₁ * P.ℓ₂ * m * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖wBar t ξ₀ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
    have hprefix : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t =
          innerV P η hη.le M b w0 sInit muVec (padTape P.hn (fun j ↦ ξ j.castSucc)) t := by
      intro ξ
      refine ((innerState_congr P η hη.le M b w0 sInit muVec t
        (fun a ha ↦ ?_)).2 (fun a ha ↦ ?_)).2
      · rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt ha)),
          padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) (Nat.lt_succ_of_lt ha)]
        rfl
      · have hlt : a < t + 1 := Nat.lt_succ_of_le ha
        rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt hlt),
          padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) hlt]
        rfl
    have hcast :
        ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t - muVec‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n =
          ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ₀) t - muVec‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n := by
      simp_rw [hprefix]
      exact integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
        (fun ξ₀ ↦ ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ₀) t - muVec‖ ^ 2)
    rw [hcast]
    cases t with
    | zero =>
      simp only [innerV_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      have h1 : 0 ≤ 3 * P.ℓ₂ ^ 2 * ∫ ξ₀ : Fin 1 → Fin m → Fin b → Fin n,
          ‖w ξ₀ 0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar 0 ξ₀)‖ ^ 2 ∂unifTapeMeasure 1 m b n :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h2 : 0 ≤ 3 * P.ℓ₁ * P.ℓ₂ * m * ∫ ξ₀ : Fin 1 → Fin m → Fin b → Fin n,
          ‖wBar 0 ξ₀ - w0Bar‖ ^ 2 ∂unifTapeMeasure 1 m b n :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hℓ₁_nonneg) P.hℓ₂_pos.le)
          (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h3 : 0 ≤ 3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
        positivity
      linarith
    | succ k =>
      have := isProbabilityMeasure_unifTapeMeasure (k + 2) m b P.hn
      have := isProbabilityMeasure_unifTapeMeasure (k + 1) m b P.hn
      rw [integral_unifTapeMeasure_succ (k + 1) m b P.hn]
      have hinner : ∀ ξ₁ : Fin (k + 1) → Fin m → Fin b → Fin n,
          ∫ B, ‖innerV P η hη.le M b w0 sInit muVec
                (padTape P.hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₁ B)) (k + 1) -
              muVec‖ ^ 2 ∂unifBatchMeasure m b n ≤
            3 * P.ℓ₂ ^ 2 * ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₁) (k + 1) -
                  WithLp.toLp 2 (fun _ : Fin m ↦
                    TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                      (padTape P.hn ξ₁) (k + 1)))‖ ^ 2 +
              3 * P.ℓ₁ * P.ℓ₂ * m *
                ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                  (padTape P.hn ξ₁) (k + 1)) - w0Bar‖ ^ 2 +
              3 * P.ℓ₂ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := fun ξ₁ ↦ by
        have heq_v : ∀ B : Fin m → Fin b → Fin n,
            innerV P η hη.le M b w0 sInit muVec
                (padTape P.hn (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₁ B)) (k + 1) =
              innerGradEst P b muVec w0
                (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₁) (k + 1)) B := fun B ↦ by
          rw [innerV_succ, padTape_snoc_last,
            (innerState_padTape_snoc P η hη.le M b w0 sInit muVec ξ₁ B).1]
        simp_rw [heq_v]
        exact expected_gradEst_sub_mu_sq_le P hb muVec w0 _
      have hm := integral_mono (μ := unifTapeMeasure (k + 1) m b n)
        Integrable.of_finite Integrable.of_finite hinner
      rw [integral_add Integrable.of_finite (integrable_const _),
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hm
      have hcast_w : ∀ ξ₀ : Fin (k + 2) → Fin m → Fin b → Fin n,
          innerW P η hη.le M b w0 sInit muVec (padTape P.hn (fun j ↦ ξ₀ j.castSucc)) (k + 1) =
            w ξ₀ (k + 1) := fun ξ₀ ↦ by
        refine (innerState_congr P η hη.le M b w0 sInit muVec (k + 1) fun a ha ↦ ?_).1
        rw [padTape_of_lt P.hn (fun j ↦ ξ₀ j.castSucc) ha,
          padTape_of_lt P.hn ξ₀ (Nat.lt_succ_of_lt ha)]
        rfl
      have hlift1 :
          ∫ ξ₁ : Fin (k + 1) → Fin m → Fin b → Fin n,
              ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₁) (k + 1) -
                WithLp.toLp 2 (fun _ : Fin m ↦
                  TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                    (padTape P.hn ξ₁) (k + 1)))‖ ^ 2
              ∂unifTapeMeasure (k + 1) m b n =
            ∫ ξ₀ : Fin (k + 2) → Fin m → Fin b → Fin n,
              ‖w ξ₀ (k + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (k + 1) ξ₀)‖ ^ 2
              ∂unifTapeMeasure (k + 2) m b n := by
        rw [← integral_unifTapeMeasure_castSucc (k + 1) m b P.hn
          (fun ξ₁ ↦ ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₁) (k + 1) -
            WithLp.toLp 2 (fun _ : Fin m ↦
              TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                (padTape P.hn ξ₁) (k + 1)))‖ ^ 2)]
        refine integral_congr_ae (ae_of_all _ fun ξ₀ ↦ ?_)
        dsimp only
        rw [hcast_w ξ₀]
      have hlift2 :
          ∫ ξ₁ : Fin (k + 1) → Fin m → Fin b → Fin n,
              ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                (padTape P.hn ξ₁) (k + 1)) - w0Bar‖ ^ 2
              ∂unifTapeMeasure (k + 1) m b n =
            ∫ ξ₀ : Fin (k + 2) → Fin m → Fin b → Fin n,
              ‖wBar (k + 1) ξ₀ - w0Bar‖ ^ 2 ∂unifTapeMeasure (k + 2) m b n := by
        rw [← integral_unifTapeMeasure_castSucc (k + 1) m b P.hn
          (fun ξ₁ ↦ ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
            (padTape P.hn ξ₁) (k + 1)) - w0Bar‖ ^ 2)]
        refine integral_congr_ae (ae_of_all _ fun ξ₀ ↦ ?_)
        dsimp only
        rw [hcast_w ξ₀]
      rwa [hlift1, hlift2] at hm
  have hw_step :
      ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ₀ (t + 1) - WithLp.toLp 2 (fun _ : Fin m ↦ wBar (t + 1) ξ₀)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n ≤
        8 * ρ ^ 2 * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖w ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ₀)‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n +
          8 * ρ ^ 2 * η ^ 2 * ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖s ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s ξ₀ t))‖ ^ 2
            ∂unifTapeMeasure (t + 1) m b n := by
    have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
      Integrable.of_finite Integrable.of_finite
      (fun ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
        innerW_consensus_sq_le P hη M b w0 sInit muVec (padTape P.hn ξ₀) t)
    rwa [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hm
  have hsum_bars :
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          (‖wBar t ξ - w0Bar‖ ^ 2 + ‖wBar (t + 1) ξ - w0Bar‖ ^ 2)
          ∂unifTapeMeasure (t + 1) m b n =
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖wBar t ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
            ‖wBar (t + 1) ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n :=
    integral_add Integrable.of_finite Integrable.of_finite
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 2))
  have hwm := mul_le_mul_of_nonneg_left hw_step (by positivity : 0 ≤ 6 * P.ℓ₂ ^ 2)
  have hr1 : 6 * P.ℓ₂ ^ 2 * (8 * ρ ^ 2 *
        ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ₀)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n +
      8 * ρ ^ 2 * η ^ 2 *
        ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖s ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s ξ₀ t))‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n) =
      48 * P.ℓ₂ ^ 2 * ρ ^ 2 *
        ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ₀)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n +
      48 * P.ℓ₂ ^ 2 * ρ ^ 2 * η ^ 2 *
        ∫ ξ₀ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖s ξ₀ t - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s ξ₀ t))‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n := by ring
  have hr2 : 6 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) *
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n =
      6 * P.ℓ₂ ^ 2 *
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n +
      48 * P.ℓ₂ ^ 2 * ρ ^ 2 *
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n := by ring
  have hr3 : 6 * P.ℓ₁ * P.ℓ₂ * ↑m *
        (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n, ‖wBar t ξ - w0Bar‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n +
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n, ‖wBar (t + 1) ξ - w0Bar‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n) =
      6 * P.ℓ₁ * P.ℓ₂ * ↑m *
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n, ‖wBar t ξ - w0Bar‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n +
      6 * P.ℓ₁ * P.ℓ₂ * ↑m *
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n, ‖wBar (t + 1) ξ - w0Bar‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n := by ring
  rw [hr1] at hwm
  rw [hr2, hsum_bars, hr3]
  linarith [h_int_split, hcomb, hwm]

/-- Coupled inner-loop consensus potential at step `t`:
`Z t = 𝔼[‖w^t - 1 w̄^t‖² + η² ‖s^t - 1 s̄^t‖²]` over `unifTapeMeasure (t + 1) m b n`. -/
def innerConsensusErr (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) : ℝ :=
  ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
    (‖innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) t -
        WithLp.toLp 2 (fun _ : Fin m ↦
          TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) t))‖ ^ 2 +
      η ^ 2 * ‖innerS P η hη M b w0 sInit muVec (padTape P.hn ξ) t -
        WithLp.toLp 2 (fun _ : Fin m ↦
          TauCeti.finiteMean ℝ (innerS P η hη M b w0 sInit muVec (padTape P.hn ξ) t))‖ ^ 2)
    ∂unifTapeMeasure (t + 1) m b n

/-- Defining formula for `innerConsensusErr`. -/
theorem innerConsensusErr_def (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) :
    innerConsensusErr P η hη M b w0 sInit muVec t =
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        (‖innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) t -
            WithLp.toLp 2 (fun _ : Fin m ↦
              TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) t))‖ ^ 2 +
          η ^ 2 * ‖innerS P η hη M b w0 sInit muVec (padTape P.hn ξ) t -
            WithLp.toLp 2 (fun _ : Fin m ↦
              TauCeti.finiteMean ℝ (innerS P η hη M b w0 sInit muVec (padTape P.hn ξ) t))‖ ^ 2)
        ∂unifTapeMeasure (t + 1) m b n := by rfl

/-- Nonnegativity of `innerConsensusErr`. -/
theorem innerConsensusErr_nonneg (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) :
    0 ≤ innerConsensusErr P η hη M b w0 sInit muVec t := by
  rw [innerConsensusErr_def]
  exact integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Initial consensus potential bound in terms of `(w0, sInit)`:
`innerConsensusErr ... 0 ≤ ‖w0 - 1 w̄^0‖² + ρ² η² ‖sInit - 1 s̄Init‖²`. -/
theorem innerConsensusErr_zero_le (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η) (M b : ℕ)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) :
    innerConsensusErr P η hη M b w0 sInit muVec 0 ≤
      ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        fastMixRate P.hW_gm M ^ 2 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 := by
  have := P.hW_gm
  have := isProbabilityMeasure_unifTapeMeasure 1 m b P.hn
  rw [innerConsensusErr_def]
  simp_rw [innerW_zero, innerS_zero, finiteMean_fastMix]
  rw [integral_const, probReal_univ, one_smul]
  have hmix := norm_fastMix_sub_mean_sq_le P.hW_gm P.hm sInit M
  nlinarith [sq_nonneg η, hmix]

/-- One-step `1 / 2`-contractive recurrence for `innerConsensusErr`: when
`ρ² * (40 + 128 * η² * P.ℓ₂²) ≤ 1`,
`Z (t + 1) ≤ (1 / 2) * Z t + 24 ρ² η² ℓ₂² ‖w0 - 1 w̄^0‖² + 12 ρ² η² ℓ₁ ℓ₂ m (D t + D (t + 1))`. -/
theorem innerConsensusStep_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (M : ℕ) {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1) (t : ℕ) :
    let ρ := fastMixRate P.hW_gm M
    let D := fun k : ℕ ↦
      ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (k + 1) m b n
    innerConsensusErr P η hη.le M b w0 sInit muVec (t + 1) ≤
      (1 / 2 : ℝ) * innerConsensusErr P η hη.le M b w0 sInit muVec t +
        24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * (D t + D (t + 1)) := by
  intro ρ D
  set w := fun (k : ℕ) (ξ : Fin (k + 1) → Fin m → Fin b → Fin n) ↦
    innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k
  set s := fun (k : ℕ) (ξ : Fin (k + 1) → Fin m → Fin b → Fin n) ↦
    innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k
  set W : ℕ → ℝ := fun k ↦
    ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      ‖w k ξ - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (w k ξ))‖ ^ 2
      ∂unifTapeMeasure (k + 1) m b n
  set S : ℕ → ℝ := fun k ↦
    ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      ‖s k ξ - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s k ξ))‖ ^ 2
      ∂unifTapeMeasure (k + 1) m b n
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (unifTapeMeasure (k + 1) m b n) :=
    fun k ↦ isProbabilityMeasure_unifTapeMeasure (k + 1) m b P.hn
  have := hprob t
  have := hprob (t + 1)
  have hW_nn : 0 ≤ W t := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S t := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_eq : ∀ k : ℕ, innerConsensusErr P η hη.le M b w0 sInit muVec k = W k + η ^ 2 * S k :=
    fun k ↦ by
      have := hprob k
      rw [innerConsensusErr_def, integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul]
  have hW_step : W (t + 1) ≤ 8 * ρ ^ 2 * W t + 8 * ρ ^ 2 * η ^ 2 * S t := by
    have hm := integral_mono (μ := unifTapeMeasure (t + 2) m b n)
      Integrable.of_finite Integrable.of_finite
      (fun ξ : Fin (t + 2) → Fin m → Fin b → Fin n ↦
        innerW_consensus_sq_le P hη M b w0 sInit muVec (padTape P.hn ξ) t)
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hm
    have hcast_w :
        ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t -
              WithLp.toLp 2 (fun _ : Fin m ↦
                TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                  (padTape P.hn ξ) t))‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n = W t := by
      have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t =
            innerW P η hη.le M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) t :=
        fun ξ ↦ (innerState_congr P η hη.le M b w0 sInit muVec t fun a ha ↦ by
          rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt ha)),
            padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) (Nat.lt_succ_of_lt ha)]
          rfl).1
      simp_rw [hcongr]
      exact integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
        (fun ξ₀ ↦ ‖w t ξ₀ - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (w t ξ₀))‖ ^ 2)
    have hcast_s :
        ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t -
              WithLp.toLp 2 (fun _ : Fin m ↦
                TauCeti.finiteMean ℝ (innerS P η hη.le M b w0 sInit muVec
                  (padTape P.hn ξ) t))‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n = S t := by
      have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t =
            innerS P η hη.le M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) t :=
        fun ξ ↦ ((innerState_congr P η hη.le M b w0 sInit muVec t fun a ha ↦ by
          rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt ha)),
            padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) (Nat.lt_succ_of_lt ha)]
          rfl).2 fun a ha ↦ by
            have hlt : a < t + 1 := Nat.lt_succ_of_le ha
            rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt hlt),
              padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) hlt]
            rfl).1
      simp_rw [hcongr]
      exact integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
        (fun ξ₀ ↦ ‖s t ξ₀ - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s t ξ₀))‖ ^ 2)
    rwa [hcast_w, hcast_s] at hm
  have hS_step : S (t + 1) ≤ 2 * ρ ^ 2 * S t +
      2 * ρ ^ 2 * ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        ‖innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          innerV P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t‖ ^ 2
        ∂unifTapeMeasure (t + 2) m b n := by
    have hm := integral_mono (μ := unifTapeMeasure (t + 2) m b n)
      Integrable.of_finite Integrable.of_finite
      (fun ξ : Fin (t + 2) → Fin m → Fin b → Fin n ↦
        innerS_consensus_sq_le P hη.le M b w0 sInit muVec (padTape P.hn ξ) t)
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hm
    have hcast_s :
        ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
            ‖innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t -
              WithLp.toLp 2 (fun _ : Fin m ↦
                TauCeti.finiteMean ℝ (innerS P η hη.le M b w0 sInit muVec
                  (padTape P.hn ξ) t))‖ ^ 2
            ∂unifTapeMeasure (t + 2) m b n = S t := by
      have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
          innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t =
            innerS P η hη.le M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) t :=
        fun ξ ↦ ((innerState_congr P η hη.le M b w0 sInit muVec t fun a ha ↦ by
          rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt ha)),
            padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) (Nat.lt_succ_of_lt ha)]
          rfl).2 fun a ha ↦ by
            have hlt : a < t + 1 := Nat.lt_succ_of_le ha
            rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt hlt),
              padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) hlt]
            rfl).1
      simp_rw [hcongr]
      exact integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
        (fun ξ₀ ↦ ‖s t ξ₀ - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (s t ξ₀))‖ ^ 2)
    rwa [hcast_s] at hm
  have hv := expected_v_diff_sq_le P hη M hb w0 sInit muVec t
  dsimp only at hv
  have hD_cast :
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          (‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t) -
              TauCeti.finiteMean ℝ w0‖ ^ 2 +
            ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1)) -
              TauCeti.finiteMean ℝ w0‖ ^ 2)
          ∂unifTapeMeasure (t + 1) m b n = D t + D (t + 1) := by
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    congr 1
    have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) =
          innerW P η hη.le M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) (t + 1) :=
      fun ξ ↦ (innerState_congr P η hη.le M b w0 sInit muVec (t + 1) fun a ha ↦ by
        rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt ha),
          padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) ha]
        rfl).1
    dsimp only [D]
    have hle := integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
      (fun ξ₀ ↦ ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ₀)
        (t + 1)) - TauCeti.finiteMean ℝ w0‖ ^ 2)
    simp_rw [← hcongr] at hle
    exact hle.symm
  rw [hD_cast] at hv
  have hS_full : η ^ 2 * S (t + 1) ≤
      12 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) * W t +
        (2 * ρ ^ 2 + 96 * ρ ^ 4 * η ^ 2 * P.ℓ₂ ^ 2) * (η ^ 2 * S t) +
        24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * (D t + D (t + 1)) := by
    have hm1 := mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ρ))
    have hm3 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg η)
    have hSη := mul_le_mul_of_nonneg_left hS_step (sq_nonneg η)
    rw [mul_add] at hSη
    have hcomb := hSη.trans (add_le_add le_rfl hm3)
    refine hcomb.trans_eq ?_
    ring
  have hρ_small : 40 * ρ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
    nlinarith [hρ, sq_nonneg ρ]
  have hcW : ρ ^ 2 * (8 + 12 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2)) ≤ (1 / 2 : ℝ) := by
    have h18 : 1 + 8 * ρ ^ 2 ≤ 2 := by linarith
    have h12 : 12 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) ≤ 24 * η ^ 2 * P.ℓ₂ ^ 2 := by
      have hnn : 0 ≤ 12 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
      nlinarith
    have hbound : 8 + 12 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) ≤ 20 + 64 * η ^ 2 * P.ℓ₂ ^ 2 := by
      have hnn : 0 ≤ η ^ 2 * P.ℓ₂ ^ 2 := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg ρ), hρ]
  have hcS : ρ ^ 2 * (10 + 96 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤ (1 / 2 : ℝ) := by
    have h96 : 96 * ρ ^ 2 ≤ 3 := by linarith
    have hbound : 10 + 96 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 20 + 64 * η ^ 2 * P.ℓ₂ ^ 2 := by
      have hnn : 0 ≤ η ^ 2 * P.ℓ₂ ^ 2 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg ρ), hρ]
  have hW_coeff :
      (8 * ρ ^ 2 + 12 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2)) * W t ≤ (1 / 2 : ℝ) * W t := by
    have heq : 8 * ρ ^ 2 + 12 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2) =
        ρ ^ 2 * (8 + 12 * η ^ 2 * P.ℓ₂ ^ 2 * (1 + 8 * ρ ^ 2)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcW hW_nn
  have hS_coeff :
      (8 * ρ ^ 2 + (2 * ρ ^ 2 + 96 * ρ ^ 4 * η ^ 2 * P.ℓ₂ ^ 2)) * (η ^ 2 * S t) ≤
        (1 / 2 : ℝ) * (η ^ 2 * S t) := by
    have heq : 8 * ρ ^ 2 + (2 * ρ ^ 2 + 96 * ρ ^ 4 * η ^ 2 * P.ℓ₂ ^ 2) =
        ρ ^ 2 * (10 + 96 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcS (mul_nonneg (sq_nonneg η) hS_nn)
  rw [hZ_eq (t + 1), hZ_eq t]
  linarith [hW_step, hS_full, hW_coeff, hS_coeff]

private lemma integrable_succ_geometricMeasure {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ}
    (hD : Integrable D (geometricMeasure p)) :
    Integrable (fun n : ℕ ↦ D (n + 1)) (geometricMeasure p) := by
  have hmu : geometricMeasure p =
      Measure.sum fun n : ℕ ↦ geometricMeasure p {n} • Measure.dirac n :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  rw [hmu, integrable_sum_dirac_iff (fun n ↦ measure_ne_top _ _)] at hD ⊢
  have hsum_D : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ := by
    refine hD.congr fun n ↦ ?_
    have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
    rw [geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn]
  have hsum_D1 : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D (n + 1)‖ := by
    have hshift : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ (n + 1) * (p : ℝ) * ‖D (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr hsum_D
    by_cases hp1 : (p : ℝ) = 1
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hp1, hn0]
    · have hpos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
      have hmul := hshift.mul_left (1 - (p : ℝ))⁻¹
      refine hmul.congr fun n ↦ ?_
      rw [pow_succ']
      field_simp [hpos.ne']
  refine hsum_D1.congr fun n ↦ ?_
  have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
  rw [geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn]

/-- **Lemma (`appendix.tex:271`, `inner_lemma_1`)**: geometric-epoch consensus bound without
`1 - p` division (valid for all `p ≠ 0`, including `p = 1`). -/
theorem inner_lemma_1 [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η) (M : ℕ)
    {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) {p : unitInterval}
    (hp : p ≠ 0) (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hZ_int : Integrable (innerConsensusErr P η hη.le M b w0 sInit muVec) (geometricMeasure p))
    (hD_int : Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p)) :
    let ρ := fastMixRate P.hW_gm M
    let Z := innerConsensusErr P η hη.le M b w0 sInit muVec
    let D := fun k : ℕ ↦
      ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (k + 1) m b n
    ∫ t, Z t ∂geometricMeasure p ≤
      (2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 +
        (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        (2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
          (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) *
          ∫ t, D (t + 1) ∂geometricMeasure p := by
  intro ρ Z D
  have hgeom_Z := geometricMeasure_integral_eq hp hZ_int
  have hgeom_D := geometricMeasure_integral_eq hp hD_int
  have hD0 : D 0 = 0 := by
    simp [D, innerW_zero]
  change _ = (1 - (p : ℝ)) * _ + (p : ℝ) * D 0 at hgeom_D
  rw [hD0, mul_zero, add_zero] at hgeom_D
  have hZ1_int : Integrable (fun t ↦ Z (t + 1)) (geometricMeasure p) :=
    integrable_succ_geometricMeasure hp hZ_int
  have hD1_int : Integrable (fun t ↦ D (t + 1)) (geometricMeasure p) :=
    integrable_succ_geometricMeasure hp hD_int
  set c₀ : ℝ := 24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 *
    ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2
  set c₁ : ℝ := 12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m
  have hstep : ∀ t : ℕ, Z (t + 1) ≤ (1 / 2 : ℝ) * Z t + c₀ + c₁ * (D t + D (t + 1)) := fun t ↦
    innerConsensusStep_le P hη M hb w0 sInit muVec hρ t
  have hrhs_int : Integrable (fun t ↦ (1 / 2 : ℝ) * Z t + c₀ + c₁ * (D t + D (t + 1)))
      (geometricMeasure p) :=
    ((hZ_int.const_mul _).add (integrable_const _)).add ((hD_int.add hD1_int).const_mul _)
  have hint := integral_mono hZ1_int hrhs_int hstep
  have hint_rhs :
      ∫ t, ((1 / 2 : ℝ) * Z t + c₀ + c₁ * (D t + D (t + 1))) ∂geometricMeasure p =
        (1 / 2 : ℝ) * ∫ t, Z t ∂geometricMeasure p + c₀ +
          c₁ * ((1 - (p : ℝ)) * ∫ t, D (t + 1) ∂geometricMeasure p +
            ∫ t, D (t + 1) ∂geometricMeasure p) := by
    have h1 : Integrable (fun t ↦ (1 / 2 : ℝ) * Z t + c₀) (geometricMeasure p) :=
      (hZ_int.const_mul _).add (integrable_const _)
    have h2 : Integrable (fun t ↦ c₁ * (D t + D (t + 1))) (geometricMeasure p) :=
      (hD_int.add hD1_int).const_mul _
    rw [integral_add h1 h2, integral_add (hZ_int.const_mul (1 / 2 : ℝ)) (integrable_const c₀),
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add hD_int hD1_int, hgeom_D]
  rw [hint_rhs] at hint
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p_pos : 0 < 1 + (p : ℝ) := by linarith [p.2.1]
  have hmul := mul_le_mul_of_nonneg_left hint h1p_nn
  have hlin : (1 + (p : ℝ)) / 2 * ∫ t, Z t ∂geometricMeasure p ≤
      (p : ℝ) * Z 0 + (1 - (p : ℝ)) * c₀ +
        (1 - (p : ℝ)) * (2 - (p : ℝ)) * c₁ * ∫ t, D (t + 1) ∂geometricMeasure p := by
    have hD_sum : (1 - (p : ℝ)) * ∫ t, D (t + 1) ∂geometricMeasure p +
        ∫ t, D (t + 1) ∂geometricMeasure p =
        (2 - (p : ℝ)) * ∫ t, D (t + 1) ∂geometricMeasure p := by ring
    rw [hD_sum] at hmul
    linarith [hgeom_Z, hmul]
  have hdiv := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / (1 + (p : ℝ)))
  refine (hdiv.trans_eq' (by field_simp [h1p_pos.ne'])).trans_eq ?_
  dsimp only [c₀, c₁]
  field_simp [h1p_pos.ne']

/-- **Expected exit-iterate consensus bound (`appendix.tex:690-693, 1244-1250`)**:
`𝔼_T[𝔼_ξ[‖w^{T+1} - 1 w̄^{T+1}‖²]]` bounded linearly in `‖w0 - 1 w̄^0‖²`, `‖sInit - 1 s̄Init‖²`,
and `𝔼_T[𝔼_ξ[‖w̄^{T+1} - w̄^0‖²]]`. -/
theorem inner_exit_consensus_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (M : ℕ) {b : ℕ} (hb : 0 < b) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) {p : unitInterval}
    (hp : p ≠ 0) (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hZ_int : Integrable (innerConsensusErr P η hη.le M b w0 sInit muVec) (geometricMeasure p))
    (hD_int : Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p)) :
    let ρ := fastMixRate P.hW_gm M
    let D := fun k : ℕ ↦
      ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (k + 1) m b n
    ∫ t : ℕ, (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          WithLp.toLp 2 (fun _ : Fin m ↦
            TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
              (padTape P.hn ξ) (t + 1)))‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n)
        ∂geometricMeasure p ≤
      11 * ρ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        8 * ρ ^ 4 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 +
        384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * ∫ t, D (t + 1) ∂geometricMeasure p := by
  intro ρ D
  set Wnext : ℕ → ℝ := fun t ↦
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
        WithLp.toLp 2 (fun _ : Fin m ↦
          TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
            (padTape P.hn ξ) (t + 1)))‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n
  have hpt : ∀ t : ℕ, Wnext t ≤ 8 * ρ ^ 2 * innerConsensusErr P η hη.le M b w0 sInit muVec t :=
    fun t ↦ by
      have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
      have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
        Integrable.of_finite Integrable.of_finite
        (fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
          innerW_consensus_sq_le P hη M b w0 sInit muVec (padTape P.hn ξ) t)
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const_mul] at hm
      rw [innerConsensusErr_def, integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul]
      linarith
  have hWnext_int : Integrable Wnext (geometricMeasure p) := by
    refine (hZ_int.const_mul (8 * ρ ^ 2)).mono'
      MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    have hnn : 0 ≤ Wnext t := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hpt t
  have h1 : ∫ t, Wnext t ∂geometricMeasure p ≤
      8 * ρ ^ 2 * ∫ t, innerConsensusErr P η hη.le M b w0 sInit muVec t ∂geometricMeasure p := by
    have h1' := integral_mono hWnext_int (hZ_int.const_mul (8 * ρ ^ 2)) hpt
    rwa [integral_const_mul] at h1'
  have h1_rhs := mul_le_mul_of_nonneg_left
    (inner_lemma_1 P hη M hb w0 sInit muVec hp hρ hZ_int hD_int)
    (by positivity : 0 ≤ 8 * ρ ^ 2)
  have h1_all := h1.trans h1_rhs
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1p_pos : 0 < 1 + (p : ℝ) := by linarith
  have hc1 : 2 * (p : ℝ) / (1 + (p : ℝ)) ≤ 1 := by
    rw [div_le_one h1p_pos]; linarith
  have hc2 : 2 * (1 - (p : ℝ)) / (1 + (p : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ h1p_pos]; linarith
  have hc3 : 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ)) ≤ 4 := by
    rw [div_le_iff₀ h1p_pos]
    nlinarith [sq_nonneg (p : ℝ)]
  have hZ0 := innerConsensusErr_zero_le P η hη.le M b w0 sInit muVec
  have hZ0_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec 0 :=
    innerConsensusErr_nonneg ..
  have hw0_nn : 0 ≤ ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 :=
    sq_nonneg _
  have hs0_nn : 0 ≤ ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 :=
    sq_nonneg _
  have hD_nn : 0 ≤ ∫ t, D (t + 1) ∂geometricMeasure p :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hb1 : (2 * (p : ℝ) / (1 + (p : ℝ))) *
      innerConsensusErr P η hη.le M b w0 sInit muVec 0 ≤
      ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        ρ ^ 2 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hc1 hZ0_nn).trans (by simpa [one_mul] using hZ0)
  have hb2 : (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) *
      ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 ≤
      48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 *
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2)
    have hm2 := mul_le_mul_of_nonneg_right (by linarith : (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) *
      (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) hw0_nn
    linarith
  have h128 : 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ 40 * ρ ^ 2 := by positivity
    nlinarith [hρ]
  have hb2' : 8 * ρ ^ 2 * (48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 3 * ρ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h128 (sq_nonneg ρ)
    linarith
  have hb3 : (2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
      (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) * ∫ t, D (t + 1) ∂geometricMeasure p ≤
      48 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * ∫ t, D (t + 1) ∂geometricMeasure p := by
    have hℓ₁ : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
    have hℓ₂ : 0 ≤ P.ℓ₂ := P.hℓ₂_pos.le
    have hm := mul_le_mul_of_nonneg_right hc3
      (by positivity : 0 ≤ 12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)
    exact mul_le_mul_of_nonneg_right (by linarith) hD_nn
  have hmul8 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb1 hb2) hb3)
    (by positivity : 0 ≤ 8 * ρ ^ 2)
  have hfin := h1_all.trans hmul8
  have h11 : 8 * ρ ^ 2 + 8 * ρ ^ 2 * (48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 11 * ρ ^ 2 := by linarith
  have h11w := mul_le_mul_of_nonneg_right h11 hw0_nn
  have hexp : 8 * ρ ^ 2 *
        ((‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
            ρ ^ 2 * η ^ 2 *
              ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2) +
          48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 *
            ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
          48 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * ∫ t, D (t + 1) ∂geometricMeasure p) =
      (8 * ρ ^ 2 + 8 * ρ ^ 2 * (48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2)) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        8 * ρ ^ 4 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 +
        384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m * ∫ t, D (t + 1) ∂geometricMeasure p := by ring
  linarith [hfin, h11w, hexp]

end ConsensusRecurrence

end Papers.arxiv_2402_02356

end
