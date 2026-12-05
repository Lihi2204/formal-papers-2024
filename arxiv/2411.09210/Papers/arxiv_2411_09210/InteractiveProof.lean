module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09210.AgnosticParity

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Classical Verification of Noisy Quantum Agnostic Parity Learning

This module formalizes Theorem 3 (`\label{Thm-IntProof}`, `main.tex:227-245`): a one-round
classical-quantum interactive proof protocol `(V, P)` for `1`-agnostic parity learning of
`τ`-Fourier-granular Boolean functions `f`, together with:
* Unconditional **soundness** (`≤ δ / 3 ≤ δ`) of the efficient classical verifier
  `parityVerifierPMF` against arbitrary computationally unbounded, full-information provers `P'`.
* **Completeness** (`≥ 1 - δ`) for both:
  1. The paper's exact efficient Theorem-1 prover (`efficientProverPMF`) for `η ≤ τ² / 10`
     (`interactive_proof_agnostic_parity_efficient`), and
  2. The literal `η ≤ ε² / 10` (in fact any `η < 1 / 2`) prover (`literalProverPMF`) matching
     `main.tex:227-234` with zero additional hypotheses (`interactive_proof_agnostic_parity`).
* A compiling counterexample (`step3_argmax_on_L_counterexample`) showing why Step 3 in
  `main.tex:241` must maximize over all `s ∈ {0, 1}ⁿ` (via `argmaxSuccinct`) rather than restricting
  to `s ∈ L`.
* Unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_*`) on the 2-bit AND
  function.

## Main definitions

* `Papers.arxiv_2411_09210.verifierStep2Samples`,
  `Papers.arxiv_2411_09210.verifierStep3Samples`: classical verifier sample counts.
* `Papers.arxiv_2411_09210.parityVerifierPMF`: one-round classical verifier `V`.
* `Papers.arxiv_2411_09210.efficientProverPMF`, `Papers.arxiv_2411_09210.literalProverPMF`:
  honest noisy quantum provers `P`.

## Main results

* `Papers.arxiv_2411_09210.parseval_verification_gap`: strict Cauchy-Schwarz Parseval gap
  `|S̃ - S| < τ² / 2`.
* `Papers.arxiv_2411_09210.parityVerifier_soundness`: unconditional soundness (`≤ δ / 3 ≤ δ`)
  against all provers `P'`.
* `Papers.arxiv_2411_09210.interactive_proof_agnostic_parity_efficient`: Theorem 3 with the
  efficient Step-1 prover (`η ≤ τ² / 10`).
* `Papers.arxiv_2411_09210.interactive_proof_agnostic_parity`: literal Theorem 3
  (`\label{Thm-IntProof}`, `η ≤ ε² / 10`).
* `Papers.arxiv_2411_09210.step3_argmax_on_L_counterexample`: counterexample to restricting the
  Step-3 argmax to `L` (`main.tex:241`).
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Step 2 Parseval Cauchy-Schwarz verification gap (`main.tex:240,244`) -/

/-- **Parseval verification gap (`main.tex:244`)**: if `|L| ≤ 2 / τ²`, `τ ∈ (0, 1]`, and `gEst`
approximates `ĝ` on `L` to within `τ³ / 8`, then `|∑_{s∈L} gEst(s)² - ∑_{s∈L} ĝ(s)²| < τ² / 2`. -/
theorem parseval_verification_gap {n : ℕ} (f : BooleanFunction n) (L : Finset (BitString n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {gEst : BitString n → ℝ}
    (hL : (L.card : ℝ) ≤ 2 / τ ^ 2)
    (happrox : ∀ s ∈ L, |gEst s - fourierHat f s| ≤ τ ^ 3 / 8) :
    |(∑ s ∈ L, gEst s ^ 2) - ∑ s ∈ L, fourierHat f s ^ 2| < (1 / 2 : ℝ) * τ ^ 2 := by
  have hsum_sq_le : (∑ s ∈ L, fourierHat f s ^ 2) ≤ 1 := by
    rw [← sum_fourierHat_sq f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _ => sq_nonneg _
  have hcs : (∑ s ∈ L, |fourierHat f s|) ^ 2 ≤ 2 / τ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq L (fun s => |fourierHat f s|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul hsum_sq_le hL (Nat.cast_nonneg _) zero_le_one |>.trans_eq
      (one_mul _))
  have hsum_abs : (∑ s ∈ L, |fourierHat f s|) ≤ 3 / (2 * τ) := by
    have hsq : (∑ s ∈ L, |fourierHat f s|) ^ 2 ≤ (3 / (2 * τ)) ^ 2 := by
      have h29 : 2 / τ ^ 2 ≤ 9 / (4 * τ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hτ0]
      have heq : (3 / (2 * τ)) ^ 2 = 9 / (4 * τ ^ 2) := by ring
      linarith
    have hnn1 : 0 ≤ ∑ s ∈ L, |fourierHat f s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ 3 / (2 * τ) := by positivity
    nlinarith
  have hdiff :
      (∑ s ∈ L, gEst s ^ 2) - ∑ s ∈ L, fourierHat f s ^ 2 =
        ∑ s ∈ L, (2 * fourierHat f s * (gEst s - fourierHat f s) +
          (gEst s - fourierHat f s) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hdiff]
  have htri :
      |∑ s ∈ L, (2 * fourierHat f s * (gEst s - fourierHat f s) +
          (gEst s - fourierHat f s) ^ 2)| ≤
      2 * (∑ s ∈ L, |fourierHat f s| * |gEst s - fourierHat f s|) +
        ∑ s ∈ L, |gEst s - fourierHat f s| ^ 2 := by
    calc
      |∑ s ∈ L, (2 * fourierHat f s * (gEst s - fourierHat f s) +
            (gEst s - fourierHat f s) ^ 2)|
          ≤ ∑ s ∈ L, |2 * fourierHat f s * (gEst s - fourierHat f s) +
              (gEst s - fourierHat f s) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ L, (2 * (|fourierHat f s| * |gEst s - fourierHat f s|) +
            |gEst s - fourierHat f s| ^ 2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have h1 := abs_add_le (2 * fourierHat f s * (gEst s - fourierHat f s))
              ((gEst s - fourierHat f s) ^ 2)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow] at h1
            linarith
      _ = 2 * (∑ s ∈ L, |fourierHat f s| * |gEst s - fourierHat f s|) +
            ∑ s ∈ L, |gEst s - fourierHat f s| ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 :
      2 * (∑ s ∈ L, |fourierHat f s| * |gEst s - fourierHat f s|) ≤ (3 / 8 : ℝ) * τ ^ 2 := by
    have h1 : (∑ s ∈ L, |fourierHat f s| * |gEst s - fourierHat f s|) ≤
        (∑ s ∈ L, |fourierHat f s|) * (τ ^ 3 / 8) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (happrox s hs) (abs_nonneg _)
    calc
      2 * (∑ s ∈ L, |fourierHat f s| * |gEst s - fourierHat f s|)
          ≤ 2 * ((∑ s ∈ L, |fourierHat f s|) * (τ ^ 3 / 8)) := by linarith
      _ ≤ 2 * ((3 / (2 * τ)) * (τ ^ 3 / 8)) := by gcongr
      _ = (3 / 8 : ℝ) * τ ^ 2 := by field_simp
  have hterm2 : (∑ s ∈ L, |gEst s - fourierHat f s| ^ 2) ≤ (1 / 32 : ℝ) * τ ^ 2 := by
    have h1 : (∑ s ∈ L, |gEst s - fourierHat f s| ^ 2) ≤
        (L.card : ℝ) * (τ ^ 3 / 8) ^ 2 := by
      calc
        _ ≤ ∑ _s ∈ L, (τ ^ 3 / 8) ^ 2 :=
            Finset.sum_le_sum fun s hs =>
              pow_le_pow_left₀ (abs_nonneg _) (happrox s hs) 2
        _ = (L.card : ℝ) * (τ ^ 3 / 8) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hτ4 : τ ^ 4 ≤ τ ^ 2 := by
      have hsq : τ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg τ]
    calc
      _ ≤ (L.card : ℝ) * (τ ^ 3 / 8) ^ 2 := h1
      _ ≤ (2 / τ ^ 2) * (τ ^ 3 / 8) ^ 2 := by gcongr
      _ = (1 / 32 : ℝ) * τ ^ 4 := by field_simp; ring
      _ ≤ (1 / 32 : ℝ) * τ ^ 2 := by linarith
  have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  linarith

/-! ### One-round classical verifier `V` (`main.tex:239-245`) -/

/-- Step-2 classical random example count `k'₂ = ⌈(128 / τ⁶) log(12 / (τ² δ))⌉ =
O(log(1 / (τ δ)) / τ⁶)` (`main.tex:240`). -/
noncomputable def verifierStep2Samples (τ δ : ℝ) : ℕ :=
  classicalEstSampleCount (2 / τ ^ 2) (τ ^ 3 / 8) (δ / 3)

/-- Step-3 classical random example count `k'₃ = ⌈(2 / ε²) log(12 / (τ² δ))⌉ =
O(log(1 / (τ δ)) / ε²)` (`main.tex:241`). -/
noncomputable def verifierStep3Samples (τ ε δ : ℝ) : ℕ :=
  classicalEstSampleCount (2 / τ ^ 2) ε (δ / 3)

theorem verifierStep2Samples_le {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (verifierStep2Samples τ δ : ℝ) ≤
      (256 * Real.log (1 / (τ * δ)) + 513) / τ ^ 6 := by
  have harg : 2 * (2 / τ ^ 2) / (δ / 3) = 12 / (τ ^ 2 * δ) := by field_simp; ring
  have hge1 : (1 : ℝ) ≤ 12 / (τ ^ 2 * δ) := by
    rw [one_le_div (by positivity)]
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog0 : 0 ≤ Real.log (12 / (τ ^ 2 * δ)) := Real.log_nonneg hge1
  have hceil : (verifierStep2Samples τ δ : ℝ) ≤
      2 * Real.log (12 / (τ ^ 2 * δ)) / (τ ^ 3 / 8) ^ 2 + 1 := by
    rw [verifierStep2Samples]
    have hnn : 0 ≤ 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / (τ ^ 3 / 8) ^ 2 := by
      rw [harg]; positivity
    have hle := classicalEstSampleCount_le hnn
    rwa [harg] at hle
  have hlog12 : Real.log 12 ≤ 4 := by
    have h12 : (12 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (12 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num) h12
    rwa [Real.log_exp] at h
  have hlog_split : Real.log (12 / (τ ^ 2 * δ)) ≤ 4 + 2 * Real.log (1 / (τ * δ)) := by
    have h1 : 12 / (τ ^ 2 * δ) = 12 * (1 / (τ * δ)) ^ 2 * δ := by field_simp
    have hle : 12 / (τ ^ 2 * δ) ≤ 12 * (1 / (τ * δ)) ^ 2 := by
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) hδ1.le
    calc
      Real.log (12 / (τ ^ 2 * δ)) ≤ Real.log (12 * (1 / (τ * δ)) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = Real.log 12 + 2 * Real.log (1 / (τ * δ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        ring
      _ ≤ 4 + 2 * Real.log (1 / (τ * δ)) := by linarith
  have hτ6 : τ ^ 6 ≤ 1 := by
    have : τ ^ 2 ≤ 1 := by nlinarith
    have : τ ^ 4 ≤ 1 := by nlinarith
    nlinarith
  have hmain : 2 * Real.log (12 / (τ ^ 2 * δ)) / (τ ^ 3 / 8) ^ 2 =
      128 * Real.log (12 / (τ ^ 2 * δ)) / τ ^ 6 := by field_simp; ring
  have h1 : 1 ≤ 1 / τ ^ 6 := by rw [one_le_div (by positivity)]; exact hτ6
  have h2 : 128 * Real.log (12 / (τ ^ 2 * δ)) / τ ^ 6 ≤
      128 * (4 + 2 * Real.log (1 / (τ * δ))) / τ ^ 6 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : 128 * (4 + 2 * Real.log (1 / (τ * δ))) / τ ^ 6 + 1 / τ ^ 6 =
      (256 * Real.log (1 / (τ * δ)) + 513) / τ ^ 6 := by ring
  linarith

theorem verifierStep3Samples_le {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (verifierStep3Samples τ ε δ : ℝ) ≤
      (4 * Real.log (1 / (τ * δ)) + 9) / ε ^ 2 := by
  have harg : 2 * (2 / τ ^ 2) / (δ / 3) = 12 / (τ ^ 2 * δ) := by field_simp; ring
  have hge1 : (1 : ℝ) ≤ 12 / (τ ^ 2 * δ) := by
    rw [one_le_div (by positivity)]
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog0 : 0 ≤ Real.log (12 / (τ ^ 2 * δ)) := Real.log_nonneg hge1
  have hceil : (verifierStep3Samples τ ε δ : ℝ) ≤
      2 * Real.log (12 / (τ ^ 2 * δ)) / ε ^ 2 + 1 := by
    rw [verifierStep3Samples]
    have hnn : 0 ≤ 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / ε ^ 2 := by
      rw [harg]; positivity
    have hle := classicalEstSampleCount_le hnn
    rwa [harg] at hle
  have hlog12 : Real.log 12 ≤ 4 := by
    have h12 : (12 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (12 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num) h12
    rwa [Real.log_exp] at h
  have hlog_split : Real.log (12 / (τ ^ 2 * δ)) ≤ 4 + 2 * Real.log (1 / (τ * δ)) := by
    have h1 : 12 / (τ ^ 2 * δ) = 12 * (1 / (τ * δ)) ^ 2 * δ := by field_simp
    have hle : 12 / (τ ^ 2 * δ) ≤ 12 * (1 / (τ * δ)) ^ 2 := by
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) hδ1.le
    calc
      Real.log (12 / (τ ^ 2 * δ)) ≤ Real.log (12 * (1 / (τ * δ)) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = Real.log 12 + 2 * Real.log (1 / (τ * δ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        ring
      _ ≤ 4 + 2 * Real.log (1 / (τ * δ)) := by linarith
  have h1 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
  have h2 : 2 * Real.log (12 / (τ ^ 2 * δ)) / ε ^ 2 ≤
      2 * (4 + 2 * Real.log (1 / (τ * δ))) / ε ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : 2 * (4 + 2 * Real.log (1 / (τ * δ))) / ε ^ 2 + 1 / ε ^ 2 =
      (4 * Real.log (1 / (τ * δ)) + 9) / ε ^ 2 := by ring
  linarith

/-- One-round classical verifier `V` (`main.tex:240-241`):
1. Reject (`none`) if `|L| > ⌊2 / τ²⌋`.
2. Draw `k'₂` classical examples; compute `S̃ = ∑_{s ∈ L} empiricalFourier(s)²`. If
   `S̃ < 1 - τ² / 2`, reject (`none`).
3. Draw `k'₃` classical examples; extend `empiricalFourier` by `0` outside `L` and output
   `some (argmaxSuccinct L (empiricalFourier f xs3))`. -/
noncomputable def parityVerifierPMF {n : ℕ} (f : BooleanFunction n) (τ ε δ : ℝ)
    (L : Finset (BitString n)) : PMF (Option (BitString n)) :=
  if L.card ≤ Nat.floor (2 / τ ^ 2) then
    (PMF.uniformOfFintype (Fin (verifierStep2Samples τ δ) → BitString n)).bind fun xs2 =>
      if 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 then
        (PMF.uniformOfFintype (Fin (verifierStep3Samples τ ε δ) → BitString n)).map fun xs3 =>
          some (argmaxSuccinct L (empiricalFourier f xs3))
      else
        PMF.pure none
  else
    PMF.pure none

/-- Fixed-message soundness of `parityVerifierPMF`: for ANY `L : Finset (BitString n)` sent by an
arbitrary prover, the probability that `V` accepts and outputs an `ε`-suboptimal parity is at most
`δ / 3` (`main.tex:244`). -/
theorem parityVerifierPMF_soundness_fixed {n : ℕ} {f : BooleanFunction n} {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hf : IsFourierGranular f τ) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (L : Finset (BitString n)) :
    ((parityVerifierPMF f τ ε δ L).toOuterMeasure
      {res | ∃ s₀, res = some s₀ ∧ optParityLoss f + ε < parityLoss f (parityFn s₀)}).toReal ≤
      δ / 3 := by
  classical
  have hτ1 : τ ≤ 1 := hf.le_one
  let badOut : Set (Option (BitString n)) :=
    {res | ∃ s₀, res = some s₀ ∧ optParityLoss f + ε < parityLoss f (parityFn s₀)}
  unfold parityVerifierPMF
  split_ifs with hcard
  · have hLreal : (L.card : ℝ) ≤ 2 / τ ^ 2 :=
      (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    by_cases hH : heavySet (qfsDist f) (τ ^ 2) ⊆ L
    · -- Case `H ⊆ L`: wrong answer implies Step 3 failed
      have hstep3_le : ∀ xs2 : Fin (verifierStep2Samples τ δ) → BitString n,
          ((if 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 then
              (PMF.uniformOfFintype (Fin (verifierStep3Samples τ ε δ) → BitString n)).map
                fun xs3 => some (argmaxSuccinct L (empiricalFourier f xs3))
            else PMF.pure none).toOuterMeasure badOut).toReal ≤ δ / 3 := by
        intro xs2
        split_ifs with hpass
        · rw [toOuterMeasure_map_apply_toReal]
          have hsub :
              (fun xs3 : Fin (verifierStep3Samples τ ε δ) → BitString n =>
                some (argmaxSuccinct L (empiricalFourier f xs3))) ⁻¹' badOut ⊆
              {xs3 | ∃ s ∈ L, ε ≤ |empiricalFourier f xs3 s - fourierHat f s|} := by
            intro xs3 hbad
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, badOut] at hbad
            rcases hbad with ⟨s₀, hs₀_eq, hloss⟩
            have hs₀ : s₀ = argmaxSuccinct L (empiricalFourier f xs3) :=
              (Option.some.inj hs₀_eq).symm
            subst hs₀
            by_contra hall
            simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hall
            have happrox : ∀ s : BitString n,
                |fourierHat f s - succinctFourierEst f L xs3 s| ≤ ε := by
              intro s
              by_cases hs : s ∈ L
              · rw [succinctFourierEst_eq_of_mem f L xs3 hs, abs_sub_comm]
                exact le_of_lt (hall s hs)
              · rw [succinctFourierEst_eq_zero_of_notMem f L xs3 hs, sub_zero]
                have hnotH : s ∉ heavySet (qfsDist f) (τ ^ 2) := fun h => hs (hH h)
                have h0 : fourierHat f s = 0 := by
                  by_contra hne
                  exact hnotH ((heavySet_qfsDist_eq_support hτ0 hf s).mpr hne)
                rw [h0, abs_zero]
                exact hε0.le
            have hmax : ∀ s : BitString n,
                succinctFourierEst f L xs3 s ≤
                  succinctFourierEst f L xs3 (argmaxSuccinct L (empiricalFourier f xs3)) := by
              intro s
              have hge := argmaxSuccinct_ge L (empiricalFourier f xs3) s
              have heq : ∀ u : BitString n,
                  (if u ∈ L then empiricalFourier f xs3 u else 0) =
                    succinctFourierEst f L xs3 u :=
                fun u => (succinctFourierEst_eq_ite f L xs3 u).symm
              rwa [heq s, heq _] at hge
            have hgood := parityLoss_le_opt_of_fourier_approx f happrox hmax
            linarith
          have hk'3 : 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / ε ^ 2 ≤
              (verifierStep3Samples τ ε δ : ℝ) := classicalEstSampleCount_ge _ _ _
          calc
            _ ≤ ((PMF.uniformOfFintype
                  (Fin (verifierStep3Samples τ ε δ) → BitString n)).toOuterMeasure
                  {xs3 | ∃ s ∈ L, ε ≤ |empiricalFourier f xs3 s - fourierHat f s|}).toReal :=
                ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
                  (MeasureTheory.measure_mono hsub)
            _ ≤ δ / 3 :=
                empiricalFourier_uniform_bound f L (by positivity) hLreal hε0 (by positivity) hk'3
        · have hzero : (PMF.pure (none : Option (BitString n))).toOuterMeasure badOut = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
            rintro x hsupp ⟨s₀, hEq, _⟩
            rw [PMF.mem_support_pure_iff] at hsupp
            rw [hsupp] at hEq
            cases hEq
          rw [hzero, ENNReal.toReal_zero]
          positivity
      have hbind := Probability.PMF.toOuterMeasure_bind_le
        (PMF.uniformOfFintype (Fin (verifierStep2Samples τ δ) → BitString n))
        (fun xs2 =>
          if 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 then
            (PMF.uniformOfFintype (Fin (verifierStep3Samples τ ε δ) → BitString n)).map
              fun xs3 => some (argmaxSuccinct L (empiricalFourier f xs3))
          else PMF.pure none)
        badOut
        (error := ENNReal.ofReal (δ / 3))
        (fun xs2 => (ENNReal.le_ofReal_iff_toReal_le
          (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr (hstep3_le xs2))
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbind
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    · -- Case `H ⊈ L`: wrong answer implies Step 2 accepted (hence Step 2 estimation failed)
      have hS_le : (∑ s ∈ L, fourierHat f s ^ 2) ≤ 1 - τ ^ 2 := by
        rw [Finset.not_subset] at hH
        rcases hH with ⟨sStar, hsStarH, hsStarNotL⟩
        have hsStar_ge : τ ^ 2 ≤ fourierHat f sStar ^ 2 := by
          rw [mem_heavySet_iff, qfsDist_apply_toReal] at hsStarH
          exact hsStarH
        have hsub_ins : insert sStar L ⊆ Finset.univ := Finset.subset_univ _
        have hsum_ins : (∑ s ∈ insert sStar L, fourierHat f s ^ 2) ≤ 1 := by
          rw [← sum_fourierHat_sq f]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ins fun _ _ _ => sq_nonneg _
        rw [Finset.sum_insert hsStarNotL] at hsum_ins
        linarith
      have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (PMF.uniformOfFintype (Fin (verifierStep2Samples τ δ) → BitString n))
        (fun xs2 =>
          if 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 then
            (PMF.uniformOfFintype (Fin (verifierStep3Samples τ ε δ) → BitString n)).map
              fun xs3 => some (argmaxSuccinct L (empiricalFourier f xs3))
          else PMF.pure none)
        {xs2 | ∀ s ∈ L, |empiricalFourier f xs2 s - fourierHat f s| < τ ^ 3 / 8}
        badOut
        (error := 0)
        le_rfl
        (fun xs2 _ hgood2 => by
          have hgap := parseval_verification_gap f L hτ0 hτ1 hLreal
            (fun s hs => le_of_lt (hgood2 s hs))
          have hlt : ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 < 1 - τ ^ 2 / 2 := by
            have h1 := (abs_lt.mp hgap).2
            linarith
          have hnotpass : ¬(1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2) :=
            not_le_of_gt hlt
          rw [ite_eq_right_iff.mpr fun hc => absurd hc hnotpass]
          have hzero : (PMF.pure (none : Option (BitString n))).toOuterMeasure badOut = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
            rintro x hsupp ⟨s₀, hEq, _⟩
            rw [PMF.mem_support_pure_iff] at hsupp
            rw [hsupp] at hEq
            cases hEq
          rw [hzero, ENNReal.toReal_zero])
      rw [add_zero] at hbind
      have hcompl_eq :
          ({xs2 : Fin (verifierStep2Samples τ δ) → BitString n |
            ∀ s ∈ L, |empiricalFourier f xs2 s - fourierHat f s| < τ ^ 3 / 8}ᶜ) =
          {xs2 | ∃ s ∈ L, τ ^ 3 / 8 ≤ |empiricalFourier f xs2 s - fourierHat f s|} := by
        ext xs2
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, exists_prop]
      rw [hcompl_eq] at hbind
      have hk'2 : 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / (τ ^ 3 / 8) ^ 2 ≤
          (verifierStep2Samples τ δ : ℝ) := classicalEstSampleCount_ge _ _ _
      exact hbind.trans (empiricalFourier_uniform_bound f L (by positivity) hLreal
        (by positivity) (by positivity) hk'2)
  · have hzero : (PMF.pure (none : Option (BitString n))).toOuterMeasure badOut = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro x hsupp ⟨s₀, hEq, _⟩
      rw [PMF.mem_support_pure_iff] at hsupp
      rw [hsupp] at hEq
      cases hEq
    rw [hzero, ENNReal.toReal_zero]
    positivity

/-- **Unconditional Soundness of Theorem 3 (`\label{Thm-IntProof}`, `main.tex:231,244`)**:
For ANY prover `P'` (arbitrary distribution over messages `L`, even with unbounded computational
power and full knowledge of `f`), the probability that `parityVerifierPMF` outputs an incorrect
(`ε`-suboptimal) parity is at most `δ / 3` (and hence at most `δ`). -/
theorem parityVerifier_soundness {n : ℕ} {f : BooleanFunction n} {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hf : IsFourierGranular f τ) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (P' : PMF (Finset (BitString n))) :
    ((P'.bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
      {res | ∃ s₀, res = some s₀ ∧ optParityLoss f + ε < parityLoss f (parityFn s₀)}).toReal ≤
      δ / 3 := by
  have hbind := Probability.PMF.toOuterMeasure_bind_le P' (parityVerifierPMF f τ ε δ)
    {res | ∃ s₀, res = some s₀ ∧ optParityLoss f + ε < parityLoss f (parityFn s₀)}
    (error := ENNReal.ofReal (δ / 3))
    (fun L => (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _)
      (by positivity)).mpr (parityVerifierPMF_soundness_fixed hτ0 hf hε0 hδ0 L))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbind
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Conditional completeness of `parityVerifierPMF` given any valid candidate set `L` with
`H ⊆ L` and `|L| ≤ ⌊2 / τ²⌋`: the verifier fails to accept and output an `ε`-optimal parity with
probability at most `2 δ / 3`. -/
theorem parityVerifierPMF_completeness_given_valid {n : ℕ} {f : BooleanFunction n} {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hf : IsFourierGranular f τ) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {L : Finset (BitString n)} (hH : heavySet (qfsDist f) (τ ^ 2) ⊆ L)
    (hcard : L.card ≤ Nat.floor (2 / τ ^ 2)) :
    ((parityVerifierPMF f τ ε δ L).toOuterMeasure
      ({res | ∃ s₀, res = some s₀ ∧ parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}ᶜ)).toReal ≤
      2 * δ / 3 := by
  classical
  have hτ1 : τ ≤ 1 := hf.le_one
  have hLreal : (L.card : ℝ) ≤ 2 / τ ^ 2 :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hS_eq : ∑ s ∈ L, fourierHat f s ^ 2 = 1 := by
    rw [← sum_fourierHat_sq f]
    refine Finset.sum_subset (Finset.subset_univ L) fun s _ hsnot => ?_
    have hnotH : s ∉ heavySet (qfsDist f) (τ ^ 2) := fun h => hsnot (hH h)
    have h0 : fourierHat f s = 0 := by
      by_contra hne
      exact hnotH ((heavySet_qfsDist_eq_support hτ0 hf s).mpr hne)
    simp [h0]
  let goodOut : Set (Option (BitString n)) :=
    {res | ∃ s₀, res = some s₀ ∧ parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}
  unfold parityVerifierPMF
  rw [ite_eq_left_iff.mpr fun hc => absurd hcard hc]
  have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (PMF.uniformOfFintype (Fin (verifierStep2Samples τ δ) → BitString n))
    (fun xs2 =>
      if 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 then
        (PMF.uniformOfFintype (Fin (verifierStep3Samples τ ε δ) → BitString n)).map
          fun xs3 => some (argmaxSuccinct L (empiricalFourier f xs3))
      else PMF.pure none)
    {xs2 | ∀ s ∈ L, |empiricalFourier f xs2 s - fourierHat f s| < τ ^ 3 / 8}
    goodOutᶜ
    (error := δ / 3)
    (by positivity)
    (fun xs2 _ hgood2 => by
      have hgap := parseval_verification_gap f L hτ0 hτ1 hLreal
        (fun s hs => le_of_lt (hgood2 s hs))
      rw [hS_eq] at hgap
      have hpass : 1 - τ ^ 2 / 2 ≤ ∑ s ∈ L, empiricalFourier f xs2 s ^ 2 := by
        have h1 := (abs_lt.mp hgap).1
        linarith
      rw [ite_eq_left_iff.mpr fun hc => absurd hpass hc, toOuterMeasure_map_apply_toReal]
      have hsub :
          (fun xs3 : Fin (verifierStep3Samples τ ε δ) → BitString n =>
            some (argmaxSuccinct L (empiricalFourier f xs3))) ⁻¹' goodOutᶜ ⊆
          {xs3 | ∃ s ∈ L, ε ≤ |empiricalFourier f xs3 s - fourierHat f s|} := by
        intro xs3 hbad
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, goodOut] at hbad
        by_contra hall
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hall
        apply hbad
        refine ⟨argmaxSuccinct L (empiricalFourier f xs3), rfl, ?_⟩
        have happrox : ∀ s : BitString n,
            |fourierHat f s - succinctFourierEst f L xs3 s| ≤ ε := by
          intro s
          by_cases hs : s ∈ L
          · rw [succinctFourierEst_eq_of_mem f L xs3 hs, abs_sub_comm]
            exact le_of_lt (hall s hs)
          · rw [succinctFourierEst_eq_zero_of_notMem f L xs3 hs, sub_zero]
            have hnotH : s ∉ heavySet (qfsDist f) (τ ^ 2) := fun h => hs (hH h)
            have h0 : fourierHat f s = 0 := by
              by_contra hne
              exact hnotH ((heavySet_qfsDist_eq_support hτ0 hf s).mpr hne)
            rw [h0, abs_zero]
            exact hε0.le
        have hmax : ∀ s : BitString n,
            succinctFourierEst f L xs3 s ≤
              succinctFourierEst f L xs3 (argmaxSuccinct L (empiricalFourier f xs3)) := by
          intro s
          have hge := argmaxSuccinct_ge L (empiricalFourier f xs3) s
          have heq : ∀ u : BitString n,
              (if u ∈ L then empiricalFourier f xs3 u else 0) =
                succinctFourierEst f L xs3 u :=
            fun u => (succinctFourierEst_eq_ite f L xs3 u).symm
          rwa [heq s, heq _] at hge
        exact parityLoss_le_opt_of_fourier_approx f happrox hmax
      have hk'3 : 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / ε ^ 2 ≤
          (verifierStep3Samples τ ε δ : ℝ) := classicalEstSampleCount_ge _ _ _
      calc
        _ ≤ ((PMF.uniformOfFintype
              (Fin (verifierStep3Samples τ ε δ) → BitString n)).toOuterMeasure
              {xs3 | ∃ s ∈ L, ε ≤ |empiricalFourier f xs3 s - fourierHat f s|}).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)
        _ ≤ δ / 3 :=
            empiricalFourier_uniform_bound f L (by positivity) hLreal hε0 (by positivity) hk'3)
  have hcompl_eq :
      ({xs2 : Fin (verifierStep2Samples τ δ) → BitString n |
        ∀ s ∈ L, |empiricalFourier f xs2 s - fourierHat f s| < τ ^ 3 / 8}ᶜ) =
      {xs2 | ∃ s ∈ L, τ ^ 3 / 8 ≤ |empiricalFourier f xs2 s - fourierHat f s|} := by
    ext xs2
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, exists_prop]
  rw [hcompl_eq] at hbind
  have hk'2 : 2 * Real.log (2 * (2 / τ ^ 2) / (δ / 3)) / (τ ^ 3 / 8) ^ 2 ≤
      (verifierStep2Samples τ δ : ℝ) := classicalEstSampleCount_ge _ _ _
  have h2 := empiricalFourier_uniform_bound f L (by positivity) hLreal
    (by positivity) (by positivity) hk'2
  linarith

/-- Generic composition of any honest prover succeeding with probability `≥ 1 - δ / 3` with the
classical verifier `parityVerifierPMF`, yielding overall completeness `≥ 1 - δ`. -/
private theorem completeness_of_prover {n : ℕ} {f : BooleanFunction n} {τ ε δ : ℝ}
    (hτ0 : 0 < τ) (hf : IsFourierGranular f τ) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (P : PMF (Finset (BitString n)))
    (hP : 1 - δ / 3 ≤
      (P.toOuterMeasure {L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧
        L.card ≤ Nat.floor (2 / τ ^ 2)}).toReal) :
    1 - δ ≤
      ((P.bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧ parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal := by
  let goodOut : Set (Option (BitString n)) :=
    {res | ∃ s₀, res = some s₀ ∧ parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}
  let validL : Set (Finset (BitString n)) :=
    {L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / τ ^ 2)}
  have hcompl := Probability.PMF.toOuterMeasure_toReal_add_compl
    (P.bind (parityVerifierPMF f τ ε δ)) goodOut
  have hP_fail : (P.toOuterMeasure validLᶜ).toReal ≤ δ / 3 := by
    have h := Probability.PMF.toOuterMeasure_toReal_add_compl P validL
    linarith
  have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le P
    (parityVerifierPMF f τ ε δ) validL goodOutᶜ (by positivity : (0 : ℝ) ≤ 2 * δ / 3)
    (fun L _ ⟨hH, hcard⟩ =>
      parityVerifierPMF_completeness_given_valid hτ0 hf hε0 hδ0 hH hcard)
  linarith

/-! ### Theorem 3 (Efficient Step-1 Prover, `main.tex:239-245`, `η ≤ τ² / 10`) -/

/-- Efficient noisy quantum prover from Step 1 of `main.tex:239`: runs Theorem 1 error
rectification on `k = errorRectSampleCount n (τ ^ 2) (δ / 3)` noisy QFS samples. -/
noncomputable def efficientProverPMF {n : ℕ} (f : BooleanFunction n) (τ δ η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (Finset (BitString n)) :=
  (Probability.PMF.iid (bitFlipNoiseDist (qfsDist f) η hη0 hη1)
    (errorRectSampleCount n (τ ^ 2) (δ / 3))).bind
    fun T => errorRectificationPMF T (τ ^ 2)

/-- **Theorem 3 (Efficient Step-1 Protocol, `main.tex:227-245`)**:
Using the paper's exact efficient Theorem-1 prover (`k = O(log(n / δ) / τ⁴)` noisy QFS samples)
and 1-round classical verifier `parityVerifierPMF`:
* **Completeness**: for `η ≤ τ² / 10`, `V` obtains an `ε`-optimal parity with probability
  `≥ 1 - δ`.
* **Soundness**: for ANY unbounded prover `P'`, `V` outputs an `ε`-suboptimal parity with
  probability `≤ δ / 3 ≤ δ`. -/
theorem interactive_proof_agnostic_parity_efficient {n : ℕ} (f : BooleanFunction n)
    {τ ε δ η : ℝ} (hτ0 : 0 < τ) (hf : IsFourierGranular f τ)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (hη : η ≤ τ ^ 2 / 10) :
    have hη1 : η ≤ 1 := by
      have hτ1 : τ ≤ 1 := hf.le_one
      nlinarith
    (1 - δ ≤
      (((efficientProverPMF f τ δ η hη0 hη1).bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧
          parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal) ∧
    (∀ P' : PMF (Finset (BitString n)),
      ((P'.bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧
          optParityLoss f + ε < parityLoss f (parityFn s₀)}).toReal ≤ δ) := by
  intro hη1
  have hτ1 : τ ≤ 1 := hf.le_one
  refine ⟨?_, fun P' => (parityVerifier_soundness hτ0 hf hε0 hδ0 P').trans (by linarith)⟩
  have hP := noisy_qfs_error_rectification (qfsDist f) (θ := τ ^ 2) (δ := δ / 3)
    (by positivity) (by nlinarith) (by positivity) (by linarith) hη0 hη
  exact completeness_of_prover hτ0 hf hε0 hδ0 (efficientProverPMF f τ δ η hη0 hη1) hP

/-! ### Unbiased noise deconvolution & Literal Theorem 3 (`main.tex:227-234`) -/

/-- Exact single-sample unbiased noise deconvolution kernel `Φ_η(s, t)` for bit-flip rate
`η < 1 / 2`: `𝔼_{t ~ p_η}[Φ_η(s, t)] = p₀(s)`. -/
noncomputable def deconvKernel {n : ℕ} (η : ℝ) (s t : BitString n) : ℝ :=
  ∏ i : Fin n, if t i = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η)

private theorem deconvKernel_abs_le {n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hηhalf : η < 1 / 2)
    (s t : BitString n) :
    |deconvKernel η s t| ≤ ((1 - η) / (1 - 2 * η)) ^ n := by
  rw [deconvKernel, Finset.abs_prod]
  have h12 : 0 < 1 - 2 * η := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hbound : ∀ i : Fin n,
      |if t i = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η)| ≤
        (1 - η) / (1 - 2 * η) := by
    intro i
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) h12.le
  calc
    ∏ i : Fin n, |if t i = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η)|
        ≤ ∏ _i : Fin n, ((1 - η) / (1 - 2 * η)) := by
          gcongr with i _
          exact hbound i
    _ = ((1 - η) / (1 - 2 * η)) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem deconvKernel_expect_eq {n : ℕ} (p₀ : PMF (BitString n)) {η : ℝ}
    (hη0 : 0 ≤ η) (hηhalf : η < 1 / 2) (s : BitString n) :
    have hη1 : η ≤ 1 := by linarith
    (∑ t : BitString n, (bitFlipNoiseDist p₀ η hη0 hη1 t).toReal * deconvKernel η s t) =
      (p₀ s).toReal := by
  intro hη1
  have h12 : 1 - 2 * η ≠ 0 := by linarith
  have hbit : ∀ (s' : BitString n),
      (∑ t : BitString n,
        (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) * deconvKernel η s t) =
      if s' = s then 1 else 0 := by
    intro s'
    have hprod_eq : ∀ t : BitString n,
        (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) * deconvKernel η s t =
        ∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal *
          (if t i = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η)) := by
      intro t
      rw [deconvKernel, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      (bernBoolPMF η hη0 hη1 (s' i != b)).toReal *
        (if b = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η)))]
    have hcoord : ∀ i : Fin n,
        (∑ b : Bool, (bernBoolPMF η hη0 hη1 (s' i != b)).toReal *
          (if b = s i then (1 - η) / (1 - 2 * η) else -η / (1 - 2 * η))) =
        if s' i = s i then 1 else 0 := by
      intro i
      rw [Fintype.sum_bool]
      have hT := bernBoolPMF_toReal_true hη0 hη1
      have hF := bernBoolPMF_toReal_false hη0 hη1
      cases hs'i : s' i <;> cases hsi : s i
      · change (bernBoolPMF η hη0 hη1 true).toReal * (-η / (1 - 2 * η)) +
            (bernBoolPMF η hη0 hη1 false).toReal * ((1 - η) / (1 - 2 * η)) = 1
        rw [hT, hF, show η * (-η / (1 - 2 * η)) + (1 - η) * ((1 - η) / (1 - 2 * η)) =
          (1 - 2 * η) / (1 - 2 * η) by ring, div_self h12]
      · change (bernBoolPMF η hη0 hη1 true).toReal * ((1 - η) / (1 - 2 * η)) +
            (bernBoolPMF η hη0 hη1 false).toReal * (-η / (1 - 2 * η)) = 0
        rw [hT, hF]; ring
      · change (bernBoolPMF η hη0 hη1 false).toReal * (-η / (1 - 2 * η)) +
            (bernBoolPMF η hη0 hη1 true).toReal * ((1 - η) / (1 - 2 * η)) = 0
        rw [hT, hF]; ring
      · change (bernBoolPMF η hη0 hη1 false).toReal * ((1 - η) / (1 - 2 * η)) +
            (bernBoolPMF η hη0 hη1 true).toReal * (-η / (1 - 2 * η)) = 1
        rw [hT, hF, show (1 - η) * ((1 - η) / (1 - 2 * η)) + η * (-η / (1 - 2 * η)) =
          (1 - 2 * η) / (1 - 2 * η) by ring, div_self h12]
    simp_rw [hcoord]
    by_cases hEq : s' = s
    · subst hEq
      simp
    · simp only [hEq, ite_false]
      have hex : ∃ i : Fin n, s' i ≠ s i := by
        by_contra hall
        push Not at hall
        exact hEq (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hnoise : ∀ t : BitString n,
      (bitFlipNoiseDist p₀ η hη0 hη1 t).toReal =
        ∑ s' : BitString n,
          (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) * (p₀ s').toReal := by
    intro t
    rw [bitFlipNoiseDist_apply_toReal]
    refine Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    have hprod_eq :
        (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) =
          (bitFlipVec n η hη0 hη1 (t + s')).toReal := by
      rw [bitFlipVec_apply hη0 hη1, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases s' i <;> cases t i <;> decide
    rw [hprod_eq, bitFlipVec_apply_toReal, ← hammingDist_add_eq_hammingWeight]
  simp_rw [hnoise, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s' : BitString n,
      (∑ t : BitString n,
        (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) * (p₀ s').toReal *
          deconvKernel η s t) =
      if s' = s then (p₀ s').toReal else 0 := by
    intro s'
    calc
      _ = (p₀ s').toReal * ∑ t : BitString n,
            (∏ i : Fin n, (bernBoolPMF η hη0 hη1 (s' i != t i)).toReal) * deconvKernel η s t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = (p₀ s').toReal * if s' = s then 1 else 0 := by rw [hbit s']
      _ = if s' = s then (p₀ s').toReal else 0 := by split_ifs <;> ring
  simp_rw [hinner]
  simp

/-- Sample count for unbiased noise deconvolution when `τ² / 10 < η < 1 / 2`. -/
noncomputable def deconvSampleCount (n : ℕ) (τ δ η : ℝ) : ℕ :=
  let B := ((1 - η) / (1 - 2 * η)) ^ n
  Nat.ceil (18 * B ^ 2 * Real.log (6 * (2 ^ n : ℝ) / δ) / τ ^ 4)

/-- Unbiased noise-deconvolution prover for `η < 1 / 2`. -/
noncomputable def deconvProverPMF {n : ℕ} (f : BooleanFunction n) (τ δ η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (Finset (BitString n)) :=
  let m := deconvSampleCount n τ δ η
  (Probability.PMF.iid (bitFlipNoiseDist (qfsDist f) η hη0 hη1) m).map fun T =>
    Finset.univ.filter fun s : BitString n =>
      τ ^ 2 / 2 ≤ (∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ)

private theorem deconvProverPMF_complete {n : ℕ} (f : BooleanFunction n)
    {τ δ η : ℝ} (hτ0 : 0 < τ) (hf : IsFourierGranular f τ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hηhalf : η < 1 / 2) :
    have hη1 : η ≤ 1 := by linarith
    1 - δ / 3 ≤
      ((deconvProverPMF f τ δ η hη0 hη1).toOuterMeasure
        {L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / τ ^ 2)}).toReal := by
  classical
  intro hη1
  let m := deconvSampleCount n τ δ η
  let B := ((1 - η) / (1 - 2 * η)) ^ n
  have h12 : 0 < 1 - 2 * η := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hBpos : 0 < B := by positivity
  let pη := bitFlipNoiseDist (qfsDist f) η hη0 hη1
  have hcompl := Probability.PMF.toOuterMeasure_toReal_add_compl
    (deconvProverPMF f τ δ η hη0 hη1)
    {L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / τ ^ 2)}
  suffices hfail :
      ((deconvProverPMF f τ δ η hη0 hη1).toOuterMeasure
        ({L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / τ ^ 2)}ᶜ)).toReal ≤
        δ / 3 by
    linarith
  rw [deconvProverPMF, toOuterMeasure_map_apply_toReal]
  have hsub :
      (fun T : Fin m → BitString n =>
        Finset.univ.filter fun s : BitString n =>
          τ ^ 2 / 2 ≤ (∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ)) ⁻¹'
        ({L | heavySet (qfsDist f) (τ ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / τ ^ 2)}ᶜ) ⊆
      ⋃ s ∈ (Finset.univ : Finset (BitString n)),
        {T : Fin m → BitString n |
          τ ^ 2 / 3 ≤ |(∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) -
            (qfsDist f s).toReal|} := by
    intro T hbad
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hbad
    by_contra hall
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, not_exists,
      not_le] at hall
    apply hbad
    set L := Finset.univ.filter fun s : BitString n =>
      τ ^ 2 / 2 ≤ (∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ)
    have hLeq : L = heavySet (qfsDist f) (τ ^ 2) := by
      ext s
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      have hs := abs_lt.mp (hall s)
      constructor
      · intro hge
        by_contra hnotH
        have h0 : fourierHat f s = 0 := by
          by_contra hne
          exact hnotH ((heavySet_qfsDist_eq_support hτ0 hf s).mpr hne)
        have hq0 : (qfsDist f s).toReal = 0 := by rw [qfsDist_apply_toReal, h0]; simp
        rw [hq0] at hs
        nlinarith [sq_pos_of_pos hτ0]
      · intro hH
        have hq : τ ^ 2 ≤ (qfsDist f s).toReal := (mem_heavySet_iff _ _ _).mp hH
        nlinarith [sq_pos_of_pos hτ0]
    rw [hLeq]
    refine ⟨Finset.Subset.refl _, ?_⟩
    have hcard_le : ((heavySet (qfsDist f) (τ ^ 2)).card : ℝ) ≤ 1 / τ ^ 2 :=
      card_heavySet_le (qfsDist f) (by positivity)
    exact Nat.le_floor (hcard_le.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hsingle : ∀ s : BitString n,
      ((Probability.PMF.iid pη m).toOuterMeasure
        {T : Fin m → BitString n |
          τ ^ 2 / 3 ≤ |(∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) -
            (qfsDist f s).toReal|}).toReal ≤
      δ / (3 * (2 ^ n : ℝ)) := by
    intro s
    let sc : BitString n → ℝ := fun t => deconvKernel η s t / B
    have hsc : ∀ t : BitString n, |sc t| ≤ 1 := by
      intro t
      rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
      exact deconvKernel_abs_le hη0 hηhalf s t
    have hhoeff := Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) pη sc hsc
      (γ := (τ ^ 2 / 3) / B) (by positivity)
    have hmean : ∑ t : BitString n, (pη t).toReal * sc t = (qfsDist f s).toReal / B := by
      have : (∑ t : BitString n, (pη t).toReal * (deconvKernel η s t / B)) =
          (∑ t : BitString n, (pη t).toReal * deconvKernel η s t) / B := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [this, deconvKernel_expect_eq (qfsDist f) hη0 hηhalf s]
    have hev_eq :
        {T : Fin m → BitString n |
          τ ^ 2 / 3 ≤ |(∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) -
            (qfsDist f s).toReal|} =
        {T : Fin m → BitString n |
          (τ ^ 2 / 3) / B ≤ |(∑ j : Fin m, sc (T j)) / (m : ℝ) -
            ∑ t : BitString n, (pη t).toReal * sc t|} := by
      ext T
      simp only [Set.mem_ofPred_eq, hmean]
      have hdiv : (∑ j : Fin m, sc (T j)) / (m : ℝ) - (qfsDist f s).toReal / B =
          ((∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) - (qfsDist f s).toReal) / B := by
        simp only [sc]
        rw [← Finset.sum_div]
        field_simp
      rw [hdiv, abs_div, abs_of_pos hBpos, div_le_div_iff_of_pos_right hBpos]
    rw [Probability.PMF.iid_eq_pi, hev_eq]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    refine hto.trans ?_
    have hm_ge : 18 * B ^ 2 * Real.log (6 * (2 ^ n : ℝ) / δ) / τ ^ 4 ≤ (m : ℝ) :=
      Nat.le_ceil _
    have hexp_ge : Real.log (6 * (2 ^ n : ℝ) / δ) ≤ (m : ℝ) * ((τ ^ 2 / 3) / B) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hm_ge
        (by positivity : (0 : ℝ) ≤ ((τ ^ 2 / 3) / B) ^ 2 / 2)
      have heq : 18 * B ^ 2 * Real.log (6 * (2 ^ n : ℝ) / δ) / τ ^ 4 *
          (((τ ^ 2 / 3) / B) ^ 2 / 2) = Real.log (6 * (2 ^ n : ℝ) / δ) := by
        field_simp; ring
      linarith
    have h1 : Real.exp (-((m : ℝ) * ((τ ^ 2 / 3) / B) ^ 2) / 2) ≤ (6 * (2 ^ n : ℝ) / δ)⁻¹ := by
      calc
        Real.exp (-((m : ℝ) * ((τ ^ 2 / 3) / B) ^ 2) / 2)
            ≤ Real.exp (-Real.log (6 * (2 ^ n : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (6 * (2 ^ n : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = (6 * (2 ^ n : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
    have h2 : 2 * (6 * (2 ^ n : ℝ) / δ)⁻¹ = δ / (3 * (2 ^ n : ℝ)) := by field_simp; ring
    linarith
  calc
    _ ≤ ((Probability.PMF.iid pη m).toOuterMeasure
          (⋃ s ∈ (Finset.univ : Finset (BitString n)),
            {T : Fin m → BitString n |
              τ ^ 2 / 3 ≤ |(∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) -
                (qfsDist f s).toReal|})).toReal :=
        ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)
    _ ≤ ∑ s ∈ (Finset.univ : Finset (BitString n)),
          ((Probability.PMF.iid pη m).toOuterMeasure
            {T : Fin m → BitString n |
              τ ^ 2 / 3 ≤ |(∑ j : Fin m, deconvKernel η s (T j)) / (m : ℝ) -
                (qfsDist f s).toReal|}).toReal :=
        toOuterMeasure_biUnion_finset_toReal_le _ _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (BitString n)), (δ / (3 * (2 ^ n : ℝ))) :=
        Finset.sum_le_sum fun s _ => hsingle s
    _ = (2 ^ n : ℝ) * (δ / (3 * (2 ^ n : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = δ / 3 := by field_simp

/-- Prover for the literal statement of Theorem 3 (`main.tex:227-234`): runs the efficient
Theorem-1 prover whenever `η ≤ τ² / 10` and falls back to unbiased noise deconvolution on noisy QFS
samples when `τ² / 10 < η < 1 / 2`. -/
noncomputable def literalProverPMF {n : ℕ} (f : BooleanFunction n) (τ δ η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (Finset (BitString n)) :=
  if η ≤ τ ^ 2 / 10 then efficientProverPMF f τ δ η hη0 hη1
  else deconvProverPMF f τ δ η hη0 hη1

/-- **Theorem 3 (`\label{Thm-IntProof}`, `main.tex:227-245`, exact literal statement)**:
For any `(ε, δ) ∈ (0, 1)²` and any `τ`-Fourier-granular Boolean function `f` (`τ > 0`), the
one-round interactive proof system `(parityVerifierPMF, literalProverPMF)` satisfies:
* **Completeness**: for any bit-flip noise strength `η ≤ ε² / 10` (an `O(ε²)` noise threshold
  matching `main.tex:230`), the classical verifier obtains an `ε`-optimal parity `s₀` with
  probability at least `1 - δ`.
* **Soundness**: for ANY prover `P'` (unbounded power and full knowledge of `f`), the probability
  that the verifier outputs an `ε`-suboptimal parity is at most `δ` (in fact `≤ δ / 3`). -/
theorem interactive_proof_agnostic_parity {n : ℕ} (f : BooleanFunction n)
    {τ ε δ η : ℝ} (hτ0 : 0 < τ) (hf : IsFourierGranular f τ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ ε ^ 2 / 10) :
    have hη1 : η ≤ 1 := by nlinarith
    (1 - δ ≤
      (((literalProverPMF f τ δ η hη0 hη1).bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧
          parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal) ∧
    (∀ P' : PMF (Finset (BitString n)),
      ((P'.bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧
          optParityLoss f + ε < parityLoss f (parityFn s₀)}).toReal ≤ δ) := by
  intro hη1
  have hτ1 : τ ≤ 1 := hf.le_one
  refine ⟨?_, fun P' => (parityVerifier_soundness hτ0 hf hε0 hδ0 P').trans (by linarith)⟩
  unfold literalProverPMF
  split_ifs with hητ
  · have hP := noisy_qfs_error_rectification (qfsDist f) (θ := τ ^ 2) (δ := δ / 3)
      (by positivity) (by nlinarith) (by positivity) (by linarith) hη0 hητ
    exact completeness_of_prover hτ0 hf hε0 hδ0 (efficientProverPMF f τ δ η hη0 hη1) hP
  · have hηhalf : η < 1 / 2 := by nlinarith
    have hP := deconvProverPMF_complete f hτ0 hf hδ0 hδ1 hη0 hηhalf
    exact completeness_of_prover hτ0 hf hε0 hδ0 (deconvProverPMF f τ δ η hη0 hη1) hP

/-! ### Step 3 counterexample (`main.tex:241`) and non-vacuity witnesses -/

/-- **Counterexample to restricting the Step-3 argmax to `L` (`main.tex:241`)**:
On `n = 1` with constant function `f(x) = true` (`g ≡ -1`, `ĝ(0) = -1`, `ĝ(1) = 0`), `τ = 1`,
`ε = 1 / 4`, and `L = H = {0}`:
* `f` is `1`-Fourier-granular and `L = H` passes Step 2 with exact Parseval sum `S = 1`,
* yet `optParityLoss f = 1 / 2` (achieved by `s = fun _ => true` outside `L`),
* while every `s₀ ∈ L` has `parityLoss f (parityFn s₀) = 1 > 1 / 2 + 1 / 4 = optParityLoss f + ε`.
Extending `g̃'` by `0` outside `L` and maximizing globally via `argmaxSuccinct` repairs Step 3. -/
theorem step3_argmax_on_L_counterexample :
    let f : BooleanFunction 1 := fun _ => true
    let L : Finset (BitString 1) := {0}
    IsFourierGranular f 1 ∧
      heavySet (qfsDist f) (1 ^ 2) = L ∧
      (∑ s ∈ L, fourierHat f s ^ 2) = 1 ∧
      optParityLoss f = 1 / 2 ∧
      ∀ s₀ ∈ L, optParityLoss f + (1 / 4 : ℝ) < parityLoss f (parityFn s₀) := by
  intro f L
  have hhat0 : fourierHat f (0 : BitString 1) = -1 := by
    rw [fourierHat_eq_sum]
    have hcard : (2 ^ 1 : ℝ) = 2 := by norm_num
    rw [hcard]
    have hsum : (∑ x : BitString 1, signOfBool f x * chiBit (0 : BitString 1) x) = -2 := by
      have hch : ∀ x : BitString 1, signOfBool f x * chiBit (0 : BitString 1) x = -1 := by
        intro x
        rw [signOfBool_eq_one_sub_two_mul, chiBit_eq_prod_univ]
        simp [f, Bool.zero_eq_false]
        norm_num
      simp_rw [hch]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      norm_num
    rw [hsum]; norm_num
  let s1 : BitString 1 := fun _ => true
  have hhat1 : fourierHat f s1 = 0 := by
    rw [fourierHat_eq_sum]
    have heq_sum : (∑ x : BitString 1, signOfBool f x * chiBit s1 x) = 0 := by
      let e : Bool ≃ BitString 1 :=
        { toFun := fun b _ => b
          invFun := fun x => x 0
          left_inv := fun _ => rfl
          right_inv := fun x => funext fun i => by rw [Subsingleton.elim i 0] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_bool]
      have ht : signOfBool f (e true) * chiBit s1 (e true) = 1 := by
        rw [signOfBool_eq_one_sub_two_mul, chiBit_eq_prod_univ]
        simp [f, s1, e]
        norm_num
      have hf' : signOfBool f (e false) * chiBit s1 (e false) = -1 := by
        rw [signOfBool_eq_one_sub_two_mul, chiBit_eq_prod_univ]
        simp [f, s1, e]
        norm_num
      rw [ht, hf']; ring
    rw [heq_sum]; norm_num
  have hcases : ∀ s : BitString 1, s = 0 ∨ s = s1 := by
    intro s
    cases h : s 0
    · left; funext i; rw [Subsingleton.elim i 0, h]; rfl
    · right; funext i; rw [Subsingleton.elim i 0, h]
  have hgran : IsFourierGranular f 1 := by
    rw [isFourierGranular_iff]
    intro s
    rcases hcases s with rfl | rfl
    · right; rw [hhat0]; norm_num
    · left; exact hhat1
  have hH : heavySet (qfsDist f) (1 ^ 2) = L := by
    ext s
    rw [mem_heavySet_iff, qfsDist_apply_toReal]
    simp only [L, Finset.mem_singleton]
    rcases hcases s with rfl | rfl
    · rw [hhat0]; norm_num
    · have hne : s1 ≠ (0 : BitString 1) := by
        intro h; have := congrFun h 0; simp [s1, Bool.zero_eq_false] at this
      rw [hhat1]; simp [hne]
  have hS : (∑ s ∈ L, fourierHat f s ^ 2) = 1 := by
    simp [L, hhat0]
  have hloss0 : parityLoss f (parityFn (0 : BitString 1)) = 1 := by
    rw [parityLoss_parityFn, hhat0]; norm_num
  have hloss1 : parityLoss f (parityFn s1) = 1 / 2 := by
    rw [parityLoss_parityFn, hhat1]; norm_num
  have hopt : optParityLoss f = 1 / 2 := by
    obtain ⟨sBest, hsBest⟩ := exists_parityLoss_eq_optParityLoss f
    have hle : optParityLoss f ≤ 1 / 2 := by
      rw [← hloss1]; exact optParityLoss_le f s1
    have hge : 1 / 2 ≤ optParityLoss f := by
      rw [← hsBest]
      rcases hcases sBest with rfl | rfl
      · rw [hloss0]; norm_num
      · rw [hloss1]
    linarith
  refine ⟨hgran, hH, hS, hopt, fun s₀ hs₀ => ?_⟩
  rw [Finset.mem_singleton] at hs₀
  subst hs₀
  rw [hopt, hloss0]
  norm_num

/-- Non-degenerate 2-bit AND witness (`f_and(x) = x₀ ∧ x₁`): non-constant, non-parity, all 4
Fourier coefficients equal `± 1 / 2`, so `IsFourierGranular f_and (1 / 2)` holds with
`optParityLoss f_and = 1 / 4` and `heavySet = Finset.univ` (`card = 4`). -/
theorem nonvacuity_and2_granular :
    let f : BooleanFunction 2 := fun x => x 0 && x 1
    IsFourierGranular f (1 / 2) ∧
      optParityLoss f = 1 / 4 ∧
      (heavySet (qfsDist f) ((1 / 2 : ℝ) ^ 2)).card = 4 := by
  intro f
  let b00 : BitString 2 := fun _ => false
  let b10 : BitString 2 := fun i => i = 0
  let b01 : BitString 2 := fun i => i = 1
  let b11 : BitString 2 := fun _ => true
  have hcases : ∀ s : BitString 2, s = b00 ∨ s = b10 ∨ s = b01 ∨ s = b11 := by
    intro s
    cases h0 : s 0 <;> cases h1 : s 1
    · left; funext i; fin_cases i <;> simp [b00, h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [b01, h0, h1]
    · right; left; funext i; fin_cases i <;> simp [b10, h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [b11, h0, h1]
  have hsum4 : ∀ (g : BitString 2 → ℝ),
      (∑ x : BitString 2, g x) = g b00 + g b10 + g b01 + g b11 := by
    intro g
    let e : (Bool × Bool) ≃ BitString 2 :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun x => (x 0, x 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun x => funext fun i => by fin_cases i <;> simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    have hff : e (false, false) = b00 := by funext i; fin_cases i <;> rfl
    have htf : e (true, false) = b10 := by funext i; fin_cases i <;> rfl
    have hft : e (false, true) = b01 := by funext i; fin_cases i <;> rfl
    have htt : e (true, true) = b11 := by funext i; fin_cases i <;> rfl
    rw [hff, htf, hft, htt]
    ring
  have hhat_vals :
      fourierHat f b00 = 1 / 2 ∧ fourierHat f b10 = 1 / 2 ∧
      fourierHat f b01 = 1 / 2 ∧ fourierHat f b11 = -(1 / 2) := by
    have hval : ∀ (s : BitString 2),
        fourierHat f s =
          (signOfBool f b00 * chiBit s b00 + signOfBool f b10 * chiBit s b10 +
           signOfBool f b01 * chiBit s b01 + signOfBool f b11 * chiBit s b11) / 4 := by
      intro s
      rw [fourierHat_eq_sum, hsum4]
      norm_num
    have hchi : ∀ (s x : BitString 2),
        chiBit s x = (if s 0 && x 0 then (-1 : ℝ) else 1) *
          (if s 1 && x 1 then (-1 : ℝ) else 1) := by
      intro s x
      rw [chiBit_eq_prod_univ, Fin.prod_univ_two]
      cases s 0 <;> cases x 0 <;> cases s 1 <;> cases x 1 <;> norm_num
    have hsf00 : signOfBool f b00 = 1 := by
      rw [signOfBool_eq_one_sub_two_mul]; simp [f, b00]
    have hsf10 : signOfBool f b10 = 1 := by
      rw [signOfBool_eq_one_sub_two_mul]; simp [f, b10]
    have hsf01 : signOfBool f b01 = 1 := by
      rw [signOfBool_eq_one_sub_two_mul]; simp [f, b01]
    have hsf11 : signOfBool f b11 = -1 := by
      rw [signOfBool_eq_one_sub_two_mul]; simp [f, b11]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hval, hsf00, hsf10, hsf01, hsf11, hchi, hchi, hchi, hchi]
      simp [b00, b10, b01, b11]
      norm_num
  have hgran : IsFourierGranular f (1 / 2) := by
    rw [isFourierGranular_iff]
    intro s
    rcases hcases s with rfl | rfl | rfl | rfl
    · right; rw [hhat_vals.1]; norm_num
    · right; rw [hhat_vals.2.1]; norm_num
    · right; rw [hhat_vals.2.2.1]; norm_num
    · right; rw [hhat_vals.2.2.2]; norm_num
  have hopt : optParityLoss f = 1 / 4 := by
    obtain ⟨sBest, hsBest⟩ := exists_parityLoss_eq_optParityLoss f
    have hle : optParityLoss f ≤ 1 / 4 := by
      have h00 : parityLoss f (parityFn b00) = 1 / 4 := by
        rw [parityLoss_parityFn, hhat_vals.1]; norm_num
      rw [← h00]; exact optParityLoss_le f b00
    have hge : 1 / 4 ≤ optParityLoss f := by
      rw [← hsBest, parityLoss_parityFn]
      rcases hcases sBest with rfl | rfl | rfl | rfl
      · rw [hhat_vals.1]; norm_num
      · rw [hhat_vals.2.1]; norm_num
      · rw [hhat_vals.2.2.1]; norm_num
      · rw [hhat_vals.2.2.2]; norm_num
    linarith
  have hheavy : heavySet (qfsDist f) ((1 / 2 : ℝ) ^ 2) = Finset.univ := by
    ext s
    rw [mem_heavySet_iff, qfsDist_apply_toReal]
    simp only [Finset.mem_univ, iff_true]
    rcases hcases s with rfl | rfl | rfl | rfl
    · rw [hhat_vals.1]
    · rw [hhat_vals.2.1]
    · rw [hhat_vals.2.2.1]
    · rw [hhat_vals.2.2.2]; norm_num
  refine ⟨hgran, hopt, ?_⟩
  rw [hheavy, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- Joint non-vacuity instantiation of Theorems 1–3 and Corollary 1 on the non-degenerate 2-bit AND
function with `(τ, ε, δ, η) = (1/2, 1/4, 1/2, 1/200)`. -/
theorem nonvacuity_joint_theorems_instantiation :
    let f : BooleanFunction 2 := fun x => x 0 && x 1
    let τ : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let δ : ℝ := 1 / 2
    let η : ℝ := 1 / 200
    have hη0 : 0 ≤ η := by norm_num
    have hη1 : η ≤ 1 := by norm_num
    (1 - δ ≤
      (((literalProverPMF f τ δ η hη0 hη1).bind (parityVerifierPMF f τ ε δ)).toOuterMeasure
        {res | ∃ s₀, res = some s₀ ∧
          parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal) ∧
    (1 - δ ≤
      ((agnosticParityAlgoPMF f ε δ η hη0 hη1).toOuterMeasure
        {s₀ | parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal) := by
  intro f τ ε δ η hη0 hη1
  have hgran := nonvacuity_and2_granular.1
  have h3 := (interactive_proof_agnostic_parity f (τ := τ) (ε := ε) (δ := δ) (η := η)
    (by norm_num) hgran (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hη0 (by norm_num)).1
  have h2 := noisy_agnostic_parity_learning f (ε := ε) (δ := δ) (η := η)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη0 (by norm_num)
  exact ⟨h3, h2⟩

end Papers.arxiv_2411_09210
