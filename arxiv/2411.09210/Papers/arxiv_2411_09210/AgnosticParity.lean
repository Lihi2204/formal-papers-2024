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

public import Papers.arxiv_2411_09210.ErrorRectification
public import Papers.arxiv_2411_09210.QuantumQFS

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 1 and Theorem 2: Succinct Fourier Estimation and Agnostic Parity Learning with Noises

This module formalizes:
* **Corollary 1** (`\label{T noise2}`, `main.tex:180-195`): estimating all Fourier coefficients of a
  Boolean function `f` to `ℓ∞`-accuracy `ε` with `ℓ₀`-support at most `2 / ε²` using
  `k = O(log(n / δ) / ε⁴)` noisy QFS samples (`η ≤ ε² / 10`) and
  `k' = O(log(1 / (ε δ)) / ε²)` classical random examples, in time `Õ(n² log(n / δ) / ε⁶)` and
  space `O(n log(n / δ) / ε⁴)`.
* **Depolarizing-noise extension** (`main.tex:197-202`): applying Theorem 1 to the effective
  distribution `effQfsDist` of Eqs. (5)–(6).
* **Theorem 2** (`\label{T pac}`, `main.tex:207-217`): `1`-agnostic parity learning with noisy QFS
  samples and classical random examples.

## Main definitions

* `Papers.arxiv_2411_09210.fourierEstSampleCount`: classical sample count `k'`.
* `Papers.arxiv_2411_09210.succinctFourierEst`: succinct Fourier estimator `g̃` supported on `L`.
* `Papers.arxiv_2411_09210.fourierEstAlgoPMF`, `Papers.arxiv_2411_09210.agnosticParityAlgoPMF`:
  probabilistic algorithms for Corollary 1 and Theorem 2.
* `Papers.arxiv_2411_09210.argmaxSuccinct`: global maximizer of a succinct estimator `g̃`.
* `Papers.arxiv_2411_09210.fourierEstRunM`, `Papers.arxiv_2411_09210.fourierEstPeakSpace`:
  executable `TimeM ℕ` time and peak space bounds.

## Main results

* `Papers.arxiv_2411_09210.empiricalFourier_uniform_bound`: reusable Hoeffding + union bound
  over an arbitrary candidate finset `L`.
* `Papers.arxiv_2411_09210.noisy_qfs_fourier_estimation`: Corollary 1.
* `Papers.arxiv_2411_09210.depolarizing_qfs_error_rectification`: depolarizing-noise corollary
  (`main.tex:197-202`).
* `Papers.arxiv_2411_09210.noisy_agnostic_parity_learning`: Theorem 2.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.Algorithms.Lean Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Reusable Hoeffding + union bound for empirical Fourier estimation on a candidate set `L` -/

/-- Classical random example count `k' = ⌈(2 / γ²) log(2 M / δ')⌉` guaranteeing simultaneous
`γ`-accuracy on any candidate set of cardinality at most `M` with failure probability at most
`δ'`. -/
noncomputable def classicalEstSampleCount (M γ δ' : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (2 * M / δ') / γ ^ 2)

theorem classicalEstSampleCount_ge (M γ δ' : ℝ) :
    2 * Real.log (2 * M / δ') / γ ^ 2 ≤ (classicalEstSampleCount M γ δ' : ℝ) := by
  exact Nat.le_ceil _

theorem classicalEstSampleCount_le {M γ δ' : ℝ}
    (h : 0 ≤ 2 * Real.log (2 * M / δ') / γ ^ 2) :
    (classicalEstSampleCount M γ δ' : ℝ) ≤ 2 * Real.log (2 * M / δ') / γ ^ 2 + 1 := by
  exact (Nat.ceil_lt_add_one h).le

/-- Simultaneous empirical Fourier concentration on a finite candidate set `L`: if `|L| ≤ M` and
`k' ≥ 2 log(2 M / δ') / γ²`, then `|empiricalFourier f xs s - fourierHat f s| < γ` (and `≤ γ`)
holds for all `s ∈ L` with failure probability at most `δ'`. -/
theorem empiricalFourier_uniform_bound {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) {M γ δ' : ℝ} (hM : 0 < M) (hL : (L.card : ℝ) ≤ M)
    (hγ : 0 < γ) (hδ' : 0 < δ')
    (hk' : 2 * Real.log (2 * M / δ') / γ ^ 2 ≤ (k' : ℝ)) :
    ((PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
      {xs | ∃ s ∈ L, γ ≤ |empiricalFourier f xs s - fourierHat f s|}).toReal ≤ δ' := by
  classical
  have hcov :
      {xs : Fin k' → BitString n | ∃ s ∈ L, γ ≤ |empiricalFourier f xs s - fourierHat f s|} ⊆
      ⋃ s ∈ L, {xs | γ ≤ |empiricalFourier f xs s - fourierHat f s|} := by
    intro xs hxs
    rcases hxs with ⟨s, hs, hge⟩
    exact Set.mem_biUnion hs hge
  have hexp : 2 * Real.exp (-((k' : ℝ) * γ ^ 2) / 2) ≤ δ' / M := by
    have h1 : Real.log (2 * M / δ') ≤ (k' : ℝ) * γ ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ γ ^ 2)
      have heq : 2 * Real.log (2 * M / δ') / γ ^ 2 * γ ^ 2 = 2 * Real.log (2 * M / δ') := by
        field_simp
      linarith
    have h2 : -((k' : ℝ) * γ ^ 2) / 2 ≤ -Real.log (2 * M / δ') := by linarith
    have h3 : Real.exp (-((k' : ℝ) * γ ^ 2) / 2) ≤ (2 * M / δ')⁻¹ := by
      calc
        Real.exp (-((k' : ℝ) * γ ^ 2) / 2) ≤ Real.exp (-Real.log (2 * M / δ')) :=
          Real.exp_le_exp.mpr h2
        _ = (Real.exp (Real.log (2 * M / δ')))⁻¹ := Real.exp_neg _
        _ = (2 * M / δ')⁻¹ := by rw [Real.exp_log (by positivity)]
    have h4 : 2 * (2 * M / δ')⁻¹ = δ' / M := by field_simp
    linarith
  calc
    ((PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
      {xs | ∃ s ∈ L, γ ≤ |empiricalFourier f xs s - fourierHat f s|}).toReal
        ≤ ((PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
            (⋃ s ∈ L, {xs | γ ≤ |empiricalFourier f xs s - fourierHat f s|})).toReal :=
          ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hcov)
    _ ≤ ∑ s ∈ L, ((PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
          {xs | γ ≤ |empiricalFourier f xs s - fourierHat f s|}).toReal :=
          toOuterMeasure_biUnion_finset_toReal_le _ _ _
    _ ≤ ∑ _s ∈ L, (2 * Real.exp (-((k' : ℝ) * γ ^ 2) / 2)) :=
          Finset.sum_le_sum fun s _ => empiricalFourier_hoeffding f s hγ.le
    _ = (L.card : ℝ) * (2 * Real.exp (-((k' : ℝ) * γ ^ 2) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (δ' / M) := mul_le_mul hL hexp (by positivity) hM.le
    _ = δ' := by field_simp

/-! ### Corollary 1: Succinct Fourier estimation with noisy QFS -/

/-- Succinct Fourier estimator `g̃` supported on `L`, equal to `empiricalFourier f xs s` on `L`
and `0` outside `L` (`main.tex:188-192`). -/
noncomputable def succinctFourierEst {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) (xs : Fin k' → BitString n) (s : BitString n) : ℝ :=
  if s ∈ L then empiricalFourier f xs s else 0

theorem succinctFourierEst_eq_ite {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) (xs : Fin k' → BitString n) (s : BitString n) :
    succinctFourierEst f L xs s = if s ∈ L then empiricalFourier f xs s else 0 := by
  rfl

theorem succinctFourierEst_eq_zero_of_notMem {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) (xs : Fin k' → BitString n) {s : BitString n} (hs : s ∉ L) :
    succinctFourierEst f L xs s = 0 := by
  simp [succinctFourierEst, hs]

theorem succinctFourierEst_eq_of_mem {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) (xs : Fin k' → BitString n) {s : BitString n} (hs : s ∈ L) :
    succinctFourierEst f L xs s = empiricalFourier f xs s := by
  simp [succinctFourierEst, hs]

theorem supportCard_succinctFourierEst_le {n k' : ℕ} (f : BooleanFunction n)
    (L : Finset (BitString n)) (xs : Fin k' → BitString n) :
    (Finset.univ.filter fun s : BitString n => succinctFourierEst f L xs s ≠ 0).card ≤ L.card := by
  refine Finset.card_le_card fun s hs => ?_
  rw [Finset.mem_filter] at hs
  by_contra hnot
  exact hs.2 (succinctFourierEst_eq_zero_of_notMem f L xs hnot)

/-- Number of noisy QFS samples for Corollary 1 and Theorem 2: `k = O(log(n / δ) / ε⁴)`. -/
noncomputable def fourierEstQfsSamples (n : ℕ) (ε δ : ℝ) : ℕ :=
  errorRectSampleCount n (ε ^ 2) (δ / 2)

/-- Number of classical random examples for Corollary 1 and Theorem 2:
`k' = ⌈(2 / ε²) log(8 / (ε² δ))⌉ = O(log(1 / (ε δ)) / ε²)`. -/
noncomputable def fourierEstClassicalSamples (ε δ : ℝ) : ℕ :=
  classicalEstSampleCount (2 / ε ^ 2) ε (δ / 2)

theorem fourierEstQfsSamples_le (n : ℕ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fourierEstQfsSamples n ε δ : ℝ) ≤
      200004 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4 := by
  have h1 := errorRectSampleCount_le n (θ := ε ^ 2) (δ := δ / 2)
    (by positivity) (by nlinarith) (by positivity) (by linarith)
  have heq1 : (n : ℝ) / (δ / 2) = 2 * (n : ℝ) / δ := by ring
  have heq2 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [fourierEstQfsSamples]
  rwa [heq1, heq2] at h1

theorem fourierEstClassicalSamples_le {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fourierEstClassicalSamples ε δ : ℝ) ≤
      (4 * Real.log (1 / (ε * δ)) + 7) / ε ^ 2 := by
  rw [fourierEstClassicalSamples, classicalEstSampleCount]
  have harg : 2 * (2 / ε ^ 2) / (δ / 2) = 8 / (ε ^ 2 * δ) := by field_simp; ring
  rw [harg]
  have hpos : (1 : ℝ) ≤ 8 / (ε ^ 2 * δ) := by
    rw [one_le_div (by positivity)]
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog0 : 0 ≤ Real.log (8 / (ε ^ 2 * δ)) := Real.log_nonneg hpos
  have hceil := Nat.ceil_lt_add_one (a := 2 * Real.log (8 / (ε ^ 2 * δ)) / ε ^ 2) (by positivity)
  have hlog8 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num) h8
    rwa [Real.log_exp] at h
  have hlog_split : Real.log (8 / (ε ^ 2 * δ)) ≤ 3 + 2 * Real.log (1 / (ε * δ)) := by
    have h1 : 8 / (ε ^ 2 * δ) = 8 * (1 / (ε * δ)) ^ 2 * δ := by field_simp
    have hle : 8 / (ε ^ 2 * δ) ≤ 8 * (1 / (ε * δ)) ^ 2 := by
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) hδ1.le
    calc
      Real.log (8 / (ε ^ 2 * δ)) ≤ Real.log (8 * (1 / (ε * δ)) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = Real.log 8 + Real.log ((1 / (ε * δ)) ^ 2) :=
        Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 8 + 2 * Real.log (1 / (ε * δ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 3 + 2 * Real.log (1 / (ε * δ)) := by linarith
  have h1_le : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
  have hdiv : 2 * Real.log (8 / (ε ^ 2 * δ)) / ε ^ 2 ≤
      (6 + 4 * Real.log (1 / (ε * δ))) / ε ^ 2 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hadd : (6 + 4 * Real.log (1 / (ε * δ))) / ε ^ 2 + 1 / ε ^ 2 =
      (4 * Real.log (1 / (ε * δ)) + 7) / ε ^ 2 := by ring
  linarith

/-- Probabilistic algorithm for Corollary 1 (`main.tex:186-194`): runs Theorem 1 with
`θ = ε²`, `δ₁ = δ / 2`, then estimates `ĝ(s)` on `L` from `k'` uniform classical random examples,
returning the succinct pair `(L, g̃)`. -/
noncomputable def fourierEstAlgoPMF {n : ℕ} (f : BooleanFunction n)
    (ε δ η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PMF (Finset (BitString n) × (BitString n → ℝ)) :=
  ((Probability.PMF.iid (bitFlipNoiseDist (qfsDist f) η hη0 hη1)
      (fourierEstQfsSamples n ε δ)).bind
    fun T => errorRectificationPMF T (ε ^ 2)).bind fun L =>
      (PMF.uniformOfFintype (Fin (fourierEstClassicalSamples ε δ) → BitString n)).map fun xs =>
        (L, succinctFourierEst f L xs)

/-- **Corollary 1 (`\label{T noise2}`, `main.tex:180-195`)**:
For any Boolean function `f : BitString n → Bool`, `(ε, δ) ∈ (0, 1)²`, and noisy QFS bit-flip
strength `η ∈ [0, ε² / 10]`, `fourierEstAlgoPMF` uses `k = O(log(n / δ) / ε⁴)` noisy QFS samples
and `k' = O(log(1 / (ε δ)) / ε²)` classical random examples to output a succinct estimation
`(L, g̃)` satisfying `|L| ≤ ⌊2 / ε²⌋`, `g̃(s) = 0` for `s ∉ L`, `‖g̃‖₀ ≤ 2 / ε²`, and
`‖ĝ - g̃‖_∞ ≤ ε` with probability at least `1 - δ`. -/
theorem noisy_qfs_fourier_estimation {n : ℕ} (f : BooleanFunction n)
    {ε δ η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ ε ^ 2 / 10) :
    have hη1 : η ≤ 1 := by nlinarith
    1 - δ ≤
      ((fourierEstAlgoPMF f ε δ η hη0 hη1).toOuterMeasure
        {out |
          out.1.card ≤ Nat.floor (2 / ε ^ 2) ∧
          (∀ s, s ∉ out.1 → out.2 s = 0) ∧
          ((Finset.univ.filter fun s : BitString n => out.2 s ≠ 0).card : ℝ) ≤ 2 / ε ^ 2 ∧
          ∀ s : BitString n, |fourierHat f s - out.2 s| ≤ ε}).toReal := by
  intro hη1
  let μL := (Probability.PMF.iid (bitFlipNoiseDist (qfsDist f) η hη0 hη1)
    (fourierEstQfsSamples n ε δ)).bind fun T => errorRectificationPMF T (ε ^ 2)
  let μ := fourierEstAlgoPMF f ε δ η hη0 hη1
  let goodOut : Set (Finset (BitString n) × (BitString n → ℝ)) :=
    {out |
      out.1.card ≤ Nat.floor (2 / ε ^ 2) ∧
      (∀ s, s ∉ out.1 → out.2 s = 0) ∧
      ((Finset.univ.filter fun s : BitString n => out.2 s ≠ 0).card : ℝ) ≤ 2 / ε ^ 2 ∧
      ∀ s : BitString n, |fourierHat f s - out.2 s| ≤ ε}
  have hcompl : 1 - (μ.toOuterMeasure goodOutᶜ).toReal = (μ.toOuterMeasure goodOut).toReal := by
    have h := Probability.PMF.toOuterMeasure_toReal_add_compl μ goodOut
    linarith
  change 1 - δ ≤ (μ.toOuterMeasure goodOut).toReal
  rw [← hcompl]
  suffices hfail : (μ.toOuterMeasure goodOutᶜ).toReal ≤ δ by linarith
  have hstep1 :
      (μL.toOuterMeasure ({L | heavySet (qfsDist f) (ε ^ 2) ⊆ L ∧
          L.card ≤ Nat.floor (2 / ε ^ 2)}ᶜ)).toReal ≤ δ / 2 := by
    have hthm1 := noisy_qfs_error_rectification (qfsDist f) (θ := ε ^ 2) (δ := δ / 2)
      (by positivity) (by nlinarith) (by positivity) (by linarith) hη0 hη
    have hadd := Probability.PMF.toOuterMeasure_toReal_add_compl μL
      {L | heavySet (qfsDist f) (ε ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / ε ^ 2)}
    change 1 - δ / 2 ≤ (μL.toOuterMeasure _).toReal at hthm1
    linarith
  have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le μL
    (fun L => (PMF.uniformOfFintype (Fin (fourierEstClassicalSamples ε δ) → BitString n)).map
      fun xs => (L, succinctFourierEst f L xs))
    {L | heavySet (qfsDist f) (ε ^ 2) ⊆ L ∧ L.card ≤ Nat.floor (2 / ε ^ 2)}
    goodOutᶜ
    (by positivity : (0 : ℝ) ≤ δ / 2)
    (fun L _ ⟨hHsub, hLcard⟩ => by
      rw [toOuterMeasure_map_apply_toReal]
      have hsub_ev :
          (fun xs : Fin (fourierEstClassicalSamples ε δ) → BitString n =>
            (L, succinctFourierEst f L xs)) ⁻¹' goodOutᶜ ⊆
          {xs | ∃ s ∈ L, ε ≤ |empiricalFourier f xs s - fourierHat f s|} := by
        intro xs hnot
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, goodOut] at hnot
        by_contra hall
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hall
        apply hnot
        refine ⟨hLcard, fun s hs => succinctFourierEst_eq_zero_of_notMem f L xs hs, ?_, ?_⟩
        · have hc : ((Finset.univ.filter fun s => succinctFourierEst f L xs s ≠ 0).card : ℝ) ≤
              (L.card : ℝ) := by exact_mod_cast supportCard_succinctFourierEst_le f L xs
          have hfl : (L.card : ℝ) ≤ 2 / ε ^ 2 :=
            (Nat.cast_le.mpr hLcard).trans (Nat.floor_le (by positivity))
          exact hc.trans hfl
        · intro s
          by_cases hs : s ∈ L
          · rw [succinctFourierEst_eq_of_mem f L xs hs, abs_sub_comm]
            exact le_of_lt (hall s hs)
          · rw [succinctFourierEst_eq_zero_of_notMem f L xs hs, sub_zero]
            have hnotH : s ∉ heavySet (qfsDist f) (ε ^ 2) := fun h => hs (hHsub h)
            rw [mem_heavySet_iff, qfsDist_apply_toReal] at hnotH
            push Not at hnotH
            have habs_sq : |fourierHat f s| ^ 2 < ε ^ 2 := by simpa [sq_abs] using hnotH
            nlinarith [abs_nonneg (fourierHat f s)]
      have hLreal : (L.card : ℝ) ≤ 2 / ε ^ 2 :=
        (Nat.cast_le.mpr hLcard).trans (Nat.floor_le (by positivity))
      have hk' : 2 * Real.log (2 * (2 / ε ^ 2) / (δ / 2)) / ε ^ 2 ≤
          (fourierEstClassicalSamples ε δ : ℝ) := Nat.le_ceil _
      calc
        _ ≤ ((PMF.uniformOfFintype
              (Fin (fourierEstClassicalSamples ε δ) → BitString n)).toOuterMeasure
              {xs | ∃ s ∈ L, ε ≤ |empiricalFourier f xs s - fourierHat f s|}).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub_ev)
        _ ≤ δ / 2 :=
            empiricalFourier_uniform_bound f L (by positivity) hLreal hε0 (by positivity) hk')
  exact hbind.trans (by linarith)

/-! ### Executable `TimeM ℕ` time and space complexity for Corollary 1 and Theorem 2 -/

/-- Timed classical empirical Fourier evaluation on a candidate list `L` from `k'` random examples
(`main.tex:188-192`). Each `(s, x_j)` pair computes `g(x_j) χ_s(x_j)` in `n + 1` bit ops. -/
noncomputable def fourierEstEvalM {n k' : ℕ} (f : BooleanFunction n)
    (L : List (BitString n)) (xs : Fin k' → BitString n) :
    TimeM ℕ (BitString n → ℝ) := do
  TimeM.tick (L.length * k' * (n + 1) + 1)
  pure (succinctFourierEst f L.toFinset xs)

/-- Full executable timed computation for Corollary 1 (`main.tex:181`): error-rectification
followed by classical empirical Fourier estimation. -/
noncomputable def fourierEstRunM {n : ℕ} (f : BooleanFunction n) (ε δ : ℝ)
    (T : Fin (fourierEstQfsSamples n ε δ) → BitString n)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin (fourierEstQfsSamples n ε δ) →
      List (BitString (m + 1)) → BitString (m + 1))
    (xs : Fin (fourierEstClassicalSamples ε δ) → BitString n) :
    TimeM ℕ (List (BitString n) × (BitString n → ℝ)) := do
  let L ← errorRectRunM T (ε ^ 2) tie
  let gtilde ← fourierEstEvalM f L xs
  pure (L, gtilde)

/-- Peak bit-space usage of Corollary 1 and Theorem 2: error-rectification workspace plus
streaming `|L| ≤ ⌊2 / ε²⌋` empirical counters over `k'` examples (`main.tex:181,210`). -/
noncomputable def fourierEstPeakSpace (n : ℕ) (ε δ : ℝ) : ℕ :=
  errorRectPeakSpace n (Nat.floor (2 / ε ^ 2)) (fourierEstQfsSamples n ε δ) +
    n + 2 * Nat.floor (2 / ε ^ 2) * (Nat.log 2 (fourierEstClassicalSamples ε δ + 1) + 1)

/-- **Time complexity of Corollary 1 and Theorem 2 (`main.tex:181,210`)**:
`time = Õ(n² log(n / δ) / ε⁶)`. -/
theorem fourierEstRunM_time_le {n : ℕ} (hn : 2 ≤ n) (f : BooleanFunction n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (T : Fin (fourierEstQfsSamples n ε δ) → BitString n)
    (tie : (m : ℕ) → m + 1 ≤ n → Fin (fourierEstQfsSamples n ε δ) →
      List (BitString (m + 1)) → BitString (m + 1))
    (xs : Fin (fourierEstClassicalSamples ε δ) → BitString n) :
    ((fourierEstRunM f ε δ T tie xs).time : ℝ) ≤
      24000100 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) *
        (Real.log ((fourierEstQfsSamples n ε δ : ℝ) + 2) + 1) := by
  let k := fourierEstQfsSamples n ε δ
  let k' := fourierEstClassicalSamples ε δ
  let cap := Nat.floor (2 / ε ^ 2)
  have hcap1 : 1 ≤ cap := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith)
  have hcap_le : (cap : ℝ) ≤ 2 / ε ^ 2 := Nat.floor_le (by positivity)
  have ht1 := errorRectRunM_time_le hn (θ := ε ^ 2) (δ := δ / 2)
    (by positivity) (by nlinarith) (by positivity) (by linarith) T tie
  have harg : (n : ℝ) / (δ / 2) = 2 * (n : ℝ) / δ := by ring
  have hpow6 : (ε ^ 2) ^ 3 = ε ^ 6 := by ring
  rw [harg, hpow6] at ht1
  have hLlen : (errorRectRunM T (ε ^ 2) tie).ret.length ≤ cap :=
    length_errorRectRunM_le T (by positivity) (by nlinarith) tie
  have hk'_le : (k' : ℝ) ≤ (4 * Real.log (1 / (ε * δ)) + 7) / ε ^ 2 :=
    fourierEstClassicalSamples_le hε0 hε1 hδ0 hδ1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2nd : (1 : ℝ) ≤ Real.log (2 * (n : ℝ) / δ) := by
    have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h1 : (1 : ℝ) < Real.log 4 := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hl
    exact le_of_lt (lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) h4))
  have hlog_inv2 : Real.log (1 / (ε * δ)) ≤ 2 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) := by
    have hsplit : Real.log (1 / (ε * δ)) = Real.log (1 / ε) + Real.log (1 / δ) := by
      have : 1 / (ε * δ) = (1 / ε) * (1 / δ) := by ring
      rw [this, Real.log_mul (by positivity) (by positivity)]
    have hle1 : Real.log (1 / ε) ≤ 1 / ε ^ 2 := by
      have h1 : 1 / ε ≤ Real.exp (1 / ε) := by linarith [Real.add_one_le_exp (1 / ε)]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_exp] at h2
      have h3 : 1 / ε ≤ 1 / ε ^ 2 := by rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith
      exact h2.trans h3
    have hle2 : Real.log (1 / δ) ≤ Real.log (2 * (n : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hδ0]; linarith)
    have hinv_e2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    have ha : Real.log (1 / ε) ≤ (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) :=
      hle1.trans (le_mul_of_one_le_right (by positivity) hlog2nd)
    have hb : Real.log (1 / δ) ≤ (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) :=
      hle2.trans (le_mul_of_one_le_left (by positivity) hinv_e2)
    linarith
  have hk'_bound : (k' : ℝ) ≤ 15 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4 := by
    have h7 : (7 : ℝ) ≤ 7 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) := by
      have hinv_e2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
      nlinarith
    have hnum : 4 * Real.log (1 / (ε * δ)) + 7 ≤
        15 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) := by linarith
    calc
      (k' : ℝ) ≤ (4 * Real.log (1 / (ε * δ)) + 7) / ε ^ 2 := hk'_le
      _ ≤ (15 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ)) / ε ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = 15 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4 := by ring
  have hlogk : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
    have : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have ht2 : ((fourierEstEvalM f (errorRectRunM T (ε ^ 2) tie).ret xs).time : ℝ) ≤
      100 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) *
        (Real.log ((k : ℝ) + 2) + 1) := by
    simp only [fourierEstEvalM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    push_cast
    have hLreal : ((errorRectRunM T (ε ^ 2) tie).ret.length : ℝ) ≤ 2 / ε ^ 2 :=
      (Nat.cast_le.mpr hLlen).trans hcap_le
    have hn1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hbase : (1 : ℝ) ≤ (n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6 := by
      rw [one_le_div (by positivity)]
      have hε6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε0.le hε1.le
      nlinarith
    have hprod :
        ((errorRectRunM T (ε ^ 2) tie).ret.length : ℝ) * (k' : ℝ) * ((n : ℝ) + 1) ≤
          30 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) := by
      calc
        ((errorRectRunM T (ε ^ 2) tie).ret.length : ℝ) * (k' : ℝ) * ((n : ℝ) + 1)
            ≤ (2 / ε ^ 2) * (15 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4) * (n : ℝ) ^ 2 := by
              gcongr
        _ = 30 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) := by ring
    have h31 :
        ((errorRectRunM T (ε ^ 2) tie).ret.length : ℝ) * (k' : ℝ) * ((n : ℝ) + 1) + 1 ≤
          31 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) := by linarith
    have hmul := le_mul_of_one_le_right
      (show (0 : ℝ) ≤ 31 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) by positivity) hlogk
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) *
      (Real.log ((k : ℝ) + 2) + 1) by positivity]
  have htime_eq : (fourierEstRunM f ε δ T tie xs).time =
      (errorRectRunM T (ε ^ 2) tie).time +
        (fourierEstEvalM f (errorRectRunM T (ε ^ 2) tie).ret xs).time := by
    simp [fourierEstRunM]
  rw [htime_eq, Nat.cast_add]
  have ht1' : ((errorRectRunM T (ε ^ 2) tie).time : ℝ) ≤
      12000000 * ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) *
        (Real.log ((k : ℝ) + 2) + 1) := ht1
  have hpos_term : (0 : ℝ) ≤ ((n : ℝ) ^ 2 * Real.log (2 * (n : ℝ) / δ) / ε ^ 6) *
      (Real.log ((k : ℝ) + 2) + 1) := by positivity
  linarith

/-- **Space complexity of Corollary 1 and Theorem 2 (`main.tex:181,210`)**:
`space = O(n log(n / δ) / ε⁴)`. -/
theorem fourierEstPeakSpace_le {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fourierEstPeakSpace n ε δ : ℝ) ≤
      600200 * ((n : ℝ) * Real.log (2 * (n : ℝ) / δ) / ε ^ 4) := by
  have hs1 := errorRectPeakSpace_le hn (θ := ε ^ 2) (δ := δ / 2)
    (by positivity) (by nlinarith) (by positivity) (by linarith)
  have harg : (n : ℝ) / (δ / 2) = 2 * (n : ℝ) / δ := by ring
  have hpow4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [harg, hpow4] at hs1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2nd : (1 : ℝ) ≤ Real.log (2 * (n : ℝ) / δ) := by
    have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h1 : (1 : ℝ) < Real.log 4 := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hl
    exact le_of_lt (lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) h4))
  have hinv_e4 : (1 : ℝ) ≤ 1 / ε ^ 4 := by
    rw [one_le_div (by positivity)]
    exact pow_le_one₀ hε0.le hε1.le
  have hcap_le : (Nat.floor (2 / ε ^ 2) : ℝ) ≤ 2 / ε ^ 2 := Nat.floor_le (by positivity)
  have hk'_le : (fourierEstClassicalSamples ε δ : ℝ) ≤
      15 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4 := by
    have h1 := fourierEstClassicalSamples_le hε0 hε1 hδ0 hδ1
    have hlog_inv2 : Real.log (1 / (ε * δ)) ≤ 2 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) := by
      have hsplit : Real.log (1 / (ε * δ)) = Real.log (1 / ε) + Real.log (1 / δ) := by
        have : 1 / (ε * δ) = (1 / ε) * (1 / δ) := by ring
        rw [this, Real.log_mul (by positivity) (by positivity)]
      have hle1 : Real.log (1 / ε) ≤ 1 / ε ^ 2 := by
        have ha : 1 / ε ≤ Real.exp (1 / ε) := by linarith [Real.add_one_le_exp (1 / ε)]
        have hb := Real.log_le_log (by positivity) ha
        rw [Real.log_exp] at hb
        have hc : 1 / ε ≤ 1 / ε ^ 2 := by rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith
        exact hb.trans hc
      have hle2 : Real.log (1 / δ) ≤ Real.log (2 * (n : ℝ) / δ) :=
        Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hδ0]; linarith)
      have hinv_e2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
      linarith [hle1.trans (le_mul_of_one_le_right (by positivity) hlog2nd),
        hle2.trans (le_mul_of_one_le_left (by positivity) hinv_e2)]
    have hinv_e2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    have h7 : (7 : ℝ) ≤ 7 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ) := by nlinarith
    calc
      (fourierEstClassicalSamples ε δ : ℝ) ≤ (4 * Real.log (1 / (ε * δ)) + 7) / ε ^ 2 := h1
      _ ≤ (15 * (1 / ε ^ 2) * Real.log (2 * (n : ℝ) / δ)) / ε ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 15 * Real.log (2 * (n : ℝ) / δ) / ε ^ 4 := by ring
  set Lnd := Real.log (2 * (n : ℝ) / δ)
  have hlogk' : (Nat.log 2 (fourierEstClassicalSamples ε δ + 1) : ℝ) + 1 ≤
      34 * (Lnd / ε ^ 2) := by
    have h1_le_e4 : (1 : ℝ) ≤ Lnd / ε ^ 4 := by
      rw [one_le_div (by positivity)]
      have : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1.le
      nlinarith
    have hk'_add : (fourierEstClassicalSamples ε δ : ℝ) + 1 ≤ 16 * (Lnd / ε ^ 4) := by
      have heq1 : 15 * Lnd / ε ^ 4 = 15 * (Lnd / ε ^ 4) := by ring
      linarith
    have hpow : (2 : ℝ) ^ Nat.log 2 (fourierEstClassicalSamples ε δ + 1) ≤
        (fourierEstClassicalSamples ε δ : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have hlog_le := Real.log_le_log (by positivity) (hpow.trans hk'_add)
    rw [Real.log_pow] at hlog_le
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_rhs : Real.log (16 * (Lnd / ε ^ 4)) ≤ 16 * (Lnd / ε ^ 2) := by
      have hsplit : 16 * (Lnd / ε ^ 4) = (16 * Lnd) * (1 / ε ^ 4) := by ring
      rw [hsplit, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
      have hlog16 : Real.log 16 ≤ 4 := by
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h := Real.log_le_log (by norm_num) h16
        rwa [Real.log_exp] at h
      have hlogL : Real.log Lnd ≤ Lnd := by
        have h1 : Lnd ≤ Real.exp Lnd := by linarith [Real.add_one_le_exp Lnd]
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_exp] at h2
      have hb : Real.log (1 / ε ^ 4) ≤ 4 / ε := by
        have hpow_eq : (1 / ε ^ 4 : ℝ) = (1 / ε) ^ 4 := by ring
        rw [hpow_eq, Real.log_pow]
        have h1 : 1 / ε ≤ Real.exp (1 / ε) := by linarith [Real.add_one_le_exp (1 / ε)]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_exp] at h2
        have h4eq : 4 * (1 / ε) = 4 / ε := by ring
        push_cast
        linarith
      have hinv_e2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
      have h4e : 4 / ε ≤ 4 * (Lnd / ε ^ 2) := by
        have h1 : 4 / ε ≤ 4 / ε ^ 2 := by rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith
        have h2 : 4 / ε ^ 2 ≤ (4 / ε ^ 2) * Lnd :=
          le_mul_of_one_le_right (by positivity) hlog2nd
        have heq : (4 / ε ^ 2) * Lnd = 4 * (Lnd / ε ^ 2) := by ring
        linarith
      have hLnd_le : Lnd ≤ Lnd / ε ^ 2 := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ Lnd) hinv_e2
        have heq : Lnd * (1 / ε ^ 2) = Lnd / ε ^ 2 := by ring
        linarith
      have h1_le_e2 : (1 : ℝ) ≤ Lnd / ε ^ 2 := hlog2nd.trans hLnd_le
      linarith
    have hnat_le : (Nat.log 2 (fourierEstClassicalSamples ε δ + 1) : ℝ) ≤
        32 * (Lnd / ε ^ 2) := by nlinarith
    have h1_le : (1 : ℝ) ≤ 2 * (Lnd / ε ^ 2) := by
      have : (1 : ℝ) ≤ Lnd / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    linarith
  unfold fourierEstPeakSpace
  push_cast
  have hterm_n : (n : ℝ) ≤ (n : ℝ) * Lnd / ε ^ 4 := by
    have : (n : ℝ) ≤ (n : ℝ) * (Lnd * (1 / ε ^ 4)) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith)
    have heq : (n : ℝ) * (Lnd * (1 / ε ^ 4)) = (n : ℝ) * Lnd / ε ^ 4 := by ring
    linarith
  have hterm_cnt :
      2 * (Nat.floor (2 / ε ^ 2) : ℝ) *
        ((Nat.log 2 (fourierEstClassicalSamples ε δ + 1) : ℝ) + 1) ≤
      136 * ((n : ℝ) * Lnd / ε ^ 4) := by
    calc
      2 * (Nat.floor (2 / ε ^ 2) : ℝ) *
          ((Nat.log 2 (fourierEstClassicalSamples ε δ + 1) : ℝ) + 1)
          ≤ 2 * (2 / ε ^ 2) * (34 * (Lnd / ε ^ 2)) := by gcongr
      _ = 136 * (1 * (Lnd / ε ^ 4)) := by ring
      _ ≤ 136 * ((n : ℝ) * (Lnd / ε ^ 4)) := by gcongr; linarith
      _ = 136 * ((n : ℝ) * Lnd / ε ^ 4) := by ring
  have hs1' :
      (errorRectPeakSpace n (Nat.floor (2 / ε ^ 2)) (fourierEstQfsSamples n ε δ) : ℝ) ≤
        600012 * ((n : ℝ) * Lnd / ε ^ 4) := hs1
  have hpos_base : 0 ≤ (n : ℝ) * Lnd / ε ^ 4 := by positivity
  linarith

/-! ### Depolarizing-noise extension (`main.tex:197-202`) -/

/-- **Depolarizing-noise error rectification (`main.tex:197-202`)**:
Under single-qubit depolarizing noise `η_dep ≤ (1 / 11) θ` (so `η_eff = η_dep - η_dep² / 2 ≤
(1 / 10) * ((10 / 11) θ)`), Theorem 1 applied to the depolarized QFS distribution
`bitFlipNoiseDist (effQfsDist f η_eff) η_eff` (Eqs. (5)–(6)) recovers all `θ`-heavy Fourier
coefficients of `f` with probability at least `1 - δ` and list size at most `⌊22 / (10 θ)⌋`. -/
theorem depolarizing_qfs_error_rectification {n : ℕ} (f : BooleanFunction n)
    {θ δ η_dep : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η_dep) (hη : η_dep ≤ θ / 11) :
    let ηe := effFlipRate η_dep
    have hηe0 : 0 ≤ ηe := effFlipRate_nonneg hη0 (by linarith)
    have hηe1 : ηe ≤ 1 := (effFlipRate_le_half η_dep).trans (by norm_num)
    1 - δ ≤
      (((Probability.PMF.iid (bitFlipNoiseDist (effQfsDist f ηe hηe0 hηe1) ηe hηe0 hηe1)
          (errorRectSampleCount n (10 / 11 * θ) δ)).bind
        fun T => errorRectificationPMF T (10 / 11 * θ)).toOuterMeasure
        {L | heavySet (qfsDist f) θ ⊆ L ∧ L.card ≤ Nat.floor (2 / (10 / 11 * θ))}).toReal := by
  intro ηe hηe0 hηe1
  have hηe_le : ηe ≤ (10 / 11 * θ) / 10 := by
    have h1 : ηe ≤ η_dep := by
      have heq := effFlipRate_eq_half_one_sub_sq η_dep
      change effFlipRate η_dep ≤ η_dep
      rw [heq]
      nlinarith [sq_nonneg η_dep]
    linarith
  have hthm1 := noisy_qfs_error_rectification (effQfsDist f ηe hηe0 hηe1)
    (θ := 10 / 11 * θ) (δ := δ) (η := ηe)
    (by positivity) (by linarith) hδ0 hδ1 hηe0 hηe_le
  have hsub : heavySet (qfsDist f) θ ⊆ heavySet (effQfsDist f ηe hηe0 hηe1) (10 / 11 * θ) := by
    intro s hs
    rw [mem_heavySet_iff, effQfsDist_apply_toReal]
    rw [mem_heavySet_iff, qfsDist_apply_toReal] at hs
    have h1sub : 10 / 11 ≤ 1 - ηe := by linarith
    have hnonneg : (0 : ℝ) ≤ if s = 0 then ηe else 0 := by split_ifs <;> linarith
    have hmul : 10 / 11 * θ ≤ (1 - ηe) * fourierHat f s ^ 2 :=
      mul_le_mul h1sub hs (by positivity) (by linarith)
    linarith
  refine hthm1.trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  refine MeasureTheory.measure_mono fun L hL => ⟨hsub.trans hL.1, hL.2⟩

/-! ### Theorem 2: Agnostic parity learning with noises -/

/-- Efficient global maximizer of a succinct function `g̃(s) = if s ∈ L then val s else 0` over
all `s ∈ BitString n`: picks a maximizer in `L` when `max_{s ∈ L} val s ≥ 0` or `L = Finset.univ`,
and otherwise picks a bitstring outside `L` (where `g̃` equals `0`). -/
noncomputable def argmaxSuccinct {n : ℕ} (L : Finset (BitString n))
    (val : BitString n → ℝ) : BitString n := by
  classical
  exact
    if hL : L.Nonempty then
      let sL := (Finset.exists_max_image L val hL).choose
      if 0 ≤ val sL then sL
      else if hne : ∃ s : BitString n, s ∉ L then hne.choose else sL
    else 0

theorem argmaxSuccinct_ge {n : ℕ} (L : Finset (BitString n)) (val : BitString n → ℝ)
    (s : BitString n) :
    (if s ∈ L then val s else 0) ≤
      (if argmaxSuccinct L val ∈ L then val (argmaxSuccinct L val) else 0) := by
  classical
  by_cases hL : L.Nonempty
  · have hmem : (Finset.exists_max_image L val hL).choose ∈ L :=
      (Finset.exists_max_image L val hL).choose_spec.1
    have hmax : ∀ u ∈ L, val u ≤ val (Finset.exists_max_image L val hL).choose :=
      (Finset.exists_max_image L val hL).choose_spec.2
    have harg0 : argmaxSuccinct L val =
        if 0 ≤ val (Finset.exists_max_image L val hL).choose then
          (Finset.exists_max_image L val hL).choose
        else if hne : ∃ u : BitString n, u ∉ L then hne.choose
        else (Finset.exists_max_image L val hL).choose := by
      unfold argmaxSuccinct
      rw [dite_eq_left hL]
    rw [harg0]
    by_cases hpos : 0 ≤ val (Finset.exists_max_image L val hL).choose
    · rw [ite_eq_left_iff.mpr fun hc => absurd hpos hc]
      simp only [hmem, ite_true]
      split_ifs with hs
      · exact hmax s hs
      · exact hpos
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hpos]
      by_cases hne : ∃ u : BitString n, u ∉ L
      · rw [dite_eq_left hne]
        have hnot : hne.choose ∉ L := hne.choose_spec
        simp only [hnot, ite_false]
        split_ifs with hs
        · exact (hmax s hs).trans (le_of_not_ge hpos)
        · exact le_rfl
      · rw [dite_eq_right hne]
        have hs_in : s ∈ L := by
          by_contra hnot
          exact hne ⟨s, hnot⟩
        simp only [hmem, hs_in, ite_true]
        exact hmax s hs_in
  · have hemp : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    simp [hemp]

/-- Any global maximizer `s₀` of an `ε`-uniform approximation `gEst` to `ĝ` achieves agnostic parity
loss within `ε` of optimal (`main.tex:214-216`). -/
theorem parityLoss_le_opt_of_fourier_approx {n : ℕ} (f : BooleanFunction n)
    {gEst : BitString n → ℝ} {s₀ : BitString n} {ε : ℝ}
    (happrox : ∀ s : BitString n, |fourierHat f s - gEst s| ≤ ε)
    (hmax : ∀ s : BitString n, gEst s ≤ gEst s₀) :
    parityLoss f (parityFn s₀) ≤ optParityLoss f + ε := by
  obtain ⟨s₁, hs₁_opt⟩ := exists_parityLoss_eq_optParityLoss f
  have h0 : gEst s₀ - ε ≤ fourierHat f s₀ := by
    have := (abs_sub_le_iff.mp (happrox s₀)).2
    linarith
  have h1 : fourierHat f s₁ - ε ≤ gEst s₁ := by
    have := (abs_sub_le_iff.mp (happrox s₁)).1
    linarith
  have hhat : fourierHat f s₁ - 2 * ε ≤ fourierHat f s₀ := by
    have := hmax s₁
    linarith
  rw [← hs₁_opt, parityLoss_parityFn, parityLoss_parityFn]
  linarith

/-- Probabilistic algorithm for Theorem 2 (`main.tex:214-216`): runs Corollary 1 to get `(L, g̃)`
and outputs `s₀ = argmaxSuccinct L g̃`. -/
noncomputable def agnosticParityAlgoPMF {n : ℕ} (f : BooleanFunction n)
    (ε δ η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF (BitString n) :=
  (fourierEstAlgoPMF f ε δ η hη0 hη1).map fun out => argmaxSuccinct out.1 out.2

/-- **Theorem 2 (`\label{T pac}`, `main.tex:207-217`)**:
For any Boolean function `f : BitString n → Bool`, `(ε, δ) ∈ (0, 1)²`, and noisy QFS bit-flip
strength `η ∈ [0, ε² / 10]`, `agnosticParityAlgoPMF` takes `k = O(log(n / δ) / ε⁴)` noisy QFS
samples and `k' = O(log(1 / (ε δ)) / ε²)` classical random examples and outputs `s₀ ∈ {0, 1}ⁿ`
satisfying `L_f(s₀ · x) ≤ min_s L_f(s · x) + ε` with probability at least `1 - δ`. -/
theorem noisy_agnostic_parity_learning {n : ℕ} (f : BooleanFunction n)
    {ε δ η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ ε ^ 2 / 10) :
    have hη1 : η ≤ 1 := by nlinarith
    1 - δ ≤
      ((agnosticParityAlgoPMF f ε δ η hη0 hη1).toOuterMeasure
        {s₀ | parityLoss f (parityFn s₀) ≤ optParityLoss f + ε}).toReal := by
  intro hη1
  rw [agnosticParityAlgoPMF, toOuterMeasure_map_apply_toReal]
  have hcor1 := noisy_qfs_fourier_estimation f hε0 hε1 hδ0 hδ1 hη0 hη
  refine hcor1.trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  refine MeasureTheory.measure_mono fun out hout => ?_
  rcases hout with ⟨_, hzero, _, happrox⟩
  have hmax : ∀ s : BitString n, out.2 s ≤ out.2 (argmaxSuccinct out.1 out.2) := by
    intro s
    have hge := argmaxSuccinct_ge out.1 out.2 s
    have heq : ∀ u : BitString n, (if u ∈ out.1 then out.2 u else 0) = out.2 u := by
      intro u
      split_ifs with hu
      · rfl
      · exact (hzero u hu).symm
    rwa [heq s, heq (argmaxSuccinct out.1 out.2)] at hge
  exact parityLoss_le_opt_of_fourier_approx f happrox hmax

end Papers.arxiv_2411_09210
