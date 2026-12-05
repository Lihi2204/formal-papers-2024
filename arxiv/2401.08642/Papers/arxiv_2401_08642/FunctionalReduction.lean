module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_08642.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Functional Reduction Lemmas and Coefficient Algebra for Periodically Correlated Increments

Section 3 of Maksym Luz and Mikhail Moklyachuk, *Prediction problem for continuous time stochastic
processes with periodically correlated increments observed with noise*, `arXiv:2401.08642v1`.

## Main declarations

`negBinomCoeff`, `negBinomCoeff_conv_binom`, `hasSum_negBinomCoeff`, `stepNegBinomCoeff`,
`hasSum_stepNegBinomCoeff`, `bCoeffCont`, `vCoeffCont`, `lemma_3_1_functional_reduction`,
`bCoeffFinite`, `vCoeffFinite`, `corollary_3_2_finite_horizon_reduction`, `dTauAction`,
`dTauFiniteAction`, `aTauCoeff`, `aTauFiniteCoeff`, `dTauAction_eq_tsum_negBinomCoeff`,
`dTauFiniteAction_eq_dTauAction_trunc`, `aTauFiniteCoeff_eq_aTauCoeff_trunc`,
`tsum_aTauCoeff_exp_eq`, `periodFourierCoeff`, `bCoeffCont_period_fourierCoeff`,
`bCoeffFinite_period_fourierCoeff`, `period_parseval_gladyshev`, `lemma_3_2_series_representation`,
`corollary_3_3_finite_series_representation`, `mse_eq_of_sub_observed`, `mse_eq_of_sub_observed_Lp`,
`fr_witness_A_eq`, `fr_witness_B_eq`, `fr_witness_V_eq`, `fr_witness_corollary_3_2`.

## Source correspondence

`main.tex` (L533–665, L717–729, L862–930, L2222–2289):
`\label{predst A_cont}`, `\label{koefv_cont}`, `\label{koef b_cont}` (`nthIncrement`, `bCoeffCont`,
`vCoeffCont`, `negBinomCoeff`, `hasSum_negBinomCoeff`, `lemma_3_1_functional_reduction`);
`\label{nas predst A_T_e_c}`, `\label{koefv_N_cont}`, `\label{koef_N b_cont}` (`bCoeffFinite`,
`vCoeffFinite`, `corollary_3_2_finite_horizon_reduction`); `\label{predst H_cont}`,
`\label{a_b_relation_e_n_c}`, `\label{coeff a_mu_e_n_c}`, `\label{peretv}` (`stepNegBinomCoeff`,
`hasSum_stepNegBinomCoeff`, `dTauAction`, `aTauCoeff`, `dTauAction_eq_tsum_negBinomCoeff`,
`tsum_aTauCoeff_exp_eq`, `periodFourierCoeff`, `bCoeffCont_period_fourierCoeff`,
`lemma_3_2_series_representation`); `\label{nas predst H_T_e_c}`, `\label{a_b_N_relation}`
(`dTauFiniteAction`, `aTauFiniteCoeff`, `dTauFiniteAction_eq_dTauAction_trunc`,
`aTauFiniteCoeff_eq_aTauCoeff_trunc`, `bCoeffFinite_period_fourierCoeff`,
`corollary_3_3_finite_series_representation`); `\label{mainformula_e_n_c}`
(`mse_eq_of_sub_observed`, `mse_eq_of_sub_observed_Lp`).
-/

public section

namespace Papers.arxiv_2401_08642

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators

/-! ### Section 1: Negative Binomial Coefficients `d(k)` and `d_τ(k)` -/

/-- Negative binomial coefficient `d(k) = [x^k](1 - x)^{-d}` for `d, k : ℕ`. -/
def negBinomCoeff (d k : ℕ) : ℕ :=
  if d = 0 then (if k = 0 then 1 else 0) else Nat.choose (k + d - 1) (d - 1)

theorem negBinomCoeff_def (d k : ℕ) :
    negBinomCoeff d k =
      if d = 0 then (if k = 0 then 1 else 0) else Nat.choose (k + d - 1) (d - 1) := by rfl

@[simp] theorem negBinomCoeff_zero_left (k : ℕ) :
    negBinomCoeff 0 k = if k = 0 then 1 else 0 := by simp [negBinomCoeff]

@[simp] theorem negBinomCoeff_zero_right (d : ℕ) :
    negBinomCoeff d 0 = 1 := by cases d <;> simp [negBinomCoeff]

@[simp] theorem negBinomCoeff_one_left (k : ℕ) : negBinomCoeff 1 k = 1 := by simp [negBinomCoeff]

private lemma negBinomCoeff_succ_sub (d k : ℕ) :
    (negBinomCoeff (d + 1) (k + 1) : ℤ) - (negBinomCoeff (d + 1) k : ℤ) =
      (negBinomCoeff d (k + 1) : ℤ) := by
  cases d with
  | zero => simp [negBinomCoeff]
  | succ d =>
    simp only [negBinomCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show k + 1 + (d + 1 + 1) - 1 = (k + d + 1) + 1 by omega,
      show k + (d + 1 + 1) - 1 = k + d + 1 by omega,
      show k + 1 + (d + 1) - 1 = k + d + 1 by omega, Nat.choose_succ_succ]; push_cast; ring

private lemma negBinomCoeff_succ_eq_sum (d k : ℕ) :
    negBinomCoeff (d + 1) k = ∑ j ∈ Finset.range (k + 1), negBinomCoeff d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]; have := negBinomCoeff_succ_sub d k; omega

private lemma negBinomCoeff_mono {d k₁ k₂ : ℕ} (hd : 1 ≤ d) (hk : k₁ ≤ k₂) :
    negBinomCoeff d k₁ ≤ negBinomCoeff d k₂ := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [negBinomCoeff] using Nat.choose_le_choose d' (by omega : k₁ + d' ≤ k₂ + d')

/-- Discrete convolution inverse identity: `∑_{l ≤ min d m} (-1)^l C(d, l) d(m - l) = δ_{m, 0}`. -/
theorem negBinomCoeff_conv_binom (d m : ℕ) :
    ∑ l ∈ Finset.range (min d m + 1), ((-1 : ℤ) ^ l * (Nat.choose d l : ℤ)) *
      (negBinomCoeff d (m - l) : ℤ) = if m = 0 then 1 else 0 := by
  let c : ℕ → ℕ → ℤ := fun n l ↦ (-1 : ℤ) ^ l * (Nat.choose n l : ℤ)
  let f : ℕ → ℕ → ℤ := fun n k ↦ (negBinomCoeff n k : ℤ)
  suffices hmain : ∀ n k, ∑ l ∈ Finset.range (k + 1), c n l * f n (k - l) =
      if k = 0 then 1 else 0 by
    rw [← hmain d m]; exact Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnl ↦ by
      rw [Finset.mem_range] at hl hnl; simp [Nat.choose_eq_zero_of_lt (by omega : d < l)]
  intro n; induction n with
  | zero =>
    intro k; cases k with
    | zero => simp [c, f]
    | succ k =>
      rw [Finset.sum_eq_zero]; · simp
      · exact fun l _ ↦ if hl : l = 0 then by simp [hl, f] else by
          simp [c, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl)]
  | succ d ih =>
    intro k; rw [← ih k]; cases k with
    | zero => simp [c, f]
    | succ m =>
      rw [Finset.sum_range_succ', show ∑ l ∈ Finset.range (m + 1),
          c (d + 1) (l + 1) * f (d + 1) (m + 1 - (l + 1)) =
          (∑ l ∈ Finset.range (m + 1), c d (l + 1) * f (d + 1) (m + 1 - (l + 1))) -
          ∑ l ∈ Finset.range (m + 1), c d l * f (d + 1) (m - l) by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [c, Nat.choose_succ_succ' d l, Nat.succ_sub_succ]; push_cast; ring,
        show c (d + 1) 0 * f (d + 1) (m + 1 - 0) = c d 0 * f (d + 1) (m + 1 - 0) by simp [c],
        sub_add_eq_add_sub, ← Finset.sum_range_succ' (fun l ↦ c d l * f (d + 1) (m + 1 - l)),
        Finset.sum_range_succ (fun l ↦ c d l * f (d + 1) (m + 1 - l)) (m + 1),
        Nat.sub_self, add_sub_right_comm, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun l hl ↦ show c d l * f (d + 1) (m + 1 - l) -
          c d l * f (d + 1) (m - l) = c d l * f d (m + 1 - l) by
            obtain ⟨k, _⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hl))
            rw [show m - l = k by omega, show m + 1 - l = k + 1 by omega, ← mul_sub]
            exact congrArg (c d l * ·) (negBinomCoeff_succ_sub d k),
        Finset.sum_range_succ (fun l ↦ c d l * f d (m + 1 - l)) (m + 1)]; simp [f]

private lemma sum_negBinomCoeff_pow {R : Type*} [CommSemiring R] (d k : ℕ) (x : R) :
    ∑ j ∈ Finset.range (k + 1), (negBinomCoeff d j : R) * x ^ j * x ^ (k - j) =
      (negBinomCoeff (d + 1) k : R) * x ^ k := by
  rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hj))],
    ← Finset.sum_mul, negBinomCoeff_succ_eq_sum]; push_cast; rfl

private lemma summable_negBinomCoeff_real (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k ↦ (negBinomCoeff d k : ℝ) * r ^ k) := by
  induction d with
  | zero =>
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.1 hk]
  | succ d ih =>
    have hg := summable_geometric_of_lt_one hr0 hr1
    exact (summable_sum_mul_range_of_summable_norm'
      (by simpa [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))] using ih)
      ih (by simpa [Real.norm_of_nonneg (pow_nonneg hr0 _)] using hg) hg).congr
      (sum_negBinomCoeff_pow d · r)

/-- Generating function for `negBinomCoeff`: for `‖z‖ < 1`, `∑' k, d(k) z^k = (1 - z)⁻¹ ^ d`. -/
theorem hasSum_negBinomCoeff (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k ↦ (negBinomCoeff d k : ℂ) * z ^ k) ((1 - z)⁻¹ ^ d) := by
  induction d with
  | zero =>
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ by by_cases h : k = 0 <;> simp [h]
  | succ d ih =>
    have hp := hasSum_sum_range_mul_of_summable_norm
      (show Summable fun k ↦ ‖(negBinomCoeff d k : ℂ) * z ^ k‖ by
        simpa [norm_mul, Complex.norm_natCast, norm_pow] using
          summable_negBinomCoeff_real d (norm_nonneg z) hz)
      (show Summable fun k ↦ ‖z ^ k‖ by
        simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [ih.tsum_eq, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, ← pow_succ] at hp
    exact hp.congr_fun fun k ↦ (sum_negBinomCoeff_pow d k z).symm

/-- Strided negative binomial coefficient `d_τ(k) = [x^k](1 - x^τ)^{-d}`. -/
def stepNegBinomCoeff (d τ k : ℕ) : ℕ := if τ ∣ k then negBinomCoeff d (k / τ) else 0

theorem stepNegBinomCoeff_def (d τ k : ℕ) :
    stepNegBinomCoeff d τ k = if τ ∣ k then negBinomCoeff d (k / τ) else 0 := by rfl

@[simp] theorem stepNegBinomCoeff_mul (d : ℕ) {τ : ℕ} (hτ : 0 < τ) (m : ℕ) :
    stepNegBinomCoeff d τ (τ * m) = negBinomCoeff d m := by
  simp [stepNegBinomCoeff, Nat.mul_div_right m hτ]

/-- Generating function for `stepNegBinomCoeff`: `∑' k, d_τ(k) z^k = (1 - z^τ)⁻¹ ^ d`. -/
theorem hasSum_stepNegBinomCoeff (d : ℕ) {τ : ℕ} (hτ : 0 < τ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k ↦ (stepNegBinomCoeff d τ k : ℂ) * z ^ k) ((1 - z ^ τ)⁻¹ ^ d) := by
  have hzτ : ‖z ^ τ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hτ.ne'
  have hi : Function.Injective (fun m : ℕ ↦ τ * m) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hτ h
  rw [← hi.hasSum_iff (f := fun k ↦ (stepNegBinomCoeff d τ k : ℂ) * z ^ k)]
  · exact (hasSum_negBinomCoeff d hzτ).congr_fun fun m ↦ by
      simp [stepNegBinomCoeff_mul d hτ m, pow_mul]
  · exact fun k hk ↦ by simp [stepNegBinomCoeff, show ¬ τ ∣ k from fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩]

/-! ### Section 2: Continuous-Time Functional Reduction -/

section ContinuousReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Forward-summed kernel coefficient `b^τ(t) = ∑' k, a(t + k τ T) d(k)`. -/
noncomputable def bCoeffCont (d : ℕ) (τ T : ℝ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (t + k * (τ * T)) * (negBinomCoeff d k : ℂ)

theorem bCoeffCont_def (d : ℕ) (τ T : ℝ) (a : ℝ → ℂ) (t : ℝ) :
    bCoeffCont d τ T a t = ∑' k : ℕ, a (t + k * (τ * T)) * (negBinomCoeff d k : ℂ) := by rfl

/-- Boundary correction kernel `v^τ(t)` on `[-d τ T, 0)`. -/
noncomputable def vCoeffCont (d : ℕ) (τ T : ℝ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.Icc (Int.toNat ⌈-t / (τ * T)⌉) d,
    ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * bCoeffCont d τ T a (t + l * (τ * T))

theorem vCoeffCont_def (d : ℕ) (τ T : ℝ) (a : ℝ → ℂ) (t : ℝ) :
    vCoeffCont d τ T a t =
      ∑ l ∈ Finset.Icc (Int.toNat ⌈-t / (τ * T)⌉) d,
        ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * bCoeffCont d τ T a (t + l * (τ * T)) := by rfl

private lemma bCoeffCont_conv_eq {d : ℕ} (hd : 1 ≤ d) (τ T : ℝ) (a : ℝ → ℂ) (u : ℝ)
    (hsum : Summable (fun m : ℕ ↦ ‖a (u + (m : ℝ) * (τ * T)) * (negBinomCoeff d m : ℂ)‖)) :
    ∑ l ∈ Finset.range (d + 1),
      ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * bCoeffCont d τ T a (u + l * (τ * T)) = a u := by
  let c : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * (Nat.choose d l : ℂ)
  let g : ℕ → ℕ → ℂ := fun l m ↦
    if l ≤ m then c l * (a (u + (m : ℝ) * (τ * T)) * (negBinomCoeff d (m - l) : ℂ)) else 0
  have hg_sum : ∀ l ≤ d, Summable (g l) := fun l _ ↦ by
    have hle : Summable (fun k : ℕ ↦
        a (u + ((k + l : ℕ) : ℝ) * (τ * T)) * (negBinomCoeff d k : ℂ)) :=
      Summable.of_norm_bounded ((summable_nat_add_iff l).2 hsum) fun k ↦ by
        simp only [norm_mul, Complex.norm_natCast]; gcongr
        exact negBinomCoeff_mono hd (Nat.le_add_right k l)
    exact (summable_nat_add_iff l).1 ((hle.mul_left (c l)).congr fun _ ↦ by simp [g])
  rw [Finset.sum_congr rfl fun l _ ↦
      show c l * bCoeffCont d τ T a (u + (l : ℝ) * (τ * T)) = ∑' m, g l m by
        have hi : Function.Injective (· + l) := fun _ _ h ↦ Nat.add_right_cancel h
        rw [← (hi.tsum_eq fun m hm ↦ if hlm : l ≤ m then ⟨m - l, Nat.sub_add_cancel hlm⟩
          else absurd (by simp [g, hlm]) hm), bCoeffCont, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by
          simp only [g, Nat.le_add_left l k, ↓reduceIte, Nat.add_sub_cancel,
            show u + ((k + l : ℕ) : ℝ) * (τ * T) = u + (l : ℝ) * (τ * T) + (k : ℝ) * (τ * T) by
              push_cast; ring],
    ← Summable.tsum_finsetSum fun l hl ↦ hg_sum l (Nat.le_of_lt_succ (Finset.mem_range.1 hl))]
  simp_rw [fun m : ℕ ↦ show (∑ l ∈ Finset.range (d + 1), g l m) = if m = 0 then a u else 0 by
    have hsub : ∑ l ∈ Finset.range (d + 1), g l m = a (u + (m : ℝ) * (τ * T)) *
        ∑ l ∈ Finset.range (min d m + 1), c l * (negBinomCoeff d (m - l) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : min d m + 1 ≤ d + 1))]
      · exact Finset.sum_congr rfl fun l hl ↦ by
          simp only [g, show l ≤ m by have := Finset.mem_range.1 hl; omega, ↓reduceIte]; ring
      · exact fun l hl hnl ↦ by simp [g, show ¬ l ≤ m by
          have := Finset.mem_range.1 hl; have := Finset.mem_range.not.1 hnl; omega]
    have hcv := congrArg (Int.cast (R := ℂ)) (negBinomCoeff_conv_binom d m)
    push_cast at hcv; rw [hsub, show ∑ l ∈ Finset.range (min d m + 1),
      c l * (negBinomCoeff d (m - l) : ℂ) = if m = 0 then 1 else 0 by
      split_ifs at hcv ⊢ <;> simpa [c] using hcv]; split_ifs with hm <;> simp [hm]]; simp

private lemma mem_Icc_ceil_iff {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ∈ Set.Ico (-(d : ℝ) * s) 0)
    (l : ℕ) : l ∈ Finset.Icc (Int.toNat ⌈-t / s⌉) d ↔ l ≤ d ∧ -(l : ℝ) * s ≤ t := by
  rw [Finset.mem_Icc, and_comm]; refine and_congr_right fun _ ↦ ?_
  rw [← Int.ofNat_le, Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg (neg_nonneg.2 ht.2.le)
    hs.le)), Int.ceil_le, div_le_iff₀ hs, Int.cast_natCast]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma setIntegral_shift_split {s : ℝ} (hs : 0 ≤ s) (f : ℝ → E)
    (hf : IntegrableOn (fun t ↦ f (t - s)) (Set.Ioi 0)) :
    IntegrableOn f (Set.Ico (-s) 0) ∧ IntegrableOn f (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), f (t - s) =
        (∫ u in Set.Ico (-s) 0, f u) + ∫ u in Set.Ioi (0 : ℝ), f u := by
  have hpre : (fun t : ℝ ↦ t - s) ⁻¹' Set.Ioi (-s) = Set.Ioi 0 := by ext t; simp
  have hf_ioi : IntegrableOn f (Set.Ioi (-s)) := by
    rwa [← (measurePreserving_sub_right volume s).integrableOn_comp_preimage
      (Homeomorph.subRight s).measurableEmbedding, hpre]
  have hint : ∫ t in Set.Ioi (0 : ℝ), f (t - s) = ∫ u in Set.Ioi (-s), f u := by
    rw [← hpre, (measurePreserving_sub_right volume s).setIntegral_preimage_emb
      (Homeomorph.subRight s).measurableEmbedding f (Set.Ioi (-s))]
  have hf_pos := hf_ioi.mono_set (Set.Ioi_subset_Ioi (neg_nonpos.2 hs))
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact ⟨by simp, hf_pos, by simp⟩
  · have hsp : ∫ u in Set.Ioi (-s), f u =
        (∫ u in Set.Ioo (-s) 0, f u) + ∫ u in Set.Ici 0, f u := by
      rw [← show Set.Ioo (-s) 0 ∪ Set.Ici (0 : ℝ) = Set.Ioi (-s) by
          ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
          exact ⟨fun h ↦ h.elim And.left (fun _ ↦ by linarith), fun hu ↦
            if h0 : u < 0 then Or.inl ⟨hu, h0⟩ else Or.inr (not_lt.1 h0)⟩,
        setIntegral_union (Set.disjoint_left.2 fun _ (h1 : _ ∈ Set.Ioo (-s) 0)
          (h2 : _ ∈ Set.Ici 0) ↦ not_le.2 h1.2 h2) measurableSet_Ici
          (hf_ioi.mono_set Set.Ioo_subset_Ioi_self) (hf_pos.congr_set_ae Ioi_ae_eq_Ici.symm)]
    rw [setIntegral_congr_set Ioo_ae_eq_Ico, setIntegral_congr_set Ioi_ae_eq_Ici.symm] at hsp
    exact ⟨(hf_ioi.mono_set Set.Ioo_subset_Ioi_self).congr_set_ae Ioo_ae_eq_Ico.symm,
      hf_pos, hint.trans hsp⟩

/-- Functional reduction identity `A ζ = B ζ - V ζ` on `[0, ∞)` for step `τ * T`. -/
theorem lemma_3_1_functional_reduction
    {d : ℕ} (hd : 1 ≤ d) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (a : ℝ → ℂ) (ζ : ℝ → E)
    (h_int_a : ∀ k : ℕ,
      IntegrableOn (fun t ↦ (a (t + k * (τ * T)) * (negBinomCoeff d k : ℂ)) • ζ t) (Set.Ioi 0))
    (h_sum_norm : Summable (fun k : ℕ ↦
      ∫ t in Set.Ioi (0 : ℝ), ‖(a (t + k * (τ * T)) * (negBinomCoeff d k : ℂ)) • ζ t‖))
    (h_int_b : ∀ l ≤ d,
      IntegrableOn (fun t ↦ bCoeffCont d τ T a t • ζ (t - l * (τ * T))) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), a t • ζ t =
      (∫ t in Set.Ioi (0 : ℝ), bCoeffCont d τ T a t • nthIncrement d ζ t (τ * T)) -
        (∫ t in Set.Ico (-(d : ℝ) * (τ * T)) (0 : ℝ), vCoeffCont d τ T a t • ζ t) := by
  have hs : 0 < τ * T := mul_pos hτ hT
  let c : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * (Nat.choose d l : ℂ)
  let b := bCoeffCont d τ T a; let I : ℕ → Set ℝ := fun l ↦ Set.Ico (-(l : ℝ) * (τ * T)) 0
  let f : ℕ → ℝ → E := fun l u ↦ b (u + l * (τ * T)) • ζ u
  have hsh : ∀ l ≤ d, IntegrableOn (f l) (I l) ∧ IntegrableOn (f l) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), b t • ζ (t - l * (τ * T)) =
        (∫ u in I l, f l u) + ∫ u in Set.Ioi (0 : ℝ), f l u := fun l hl ↦ by
    have hf := h_int_b l hl
    rw [show (fun t ↦ b t • ζ (t - l * (τ * T))) = fun t ↦ f l (t - l * (τ * T)) from
      funext fun t ↦ by simp [f, sub_add_cancel]] at hf ⊢
    simpa [I, neg_mul] using setIntegral_shift_split (mul_nonneg (Nat.cast_nonneg l) hs.le) (f l) hf
  have hB : ∫ t in Set.Ioi (0 : ℝ), b t • nthIncrement d ζ t (τ * T) =
      (∑ l ∈ Finset.range (d + 1), c l • ∫ u in I l, f l u) +
      ∑ l ∈ Finset.range (d + 1), c l • ∫ u in Set.Ioi (0 : ℝ), f l u := by
    rw [show (fun t ↦ b t • nthIncrement d ζ t (τ * T)) = fun t ↦ ∑ l ∈ Finset.range (d + 1),
        c l • (b t • ζ (t - l * (τ * T))) from funext fun t ↦ by
          simp only [nthIncrement_def, Finset.smul_sum, smul_smul, c]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm],
      integral_finsetSum _ fun l hl ↦ show IntegrableOn (fun t ↦ c l • (b t • ζ (t - l * (τ * T))))
        (Set.Ioi 0) volume from (h_int_b l (Nat.le_of_lt_succ (Finset.mem_range.1 hl))).smul (c l),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [integral_smul, (hsh l (Nat.le_of_lt_succ (Finset.mem_range.1 hl))).2.2, smul_add]
  have hV : ∑ l ∈ Finset.range (d + 1), c l • ∫ u in I l, f l u =
      ∫ t in I d, vCoeffCont d τ T a t • ζ t := by
    have hsub : ∀ l ≤ d, I l ⊆ I d := fun l hld _ hu ↦ ⟨le_trans (by gcongr) hu.1, hu.2⟩
    rw [Finset.sum_congr rfl fun l hl ↦ show c l • ∫ u in I l, f l u =
        ∫ u in I d, (I l).indicator (fun u ↦ (c l * b (u + l * (τ * T))) • ζ u) u by
          rw [← integral_smul, setIntegral_indicator measurableSet_Ico,
            Set.inter_eq_self_of_subset_right (hsub l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)))]
          exact setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ smul_smul _ _ _,
      ← integral_finsetSum _ fun l hl ↦ show IntegrableOn ((I l).indicator
          (fun u ↦ (c l * b (u + l * (τ * T))) • ζ u)) (I d) volume by
        have hld := Nat.le_of_lt_succ (Finset.mem_range.1 hl)
        rw [integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet,
          Set.inter_eq_self_of_subset_left (hsub l hld)]
        exact IntegrableOn.congr_fun ((hsh l hld).1.smul (c l))
          (fun _ _ ↦ smul_smul _ _ _) measurableSet_Ico]
    refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
    simp only [vCoeffCont, Finset.sum_smul]
    rw [← Finset.sum_subset (fun l hl ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
      ((mem_Icc_ceil_iff hs hu l).1 hl).1))]
    · exact Finset.sum_congr rfl fun l hl ↦ Set.indicator_of_mem
        (⟨((mem_Icc_ceil_iff hs hu l).1 hl).2, hu.2⟩ : u ∈ I l) _
    · exact fun l hl hnl ↦ Set.indicator_of_notMem (fun (hu' : u ∈ I l) ↦
        hnl ((mem_Icc_ceil_iff hs hu l).2 ⟨Nat.le_of_lt_succ (Finset.mem_range.1 hl), hu'.1⟩)) _
  have hA : ∑ l ∈ Finset.range (d + 1), c l • ∫ u in Set.Ioi (0 : ℝ), f l u =
      ∫ u in Set.Ioi (0 : ℝ), a u • ζ u := by
    rw [show ∑ l ∈ Finset.range (d + 1), c l • ∫ u in Set.Ioi (0 : ℝ), f l u =
        ∫ u in Set.Ioi (0 : ℝ), (∑ l ∈ Finset.range (d + 1), c l * b (u + l * (τ * T))) • ζ u by
          simp_rw [← integral_smul]
          rw [← integral_finsetSum _ fun l hl ↦ show IntegrableOn (fun u ↦ c l • f l u)
            (Set.Ioi 0) volume from (hsh l (Nat.le_of_lt_succ (Finset.mem_range.1 hl))).2.1.smul _]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            simp [f, Finset.sum_smul, smul_smul]]; refine integral_congr_ae ?_
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    let F : ℕ → ℝ → E := fun k t ↦ (a (t + k * (τ * T)) * (negBinomCoeff d k : ℂ)) • ζ t
    have hm : ∀ k : ℕ, AEMeasurable (fun t ↦ ‖F k t‖ₑ) μ :=
      fun k ↦ (h_int_a k).aestronglyMeasurable.eNorm
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) (by
      have ht : ∀ k, ∫⁻ t, ‖F k t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖F k t‖ ∂μ) :=
        fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (h_int_a k)).symm
      rw [lintegral_tsum hm]; simp_rw [ht]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        h_sum_norm]; exact ENNReal.ofReal_ne_top)] with u hu
    have hu' : Summable (fun m : ℕ ↦ ‖F m u‖) := by
      simpa [coe_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hu.ne
    by_cases hζu : ζ u = 0
    · simp [hζu]
    · rw [bCoeffCont_conv_eq hd τ T a u ((hu'.mul_right ‖ζ u‖⁻¹).congr fun m ↦ by
        rw [norm_smul, mul_assoc, mul_inv_cancel₀ (norm_pos_iff.2 hζu).ne', mul_one])]
  rw [hB, hV, hA]; abel

end ContinuousReduction

/-! ### Section 3: Finite-Horizon Functional Reduction -/

private lemma integrableOn_Ioi_of_Ioc_zero {E : Type*} [NormedAddCommGroup E] {M : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioc 0 M)) (hzero : ∀ t, M < t → f t = 0) :
    IntegrableOn f (Set.Ioi 0) :=
  ((integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet).2
    (by rwa [Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self])).congr_fun
    (fun t ht ↦ if h : t ≤ M then Set.indicator_of_mem (show t ∈ Set.Ioc 0 M from
      ⟨Set.mem_Ioi.1 ht, h⟩) f else by
      rw [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 M ↦ h hm.2), hzero t (not_le.1 h)])
    measurableSet_Ioi

private lemma setIntegral_Ioi_eq_Ioc_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ) (f g : ℝ → E) (heq : ∀ t ∈ Set.Ioc 0 M, f t = g t) (hzero : ∀ t, M < t → f t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), f t = ∫ t in Set.Ioc (0 : ℝ) M, g t := by
  rw [← Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self (t := Set.Ioc 0 M),
    ← setIntegral_indicator measurableSet_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ if h : t ≤ M then by
    have hm : t ∈ Set.Ioc 0 M := ⟨Set.mem_Ioi.1 ht, h⟩; rw [Set.indicator_of_mem hm, heq t hm]
  else by rw [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 M ↦ h hm.2), hzero t (not_le.1 h)]

/-- Truncated forward-summed kernel `b^{τ, N}(t)` for the finite horizon `[0, (N + 1) T]`. -/
noncomputable def bCoeffFinite (d τ N : ℕ) (T : ℝ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋ + 1),
    a (t + k * ((τ : ℝ) * T)) * (negBinomCoeff d k : ℂ)

theorem bCoeffFinite_def (d τ N : ℕ) (T : ℝ) (a : ℝ → ℂ) (t : ℝ) :
    bCoeffFinite d τ N T a t =
      ∑ k ∈ Finset.range (Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋ + 1),
        a (t + k * ((τ : ℝ) * T)) * (negBinomCoeff d k : ℂ) := by rfl

/-- Truncated boundary correction kernel `v^{τ, N}(t)` on `[-d τ T, 0)`. -/
noncomputable def vCoeffFinite (d τ N : ℕ) (T : ℝ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.Icc (Int.toNat ⌈-t / ((τ : ℝ) * T)⌉)
      (min (Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋) d),
    ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * bCoeffFinite d τ N T a (t + l * ((τ : ℝ) * T))

theorem vCoeffFinite_def (d τ N : ℕ) (T : ℝ) (a : ℝ → ℂ) (t : ℝ) :
    vCoeffFinite d τ N T a t =
      ∑ l ∈ Finset.Icc (Int.toNat ⌈-t / ((τ : ℝ) * T)⌉)
          (min (Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋) d),
        ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) *
          bCoeffFinite d τ N T a (t + l * ((τ : ℝ) * T)) := by rfl

private lemma le_toNat_floor_iff {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    k ≤ Int.toNat ⌊x⌋ ↔ (k : ℝ) ≤ x := by
  rw [← Int.ofNat_le, Int.toNat_of_nonneg (Int.floor_nonneg.2 hx), Int.le_floor, Int.cast_natCast]

private lemma bCoeffCont_trunc_eq_bCoeffFinite (d τ N : ℕ) {T : ℝ} (hτ : 1 ≤ τ) (hT : 0 < T)
    (a : ℝ → ℂ) {t : ℝ} (ht : t ≤ ((N + 1 : ℕ) : ℝ) * T) :
    bCoeffCont d (τ : ℝ) T (fun x ↦ if x ≤ ((N + 1 : ℕ) : ℝ) * T then a x else 0) t =
      bCoeffFinite d τ N T a t := by
  have hs : 0 < (τ : ℝ) * T := mul_pos (by positivity) hT
  have hM : 0 ≤ (((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T) := div_nonneg (sub_nonneg.2 ht) hs.le
  rw [bCoeffCont, tsum_eq_sum
    (s := Finset.range (Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋ + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff, le_toNat_floor_iff hM, le_div_iff₀ hs] at hk
      rw [ite_eq_left (by linarith)]
  · exact fun k hk ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff, le_toNat_floor_iff hM, le_div_iff₀ hs] at hk
      rw [ite_eq_right (by linarith), zero_mul]

private lemma bCoeffCont_trunc_eq_zero_of_gt (d τ N : ℕ) {T : ℝ} (hτ : 1 ≤ τ) (hT : 0 < T)
    (a : ℝ → ℂ) {t : ℝ} (ht : ((N + 1 : ℕ) : ℝ) * T < t) :
    bCoeffCont d (τ : ℝ) T (fun x ↦ if x ≤ ((N + 1 : ℕ) : ℝ) * T then a x else 0) t = 0 := by
  have hs : 0 ≤ (τ : ℝ) * T := mul_nonneg (by positivity) hT.le
  rw [bCoeffCont]
  simp_rw [fun k : ℕ ↦
    show (if t + (k : ℝ) * ((τ : ℝ) * T) ≤ ((N + 1 : ℕ) : ℝ) * T
        then a (t + (k : ℝ) * ((τ : ℝ) * T)) else 0) * (negBinomCoeff d k : ℂ) = 0 by
      rw [ite_eq_right (not_le.2 (lt_of_lt_of_le ht
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hs)))), zero_mul]]
  exact tsum_zero

private lemma vCoeffCont_trunc_eq_vCoeffFinite (d τ N : ℕ) {T : ℝ} (hτ : 1 ≤ τ) (hT : 0 < T)
    (a : ℝ → ℂ) {t : ℝ} (ht : t < 0) :
    vCoeffCont d (τ : ℝ) T (fun x ↦ if x ≤ ((N + 1 : ℕ) : ℝ) * T then a x else 0) t =
      vCoeffFinite d τ N T a t := by
  have hs : 0 < (τ : ℝ) * T := mul_pos (by positivity) hT
  have hMt : 0 ≤ (((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T) :=
    div_nonneg (by linarith [mul_pos (show (0 : ℝ) < (N + 1 : ℕ) by positivity) hT]) hs.le
  let K := Int.toNat ⌊(((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T)⌋
  simp only [vCoeffCont, vCoeffFinite]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right K d))]
  · exact Finset.sum_congr rfl fun l hl ↦ by
      have hlK := le_trans (Finset.mem_Icc.1 hl).2 (min_le_left K d)
      rw [le_toNat_floor_iff hMt, le_div_iff₀ hs] at hlK
      rw [bCoeffCont_trunc_eq_bCoeffFinite d τ N hτ hT a (by linarith)]
  · intro l hl hnl; rw [Finset.mem_Icc] at hl hnl
    have hnot : ¬ (l : ℝ) ≤ (((N + 1 : ℕ) : ℝ) * T - t) / ((τ : ℝ) * T) :=
      fun h ↦ absurd ((le_toNat_floor_iff hMt l).2 h) (by omega)
    rw [bCoeffCont_trunc_eq_zero_of_gt d τ N hτ hT a
      (by linarith [(div_lt_iff₀ hs).1 (not_le.1 hnot)]), mul_zero]

/-- Finite-horizon functional reduction `A_{NT} ζ = B_{NT} ζ - V_{NT} ζ` on `[0, (N + 1) T]`. -/
theorem corollary_3_2_finite_horizon_reduction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d τ : ℕ} (hd : 1 ≤ d) (hτ : 1 ≤ τ) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (a : ℝ → ℂ) (ζ : ℝ → E)
    (ha : IntegrableOn a (Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * T)))
    (hζ : ContinuousOn ζ (Set.Icc (-(d : ℝ) * ((τ : ℝ) * T)) (((N + 1 : ℕ) : ℝ) * T))) :
    ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ) * T, a t • ζ t =
      (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ) * T,
        bCoeffFinite d τ N T a t • nthIncrement d ζ t ((τ : ℝ) * T)) -
      (∫ t in (-(d : ℝ) * ((τ : ℝ) * T))..(0 : ℝ), vCoeffFinite d τ N T a t • ζ t) := by
  let M := ((N + 1 : ℕ) : ℝ) * T; let s := (τ : ℝ) * T
  have hs : 0 < s := mul_pos (by positivity) hT
  have hM : 0 ≤ M := mul_nonneg (by positivity) hT.le
  let aT : ℝ → ℂ := fun x ↦ if x ≤ M then a x else 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ
  have h_sh : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun t ↦ aT (t + c)) (Set.Ioc 0 M) := fun c hc ↦ by
    by_cases hcM : M < c
    · exact integrableOn_zero.congr_fun
        (fun t ht ↦ by simp [aT, not_le.2 (by linarith [ht.1] : M < t + c)]) measurableSet_Ioc
    · have hind : IntegrableOn ((Set.Ioc 0 (M - c)).indicator (fun t ↦ a (t + c)))
          (Set.Ioc 0 M) := by
        rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
          Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right (by linarith))]
        change IntegrableOn (a ∘ (fun t ↦ t + c)) (Set.Ioc 0 (M - c))
        rw [← show (fun t : ℝ ↦ t + c) ⁻¹' Set.Ioc c M = Set.Ioc 0 (M - c) by
            ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
            exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
              fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩,
          (measurePreserving_add_right volume c).integrableOn_comp_preimage
            (Homeomorph.addRight c).measurableEmbedding]
        exact ha.mono_set fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
      exact hind.congr_fun (fun t ht ↦ if htc : t ≤ M - c then by
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M - c) from ⟨ht.1, htc⟩)]
        simp [aT, show t + c ≤ M by linarith]
      else by rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc 0 (M - c) ↦ htc h.2)]
              simp [aT, show ¬ t + c ≤ M by linarith]) measurableSet_Ioc
  have hK : ∀ k : ℕ, Int.toNat ⌊M / s⌋ + 1 ≤ k → M < (k : ℝ) * s := fun k hk ↦
    (div_lt_iff₀ hs).1 (not_le.1 fun h ↦ absurd ((le_toNat_floor_iff (div_nonneg hM hs.le) k).2 h)
      (by omega))
  have hsub : Set.Ioc 0 M ⊆ Set.Icc (-(d : ℝ) * s) M := fun _ hx ↦
    ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg d) hs.le], hx.2⟩
  have hred := lemma_3_1_functional_reduction hd (by positivity : (0 : ℝ) < τ) hT aT ζ
    (fun k ↦ integrableOn_Ioi_of_Ioc_zero
      (((h_sh (k * s) (mul_nonneg (Nat.cast_nonneg k) hs.le)).mul_const _).smul_bdd C
        ((hζ.mono hsub).aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hC t (hsub ht)))
      (fun t ht ↦ by simp [aT, not_le.2 (by linarith [mul_nonneg (Nat.cast_nonneg k) hs.le] :
        M < t + (k : ℝ) * ((τ : ℝ) * T))]))
    (summable_of_ne_finset_zero (s := Finset.range (Int.toNat ⌊M / s⌋ + 1)) fun k hk ↦
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        have hgt : M < t + (k : ℝ) * ((τ : ℝ) * T) := by
          linarith [Set.mem_Ioi.1 ht, hK k (not_lt.1 (Finset.mem_range.not.1 hk))]
        simp [aT, not_le.2 hgt])
    (fun l hl ↦ integrableOn_Ioi_of_Ioc_zero (by
      let K := Int.toNat ⌊M / s⌋ + 1
      have hmap : ∀ t ∈ Set.Ioc 0 M, t - (l : ℝ) * s ∈ Set.Icc (-(d : ℝ) * s) M := fun t ht ↦
        ⟨by have : (l : ℝ) * s ≤ (d : ℝ) * s := by gcongr
            linarith [ht.1],
         by linarith [ht.2, mul_nonneg (Nat.cast_nonneg l) hs.le]⟩
      refine (IntegrableOn.congr_fun (integrable_finsetSum (Finset.range K) fun k _ ↦
          (h_sh (k * s) (mul_nonneg (Nat.cast_nonneg k) hs.le)).mul_const (negBinomCoeff d k : ℂ))
        (fun t ht ↦ by
          rw [bCoeffCont, tsum_eq_sum (s := Finset.range K)]; intro k hk
          have hgt : M < t + (k : ℝ) * ((τ : ℝ) * T) := by
            linarith [ht.1, hK k (not_lt.1 (Finset.mem_range.not.1 hk))]
          simp [aT, not_le.2 hgt]) measurableSet_Ioc).smul_bdd C
        ((hζ.comp (continuous_id.sub continuous_const).continuousOn hmap).aestronglyMeasurable
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hC _ (hmap t ht))
      fun t ht ↦ by rw [bCoeffCont_trunc_eq_zero_of_gt d τ N hτ hT a ht, zero_smul])
  rw [setIntegral_Ioi_eq_Ioc_of_zero M (fun t ↦ aT t • ζ t) (fun t ↦ a t • ζ t)
        (fun _ ht ↦ by simp [aT, ht.2]) (fun _ ht ↦ by simp [aT, not_le.2 ht]),
      setIntegral_Ioi_eq_Ioc_of_zero M
        (fun t ↦ bCoeffCont d (τ : ℝ) T aT t • nthIncrement d ζ t s)
        (fun t ↦ bCoeffFinite d τ N T a t • nthIncrement d ζ t s)
        (fun _ ht ↦ by rw [bCoeffCont_trunc_eq_bCoeffFinite d τ N hτ hT a ht.2])
        (fun _ ht ↦ by rw [bCoeffCont_trunc_eq_zero_of_gt d τ N hτ hT a ht, zero_smul]),
      ← intervalIntegral.integral_of_le hM, ← intervalIntegral.integral_of_le hM,
      show ∫ t in Set.Ico (-(d : ℝ) * s) 0, vCoeffCont d (τ : ℝ) T aT t • ζ t =
        ∫ t in (-(d : ℝ) * s)..0, vCoeffFinite d τ N T a t • ζ t by
          rw [intervalIntegral.integral_of_le (by linarith [mul_nonneg (Nat.cast_nonneg d) hs.le]),
            setIntegral_congr_set (Ico_ae_eq_Ioc (a := -(d : ℝ) * s) (b := 0)).symm]
          exact setIntegral_congr_fun measurableSet_Ico fun _ ht ↦ by
            rw [vCoeffCont_trunc_eq_vCoeffFinite d τ N hτ hT a ht.2]] at hred; exact hred

/-! ### Section 4: Coefficient Algebra `D^τ`, `D^τ_N`, `a^τ`, `a^{τ,N}` and Parseval Reduction -/

/-- Infinite-horizon coefficient operator `(D^τ a)_{jk} = ∑' m, d_τ(m) a_{j + m, k}`. -/
noncomputable def dTauAction (d τ : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  ∑' m : ℕ, (stepNegBinomCoeff d τ m : ℂ) * a (j + m) k

theorem dTauAction_def (d τ : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    dTauAction d τ a j k = ∑' m : ℕ, (stepNegBinomCoeff d τ m : ℂ) * a (j + m) k := by rfl

/-- Finite-horizon coefficient operator `(D^τ_N a)_{jk}` supported on `j ≤ N`. -/
def dTauFiniteAction (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  if j ≤ N then ∑ m ∈ Finset.Icc j N, (stepNegBinomCoeff d τ (m - j) : ℂ) * a m k else 0

theorem dTauFiniteAction_def (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    dTauFiniteAction d τ N a j k =
      if j ≤ N then ∑ m ∈ Finset.Icc j N, (stepNegBinomCoeff d τ (m - j) : ℂ) * a m k
      else 0 := by rfl

/-- Differenced sequence coefficient `a^τ_{jk}` of order `d` and step `τ`. -/
def aTauCoeff (d τ : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (min (j / τ) d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * a (j - τ * l) k

theorem aTauCoeff_def (d τ : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    aTauCoeff d τ a j k =
      ∑ l ∈ Finset.range (min (j / τ) d + 1),
        ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * a (j - τ * l) k := by rfl

/-- Finite-horizon differenced sequence coefficient `a^{τ, N}_{jk}`. -/
def aTauFiniteCoeff (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  if j ≤ N + τ * d then
    ∑ l ∈ Finset.Icc (if j ≤ N then 0 else (j - N + τ - 1) / τ) (min (j / τ) d),
      ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * a (j - τ * l) k
  else 0

theorem aTauFiniteCoeff_def (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    aTauFiniteCoeff d τ N a j k =
      if j ≤ N + τ * d then
        ∑ l ∈ Finset.Icc (if j ≤ N then 0 else (j - N + τ - 1) / τ) (min (j / τ) d),
          ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) * a (j - τ * l) k
      else 0 := by rfl

/-- Strided expansion of `dTauAction`: for `0 < τ`, `(D^τ a)_{jk} = ∑' l, a_{j + τ l, k} d(l)`. -/
theorem dTauAction_eq_tsum_negBinomCoeff (d : ℕ) {τ : ℕ} (hτ : 0 < τ) (a : ℕ → ℕ → ℂ)
    (j k : ℕ) : dTauAction d τ a j k = ∑' l : ℕ, a (j + τ * l) k * (negBinomCoeff d l : ℂ) := by
  have hi : Function.Injective (fun l : ℕ ↦ τ * l) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hτ h
  rw [dTauAction, ← hi.tsum_eq]
  · exact tsum_congr fun l ↦ by rw [stepNegBinomCoeff_mul d hτ l, mul_comm]
  · exact fun m hm ↦ if h : τ ∣ m then let ⟨l, hl⟩ := h; ⟨l, hl.symm⟩
      else absurd (by simp [stepNegBinomCoeff, h]) hm

/-- Truncation compatibility: `dTauFiniteAction d τ N a` equals `dTauAction d τ` on `a · 1_{≤N}`. -/
theorem dTauFiniteAction_eq_dTauAction_trunc (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    dTauFiniteAction d τ N a j k =
      dTauAction d τ (fun m k' ↦ if m ≤ N then a m k' else 0) j k := by
  rw [dTauFiniteAction, dTauAction]; by_cases hj : j ≤ N
  · rw [ite_eq_left hj, tsum_eq_sum (s := Finset.range (N - j + 1))]
    · exact Finset.sum_bij (fun m _ ↦ m - j)
        (fun _ hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
        (fun _ h1 _ h2 _ ↦ by have := Finset.mem_Icc.1 h1; have := Finset.mem_Icc.1 h2; omega)
        (fun r hr ↦ ⟨j + r, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hr; omega⟩,
          Nat.add_sub_cancel_left j r⟩)
        (fun _ hm ↦ by rw [Nat.add_sub_cancel' (Finset.mem_Icc.1 hm).1,
          ite_eq_left (Finset.mem_Icc.1 hm).2])
    · exact fun m hm ↦ by
        rw [ite_eq_right (by have := Finset.mem_range.not.1 hm; omega : ¬ j + m ≤ N), mul_zero]
  · rw [ite_eq_right hj]; simp_rw [fun m ↦ show (stepNegBinomCoeff d τ m : ℂ) *
      (if j + m ≤ N then a (j + m) k else 0) = 0 by rw [ite_eq_right (by omega), mul_zero]]
    exact tsum_zero.symm

/-- Truncation compatibility: `aTauFiniteCoeff d τ N a` equals `aTauCoeff d τ` on `a · 1_{≤N}`. -/
theorem aTauFiniteCoeff_eq_aTauCoeff_trunc (d τ N : ℕ) (a : ℕ → ℕ → ℂ) (j k : ℕ) :
    aTauFiniteCoeff d τ N a j k =
      aTauCoeff d τ (fun m k' ↦ if m ≤ N then a m k' else 0) j k := by
  rw [aTauFiniteCoeff, aTauCoeff]; rcases eq_or_ne τ 0 with rfl | hτ0
  · by_cases hj : j ≤ N <;> simp [hj]
  · have hτ : 0 < τ := Nat.pos_of_ne_zero hτ0; by_cases hj : j ≤ N + τ * d
    · rw [ite_eq_left hj, show Finset.Icc (if j ≤ N then 0 else (j - N + τ - 1) / τ)
        (min (j / τ) d) = (Finset.range (min (j / τ) d + 1)).filter (fun l ↦ j - τ * l ≤ N) by
          ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
          rw [and_comm (a := _ ≤ l)]; refine and_congr_right fun hl ↦ ?_
          have hτl : τ * l ≤ j := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hτ).1 (le_trans hl (min_le_left _ _))
          by_cases hjN : j ≤ N
          · rw [ite_eq_left hjN]; simp [le_trans (Nat.sub_le _ _) hjN]
          · rw [ite_eq_right hjN, show j - N + τ - 1 = (j - N) + (τ - 1) by omega,
              Nat.div_le_iff_le_mul_add_pred hτ]; omega, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · rw [ite_eq_right hj]; exact (Finset.sum_eq_zero fun l hl ↦ by
        have hτl : τ * l ≤ τ * d := Nat.mul_le_mul_left τ
          (le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hl)) (min_le_right _ _))
        rw [ite_eq_right (by omega : ¬ j - τ * l ≤ N), mul_zero]).symm

/-- Generating function: `∑' j, a^τ_{jk} e^{iωj} = (1 - e^{iωτ})^d ∑' j, a_{jk} e^{iωj}`. -/
theorem tsum_aTauCoeff_exp_eq (d : ℕ) {τ : ℕ} (hτ : 0 < τ) (a : ℕ → ℕ → ℂ) (k : ℕ) (ω : ℝ)
    (ha : Summable (fun j ↦ a j k * Complex.exp (Complex.I * (ω : ℂ) * (j : ℂ)))) :
    ∑' j : ℕ, aTauCoeff d τ a j k * Complex.exp (Complex.I * (ω : ℂ) * (j : ℂ)) =
      (1 - Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) ^ d *
        ∑' j : ℕ, a j k * Complex.exp (Complex.I * (ω : ℂ) * (j : ℂ)) := by
  let z : ℂ := Complex.exp (Complex.I * (ω : ℂ))
  let c : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * (Nat.choose d l : ℂ)
  have hz : ∀ n : ℕ, z ^ n = Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ)) := fun n ↦ by
    simp only [z, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [← hz] at ha ⊢
  let g : ℕ → ℕ → ℂ := fun l m ↦ if τ * l ≤ m then c l * a (m - τ * l) k * z ^ m else 0
  have hg : ∀ l : ℕ, Summable (g l) := fun l ↦ (summable_nat_add_iff (τ * l)).1
    ((ha.mul_left (c l * z ^ (τ * l))).congr fun j ↦ by
      simp only [g, Nat.le_add_left (τ * l) j, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring)
  rw [show (1 - z ^ τ) ^ d * ∑' j : ℕ, a j k * z ^ j =
      ∑ l ∈ Finset.range (d + 1), ∑' m : ℕ, g l m by
        rw [show (1 - z ^ τ) ^ d = ∑ l ∈ Finset.range (d + 1), c l * z ^ (τ * l) by
            rw [sub_eq_add_neg, add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [neg_pow, one_pow, mul_one, ← pow_mul]; dsimp only [c]; ring, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by
          have hi : Function.Injective (· + τ * l) := fun _ _ h ↦ Nat.add_right_cancel h
          rw [show ∑' m, g l m = ∑' j, g l (j + τ * l) from (hi.tsum_eq fun m hm ↦ if h : τ * l ≤ m
            then ⟨m - τ * l, Nat.sub_add_cancel h⟩ else absurd (by simp [g, h]) hm).symm,
            ← tsum_mul_left (a := c l * z ^ (τ * l))]
          exact tsum_congr fun j ↦ by
            simp only [g, Nat.le_add_left (τ * l) j, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring,
    ← Summable.tsum_finsetSum fun l _ ↦ hg l]
  exact tsum_congr fun m ↦ by
    rw [aTauCoeff, Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (by omega : min (m / τ) d + 1 ≤ d + 1))]
    · exact Finset.sum_congr rfl fun l hl ↦ by
        have hml : τ * l ≤ m := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hτ).1
            (le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hl)) (min_le_left _ _))
        simp [g, c, hml]
    · exact fun l hl hnl ↦ by
        have hnl' : ¬ τ * l ≤ m := by
          rw [mul_comm, ← Nat.le_div_iff_mul_le hτ]
          have := Finset.mem_range.1 hl; have := Finset.mem_range.not.1 hnl; omega
        simp [g, hnl']

section FourierAndParseval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Gladyshev period Fourier coefficient on `[j T, (j + 1) T]`. -/
noncomputable def periodFourierCoeff (T : ℝ) (f : ℝ → E) (j k : ℕ) : E :=
  ((Real.sqrt T)⁻¹ : ℝ) • ∫ u in (0 : ℝ)..T,
    Complex.exp (-2 * Real.pi * Complex.I * (gladyshevFreq k : ℂ) * (u : ℂ) / (T : ℂ)) •
      f (u + (j : ℝ) * T)

theorem periodFourierCoeff_def (T : ℝ) (f : ℝ → E) (j k : ℕ) :
    periodFourierCoeff T f j k =
      ((Real.sqrt T)⁻¹ : ℝ) • ∫ u in (0 : ℝ)..T,
        Complex.exp (-2 * Real.pi * Complex.I * (gladyshevFreq k : ℂ) * (u : ℂ) / (T : ℂ)) •
          f (u + (j : ℝ) * T) := by rfl

private lemma periodFourierCoeff_eq_fourierCoeffOn {T : ℝ} (hT : 0 < T) (f : ℝ → E) (j k : ℕ) :
    periodFourierCoeff T f j k =
      Real.sqrt T • fourierCoeffOn hT (fun u ↦ f (u + (j : ℝ) * T)) (gladyshevFreq k) := by
  rw [periodFourierCoeff, fourierCoeffOn_eq_integral, sub_zero, smul_smul,
    show Real.sqrt T * (1 / T) = (Real.sqrt T)⁻¹ by
      field_simp [(Real.sqrt_pos.2 hT).ne']; rw [Real.sq_sqrt hT.le]]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [fourier_coe_apply]; congr 2; push_cast; ring

/-- Infinite-horizon Fourier coefficient relation `(b^τ)_{jk} = (D^τ a)_{jk}`. -/
theorem bCoeffCont_period_fourierCoeff {d τ : ℕ} (hτ : 0 < τ) {T : ℝ} (hT : 0 < T)
    (a : ℝ → ℂ) (j k : ℕ)
    (ha_int : ∀ l : ℕ, IntegrableOn
      (fun u ↦ a (u + ((j + τ * l : ℕ) : ℝ) * T) * (negBinomCoeff d l : ℂ)) (Set.Ioc 0 T))
    (ha_sum : Summable (fun l : ℕ ↦
      ∫ u in Set.Ioc (0 : ℝ) T, ‖a (u + ((j + τ * l : ℕ) : ℝ) * T) * (negBinomCoeff d l : ℂ)‖)) :
    periodFourierCoeff T (bCoeffCont d (τ : ℝ) T a) j k =
      dTauAction d τ (periodFourierCoeff T a) j k := by
  rw [dTauAction_eq_tsum_negBinomCoeff d hτ, periodFourierCoeff]
  let w : ℝ → ℂ := fun u ↦
    Complex.exp (-2 * Real.pi * Complex.I * (gladyshevFreq k : ℂ) * (u : ℂ) / (T : ℂ))
  let F : ℕ → ℝ → ℂ := fun l u ↦
    w u * (a (u + ((j + τ * l : ℕ) : ℝ) * T) * (negBinomCoeff d l : ℂ))
  have hw_n : ∀ u : ℝ, ‖w u‖ = 1 := fun u ↦ by
    rw [show w u = Complex.exp (((-2 * Real.pi * (gladyshevFreq k : ℝ) * u / T : ℝ) : ℂ) * I) by
      dsimp only [w]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [show (∫ u in (0 : ℝ)..T, w u • bCoeffCont d (τ : ℝ) T a (u + (j : ℝ) * T)) =
      ∫ u in Set.Ioc (0 : ℝ) T, ∑' l : ℕ, F l u by
        rw [intervalIntegral.integral_of_le hT.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
          simp only [smul_eq_mul, bCoeffCont, ← tsum_mul_left]
          exact tsum_congr fun l ↦ by
            simp only [F, show u + (j : ℝ) * T + (l : ℝ) * ((τ : ℝ) * T) =
              u + ((j + τ * l : ℕ) : ℝ) * T by push_cast; ring],
    ← integral_tsum_of_summable_integral_norm (F := F)
      (fun l ↦ (ha_int l).bdd_mul (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ (hw_n u).le))
      (ha_sum.congr fun l ↦ setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        simp only [F, norm_mul, hw_n u, one_mul]), Complex.real_smul, ← tsum_mul_left]
  exact tsum_congr fun l ↦ by
    rw [periodFourierCoeff, intervalIntegral.integral_of_le hT.le,
      show ∫ u in Set.Ioc (0 : ℝ) T, F l u = (∫ u in Set.Ioc (0 : ℝ) T,
        w u * a (u + ((j + τ * l : ℕ) : ℝ) * T)) * (negBinomCoeff d l : ℂ) by
          rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
            simp [F, mul_assoc], Complex.real_smul]; simp only [smul_eq_mul]; ring

/-- Finite-horizon Fourier coefficient relation `(b^{τ, N})_{jk} = (D^τ_N a)_{jk}` for `j ≤ N`. -/
theorem bCoeffFinite_period_fourierCoeff {d τ N : ℕ} (hτ : 1 ≤ τ) {T : ℝ} (hT : 0 < T)
    (a : ℝ → ℂ) {j : ℕ} (hj : j ≤ N) (k : ℕ)
    (ha_int : ∀ m ∈ Finset.Icc j N, IntervalIntegrable (fun u ↦ a (u + (m : ℝ) * T)) volume 0 T) :
    periodFourierCoeff T (bCoeffFinite d τ N T a) j k =
      dTauFiniteAction d τ N (periodFourierCoeff T a) j k := by
  let aT : ℝ → ℂ := fun x ↦ if x ≤ ((N + 1 : ℕ) : ℝ) * T then a x else 0
  have hle_m : ∀ (m : ℕ) (u : ℝ), m ≤ N → u ∈ Set.Ioc 0 T →
      u + (m : ℝ) * T ≤ ((N + 1 : ℕ) : ℝ) * T := fun m u hm hu ↦ by
    have : (m : ℝ) * T ≤ (N : ℝ) * T := by gcongr
    push_cast; linarith [hu.2]
  have hgt_m : ∀ (m : ℕ) (u : ℝ), ¬ m ≤ N → u ∈ Set.Ioc 0 T →
      ((N + 1 : ℕ) : ℝ) * T < u + (m : ℝ) * T := fun m u hm hu ↦ by
    have : (N + 1 : ℝ) ≤ m := by exact_mod_cast Nat.lt_of_not_le hm
    have : ((N + 1 : ℕ) : ℝ) * T ≤ (m : ℝ) * T := by push_cast; nlinarith
    linarith [hu.1]
  have hcoeff : ∀ m k', periodFourierCoeff T aT m k' =
      if m ≤ N then periodFourierCoeff T a m k' else 0 := fun m k' ↦ by
    simp only [periodFourierCoeff, intervalIntegral.integral_of_le hT.le]; by_cases hm : m ≤ N
    · rw [ite_eq_left hm]; congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        dsimp only [aT]; rw [ite_eq_left (hle_m m u hm hu)]
    · rw [ite_eq_right hm, setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        dsimp only [aT]; rw [ite_eq_right (not_le.2 (hgt_m m u hm hu)), smul_zero], smul_zero]
  rw [show periodFourierCoeff T (bCoeffFinite d τ N T a) j k =
      periodFourierCoeff T (bCoeffCont d (τ : ℝ) T aT) j k by
        simp only [periodFourierCoeff, intervalIntegral.integral_of_le hT.le]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          rw [bCoeffCont_trunc_eq_bCoeffFinite d τ N hτ hT a (hle_m j u hj hu)],
    bCoeffCont_period_fourierCoeff hτ hT aT j k
    (fun l ↦ if hl : j + τ * l ≤ N then IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (ha_int _ (Finset.mem_Icc.2
        ⟨Nat.le_add_right j _, hl⟩))).mul_const (negBinomCoeff d l : ℂ))
      (fun u hu ↦ by dsimp only [aT]; rw [ite_eq_left (hle_m _ u hl hu)]) measurableSet_Ioc
    else integrableOn_zero.congr_fun (fun u hu ↦ by
      dsimp only [aT]; rw [ite_eq_right (not_le.2 (hgt_m _ u hl hu)), zero_mul]) measurableSet_Ioc)
    (summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun l hl ↦
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        have hgt : ¬ j + τ * l ≤ N := by
          have := not_lt.1 (Finset.mem_range.not.1 hl); have := Nat.le_mul_of_pos_left l hτ; omega
        dsimp only [aT]; rw [ite_eq_right (not_le.2 (hgt_m _ u hgt hu)), zero_mul, norm_zero]),
    dTauFiniteAction_eq_dTauAction_trunc]; simp only [dTauAction, hcoeff]

/-- Period-wise Gladyshev Parseval identity on `[0, T]` for `f ∈ L²(ℂ)` and `g ∈ L²(E)`. -/
theorem period_parseval_gladyshev {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) (g : ℝ → E)
    (j : ℕ) (hf : MemLp (fun u ↦ f (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp (fun u ↦ g (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T))) :
    HasSum (fun k : ℕ ↦ periodFourierCoeff T f j (gladyshevSwap k) • periodFourierCoeff T g j k)
      (∫ u in (0 : ℝ)..T, f (u + (j : ℝ) * T) • g (u + (j : ℝ) * T)) := by
  have hTf : Fact (0 < T) := ⟨hT⟩
  let fj : ℝ → ℂ := fun u ↦ f (u + (j : ℝ) * T); let gj : ℝ → E := fun u ↦ g (u + (j : ℝ) * T)
  let μ := @AddCircle.haarAddCircle T hTf; let g_lift : AddCircle T → E := AddCircle.liftIoc T 0 gj
  let φ_mem : MemLp (AddCircle.liftIoc T 0 fj) 2 μ :=
    (show MemLp fj 2 (volume.restrict (Set.Ioc 0 (0 + T))) by simpa [zero_add] using hf
      ).memLp_liftIoc.haarAddCircle
  let φ : Lp ℂ 2 μ := φ_mem.toLp (AddCircle.liftIoc T 0 fj)
  have hg_lift : MemLp g_lift 2 μ := by
    have h' := ((show MemLp gj 2 (volume.restrict (Set.Ioc 0 (0 + T))) by
        simpa [zero_add] using hg).comp_measurePreserving
      ((measurePreserving_subtype_coe measurableSet_Ioc).comp
        (AddCircle.measurePreserving_equivIoc T))).smul_measure
      (c := (ENNReal.ofReal T)⁻¹) (by finiteness)
    rwa [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul] at h'
  have h_int : ∀ ψ : Lp ℂ 2 μ, Integrable (fun x ↦ ψ x • g_lift x) μ := fun ψ ↦
    ((Lp.memLp ψ).norm.integrable_mul hg_lift.norm).mono'
      ((Lp.aestronglyMeasurable ψ).smul hg_lift.aestronglyMeasurable)
      (ae_of_all μ fun _ ↦ by simp [norm_smul])
  let Cg : ℝ := (∫ x, ‖g_lift x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  let Λ : Lp ℂ 2 μ →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ x, ψ x • g_lift x ∂μ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← integral_add (h_int ψ₁) (h_int ψ₂)]
        exact integral_congr_ae ((Lp.coeFn_add ψ₁ ψ₂).mono fun _ hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, add_smul])
      map_smul' := fun c ψ ↦ by
        rw [← integral_smul]; exact integral_congr_ae ((Lp.coeFn_smul c ψ).mono fun _ hx ↦ by
          dsimp only; simp only [hx, Pi.smul_apply, smul_smul, RingHom.id_apply, smul_eq_mul]) }
    Cg fun ψ ↦ by
      have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all μ fun _ ↦ norm_nonneg _) (ae_of_all μ fun _ ↦ norm_nonneg _)
        (by simpa using (Lp.memLp ψ).norm) (by simpa using hg_lift.norm)
      have hsq : ∫ x, ‖ψ x‖ ^ (2 : ℝ) ∂μ = ‖ψ‖ ^ 2 := by
        have H₃ := congr(RCLike.re $(@L2.inner_def (AddCircle T) ℂ ℂ _ _ _ _ _ ψ ψ))
        rw [← integral_re (L2.integrable_inner ψ ψ)] at H₃
        simp only [← norm_sq_eq_re_inner] at H₃; simpa [Real.rpow_two] using H₃.symm
      rw [show (∫ x, ‖ψ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖ψ‖ by
        rw [hsq, ← Real.rpow_natCast ‖ψ‖ 2, ← Real.rpow_mul (norm_nonneg ψ)]; norm_num] at hhol
      calc ‖∫ x, ψ x • g_lift x ∂μ‖ ≤ ∫ x, ‖ψ x‖ * ‖g_lift x‖ ∂μ := by
            simpa [norm_smul] using norm_integral_le_integral_norm (fun x ↦ ψ x • g_lift x) (μ := μ)
        _ ≤ Cg * ‖ψ‖ := by linarith
  have hsm := (Λ.hasSum (hasSum_fourier_series_L2 φ)).const_smul T
  rw [show Λ φ = (T⁻¹ : ℝ) • ∫ u in (0 : ℝ)..T, fj u • gj u by
      change ∫ x, φ x • g_lift x ∂μ = _
      rw [show ∫ x, φ x • g_lift x ∂μ = ∫ x, AddCircle.liftIoc T 0 (fun u ↦ fj u • gj u) x ∂μ from
          integral_congr_ae (φ_mem.coeFn_toLp.mono fun _ hx ↦ by dsimp only [φ]; rw [hx]; rfl),
        AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add],
    smul_inv_smul₀ hT.ne'] at hsm
  let e : ℕ ≃ ℤ := gladyshevSwapEquiv.trans gladyshevFreqEquiv
  exact ((e.hasSum_iff).2 (hsm.congr_fun fun n ↦ by
    have hΛn : Λ (fourierLp 2 n) = fourierCoeffOn hT gj (-n) := by
      change ∫ x, (fourierLp 2 n : AddCircle T → ℂ) x • g_lift x ∂μ = _
      rw [show ∫ x, (fourierLp 2 n : AddCircle T → ℂ) x • g_lift x ∂μ =
          ∫ x, fourier n x • g_lift x ∂μ from
          integral_congr_ae ((coeFn_fourierLp 2 n).mono fun _ hx ↦ by dsimp only; rw [hx]),
        AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0,
        fourierCoeffOn_eq_integral, sub_zero, neg_neg, one_div, zero_add]
      congr 1; exact intervalIntegral.integral_congr_Ioo_of_le hT.le fun u hu ↦ by
        dsimp only [g_lift]; rw [AddCircle.liftIoc_coe_apply
          (Set.Ioo_subset_Ioc_self (show u ∈ Set.Ioo 0 (0 + T) by rwa [zero_add]))]
    have hc : fourierCoeff φ n = fourierCoeffOn hT fj n := by
      rw [fourierCoeff_congr_ae φ_mem.coeFn_toLp, fourierCoeff_liftIoc_eq]
      simp only [fourierCoeffOn_eq_integral, zero_add]
    change (Real.sqrt T • fourierCoeffOn hT fj n) • (Real.sqrt T • fourierCoeffOn hT gj (-n)) =
      T • Λ (fourierCoeff φ n • fourierLp 2 n)
    rw [map_smul, hΛn, hc, smul_assoc, smul_comm (Real.sqrt T), smul_smul,
      Real.mul_self_sqrt hT.le, smul_comm])).congr_fun fun k ↦ by
    have hek : e k = gladyshevFreq (gladyshevSwap k) := by simp [e]
    dsimp only [Function.comp_apply]
    rw [hek, show -gladyshevFreq (gladyshevSwap k) = gladyshevFreq k by
        rw [gladyshevFreq_gladyshevSwap, neg_neg],
      ← periodFourierCoeff_eq_fourierCoeffOn hT f j (gladyshevSwap k),
      ← periodFourierCoeff_eq_fourierCoeffOn hT g j k]

private lemma period_shift_integral (T : ℝ) (F : ℝ → E) (j : ℕ) :
    ∫ x in ((j : ℝ) * T)..(((j + 1 : ℕ) : ℝ) * T), F x =
      ∫ u in (0 : ℝ)..T, F (u + (j : ℝ) * T) := by
  rw [intervalIntegral.integral_comp_add_right F ((j : ℝ) * T), zero_add,
    show T + (j : ℝ) * T = ((j + 1 : ℕ) : ℝ) * T by push_cast; ring]

private lemma integral_Ioi_eq_tsum_period {T : ℝ} (hT : 0 < T) (F : ℝ → E)
    (hF : IntegrableOn F (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), F t = ∑' j : ℕ, ∫ u in (0 : ℝ)..T, F (u + (j : ℝ) * T) := by
  let s : ℕ → Set ℝ := fun j ↦ Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)
  have hu : (⋃ j : ℕ, s j) = Set.Ioi 0 := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, s]
    refine ⟨fun ⟨j, _, _⟩ ↦ by linarith [mul_nonneg (Nat.cast_nonneg j) hT.le], fun ht ↦ ?_⟩
    have hp : 1 ≤ Nat.ceil (t / T) := Nat.ceil_pos.2 (div_pos ht hT)
    exact ⟨Nat.ceil (t / T) - 1, (lt_div_iff₀ hT).1 (by
      by_contra h; have := Nat.ceil_le.2 (not_lt.1 h); omega),
      (div_le_iff₀ hT).1 (by rw [Nat.sub_add_cancel hp]; exact Nat.le_ceil _)⟩
  have hd : Pairwise (Function.onFun Disjoint s) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact Set.disjoint_left.2 fun _ h1 h2 ↦ by
      have : (i + 1 : ℝ) ≤ j := by exact_mod_cast hlt
      have : ((i + 1 : ℕ) : ℝ) * T ≤ (j : ℝ) * T := by push_cast; nlinarith
      linarith [h1.2, h2.1]
  rw [← hu, integral_iUnion (fun _ ↦ measurableSet_Ioc) hd (by rwa [hu])]
  exact tsum_congr fun j ↦ by
    rw [← intervalIntegral.integral_of_le (by
      have : (j : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
      nlinarith), period_shift_integral]

/-- Infinite-horizon Gladyshev Parseval series representation for `H ξ = B ζ - A η`. -/
theorem lemma_3_2_series_representation {d τ : ℕ} {T : ℝ} (hT : 0 < T)
    (a : ℝ → ℂ) (ζ η : ℝ → E)
    (hb_int : IntegrableOn (fun t ↦ bCoeffCont d (τ : ℝ) T a t • nthIncrement d ζ t ((τ : ℝ) * T))
      (Set.Ioi 0))
    (ha_int : IntegrableOn (fun t ↦ a t • η t) (Set.Ioi 0))
    (hb_L2 : ∀ j : ℕ, MemLp (fun u ↦ bCoeffCont d (τ : ℝ) T a (u + (j : ℝ) * T)) 2
      (volume.restrict (Set.Ioc 0 T)))
    (hζ_L2 : ∀ j : ℕ, MemLp (fun u ↦ nthIncrement d ζ (u + (j : ℝ) * T) ((τ : ℝ) * T)) 2
      (volume.restrict (Set.Ioc 0 T)))
    (ha_L2 : ∀ j : ℕ, MemLp (fun u ↦ a (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hη_L2 : ∀ j : ℕ, MemLp (fun u ↦ η (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T))) :
    (∫ t in Set.Ioi (0 : ℝ), bCoeffCont d (τ : ℝ) T a t • nthIncrement d ζ t ((τ : ℝ) * T)) -
      (∫ t in Set.Ioi (0 : ℝ), a t • η t) =
      (∑' j : ℕ, ∑' k : ℕ, periodFourierCoeff T (bCoeffCont d (τ : ℝ) T a) j (gladyshevSwap k) •
          periodFourierCoeff T (fun t ↦ nthIncrement d ζ t ((τ : ℝ) * T)) j k) -
      (∑' j : ℕ, ∑' k : ℕ,
        periodFourierCoeff T a j (gladyshevSwap k) • periodFourierCoeff T η j k) := by
  rw [integral_Ioi_eq_tsum_period hT _ hb_int, integral_Ioi_eq_tsum_period hT _ ha_int]; congr 1
  · exact tsum_congr fun j ↦ (period_parseval_gladyshev hT _
      (fun t ↦ nthIncrement d ζ t ((τ : ℝ) * T)) j (hb_L2 j) (hζ_L2 j)).tsum_eq.symm
  · exact tsum_congr fun j ↦ (period_parseval_gladyshev hT _ _ j (ha_L2 j) (hη_L2 j)).tsum_eq.symm

/-- Finite-horizon Gladyshev Parseval series representation for `H_{NT} ξ = B_{NT} ζ - A_{NT} η`. -/
theorem corollary_3_3_finite_series_representation {d τ N : ℕ} {T : ℝ}
    (hT : 0 < T) (a : ℝ → ℂ) (ζ η : ℝ → E)
    (hb_L2 : ∀ j ≤ N, MemLp (fun u ↦ bCoeffFinite d τ N T a (u + (j : ℝ) * T)) 2
      (volume.restrict (Set.Ioc 0 T)))
    (hζ_L2 : ∀ j ≤ N, MemLp (fun u ↦ nthIncrement d ζ (u + (j : ℝ) * T) ((τ : ℝ) * T)) 2
      (volume.restrict (Set.Ioc 0 T)))
    (ha_L2 : ∀ j ≤ N, MemLp (fun u ↦ a (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hη_L2 : ∀ j ≤ N, MemLp (fun u ↦ η (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T))) :
    (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ) * T,
        bCoeffFinite d τ N T a t • nthIncrement d ζ t ((τ : ℝ) * T)) -
      (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ) * T, a t • η t) =
      (∑ j ∈ Finset.range (N + 1), ∑' k : ℕ,
        periodFourierCoeff T (bCoeffFinite d τ N T a) j (gladyshevSwap k) •
          periodFourierCoeff T (fun t ↦ nthIncrement d ζ t ((τ : ℝ) * T)) j k) -
      (∑ j ∈ Finset.range (N + 1), ∑' k : ℕ,
        periodFourierCoeff T a j (gladyshevSwap k) • periodFourierCoeff T η j k) := by
  have hsplit : ∀ (f : ℝ → ℂ) (g : ℝ → E),
      (∀ j ≤ N, MemLp (fun u ↦ f (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T))) →
      (∀ j ≤ N, MemLp (fun u ↦ g (u + (j : ℝ) * T)) 2 (volume.restrict (Set.Ioc 0 T))) →
      ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ) * T, f t • g t = ∑ j ∈ Finset.range (N + 1), ∑' k : ℕ,
        periodFourierCoeff T f j (gladyshevSwap k) • periodFourierCoeff T g j k := by
    intro f g hf hg
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ) * T)
      (n := N + 1) fun j hj ↦ by
        have hle := Nat.le_of_lt_succ hj
        simpa [sub_add_cancel, zero_add, show T + (j : ℝ) * T = ((j + 1 : ℕ) : ℝ) * T by
          push_cast; ring] using ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
            (((hf j hle).norm.integrable_mul (hg j hle).norm).mono'
              ((hf j hle).aestronglyMeasurable.smul (hg j hle).aestronglyMeasurable)
              (ae_of_all _ fun _ ↦ by simp [norm_smul]))).comp_sub_right ((j : ℝ) * T)
    simp only [Nat.cast_zero, zero_mul] at hsum; rw [← hsum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hle := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [period_shift_integral, (period_parseval_gladyshev hT f g j (hf j hle) (hg j hle)).tsum_eq]
  rw [hsplit _ _ hb_L2 hζ_L2, hsplit _ _ ha_L2 hη_L2]

end FourierAndParseval

/-- Prediction MSE invariance: `‖(H - V) - (H_hat - V)‖ ^ 2 = ‖H - H_hat‖ ^ 2`. -/
theorem mse_eq_of_sub_observed {E : Type*} [NormedAddCommGroup E] (H H_hat V : E) :
    ‖(H - V) - (H_hat - V)‖ ^ 2 = ‖H - H_hat‖ ^ 2 := by rw [sub_sub_sub_cancel_right]

/-- Mean-square prediction error invariance on `Lp ℂ 2 μ`. -/
theorem mse_eq_of_sub_observed_Lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (H H_hat V : Lp ℂ 2 μ) :
    ∫ ω, ‖((H - V) - (H_hat - V) : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ = ‖H - H_hat‖ ^ 2 := by
  have H₃ := congr(RCLike.re $(@L2.inner_def Ω ℂ ℂ _ _ _ _ _ ((H - V) - (H_hat - V))
    ((H - V) - (H_hat - V))))
  rw [← integral_re (L2.integrable_inner _ _)] at H₃
  simp only [← norm_sq_eq_re_inner] at H₃; rw [← H₃, mse_eq_of_sub_observed]

/-! ### Section 5: Concrete Analytical Witness -/

/-- Explicit evaluation of `A_{1, 1} ζ = ∫_0^2 1 · t dt = 2`. -/
theorem fr_witness_A_eq : ∫ t in (0 : ℝ)..((1 + 1 : ℕ) : ℝ) * 1, (1 : ℂ) • (t : ℂ) = 2 := by
  simpa using (intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 2) (f := id)).trans
    (by norm_num [integral_id])

/-- Explicit evaluation of `V_{1, 1} ζ = ∫_{-1}^0 v^{1, 1}(t) · t dt = 1`. -/
theorem fr_witness_V_eq : ∫ t in (-(1 : ℝ) * ((1 : ℝ) * 1))..(0 : ℝ),
    vCoeffFinite 1 1 1 1 (fun _ ↦ 1) t • (t : ℂ) = 1 := by
  have hv : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, vCoeffFinite 1 1 1 1 (fun _ ↦ 1) t = -2 := fun t ht ↦ by
    have hfl : 2 ≤ ⌊2 - t⌋ := Int.le_floor.2 (by norm_num; linarith [ht.2])
    have hc : ⌈-t⌉ = 1 :=
      Int.ceil_eq_iff.2 ⟨by norm_num; linarith [ht.2], by norm_num; linarith [ht.1]⟩
    have hf : ⌊2 - (t + 1)⌋ = 1 :=
      Int.floor_eq_iff.2 ⟨by norm_num; linarith [ht.2], by norm_num; linarith [ht.1]⟩
    simp only [vCoeffFinite, bCoeffFinite]
    norm_num [hc, hf, show min (Int.toNat ⌊2 - t⌋) 1 = 1 by omega]
  rw [show -(1 : ℝ) * ((1 : ℝ) * 1) = -1 by norm_num,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht ↦ by rw [hv t ht],
    intervalIntegral.integral_smul, intervalIntegral.integral_ofReal]; norm_num [integral_id]

/-- Concrete witness of finite-horizon functional reduction at `d=τ=T=N=1`, `a=1`, `ζ(t)=t`. -/
theorem fr_witness_corollary_3_2 :
    ∫ t in (0 : ℝ)..((1 + 1 : ℕ) : ℝ) * 1, (1 : ℂ) • (t : ℂ) =
      (∫ t in (0 : ℝ)..((1 + 1 : ℕ) : ℝ) * 1,
        bCoeffFinite 1 1 1 1 (fun _ ↦ 1) t •
          nthIncrement 1 (fun t : ℝ ↦ (t : ℂ)) t ((1 : ℝ) * 1)) -
      (∫ t in (-(1 : ℝ) * ((1 : ℝ) * 1))..(0 : ℝ),
        vCoeffFinite 1 1 1 1 (fun _ ↦ 1) t • (t : ℂ)) := by
  simpa using corollary_3_2_finite_horizon_reduction le_rfl le_rfl one_pos 1 (fun _ ↦ 1)
    (fun t : ℝ ↦ (t : ℂ)) continuousOn_const.integrableOn_Icc Complex.continuous_ofReal.continuousOn

/-- Explicit evaluation of `B_{1, 1} ζ = ∫_0^2 b^{1, 1}(t) · Δ_1^1 ζ(t) dt = 3`. -/
theorem fr_witness_B_eq : ∫ t in (0 : ℝ)..((1 + 1 : ℕ) : ℝ) * 1,
    bCoeffFinite 1 1 1 1 (fun _ ↦ 1) t •
      nthIncrement 1 (fun t : ℝ ↦ (t : ℂ)) t ((1 : ℝ) * 1) = 3 := by
  have h := fr_witness_corollary_3_2; rw [fr_witness_A_eq, fr_witness_V_eq] at h
  rw [eq_add_of_sub_eq h.symm]; norm_num

end Papers.arxiv_2401_08642
