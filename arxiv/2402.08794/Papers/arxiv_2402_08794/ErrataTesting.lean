module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v1),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2402_08794.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.Variance

/-!
# Counterexamples for Testing and Parametric Rate Errata in `arXiv:2402.08794v1`

This module constructs self-contained, genuine-carrier Lean 4 counterexamples demonstrating the
first three mathematical discrepancies between literal statements in `arXiv:2402.08794v1` and
their sharp repaired counterparts:

1. **Index-offset bug in `HasWeakDistributionCloseness` (`sections/testing-lb.tex:4-29`)**:
requiring `klDiv (P v) (P v') ≤ Δ_k` only when
   `v_{1:k} = v'_{1:k}` (instead of `v_{1:k-1} = v'_{1:k-1}`) fails to yield
   `n_k > (1 - α) Δ_k⁻¹ log k` i.o. (`weak_distribution_closeness_insufficient`).
2. **Single-anchor KL hypothesis in `proposition:sams-burrito-recipe`
   (`sections/examples.tex:90-103`)**: assuming `klDiv (P θ₀) (P (θ₀ + δ)) ≤ M δ²` only from the
   fixed anchor `θ₀` (rather than uniformly across pairs `θ, θ' ∈ [θ₀, θ₀ + r]`) fails on
   `Θ = [0, 1]` (`single_anchor_kl_insufficient`).
3. **Omitted sample-size threshold in `proposition:log-alpha-dependence`
   (`sections/examples.tex:142-152`)**: `t(n) ≥ (1/2) √(log(1/(4α)) / (M n))` fails for small `n`
   (such as `n = 1`) without `n ≥ log(1/(4α)) / (M r²)`
   (`log_alpha_bound_without_sample_threshold_false`).

## Main declarations

- `Papers.arxiv_2402_08794.weak_distribution_closeness_insufficient`
- `Papers.arxiv_2402_08794.single_anchor_kl_insufficient`
- `Papers.arxiv_2402_08794.log_alpha_bound_without_sample_threshold_false`

## Source correspondence

- `arXiv:2402.08794v1`:
  - `sections/testing-lb.tex:4-29`:
    `weak_distribution_closeness_insufficient`.
  - `sections/examples.tex:90-103`:
    `single_anchor_kl_insufficient`.
  - `sections/examples.tex:142-152`:
    `log_alpha_bound_without_sample_threshold_false`.

## Formalization Notes

All three theorems in this module formalize concrete counterexamples to the literal source
statements above.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08794

section Erratum1TestingWeakCloseness

private noncomputable def blockWeight (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j ^ 2) - (1 / 2 : ℝ) ^ ((j + 1) ^ 2)

private lemma blockWeight_nonneg (j : ℕ) : 0 ≤ blockWeight j := by
  dsimp [blockWeight]
  exact sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_left (Nat.le_succ j) 2))

private lemma half_pow_sq_le_blockWeight (j : ℕ) :
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j ^ 2) ≤ blockWeight j := by
  dsimp [blockWeight]
  rw [show (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) by ring, pow_add]
  have hsub : (1 / 2 : ℝ) ^ (2 * j + 1) ≤ (1 / 2 : ℝ) := by
    calc (1 / 2 : ℝ) ^ (2 * j + 1)
        ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (j ^ 2) := by positivity
  nlinarith

private lemma summable_half_pow_sq : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow (by decide) j)

private lemma hasSum_blockWeight_from (k : ℕ) :
    HasSum (fun j : ℕ ↦ blockWeight (k + j)) ((1 / 2 : ℝ) ^ (k ^ 2)) := by
  have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((k + j) ^ 2)) :=
    summable_half_pow_sq.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
  have hshift : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((k + (j + 1)) ^ 2))
      ((∑' b : ℕ, (1 / 2 : ℝ) ^ ((k + b) ^ 2)) - (1 / 2 : ℝ) ^ (k ^ 2)) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have hsub := hs.hasSum.sub hshift
  have hfn : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((k + j) ^ 2) - (1 / 2 : ℝ) ^ ((k + (j + 1)) ^ 2)) =
      (fun j : ℕ ↦ blockWeight (k + j)) := by
    ext j; dsimp [blockWeight]; congr 2
  rw [hfn, sub_sub_cancel] at hsub
  exact hsub

private noncomputable def weakPmf (v : ℕ → Bool) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    blockWeight (m / 2) * (if v (m / 2) then 3 / 4 else 1 / 4)
  else
    blockWeight (m / 2) * (if v (m / 2) then 1 / 4 else 3 / 4)

private lemma weakPmf_pos (v : ℕ → Bool) (m : ℕ) : 0 < weakPmf v m := by
  have hw : 0 < blockWeight (m / 2) :=
    lt_of_lt_of_le (by positivity) (half_pow_sq_le_blockWeight (m / 2))
  dsimp [weakPmf]
  split_ifs <;> positivity

private lemma weakPmf_pair_sum (v : ℕ → Bool) (j : ℕ) :
    weakPmf v (2 * j) + weakPmf v (2 * j + 1) = blockWeight j := by
  have heven : (2 * j) % 2 = 0 := by omega
  have hodd : ¬ (2 * j + 1) % 2 = 0 := by omega
  dsimp [weakPmf]
  rw [ite_eq_left heven, ite_eq_right hodd,
    show (2 * j) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  cases v j <;> simp <;> ring

private lemma summable_weakPmf (v : ℕ → Bool) : Summable (weakPmf v) := by
  have hs0 : Summable (fun j : ℕ ↦ weakPmf v (2 * j)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ (weakPmf_pos v _).le) (fun j ↦ ?_)
      (hasSum_blockWeight_from 0).summable
    have h := weakPmf_pair_sum v j
    have h1 := (weakPmf_pos v (2 * j + 1)).le
    rw [zero_add]; linarith
  have hs1 : Summable (fun j : ℕ ↦ weakPmf v (2 * j + 1)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ (weakPmf_pos v _).le) (fun j ↦ ?_)
      (hasSum_blockWeight_from 0).summable
    have h := weakPmf_pair_sum v j
    have h0 := (weakPmf_pos v (2 * j)).le
    rw [zero_add]; linarith
  exact hs0.even_add_odd hs1

private lemma tsum_weakPmf_eq_one (v : ℕ → Bool) : (∑' m : ℕ, weakPmf v m) = 1 := by
  have hs := summable_weakPmf v
  have hs0 := hs.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
  have hs1 := hs.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  rw [(hs0.hasSum.even_add_odd hs1.hasSum).tsum_eq, ← hs0.tsum_add hs1]
  simp only [Function.comp_apply, weakPmf_pair_sum]
  have h0 : (∑' j : ℕ, blockWeight j) = (∑' j : ℕ, blockWeight (0 + j)) := by
    congr 1; ext j; exact congrArg blockWeight (zero_add j).symm
  rw [h0, (hasSum_blockWeight_from 0).tsum_eq]
  norm_num

private noncomputable def weakMeasure (v : ℕ → Bool) : Measure ℕ :=
  Measure.count.withDensity (fun m ↦ ENNReal.ofReal (weakPmf v m))

private lemma weakMeasure_singleton (v : ℕ → Bool) (m : ℕ) :
    weakMeasure v {m} = ENNReal.ofReal (weakPmf v m) := by
  simp [weakMeasure, withDensity_apply _ (measurableSet_singleton m)]

private lemma weakMeasure_real_singleton (v : ℕ → Bool) (m : ℕ) :
    (weakMeasure v).real {m} = weakPmf v m := by
  rw [measureReal_def, weakMeasure_singleton, ENNReal.toReal_ofReal (weakPmf_pos v m).le]

private instance instIsProbabilityMeasure_weakMeasure (v : ℕ → Bool) :
    IsProbabilityMeasure (weakMeasure v) where
  measure_univ := by
    rw [weakMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (weakPmf_pos v m).le)
        (summable_weakPmf v), tsum_weakPmf_eq_one, ENNReal.ofReal_one]

private lemma weakMeasure_ac (v v' : ℕ → Bool) : weakMeasure v ≪ weakMeasure v' := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hemp : s = ∅ := by
    ext m
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hm
    have hle : ENNReal.ofReal (weakPmf v' m) ≤ weakMeasure v' s := by
      rw [← weakMeasure_singleton]
      exact measure_mono (Set.singleton_subset_iff.mpr hm)
    have h0 := nonpos_iff_eq_zero.mp (hs ▸ hle)
    rw [ENNReal.ofReal_eq_zero] at h0
    linarith [weakPmf_pos v' m]
  simp [hemp]

private lemma weakMeasure_rnDeriv_toReal (v v' : ℕ → Bool) (m : ℕ) :
    ((weakMeasure v).rnDeriv (weakMeasure v') m).toReal = weakPmf v m / weakPmf v' m := by
  have hm : (weakMeasure v).rnDeriv (weakMeasure v') m * weakMeasure v' {m} =
      weakMeasure v {m} := by
    simpa only [lintegral_singleton] using
      Measure.setLIntegral_rnDeriv (weakMeasure_ac v v') ({m} : Set ℕ)
  rw [weakMeasure_singleton, weakMeasure_singleton] at hm
  have h1 : ((weakMeasure v).rnDeriv (weakMeasure v') m).toReal * weakPmf v' m = weakPmf v m := by
    have hto := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weakPmf_pos v' m).le,
      ENNReal.toReal_ofReal (weakPmf_pos v m).le] at hto
    exact hto
  exact eq_div_of_mul_eq (weakPmf_pos v' m).ne' h1

private lemma weakMeasure_klFun_pointwise_le (k : ℕ) {v v' : ℕ → Bool}
    (heq : ∀ i : Fin (k + 1), v i = v' i) (m : ℕ) :
    klFun (((weakMeasure v).rnDeriv (weakMeasure v') m).toReal) * weakPmf v' m ≤
      if m < 2 * (k + 1) then 0 else blockWeight (m / 2) := by
  rw [weakMeasure_rnDeriv_toReal]
  by_cases hm : m < 2 * (k + 1)
  · rw [ite_eq_left hm]
    have hbit : v (m / 2) = v' (m / 2) := heq ⟨m / 2, by omega⟩
    have hpmf : weakPmf v m = weakPmf v' m := by dsimp [weakPmf]; rw [hbit]
    rw [hpmf, div_self (weakPmf_pos v' m).ne', klFun_one, zero_mul]
  · rw [ite_eq_right hm]
    by_cases hbit : v (m / 2) = v' (m / 2)
    · have hpmf : weakPmf v m = weakPmf v' m := by dsimp [weakPmf]; rw [hbit]
      rw [hpmf, div_self (weakPmf_pos v' m).ne', klFun_one, zero_mul]
      exact blockWeight_nonneg _
    · have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog3_lt : Real.log 3 < 2 := by
        have h3lt : (3 : ℝ) < Real.exp 2 := by
          have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3lt
      have hw_pos : 0 < blockWeight (m / 2) :=
        lt_of_lt_of_le (by positivity) (half_pow_sq_le_blockWeight (m / 2))
      cases hvm : v (m / 2) <;> cases hv'm : v' (m / 2)
      · exfalso; exact hbit (hvm.trans hv'm.symm)
      · dsimp [weakPmf, klFun]
        simp only [hvm, hv'm, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hev
        · have hratio : (blockWeight (m / 2) * (1 / 4)) / (blockWeight (m / 2) * (3 / 4)) =
              3⁻¹ := by field_simp [hw_pos.ne']
          rw [hratio, Real.log_inv]; nlinarith
        · have hratio : (blockWeight (m / 2) * (3 / 4)) / (blockWeight (m / 2) * (1 / 4)) =
              3 := by field_simp [hw_pos.ne']
          rw [hratio]; nlinarith
      · dsimp [weakPmf, klFun]
        simp only [hvm, hv'm, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hev
        · have hratio : (blockWeight (m / 2) * (3 / 4)) / (blockWeight (m / 2) * (1 / 4)) =
              3 := by field_simp [hw_pos.ne']
          rw [hratio]; nlinarith
        · have hratio : (blockWeight (m / 2) * (1 / 4)) / (blockWeight (m / 2) * (3 / 4)) =
              3⁻¹ := by field_simp [hw_pos.ne']
          rw [hratio, Real.log_inv]; nlinarith
      · exfalso; exact hbit (hvm.trans hv'm.symm)

private lemma summable_ite_half (w : ℕ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w) (k : ℕ) :
    Summable (fun m : ℕ ↦ if m < 2 * (k + 1) then 0 else w (m / 2)) := by
  have h1 : Summable (fun j : ℕ ↦ w ((2 * j) / 2)) := by
    have hdiv : ∀ j : ℕ, (2 * j) / 2 = j := fun j ↦ by omega
    rw [show (fun j : ℕ ↦ w ((2 * j) / 2)) = w from funext fun j ↦ congrArg w (hdiv j)]
    exact hw
  have h2 : Summable (fun j : ℕ ↦ w ((2 * j + 1) / 2)) := by
    have hdiv : ∀ j : ℕ, (2 * j + 1) / 2 = j := fun j ↦ by omega
    rw [show (fun j : ℕ ↦ w ((2 * j + 1) / 2)) = w from funext fun j ↦ congrArg w (hdiv j)]
    exact hw
  exact Summable.of_nonneg_of_le
    (fun m ↦ by split_ifs; { exact le_rfl }; { exact hw0 _ })
    (fun m ↦ by split_ifs; { exact hw0 _ }; { exact le_rfl })
    (Summable.even_add_odd (f := fun m : ℕ ↦ w (m / 2)) h1 h2)

private lemma tsum_ite_half_eq (w : ℕ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w) (k : ℕ) :
    (∑' m : ℕ, if m < 2 * (k + 1) then 0 else w (m / 2)) =
      2 * ∑' j : ℕ, w ((k + 1) + j) := by
  rw [← (summable_ite_half w hw0 hw k).sum_add_tsum_nat_add (2 * (k + 1))]
  have hzero : ∑ i ∈ Finset.range (2 * (k + 1)),
      (if i < 2 * (k + 1) then (0 : ℝ) else w (i / 2)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
  rw [hzero, zero_add]
  have hshift : (fun i : ℕ ↦ if i + 2 * (k + 1) < 2 * (k + 1) then (0 : ℝ)
      else w ((i + 2 * (k + 1)) / 2)) =
      fun i : ℕ ↦ w ((k + 1) + i / 2) := by
    ext i; rw [ite_eq_right (by omega : ¬ i + 2 * (k + 1) < 2 * (k + 1))]; congr 1; omega
  rw [hshift]
  have hs_shift : Summable (fun j : ℕ ↦ w ((k + 1) + j)) :=
    hw.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
  have hs_e : Summable (fun j : ℕ ↦ w ((k + 1) + (2 * j) / 2)) := by
    have hdiv : ∀ j : ℕ, (k + 1) + (2 * j) / 2 = (k + 1) + j := fun j ↦ by omega
    rw [show (fun j : ℕ ↦ w ((k + 1) + (2 * j) / 2)) = fun j ↦ w ((k + 1) + j) from
      funext fun j ↦ congrArg w (hdiv j)]
    exact hs_shift
  have hs_o : Summable (fun j : ℕ ↦ w ((k + 1) + (2 * j + 1) / 2)) := by
    have hdiv : ∀ j : ℕ, (k + 1) + (2 * j + 1) / 2 = (k + 1) + j := fun j ↦ by omega
    rw [show (fun j : ℕ ↦ w ((k + 1) + (2 * j + 1) / 2)) = fun j ↦ w ((k + 1) + j) from
      funext fun j ↦ congrArg w (hdiv j)]
    exact hs_shift
  rw [(hs_e.hasSum.even_add_odd hs_o.hasSum).tsum_eq]
  have hdiv1 : ∀ j : ℕ, (k + 1) + (2 * j) / 2 = (k + 1) + j := fun j ↦ by omega
  have hdiv2 : ∀ j : ℕ, (k + 1) + (2 * j + 1) / 2 = (k + 1) + j := fun j ↦ by omega
  rw [show (fun j : ℕ ↦ w ((k + 1) + (2 * j) / 2)) = fun j ↦ w ((k + 1) + j) from
      funext fun j ↦ congrArg w (hdiv1 j),
    show (fun j : ℕ ↦ w ((k + 1) + (2 * j + 1) / 2)) = fun j ↦ w ((k + 1) + j) from
      funext fun j ↦ congrArg w (hdiv2 j)]
  ring

private lemma weakMeasure_klDiv_le (k : ℕ) {v v' : ℕ → Bool}
    (heq : ∀ i : Fin (k + 1), v i = v' i) :
    klDiv (weakMeasure v) (weakMeasure v') ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ ((k + 1) ^ 2)) := by
  have hbw_summable : Summable blockWeight := by
    have hs0 := (hasSum_blockWeight_from 0).summable
    rw [show (fun j : ℕ ↦ blockWeight (0 + j)) = blockWeight from
      funext fun j ↦ congrArg blockWeight (zero_add j)] at hs0
    exact hs0
  rw [klDiv_eq_lintegral_klFun_of_ac (weakMeasure_ac v v')]
  change ∫⁻ m : ℕ, ENNReal.ofReal (klFun (((weakMeasure v).rnDeriv (weakMeasure v') m).toReal))
    ∂(Measure.count.withDensity (fun m ↦ ENNReal.ofReal (weakPmf v' m))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀
      (f := fun m : ℕ ↦ ENNReal.ofReal (weakPmf v' m))
      (g := fun m : ℕ ↦
        ENNReal.ofReal (klFun (((weakMeasure v).rnDeriv (weakMeasure v') m).toReal)))
      (Measurable.of_discrete (α := ℕ)).aemeasurable
      (Measurable.of_discrete (α := ℕ)).aemeasurable]
  simp only [Pi.mul_apply, mul_comm]
  rw [lintegral_count]
  have hdens : ∀ m : ℕ,
      ENNReal.ofReal (klFun (((weakMeasure v).rnDeriv (weakMeasure v') m).toReal)) *
        ENNReal.ofReal (weakPmf v' m) ≤
      ENNReal.ofReal (if m < 2 * (k + 1) then 0 else blockWeight (m / 2)) := fun m ↦ by
    rw [← ENNReal.ofReal_mul (klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (weakMeasure_klFun_pointwise_le k heq m)
  refine (tsum_le_tsum hdens).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ by split_ifs; { exact le_rfl }; { exact blockWeight_nonneg _ })
      (summable_ite_half blockWeight blockWeight_nonneg hbw_summable k),
    tsum_ite_half_eq blockWeight blockWeight_nonneg hbw_summable k,
    (hasSum_blockWeight_from (k + 1)).tsum_eq]

private noncomputable def blockScore (k m : ℕ) : ℝ :=
  if m = 2 * k then 1 else if m = 2 * k + 1 then -1 else 0

private lemma integrable_blockScore (v : ℕ → Bool) (k : ℕ) :
    Integrable (blockScore k) (weakMeasure v) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards with m; dsimp [blockScore]; split_ifs <;> norm_num

private lemma memLp_two_blockScore (v : ℕ → Bool) (k : ℕ) :
    MemLp (blockScore k) 2 (weakMeasure v) := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards with m; dsimp [blockScore]; split_ifs <;> norm_num

private lemma integral_finset_of_support {f : ℕ → ℝ} {μ : Measure ℕ} (hf : Integrable f μ)
    (s : Finset ℕ) (hsupp : ∀ m ∉ s, f m = 0) :
    ∫ m, f m ∂μ = ∑ m ∈ s, μ.real {m} * f m := by
  rw [← integral_add_compl s.measurableSet hf,
    MeasureTheory.setIntegral_congr_fun s.measurableSet.compl fun x hx ↦ hsupp x hx]
  simp [setIntegral_finset s hf.integrableOn]

private lemma integral_blockScore (v : ℕ → Bool) (k : ℕ) :
    ∫ m, blockScore k m ∂weakMeasure v =
      (if v k then (1 : ℝ) else -1) * (blockWeight k / 2) := by
  have hsupp : ∀ m ∉ ({2 * k, 2 * k + 1} : Finset ℕ), blockScore k m = 0 := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [blockScore, hm.1, hm.2]
  rw [integral_finset_of_support (integrable_blockScore v k) {2 * k, 2 * k + 1} hsupp,
    Finset.sum_pair (by omega : 2 * k ≠ 2 * k + 1)]
  simp only [blockScore, ↓reduceIte, show 2 * k + 1 ≠ 2 * k by omega, weakMeasure_real_singleton]
  have heven : (2 * k) % 2 = 0 := by omega
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  dsimp [weakPmf]
  rw [ite_eq_left heven, ite_eq_right hodd,
    show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  cases v k <;> simp <;> ring

private lemma variance_blockScore_le (v : ℕ → Bool) (k : ℕ) :
    variance (blockScore k) (weakMeasure v) ≤ blockWeight k := by
  have hmem := memLp_two_blockScore v k
  rw [variance_eq_integral hmem.aemeasurable]
  have hsq_int : Integrable (fun m ↦ (blockScore k m) ^ 2) (weakMeasure v) := hmem.integrable_sq
  have hpt : ∀ m, (blockScore k m - (weakMeasure v)[blockScore k]) ^ 2 =
      (blockScore k m) ^ 2 + (weakMeasure v)[blockScore k] ^ 2 -
        2 * (weakMeasure v)[blockScore k] * blockScore k m := fun m ↦ by ring
  have hle : ∫ m, (blockScore k m - (weakMeasure v)[blockScore k]) ^ 2 ∂weakMeasure v ≤
      ∫ m, (blockScore k m) ^ 2 ∂weakMeasure v := by
    calc ∫ m, (blockScore k m - (weakMeasure v)[blockScore k]) ^ 2 ∂weakMeasure v
        = ∫ m, ((blockScore k m) ^ 2 + (weakMeasure v)[blockScore k] ^ 2 -
            2 * (weakMeasure v)[blockScore k] * blockScore k m) ∂weakMeasure v := by
          simp_rw [hpt]
      _ = (∫ m, (blockScore k m) ^ 2 ∂weakMeasure v) -
            (weakMeasure v)[blockScore k] ^ 2 := by
          rw [integral_sub (f := fun m ↦ (blockScore k m) ^ 2 + (weakMeasure v)[blockScore k] ^ 2)
              (g := fun m ↦ 2 * (weakMeasure v)[blockScore k] * blockScore k m)
              (hsq_int.add (integrable_const _)) ((integrable_blockScore v k).const_mul _),
            integral_add (f := fun m ↦ (blockScore k m) ^ 2)
              (g := fun _ ↦ (weakMeasure v)[blockScore k] ^ 2)
              hsq_int (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
      _ ≤ ∫ m, (blockScore k m) ^ 2 ∂weakMeasure v := by
          nlinarith [sq_nonneg ((weakMeasure v)[blockScore k])]
  refine hle.trans (le_of_eq ?_)
  have hsupp : ∀ m ∉ ({2 * k, 2 * k + 1} : Finset ℕ), (blockScore k m) ^ 2 = 0 := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [blockScore, hm.1, hm.2]
  rw [integral_finset_of_support hsq_int {2 * k, 2 * k + 1} hsupp,
    Finset.sum_pair (by omega : 2 * k ≠ 2 * k + 1)]
  simp only [blockScore, ↓reduceIte, show 2 * k + 1 ≠ 2 * k by omega, weakMeasure_real_singleton]
  have heven : (2 * k) % 2 = 0 := by omega
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  dsimp [weakPmf]
  rw [ite_eq_left heven, ite_eq_right hodd,
    show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  cases v k <;> simp <;> ring

private noncomputable def weakSampleSize (k : ℕ) : ℕ := 64 * (k + 1) ^ 2 * 2 ^ (k ^ 2)

private noncomputable def weakTest (k : ℕ) (x : Fin (weakSampleSize k) → ℕ) : Bool :=
  decide ((0 : ℝ) < ∑ i : Fin (weakSampleSize k), blockScore k (x i))

private lemma weakTest_isDetTimeUniformTest :
    IsDetTimeUniformTest weakMeasure (1 / 4 : ℝ) weakSampleSize weakTest := by
  rw [isDetTimeUniformTest_iff]
  refine ⟨fun _ ↦ Measurable.of_discrete, fun v ↦ ?_⟩
  let G : ℕ → Set (ℕ → ℕ) := fun k ↦
    {ω : ℕ → ℕ | weakTest k (fun i : Fin (weakSampleSize k) ↦ ω i) = v k}
  have hG_meas : ∀ k : ℕ, MeasurableSet (G k) := fun k ↦ by
    have hm : Measurable (weakTest k ∘
        fun (ω : ℕ → ℕ) (i : Fin (weakSampleSize k)) ↦ ω i) :=
      Measurable.of_discrete.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))
    exact hm (measurableSet_singleton (v k))
  have hcompl_le : ∀ k : ℕ,
      iidLaw (weakMeasure v) (G k)ᶜ ≤ ENNReal.ofReal ((1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    intro k
    let N := weakSampleSize k
    let X : Fin N → (ℕ → ℕ) → ℝ := fun i ω ↦ blockScore k (ω i)
    have hindep : iIndepFun X (iidLaw (weakMeasure v)) := by
      have hcoord : iIndepFun (fun (m : ℕ) (ω : ℕ → ℕ) ↦ blockScore k (ω m))
          (iidLaw (weakMeasure v)) := by
        rw [iidLaw_def]
        exact iIndepFun_infinitePi (X := fun (_ : ℕ) (m : ℕ) ↦ blockScore k m) (fun _ ↦ by fun_prop)
      exact hcoord.precomp Fin.val_injective
    have hX_memLp : ∀ i : Fin N, MemLp (X i) 2 (iidLaw (weakMeasure v)) := fun i ↦ by
      refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with ω; dsimp [X, blockScore]; split_ifs <;> norm_num
    have hident : ∀ i : Fin N,
        IdentDistrib (blockScore k) (X i) (weakMeasure v) (iidLaw (weakMeasure v)) := fun i ↦
      { aemeasurable_fst := by fun_prop
        aemeasurable_snd := by fun_prop
        map_eq := by
          have hmap : (iidLaw (weakMeasure v)).map (fun ω : ℕ → ℕ ↦ ω (i : ℕ)) = weakMeasure v := by
            rw [iidLaw_def]; exact Measure.infinitePi_map_eval _ _
          change (weakMeasure v).map (blockScore k) =
            (iidLaw (weakMeasure v)).map ((blockScore k) ∘ (fun ω : ℕ → ℕ ↦ ω (i : ℕ)))
          rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap] }
    have hX_var : ∀ i : Fin N, variance (X i) (iidLaw (weakMeasure v)) ≤ blockWeight k := fun i ↦ by
      rw [← (hident i).variance_eq]; exact variance_blockScore_le v k
    have hX_mean : ∀ i : Fin N, (iidLaw (weakMeasure v))[X i] =
        (if v k then (1 : ℝ) else -1) * (blockWeight k / 2) := fun i ↦ by
      rw [← (hident i).integral_eq]; exact integral_blockScore v k
    let S : (ℕ → ℕ) → ℝ := fun ω ↦ ∑ i : Fin N, X i ω
    have hS_memLp : MemLp S 2 (iidLaw (weakMeasure v)) := by
      refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (N : ℝ) ?_
      filter_upwards with ω
      dsimp [S]
      calc ‖∑ i : Fin N, X i ω‖
          ≤ ∑ i : Fin N, ‖X i ω‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            dsimp [X, blockScore]; split_ifs <;> norm_num
        _ = (N : ℝ) := by simp [N]
    have hS_var : variance S (iidLaw (weakMeasure v)) ≤ (N : ℝ) * blockWeight k := by
      have hS_eq : S = ∑ i : Fin N, X i := by ext ω; simp [S]
      rw [hS_eq, ProbabilityTheory.IndepFun.variance_sum (s := Finset.univ)
        (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hindep.indepFun hij)]
      calc ∑ i : Fin N, variance (X i) (iidLaw (weakMeasure v))
          ≤ ∑ _ : Fin N, blockWeight k := Finset.sum_le_sum fun i _ ↦ hX_var i
        _ = (N : ℝ) * blockWeight k := by simp [N]
    have hS_mean : (iidLaw (weakMeasure v))[S] =
        (N : ℝ) * ((if v k then (1 : ℝ) else -1) * (blockWeight k / 2)) := by
      have hsum_int : ∀ (M : ℕ) (Y : Fin M → (ℕ → ℕ) → ℝ),
          (∀ i, Integrable (Y i) (iidLaw (weakMeasure v))) →
          Integrable (fun ω ↦ ∑ i : Fin M, Y i ω) (iidLaw (weakMeasure v)) ∧
            (∫ ω, ∑ i : Fin M, Y i ω ∂iidLaw (weakMeasure v)) =
              ∑ i : Fin M, ∫ ω, Y i ω ∂iidLaw (weakMeasure v) := by
        intro M
        induction M with
        | zero => intro _ _; exact ⟨integrable_zero _ _ _, by simp⟩
        | succ M ih =>
          intro Y hY
          obtain ⟨hint, heq⟩ := ih (fun i ↦ Y i.succ) (fun i ↦ hY i.succ)
          have heq_fn : (fun ω ↦ ∑ i : Fin (M + 1), Y i ω) =
              fun ω ↦ Y 0 ω + ∑ i : Fin M, Y i.succ ω := by
            ext ω; simp [Fin.sum_univ_succ]
          refine ⟨heq_fn ▸ (hY 0).add hint, ?_⟩
          simp_rw [Fin.sum_univ_succ]
          rw [integral_add (hY 0) hint, heq]
      dsimp [S]
      rw [(hsum_int N X fun i ↦ (hX_memLp i).integrable one_le_two).2]
      simp [hX_mean, N]
    let c : ℝ := (N : ℝ) * blockWeight k / 2
    have hw_pos : 0 < blockWeight k :=
      lt_of_lt_of_le (by positivity) (half_pow_sq_le_blockWeight k)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N, weakSampleSize]; positivity
    have hc_def : c = (N : ℝ) * blockWeight k / 2 := rfl
    have hc_pos : 0 < c := by rw [hc_def]; positivity
    have hsub : (G k)ᶜ ⊆ {ω : ℕ → ℕ | c ≤ |S ω - (iidLaw (weakMeasure v))[S]|} := by
      intro ω hω
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, weakTest] at hω ⊢
      change ¬ decide ((0 : ℝ) < S ω) = v k at hω
      rw [hS_mean]
      cases hvk : v k
      · simp only [hvk, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt,
          not_le] at hω ⊢
        rw [abs_of_nonneg (by linarith [hc_def])]; linarith [hc_def]
      · simp only [hvk, ↓reduceIte, decide_eq_true_eq, not_lt] at hω ⊢
        rw [abs_of_nonpos (by linarith [hc_def])]; linarith [hc_def]
    have hcheb := meas_ge_le_variance_div_sq hS_memLp hc_pos
    have hdiv_le : variance S (iidLaw (weakMeasure v)) / c ^ 2 ≤
        (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
      have hw_lb : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) ≤ blockWeight k :=
        half_pow_sq_le_blockWeight k
      have hN_eq : (N : ℝ) = 64 * ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (k ^ 2) := by
        dsimp [N, weakSampleSize]; push_cast; ring
      have hprod : 32 * ((k + 1 : ℝ) ^ 2) ≤ (N : ℝ) * blockWeight k := by
        rw [hN_eq]
        have hpow_cancel : (2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ (k ^ 2)) = 1 := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
        calc 32 * ((k + 1 : ℝ) ^ 2)
            = 64 * ((k + 1 : ℝ) ^ 2) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (k ^ 2) *
                ((1 / 2 : ℝ) ^ (k ^ 2)))) := by rw [hpow_cancel]; ring
          _ = (64 * ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (k ^ 2)) *
                ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) := by ring
          _ ≤ (64 * ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (k ^ 2)) * blockWeight k :=
                mul_le_mul_of_nonneg_left hw_lb (by positivity)
      calc variance S (iidLaw (weakMeasure v)) / c ^ 2
          ≤ ((N : ℝ) * blockWeight k) / (((N : ℝ) * blockWeight k / 2) ^ 2) :=
            div_le_div_of_nonneg_right hS_var (sq_nonneg _)
        _ = 4 / ((N : ℝ) * blockWeight k) := by field_simp [hN_pos.ne', hw_pos.ne']; norm_num
        _ ≤ 4 / (32 * ((k + 1 : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
        _ = (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
            have hne1 : 32 * ((k + 1 : ℝ) ^ 2) ≠ 0 := by positivity
            have hne2 : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hne1, hne2]; norm_num
    exact (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hdiv_le))
  have hsum_err : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have h1 := ((hasSum_nat_add_iff' 1).mpr h0).mul_left (1 / 8 : ℝ)
    convert h1.summable using 1
    ext k; simp; ring
  have htsum_err : (∑' k : ℕ, (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2)) ≤ 1 / 4 := by
    have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have h1 : HasSum (fun k : ℕ ↦ (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2))
        ((1 / 8 : ℝ) * (Real.pi ^ 2 / 6)) := by
      convert ((hasSum_nat_add_iff' 1).mpr h0).mul_left (1 / 8 : ℝ) using 1
      · ext k; simp; ring
      · simp
    rw [h1.tsum_eq]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    nlinarith
  have hunion : iidLaw (weakMeasure v) (⋃ k : ℕ, (G k)ᶜ) ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    calc iidLaw (weakMeasure v) (⋃ k : ℕ, (G k)ᶜ)
        ≤ ∑' k : ℕ, iidLaw (weakMeasure v) (G k)ᶜ := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
          tsum_le_tsum hcompl_le
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 8 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_err).symm
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal htsum_err
  have hinter_eq : {ω : ℕ → ℕ | ∀ k : ℕ, weakTest k (fun i : Fin (weakSampleSize k) ↦ ω i) = v k} =
      (⋃ k : ℕ, (G k)ᶜ)ᶜ := by ext ω; simp [G]
  have hunion_meas : MeasurableSet (⋃ k : ℕ, (G k)ᶜ) :=
    MeasurableSet.iUnion fun k ↦ (hG_meas k).compl
  have hprob_u := probReal_add_probReal_compl (μ := iidLaw (weakMeasure v)) hunion_meas
  have hunion_real : (iidLaw (weakMeasure v)).real (⋃ k : ℕ, (G k)ᶜ) ≤ 1 / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hunion
  rw [hinter_eq]
  linarith

private lemma nat_poly_lt_two_pow : ∀ k : ℕ, 12 ≤ k → 64 * (k + 1) ^ 2 < 2 ^ (2 * k + 1)
  | 0, h => by omega
  | k + 1, hk => by
    by_cases hk12 : k + 1 = 12
    · have hk11 : k = 11 := by omega
      subst hk11; decide
    · have ih := nat_poly_lt_two_pow k (by omega)
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
      have hquad : 64 * (k + 1 + 1) ^ 2 ≤ 4 * (64 * (k + 1) ^ 2) := by nlinarith
      omega

/-- **Erratum 1 (`sections/testing-lb.tex:4-29`)**:
The literal definition `HasWeakDistributionCloseness` (`v_{1:k} = v'_{1:k}`) is strictly weaker
than `HasDistributionCloseness` (`v_{1:k-1} = v'_{1:k-1}`) and does NOT imply the sequential
testing sample-size lower bound `n_k > (1 - α) Δ_k⁻¹ log k` infinitely often. -/
theorem weak_distribution_closeness_insufficient :
    ∃ (P : (ℕ → Bool) → Measure ℕ) (Δ : ℕ → ℝ) (α : ℝ) (n : ℕ → ℕ)
      (V : (k : ℕ) → (Fin (n k) → ℕ) → Bool),
      (∀ v : ℕ → Bool, IsProbabilityMeasure (P v)) ∧
      (∀ k : ℕ, 0 < Δ k) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      HasWeakDistributionCloseness P Δ ∧
      IsDetTimeUniformTest P α n V ∧
      ¬ (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (1 - α) * (Δ k)⁻¹ * Real.log (k : ℝ) < (n k : ℝ)) := by
  let Δ : ℕ → ℝ := fun k ↦ 2 * (1 / 2 : ℝ) ^ ((k + 1) ^ 2)
  refine ⟨weakMeasure, Δ, 1 / 4, weakSampleSize, weakTest,
    fun v ↦ instIsProbabilityMeasure_weakMeasure v,
    fun k ↦ by dsimp [Δ]; positivity,
    ⟨by norm_num, by norm_num⟩,
    hasWeakDistributionCloseness_iff.mpr fun k v v' heq ↦ weakMeasure_klDiv_le k heq,
    weakTest_isDetTimeUniformTest, ?_⟩
  intro hcontra
  obtain ⟨k, hk25, hlt⟩ := hcontra 25
  have hk12 : 12 ≤ k := by omega
  have hk_ge25 : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk25
  have hlog_gt3 : 3 < Real.log (k : ℝ) := by
    have hexp3 : Real.exp 3 < (k : ℝ) := by
      have h1 : Real.exp 1 < 2.8 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.8)
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have hpos := Real.exp_pos 1
      nlinarith
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp3
  have hΔ_inv : (Δ k)⁻¹ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((k + 1) ^ 2) := by
    dsimp [Δ]; rw [mul_inv, one_div, inv_pow, inv_inv]
  have hpow_split : (2 : ℝ) ^ ((k + 1) ^ 2) = (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (k ^ 2) := by
    rw [← pow_add]; congr 1; ring
  have hpoly : (64 * ((k + 1 : ℝ) ^ 2)) < (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast nat_poly_lt_two_pow k hk12
  have hnk : (weakSampleSize k : ℝ) = 64 * ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (k ^ 2) := by
    dsimp [weakSampleSize]; push_cast; ring
  have hlb : (weakSampleSize k : ℝ) < (1 - (1 / 4 : ℝ)) * (Δ k)⁻¹ * Real.log (k : ℝ) := by
    rw [hΔ_inv, hpow_split, hnk]
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2) := by positivity
    have hcoeff : (1 : ℝ) ≤ (1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ) * Real.log (k : ℝ) := by nlinarith
    calc 64 * ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (k ^ 2)
        < (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (k ^ 2) :=
          mul_lt_mul_of_pos_right hpoly hpow2
      _ ≤ ((1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ) * Real.log (k : ℝ)) *
            ((2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (k ^ 2)) :=
          le_mul_of_one_le_left (by positivity) hcoeff
      _ = (1 - (1 / 4 : ℝ)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (k ^ 2))) *
            Real.log (k : ℝ) := by ring
  linarith

end Erratum1TestingWeakCloseness

section Erratum2SingleAnchorKL

private noncomputable def twoPointMixture (θ : ℝ) : Measure ℝ :=
  if θ ∈ Set.Icc (0 : ℝ) 1 then
    ENNReal.ofReal (1 - θ ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (θ ^ 2) • Measure.dirac (1 + θ)
  else Measure.dirac 0

private lemma twoPointMixture_of_mem {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    twoPointMixture θ =
      ENNReal.ofReal (1 - θ ^ 2) • Measure.dirac 0 +
        ENNReal.ofReal (θ ^ 2) • Measure.dirac (1 + θ) := by
  simp [twoPointMixture, hθ]

private lemma twoPointMixture_zero : twoPointMixture 0 = Measure.dirac 0 := by
  rw [twoPointMixture_of_mem ⟨le_rfl, zero_le_one⟩]; simp

private instance instIsProbabilityMeasure_twoPointMixture (θ : ℝ) :
    IsProbabilityMeasure (twoPointMixture θ) where
  measure_univ := by
    by_cases hθ : θ ∈ Set.Icc (0 : ℝ) 1
    · rw [twoPointMixture_of_mem hθ]
      have h1 : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
      simp [← ENNReal.ofReal_add h1 (sq_nonneg θ)]
    · simp [twoPointMixture, hθ]

private noncomputable def sqrtTailParam (μ : Measure ℝ) : ℝ :=
  Real.sqrt (μ.real (Set.Ioi 0))

private lemma sqrtTailParam_twoPointMixture {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    sqrtTailParam (twoPointMixture θ) = θ := by
  dsimp [sqrtTailParam]
  rw [twoPointMixture_of_mem hθ, measureReal_def]
  simp only [add_apply, smul_apply, measurableSet_Ioi, Measure.dirac_apply', Set.mem_Ioi,
    lt_self_iff_false, not_false_eq_true, Set.indicator_of_notMem, smul_eq_mul, mul_zero,
    zero_add, ENNReal.toReal_mul, ENNReal.toReal_nonneg, Real.sqrt_mul]
  rw [Set.indicator_of_mem (show 1 + θ ∈ Set.Ioi (0 : ℝ) by simp; linarith [hθ.1]),
    Pi.one_apply, ENNReal.toReal_ofReal (sq_nonneg θ), ENNReal.toReal_one, Real.sqrt_one, mul_one]
  exact Real.sqrt_sq hθ.1

private lemma klDiv_twoPointMixture_zero {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    klDiv (twoPointMixture 0) (twoPointMixture (0 + δ)) ≤ ENNReal.ofReal (2 * δ ^ 2) := by
  rw [zero_add, twoPointMixture_zero]
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  let ν := twoPointMixture δ
  have hν0_ne : 1 + δ ≠ (0 : ℝ) := by linarith [hδ.1]
  have hν_zero : ν {0} = ENNReal.ofReal (1 - δ ^ 2) := by
    dsimp [ν]; rw [twoPointMixture_of_mem hδ_mem]; simp [hν0_ne]
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
  have hac : Measure.dirac (0 : ℝ) ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    by_cases h0 : (0 : ℝ) ∈ s
    · have hle : ν {0} ≤ ν s := measure_mono (Set.singleton_subset_iff.mpr h0)
      rw [hν_zero, hs] at hle
      simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      linarith
    · simp [h0]
  have hrn : (((Measure.dirac (0 : ℝ)).rnDeriv ν 0)).toReal = (1 - δ ^ 2)⁻¹ := by
    have hset := Measure.setLIntegral_rnDeriv hac ({0} : Set ℝ)
    simp only [lintegral_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton _), hν_zero]
      at hset
    have hto := congrArg ENNReal.toReal hset
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δ_pos.le, ENNReal.toReal_one] at hto
    exact eq_inv_of_mul_eq_one_left hto
  have hint_llr : Integrable (llr (Measure.dirac (0 : ℝ)) ν) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp [llr_def, hrn])
  rw [klDiv_of_ac_of_integrable hac hint_llr, integral_dirac, llr_def, probReal_univ, probReal_univ]
  dsimp only
  rw [hrn, Real.log_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ_pos)
  have hfrac : (1 - δ ^ 2)⁻¹ - 1 ≤ 2 * δ ^ 2 := by
    have hδ_sq : δ ^ 2 ≤ 1 / 4 := by nlinarith [hδ.1, hδ.2]
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1δ_pos]
    nlinarith [sq_nonneg δ]
  linarith

private noncomputable def lastPosEstimator : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x =>
    if 0 < x (Fin.last n) then x (Fin.last n) - 1
    else lastPosEstimator n (fun i ↦ x i.castSucc)

private lemma measurable_lastPosEstimator : ∀ n : ℕ, Measurable (lastPosEstimator n)
  | 0 => measurable_const
  | n + 1 => by
    dsimp [lastPosEstimator]
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
      ((measurable_pi_apply _).sub measurable_const) ?_
    exact (measurable_lastPosEstimator n).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)

private lemma lastPosEstimator_eq_zero_of_nonpos :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i : Fin n, x i ≤ 0) → lastPosEstimator n x = 0
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    dsimp [lastPosEstimator]
    split_ifs with h
    · linarith [hx (Fin.last n)]
    · exact lastPosEstimator_eq_zero_of_nonpos n _ fun i ↦ hx i.castSucc

private lemma lastPosEstimator_exists_pos :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∃ i : Fin n, 0 < x i) →
      ∃ j : Fin n, 0 < x j ∧ lastPosEstimator n x = x j - 1
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, x, ⟨i, hi⟩ => by
    dsimp [lastPosEstimator]
    split_ifs with hlast
    · exact ⟨Fin.last n, hlast, rfl⟩
    · refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hi
      · intro hl; exact (hlast hl).elim
      · obtain ⟨j₀, hj₀, heq⟩ := lastPosEstimator_exists_pos n (fun k ↦ x k.castSucc) ⟨j, hj⟩
        exact ⟨j₀.castSucc, hj₀, heq⟩

/-- **Erratum 2 (`sections/examples.tex:90-103`)**:
Assuming `klDiv (P θ₀) (P (θ₀ + δ)) ≤ M δ²` only from the fixed anchor `θ₀` (instead of uniformly
across pairs `θ, θ' ∈ [θ₀, θ₀ + r]`) does NOT imply the `√((1 - α) / (8 M)) √(log log n / n)`
lower bound: on `Θ = [0, 1]` with `P θ = (1 - θ²) δ_0 + θ² δ_{1 + θ}`, an `(α, √(log 4 / n))`
time-uniform estimator exists without any `log log n` factor. -/
theorem single_anchor_kl_insufficient :
    ∃ (P : ℝ → Measure ℝ) (θParam : Measure ℝ → ℝ) (α : ℝ) (t : ℕ → ℝ)
      (θHat : (n : ℕ) → (Fin n → ℝ) → ℝ),
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (P θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, θParam (P θ) = θ) ∧
      (∀ δ ∈ Set.Icc (0 : ℝ) (1 / 2), klDiv (P 0) (P (0 + δ)) ≤ ENNReal.ofReal (2 * δ ^ 2)) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsTimeUniformEstimator (P '' Set.Icc (0 : ℝ) 1) θParam α t θHat ∧
      ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        Real.sqrt ((1 - α) / (8 * 2)) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤
          t n) := by
  let t : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log 4 / (n : ℝ))
  refine ⟨twoPointMixture, sqrtTailParam, 1 / 4, t, lastPosEstimator,
    fun θ _ ↦ instIsProbabilityMeasure_twoPointMixture θ,
    fun θ hθ ↦ sqrtTailParam_twoPointMixture hθ,
    fun δ hδ ↦ klDiv_twoPointMixture_zero hδ,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isTimeUniformEstimator_iff]
    refine ⟨measurable_lastPosEstimator, ?_⟩
    have hmeas_event : ∀ θ : ℝ, MeasurableSet
        {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ| ≤ t n} := by
      intro θ
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun (_ : 1 ≤ n) ↦ ?_
      have hm : Measurable (fun ω : ℕ → ℝ ↦ |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ|) :=
        continuous_abs.measurable.comp (((measurable_lastPosEstimator n).comp
          (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))).sub measurable_const)
      exact measurableSet_le hm measurable_const
    rintro _ ⟨θ, hθ, rfl⟩
    rw [sqrtTailParam_twoPointMixture hθ]
    by_cases hθ0 : θ = 0
    · subst hθ0
      have hae : ∀ᵐ ω ∂(iidLaw (twoPointMixture 0)),
          ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - 0| ≤ t n := by
        have hcoord : ∀ m : ℕ, ∀ᵐ ω ∂(iidLaw (twoPointMixture 0)), ω m = 0 := fun m ↦ by
          have hmap : (iidLaw (twoPointMixture 0)).map (fun ω : ℕ → ℝ ↦ ω m) =
              twoPointMixture 0 := by rw [iidLaw_def]; exact Measure.infinitePi_map_eval _ _
          have h0 : (twoPointMixture 0) ({0}ᶜ) = 0 := by rw [twoPointMixture_zero]; simp
          have hpre : (iidLaw (twoPointMixture 0)) ((fun ω : ℕ → ℝ ↦ ω m) ⁻¹' ({0}ᶜ)) = 0 := by
            rw [← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton (0 : ℝ)).compl,
              hmap, h0]
          exact ae_iff.mpr hpre
        filter_upwards [ae_all_iff.mpr hcoord] with ω hω n _
        rw [lastPosEstimator_eq_zero_of_nonpos n _ fun i ↦ by simp [hω i]]
        simp only [sub_zero, abs_zero]; exact Real.sqrt_nonneg _
      have hnull : (iidLaw (twoPointMixture 0))
          {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - 0| ≤ t n}ᶜ =
          0 := ae_iff.mp hae
      have htot := probReal_add_probReal_compl (μ := iidLaw (twoPointMixture 0)) (hmeas_event 0)
      have hnr : (iidLaw (twoPointMixture 0)).real
          {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - 0| ≤ t n}ᶜ =
          0 := by rw [measureReal_def, hnull, ENNReal.toReal_zero]
      linarith
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
      let m₀ : ℕ := Nat.ceil (Real.log 4 / θ ^ 2)
      let B : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ i : Fin m₀, ω i = 0}
      have hB_eq : B = Set.pi (Finset.range m₀ : Set ℕ) (fun _ ↦ ({0} : Set ℝ)) := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
          Set.mem_singleton_iff]
        exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
      have hB_meas : MeasurableSet B := by
        rw [hB_eq]
        exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton 0
      have hB_prob : (iidLaw (twoPointMixture θ)).real B ≤ 1 / 4 := by
        rw [measureReal_def, hB_eq, iidLaw_def, Measure.infinitePi_pi _ fun _ _ ↦
          measurableSet_singleton 0]
        have h0_mass : twoPointMixture θ {0} = ENNReal.ofReal (1 - θ ^ 2) := by
          rw [twoPointMixture_of_mem hθ]; simp [show 1 + θ ≠ (0 : ℝ) by linarith]
        have h1θ_nonneg : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
        rw [Finset.prod_const, Finset.card_range, h0_mass, ← ENNReal.ofReal_pow h1θ_nonneg,
          ENNReal.toReal_ofReal (pow_nonneg h1θ_nonneg _)]
        have hexp1 : 1 - θ ^ 2 ≤ Real.exp (- θ ^ 2) := by linarith [Real.add_one_le_exp (- θ ^ 2)]
        have hexp_pow : (1 - θ ^ 2) ^ m₀ ≤ Real.exp (- ((m₀ : ℝ) * θ ^ 2)) := by
          calc (1 - θ ^ 2) ^ m₀ ≤ (Real.exp (- θ ^ 2)) ^ m₀ :=
                pow_le_pow_left₀ h1θ_nonneg hexp1 m₀
            _ = Real.exp ((m₀ : ℝ) * (- θ ^ 2)) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (- ((m₀ : ℝ) * θ ^ 2)) := by ring_nf
        have hm₀_ge : Real.log 4 ≤ (m₀ : ℝ) * θ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hθ_pos)).mp (Nat.le_ceil _)
        calc (1 - θ ^ 2) ^ m₀ ≤ Real.exp (- ((m₀ : ℝ) * θ ^ 2)) := hexp_pow
          _ ≤ Real.exp (- Real.log 4) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have hsupp_ae : ∀ᵐ ω ∂(iidLaw (twoPointMixture θ)),
          ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ := by
        refine ae_all_iff.mpr fun m ↦ ?_
        have hmap : (iidLaw (twoPointMixture θ)).map (fun ω : ℕ → ℝ ↦ ω m) =
            twoPointMixture θ := by rw [iidLaw_def]; exact Measure.infinitePi_map_eval _ _
        have hsupp0 : (twoPointMixture θ) ({0, 1 + θ}ᶜ) = 0 := by
          rw [twoPointMixture_of_mem hθ]; simp
        have hset_eq : ({0, 1 + θ} : Set ℝ)ᶜ = ({1 + θ, 0} : Set ℝ)ᶜ := by
          ext x; simp [Set.mem_insert_iff, or_comm]
        have hpre : (iidLaw (twoPointMixture θ)) ((fun ω : ℕ → ℝ ↦ ω m) ⁻¹' ({0, 1 + θ}ᶜ)) = 0 := by
          rw [hset_eq, ← Measure.map_apply (measurable_pi_apply m)
            ((measurableSet_singleton (0 : ℝ)).insert (1 + θ)).compl, hmap, ← hset_eq, hsupp0]
        exact ae_iff.mpr hpre
      have hgood_sub : {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ} \ B ⊆
          {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ| ≤ t n} := by
        rintro ω ⟨hsupp, hnotB⟩ n hn1
        by_cases hnm : m₀ ≤ n
        · simp only [B, Set.mem_ofPred_eq, not_forall] at hnotB
          obtain ⟨i₀, hi₀⟩ := hnotB
          have hi₀_val : ω i₀ = 1 + θ := (hsupp i₀).resolve_left hi₀
          have hex_pos : ∃ i : Fin n, 0 < ω i :=
            ⟨⟨i₀.1, lt_of_lt_of_le i₀.2 hnm⟩, by dsimp; linarith⟩
          obtain ⟨j, hj_pos, hest⟩ := lastPosEstimator_exists_pos n _ hex_pos
          have hj_val : ω j = 1 + θ := (hsupp j).resolve_left (by linarith)
          rw [hest, hj_val]; simp only [add_sub_cancel_left, sub_self, abs_zero]
          exact Real.sqrt_nonneg _
        · push Not at hnm
          have hn_lt : (n : ℝ) < Real.log 4 / θ ^ 2 := by
            by_contra hge; push Not at hge
            have hceil_le : m₀ ≤ n := Nat.ceil_le.mpr hge; omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hθ_le_t : θ ≤ t n := by
            dsimp [t]; rw [← Real.sqrt_sq hθ.1]
            refine Real.sqrt_le_sqrt ((le_div_iff₀ hn_pos).mpr ?_)
            have hmul : (n : ℝ) * θ ^ 2 < Real.log 4 :=
              (lt_div_iff₀ (sq_pos_of_pos hθ_pos)).mp hn_lt
            nlinarith
          by_cases hex : ∃ i : Fin n, 0 < ω i
          · obtain ⟨j, hj_pos, hest⟩ := lastPosEstimator_exists_pos n _ hex
            have hj_val : ω j = 1 + θ := (hsupp j).resolve_left (by linarith)
            rw [hest, hj_val]; simp only [add_sub_cancel_left, sub_self, abs_zero]
            exact Real.sqrt_nonneg _
          · push Not at hex
            rw [lastPosEstimator_eq_zero_of_nonpos n _ hex, zero_sub, abs_neg,
              abs_of_nonneg hθ.1]
            exact hθ_le_t
      have hae_compl_sub :
          {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ| ≤ t n}ᶜ ⊆
            B ∪ {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ}ᶜ := by
        intro ω hω; by_cases hB : ω ∈ B
        · exact Or.inl hB
        · right; intro hs; exact hω (hgood_sub ⟨hs, hB⟩)
      have hnull_supp : (iidLaw (twoPointMixture θ))
          {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ}ᶜ = 0 := ae_iff.mp hsupp_ae
      have hbad_le : (iidLaw (twoPointMixture θ)).real
          {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ| ≤ t n}ᶜ ≤
          1 / 4 := by
        calc (iidLaw (twoPointMixture θ)).real
              {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n →
                |lastPosEstimator n (fun i : Fin n ↦ ω i) - θ| ≤ t n}ᶜ
            ≤ (iidLaw (twoPointMixture θ)).real
                (B ∪ {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ}ᶜ) :=
              measureReal_mono hae_compl_sub (measure_ne_top _ _)
          _ ≤ (iidLaw (twoPointMixture θ)).real B +
                (iidLaw (twoPointMixture θ)).real
                  {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ}ᶜ := measureReal_union_le _ _
          _ ≤ 1 / 4 + 0 := by
              have h0 : (iidLaw (twoPointMixture θ)).real
                  {ω : ℕ → ℝ | ∀ m : ℕ, ω m = 0 ∨ ω m = 1 + θ}ᶜ = 0 := by
                rw [measureReal_def, hnull_supp, ENNReal.toReal_zero]
              linarith
          _ = 1 / 4 := add_zero _
      have htot := probReal_add_probReal_compl (μ := iidLaw (twoPointMixture θ)) (hmeas_event θ)
      linarith
  · intro hcontra
    let N₀ : ℕ := Nat.ceil (Real.exp (Real.exp 100)) + 2
    obtain ⟨n, hn, hle⟩ := hcontra N₀
    dsimp [t] at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog4_lt : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
    have hexp_le_n : Real.exp (Real.exp 100) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 100)) ≤ n))
    have hloglog : (100 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      have hlog1 : Real.exp 100 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le_n
      exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 100) hlog1)).mpr hlog1
    have hsq_le : ((1 - (1 / 4 : ℝ)) / (8 * 2)) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤
        Real.log 4 / (n : ℝ) := by
      have hmul_sq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hle 2
      rw [mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le),
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le)] at hmul_sq
      exact hmul_sq
    simp only [div_eq_mul_inv] at hsq_le
    norm_num at hsq_le
    have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have hmul_le : (3 / 64 : ℝ) * Real.log (Real.log (n : ℝ)) * (n : ℝ)⁻¹ ≤
        Real.log 4 * (n : ℝ)⁻¹ := by
      linarith [show (3 / 64 : ℝ) * Real.log (Real.log (n : ℝ)) * (n : ℝ)⁻¹ =
        3 * 64⁻¹ * (Real.log (Real.log (n : ℝ)) * (n : ℝ)⁻¹) by ring]
    have hnum_le : (3 / 64 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log 4 :=
      le_of_mul_le_mul_right hmul_le hinv_pos
    linarith

end Erratum2SingleAnchorKL

section Erratum3LogAlphaThreshold

/-- **Erratum 3 (`sections/examples.tex:142-152`)**:
Even under uniform quadratic KL scaling `klDiv (P θ) (P θ') ≤ M (θ - θ')²` across `[θ₀, θ₀ + r]`,
the lower bound `t(n) ≥ (1/2) √(log(1/(4α)) / (M n))` fails for small sample sizes `n` (such as
`n = 1`) unless `n ≥ log(1/(4α)) / (M r²)`: on `Θ = [0, 1]` with `P θ = N(θ, 1)` (`M = 1/2`,
`r = 1`), the constant estimator `θHat = 1/2` achieves `t(n) = 1/2` for all `α > 0`. -/
theorem log_alpha_bound_without_sample_threshold_false :
    ∃ (P : ℝ → Measure ℝ) (θParam : Measure ℝ → ℝ) (α : ℝ) (t : ℕ → ℝ)
      (θHat : (n : ℕ) → (Fin n → ℝ) → ℝ),
      (∀ θ : ℝ, IsProbabilityMeasure (P θ)) ∧
      (∀ θ : ℝ, θParam (P θ) = θ) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1,
        klDiv (P θ) (P θ') ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (θ - θ') ^ 2)) ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      IsTimeUniformEstimator (P '' Set.Icc (0 : ℝ) 1) θParam α t θHat ∧
      t 1 < (1 / 2 : ℝ) * Real.sqrt (Real.log (1 / (4 * α)) / ((1 / 2 : ℝ) * ((1 : ℕ) : ℝ))) := by
  let P : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
  let θParam : Measure ℝ → ℝ := fun μ ↦ ∫ x, x ∂μ
  let α : ℝ := Real.exp (-10)
  refine ⟨P, θParam, α, fun _ ↦ 1 / 2, fun _ _ ↦ 1 / 2,
    fun _ ↦ inferInstance,
    fun _ ↦ integral_id_gaussianReal, ?_, ?_, ?_, ?_⟩
  · intro θ _ θ' _
    have hkl := klDiv_gaussianReal_same_var θ θ' one_ne_zero
    rw [hkl]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one]
    linarith [sq_nonneg (θ - θ')]
  · refine ⟨Real.exp_pos _, ?_⟩
    have hlt : Real.exp (-10 : ℝ) < Real.exp (-2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hinv : Real.exp (-2 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    exact lt_trans hlt hinv
  · rw [isTimeUniformEstimator_iff]
    refine ⟨fun _ ↦ measurable_const, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    dsimp [P, θParam]
    rw [integral_id_gaussianReal]
    have huniv : {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → |(1 / 2 : ℝ) - θ| ≤ 1 / 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro n _
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-10 : ℝ)]
  · have hlog4_lt : Real.log 4 < 2 := by
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
    have harg : (16 : ℝ) < Real.log (1 / (4 * α)) / ((1 / 2 : ℝ) * ((1 : ℕ) : ℝ)) := by
      have hlog_eq : Real.log (1 / (4 * α)) = 10 - Real.log 4 := by
        dsimp [α]
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hlog_eq]
      norm_num
      linarith
    have hsqrt_gt :
        (4 : ℝ) < Real.sqrt (Real.log (1 / (4 * α)) / ((1 / 2 : ℝ) * ((1 : ℕ) : ℝ))) := by
      calc (4 : ℝ) = Real.sqrt 16 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < Real.sqrt (Real.log (1 / (4 * α)) / ((1 / 2 : ℝ) * ((1 : ℕ) : ℝ))) :=
            Real.sqrt_lt_sqrt (by norm_num) harg
    linarith

end Erratum3LogAlphaThreshold

end Papers.arxiv_2402_08794
