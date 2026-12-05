module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2411_13767.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Apéry Sets and the Typical Generation Process for Erdős–Rényi Numerical Semigroups

Formalization of Section 3 of Bogart and Morales, *Improved Upper Bounds on Key Invariants of
Erdős–Rényi Numerical Semigroups* (`arXiv:2411.13767`), under standard Lean axioms.

## Main declarations

- `tendsto_aperyScale_atTop`, `tendsto_card_primeWindow_div`,
  `measureReal_compl_eventD1_isLittleO`, `measureReal_eventD1_pos`,
  `isProbabilityMeasure_cond_eventD1`, `tendsto_measureReal_eventD1_one`: asymptotic growth of
  `primeWindow p` via the Prime Number Theorem and `o(p ^ 4)` decay of `Pr[¬ D₁]`.
- `measureReal_largestSelectedPrime_eq`, `isProbabilityMeasure_cond_largestSelectedPrime_eq`,
  `cond_largestSelectedPrime_real_selectedBelowFinset_eq`, `map_selectedBelowFinset_cond_eq`,
  `iIndepFun_mem_cond_largestSelectedPrime_eq`, `integral_cond_selectedBelowCount_eq`,
  `integral_cond_eventD1_selectedBelowCount_eq`: fiber independence of `{1, …, q₀ - 1}` given
  `largestSelectedPrime p A = q₀` and conditional expectation `E[G | q] = (q - 1) p` and
  `E[G | D₁] = E[(q - 1) p | D₁]`.
- `measureReal_selectedBelowCount_le_sub_le`, `measureReal_cond_selectedBelowCount_le_half_mean`,
  `eventually_measureReal_cond_compl_eventD2Ceil_le`, `measureReal_cond_compl_eventD2Ceil_isBigO`,
  `measureReal_cond_compl_eventD2Ceil_isLittleO_rpow`,
  `measureReal_cond_compl_eventD2Ceil_isLittleO_pow`, `measureReal_cond_compl_eventD2_isBigO`,
  `measureReal_cond_compl_eventD2_isLittleO_rpow`, `measureReal_cond_compl_eventD2_isLittleO_pow`:
  multiplicative lower-tail Chernoff bound yielding
  `Pr[¬ D₂ | D₁] = O(p ^ ((1 / 8) * log (1 / p))) = o(p ^ m)` for every `m : ℝ`.
- `eventD3Floor`, `measurableSet_eventD3Floor`, `fst_mem_eventAperyBounded_of_mem_eventD3Floor`:
  floor-rounded coupled Apéry event `D₃` and deterministic bridge into `eventAperyBounded p`.
  (The conditional sumset reduction for `Pr[¬ D₃ | D₁ ∧ D₂] = o(p ^ 4)` and unconditional
  `Pr[¬ D₃] = o(p ^ 4)` tail bounds live in `Papers.«arxiv-2411.13767».AperyFailureBound`.)

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 3, Proposition 3.1 (`prop:notD1`, lines 319–338):
  `tendsto_card_primeWindow_div`, `measureReal_compl_eventD1_isLittleO`.
- Section 3, Lemma 3.2 (`lem:expectedG`, lines 348–360):
  `iIndepFun_mem_cond_largestSelectedPrime_eq`, `integral_cond_selectedBelowCount_eq`,
  `integral_cond_eventD1_selectedBelowCount_eq`.
- Section 3, Proposition 3.3 (`prop:notD2`, lines 362–375):
  `measureReal_cond_compl_eventD2_isBigO`, `measureReal_cond_compl_eventD2_isLittleO_rpow`.
- Section 3, `D_3` setup (`line 308`): `eventD3Floor`,
  `fst_mem_eventAperyBounded_of_mem_eventD3Floor`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Prime Search Window Asymptotics and `Pr[¬ D₁] = o(p ^ 4)` -/

/-- As `p → 0⁺`, `Real.log (1 / p) → +∞`. -/
private lemma tendsto_log_one_div_atTop :
    Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- As `p → 0⁺`, `aperyScale p = (1 / p) * (Real.log (1 / p)) ^ 2 → +∞`. -/
theorem tendsto_aperyScale_atTop :
    Tendsto aperyScale (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h1p : Tendsto (fun p : ℝ ↦ 1 / p) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hL : Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_one_div_atTop
  have hL2 : Tendsto (fun p : ℝ ↦ (Real.log (1 / p)) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [sq] using hL.atTop_mul_atTop₀ hL
  exact (h1p.atTop_mul_atTop₀ hL2).congr fun p ↦ (aperyScale_def p).symm

/-- As `x → +∞`, `Real.log (x * (Real.log x) ^ 2) / Real.log x → 1`. -/
private lemma tendsto_log_mul_log_sq_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (x * (Real.log x) ^ 2) / Real.log x) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ 2 * (Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [Function.comp_def, mul_zero] using
      (h0.comp Real.tendsto_log_atTop).const_mul (2 : ℝ)
  have hsum : Tendsto (fun x : ℝ ↦ 1 + 2 * (Real.log (Real.log x) / Real.log x)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlog_div
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hx1 hlogx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  rw [Real.log_mul hx0.ne' (pow_ne_zero 2 hlogx.ne'), Real.log_pow]
  push_cast
  field_simp [hlogx.ne']

/-- For any positive constant `c > 0`, as `p → 0⁺`,
`π(⌊c * aperyScale p⌋₊) / ((c / p) * Real.log (1 / p)) → 1`. -/
private lemma tendsto_primeCounting_floor_mul_aperyScale_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℝ ↦
      (Nat.primeCounting ⌊c * aperyScale p⌋₊ : ℝ) / ((c / p) * Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hcf : Tendsto (fun p : ℝ ↦ c * aperyScale p) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_aperyScale_atTop.const_mul_atTop hc
  have hPNT : Tendsto (fun p : ℝ ↦
      (Nat.primeCounting ⌊c * aperyScale p⌋₊ : ℝ) /
        ((c * aperyScale p) / Real.log (c * aperyScale p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp hcf
  have hlog_cf : Tendsto (fun p : ℝ ↦
      Real.log (aperyScale p) / Real.log (c * aperyScale p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hinv : Tendsto (fun p : ℝ ↦ Real.log c / Real.log (aperyScale p) + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_aperyScale_atTop)).add tendsto_const_nhds
    rw [zero_add] at hinv
    have hinv2 := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv2
    refine hinv2.congr' ?_
    filter_upwards [tendsto_aperyScale_atTop.eventually_gt_atTop (1 : ℝ),
      hcf.eventually_gt_atTop (1 : ℝ)] with p hf1 hcf1
    have hf_pos : 0 < aperyScale p := lt_trans zero_lt_one hf1
    have hlogf_ne : Real.log (aperyScale p) ≠ 0 := (Real.log_pos hf1).ne'
    rw [Real.log_mul hc.ne' hf_pos.ne']
    field_simp [hlogf_ne]
  have hlog_f : Tendsto (fun p : ℝ ↦ Real.log (aperyScale p) / Real.log (1 / p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have h1p : Tendsto (fun p : ℝ ↦ 1 / p) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hc' := tendsto_log_mul_log_sq_div_log_atTop.comp h1p
    refine hc'.congr fun p ↦ ?_
    simp only [Function.comp_apply, aperyScale_def]
  have hlog_ratio : Tendsto (fun p : ℝ ↦ Real.log (1 / p) / Real.log (c * aperyScale p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hq := hlog_cf.div hlog_f one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [tendsto_aperyScale_atTop.eventually_gt_atTop (1 : ℝ),
      tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p hf1 hL0
    have hlogf_ne : Real.log (aperyScale p) ≠ 0 := (Real.log_pos hf1).ne'
    simp only [Pi.div_apply]
    field_simp [hlogf_ne, hL0.ne']
  have hprod := hPNT.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ),
    hcf.eventually_gt_atTop (1 : ℝ)] with p hp hL0 hcf1
  have hp_pos : (0 : ℝ) < p := hp
  have hcf_ne : c * aperyScale p ≠ 0 := (lt_trans zero_lt_one hcf1).ne'
  have hlogcf_ne : Real.log (c * aperyScale p) ≠ 0 := (Real.log_pos hcf1).ne'
  field_simp [hp_pos.ne', hL0.ne', hlogcf_ne, hcf_ne, hc.ne']
  rw [aperyScale_def]
  field_simp [hp_pos.ne']

/-- Lower sandwich for `primeWindow p`: when `1 ≤ aperyScale p`,
`π(⌊6 * aperyScale p⌋₊) - π(⌊aperyScale p⌋₊) - 1 ≤ (primeWindow p).card`. -/
private lemma primeCounting_sub_one_le_card_primeWindow {p : ℝ} (hf : 1 ≤ aperyScale p) :
    (Nat.primeCounting ⌊6 * aperyScale p⌋₊ : ℝ) -
      (Nat.primeCounting ⌊aperyScale p⌋₊ : ℝ) - 1 ≤ ((primeWindow p).card : ℝ) := by
  have hf_nn : 0 ≤ aperyScale p := le_trans zero_le_one hf
  have h5f_nn : 0 ≤ 5 * aperyScale p := by linarith
  have hsubset : (Finset.Ioc ⌊aperyScale p⌋₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime ⊆
      insert ⌊aperyScale p + 1⌋₊ (primeWindow p) := by
    intro q hq
    have hq_mem : q ∈ (Finset.Ioc ⌊aperyScale p⌋₊
        ⌊aperyScale p + 5 * aperyScale p⌋₊).filter Nat.Prime := by
      simpa only [show aperyScale p + 5 * aperyScale p = 6 * aperyScale p by ring] using hq
    have hq' := (Nat.mem_primes_Ioc_floor_iff hf_nn h5f_nn).mp hq_mem
    have hq_le6 : (q : ℝ) ≤ 6 * aperyScale p := by linarith [hq'.2.2]
    rw [Finset.mem_insert]
    by_cases hq_lt : (q : ℝ) < aperyScale p + 1
    · left
      exact ((Nat.floor_eq_iff (by linarith)).mpr ⟨hq_lt.le, by linarith [hq'.2.1]⟩).symm
    · right
      push Not at hq_lt
      exact mem_primeWindow_iff.mpr ⟨hq'.1, hq_lt, hq_le6⟩
  have hsub : ((Finset.Ioc ⌊aperyScale p⌋₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime).card ≤
      (primeWindow p).card + 1 :=
    (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)
  have hcard_eq : ((Finset.Ioc ⌊aperyScale p⌋₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime).card =
      Nat.primeCounting ⌊6 * aperyScale p⌋₊ - Nat.primeCounting ⌊aperyScale p⌋₊ := by
    simpa only [show aperyScale p + 5 * aperyScale p = 6 * aperyScale p by ring] using
      Nat.card_primes_Ioc_floor_eq_primeCounting_sub (aperyScale p) h5f_nn
  have hmono : Nat.primeCounting ⌊aperyScale p⌋₊ ≤ Nat.primeCounting ⌊6 * aperyScale p⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_le_floor (by linarith))
  have h1 : ((Nat.primeCounting ⌊6 * aperyScale p⌋₊ - Nat.primeCounting ⌊aperyScale p⌋₊ : ℕ) :
      ℝ) ≤ ((primeWindow p).card : ℝ) + 1 := by
    rw [← hcard_eq]
    exact_mod_cast hsub
  rw [Nat.cast_sub hmono] at h1
  linarith

/-- Upper sandwich for `primeWindow p`: when `1 ≤ aperyScale p`,
`(primeWindow p).card ≤ π(⌊6 * aperyScale p⌋₊) - π(⌊aperyScale p⌋₊)`. -/
private lemma card_primeWindow_le_primeCounting {p : ℝ} (hf : 1 ≤ aperyScale p) :
    ((primeWindow p).card : ℝ) ≤
      (Nat.primeCounting ⌊6 * aperyScale p⌋₊ : ℝ) - (Nat.primeCounting ⌊aperyScale p⌋₊ : ℝ) := by
  have hf_nn : 0 ≤ aperyScale p := le_trans zero_le_one hf
  have h5f_nn : 0 ≤ 5 * aperyScale p := by linarith
  have hsub : primeWindow p ⊆
      (Finset.Ioc ⌊aperyScale p⌋₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime := by
    intro q hq
    have hq' := mem_primeWindow_iff.mp hq
    have hq_mem := (Nat.mem_primes_Ioc_floor_iff hf_nn h5f_nn).mpr
      ⟨hq'.1, by linarith [hq'.2.1], by linarith [hq'.2.2]⟩
    simpa only [show aperyScale p + 5 * aperyScale p = 6 * aperyScale p by ring] using hq_mem
  have hcard_le : (primeWindow p).card ≤
      Nat.primeCounting ⌊6 * aperyScale p⌋₊ - Nat.primeCounting ⌊aperyScale p⌋₊ := by
    have hcard_eq := Nat.card_primes_Ioc_floor_eq_primeCounting_sub (aperyScale p) h5f_nn
    rw [show aperyScale p + 5 * aperyScale p = 6 * aperyScale p by ring] at hcard_eq
    exact (Finset.card_le_card hsub).trans_eq hcard_eq
  have hmono : Nat.primeCounting ⌊aperyScale p⌋₊ ≤ Nat.primeCounting ⌊6 * aperyScale p⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_le_floor (by linarith))
  have h1 : ((primeWindow p).card : ℝ) ≤
      ((Nat.primeCounting ⌊6 * aperyScale p⌋₊ - Nat.primeCounting ⌊aperyScale p⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  rwa [Nat.cast_sub hmono] at h1

/-- The number of primes in `primeWindow p` satisfies
`|primeWindow p| / ((5 / p) * Real.log (1 / p)) → 1` as `p → 0⁺`. -/
theorem tendsto_card_primeWindow_div :
    Tendsto (fun p : ℝ ↦ ((primeWindow p).card : ℝ) / ((5 / p) * Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have h6 := tendsto_primeCounting_floor_mul_aperyScale_div (c := 6) (by norm_num)
  have h1 := tendsto_primeCounting_floor_mul_aperyScale_div (c := 1) one_pos
  have hdiff : Tendsto (fun p : ℝ ↦
      ((Nat.primeCounting ⌊6 * aperyScale p⌋₊ : ℝ) -
        (Nat.primeCounting ⌊aperyScale p⌋₊ : ℝ)) / ((5 / p) * Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hcomb := (h6.const_mul (6 / 5 : ℝ)).sub (h1.const_mul (1 / 5 : ℝ))
    have hlim : (6 / 5 : ℝ) * 1 - (1 / 5 : ℝ) * 1 = 1 := by norm_num
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p hp hL0
    have hp_pos : (0 : ℝ) < p := hp
    field_simp [hp_pos.ne', hL0.ne']
  have herr : Tendsto (fun p : ℝ ↦ (1 : ℝ) / ((5 / p) * Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hdenom : Tendsto (fun p : ℝ ↦ (5 / p) * Real.log (1 / p))
        (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have h5p : Tendsto (fun p : ℝ ↦ 5 / p) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
      exact h5p.atTop_mul_atTop₀ tendsto_log_one_div_atTop
    exact tendsto_const_nhds.div_atTop hdenom
  have hlo : Tendsto (fun p : ℝ ↦
      ((Nat.primeCounting ⌊6 * aperyScale p⌋₊ : ℝ) -
        (Nat.primeCounting ⌊aperyScale p⌋₊ : ℝ)) / ((5 / p) * Real.log (1 / p)) -
      (1 : ℝ) / ((5 / p) * Real.log (1 / p))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa only [sub_zero] using hdiff.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hdiff ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_aperyScale_atTop.eventually_ge_atTop (1 : ℝ),
      tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p hp hf1 hL0
    have hp_pos : (0 : ℝ) < p := hp
    have hden_pos : 0 < (5 / p) * Real.log (1 / p) := by positivity
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (primeCounting_sub_one_le_card_primeWindow hf1) hden_pos.le
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_aperyScale_atTop.eventually_ge_atTop (1 : ℝ),
      tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p hp hf1 hL0
    have hp_pos : (0 : ℝ) < p := hp
    have hden_pos : 0 < (5 / p) * Real.log (1 / p) := by positivity
    exact div_le_div_of_nonneg_right (card_primeWindow_le_primeCounting hf1) hden_pos.le

/-- Eventually as `p → 0⁺`, `primeWindow p` is nonempty. -/
theorem eventually_primeWindow_nonempty :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), (primeWindow p).Nonempty := by
  have hev : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2 : ℝ) < ((primeWindow p).card : ℝ) / ((5 / p) * Real.log (1 / p)) :=
    tendsto_card_primeWindow_div.eventually (eventually_gt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hev,
    tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p hp hdiv hL0
  have hp_pos : (0 : ℝ) < p := hp
  have hden_pos : 0 < (5 / p) * Real.log (1 / p) := by positivity
  have hcard_pos : (0 : ℝ) < (primeWindow p).card := by
    by_contra! hle
    have hle' : ((primeWindow p).card : ℝ) / ((5 / p) * Real.log (1 / p)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hden_pos.le
    linarith
  exact Finset.card_pos.mp (by exact_mod_cast hcard_pos)

/-- For `p ∈ [0, 1]`, `(unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ ≤
Real.exp (- p * (primeWindow p).card)`. -/
theorem measureReal_compl_eventD1_le_exp {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ ≤
      Real.exp (- p * ((primeWindow p).card : ℝ)) := by
  rw [unconstrainedErGeneratorMeasure_real_compl_eventD1 hp]
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hle : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ (primeWindow p).card
      ≤ (Real.exp (-p)) ^ (primeWindow p).card := pow_le_pow_left₀ h1p_nn hle _
    _ = Real.exp (((primeWindow p).card : ℝ) * (-p)) := (Real.exp_nat_mul (-p) _).symm
    _ = Real.exp (-p * ((primeWindow p).card : ℝ)) := by ring_nf

/-- As `p → 0⁺`, `(unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ = o(p ^ 4)`. -/
theorem measureReal_compl_eventD1_isLittleO :
    (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have htail : Tendsto (fun p : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_log_one_div_atTop.const_mul_atTop_of_neg (by norm_num))
  have hratio : Tendsto
      (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ / p ^ (4 : ℕ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_pos : (0 : ℝ) < p := hp
      exact div_nonneg measureReal_nonneg (pow_nonneg hp_pos.le 4)
    · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
      have hev_div : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (9 / 10 : ℝ) ≤ ((primeWindow p).card : ℝ) / ((5 / p) * Real.log (1 / p)) :=
        tendsto_card_primeWindow_div.eventually (eventually_ge_nhds (by norm_num))
      filter_upwards [hIoo, hev_div,
        tendsto_log_one_div_atTop.eventually_gt_atTop (0 : ℝ)] with p ⟨hp0, hp1⟩ hdiv hL0
      have hcard_ge : (9 / 2 : ℝ) * Real.log (1 / p) ≤ p * ((primeWindow p).card : ℝ) := by
        have hden_pos : 0 < (5 / p) * Real.log (1 / p) := by positivity
        have h1 : (9 / 10 : ℝ) * ((5 / p) * Real.log (1 / p)) ≤ ((primeWindow p).card : ℝ) :=
          (le_div_iff₀ hden_pos).mp hdiv
        have h2 := mul_le_mul_of_nonneg_left h1 hp0.le
        calc (9 / 2 : ℝ) * Real.log (1 / p)
            = p * ((9 / 10 : ℝ) * ((5 / p) * Real.log (1 / p))) := by
                field_simp [hp0.ne']
                ring
          _ ≤ p * ((primeWindow p).card : ℝ) := h2
      have hp4 : p ^ (4 : ℕ) = Real.exp (-4 * Real.log (1 / p)) := by
        rw [← Real.rpow_natCast p 4, Real.rpow_def_of_pos hp0, one_div, Real.log_inv]
        congr 1
        ring
      have hle_exp : (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ ≤
          Real.exp (-p * ((primeWindow p).card : ℝ)) :=
        measureReal_compl_eventD1_le_exp ⟨hp0.le, hp1.le⟩
      calc (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ / p ^ (4 : ℕ)
          ≤ Real.exp (-p * ((primeWindow p).card : ℝ)) / Real.exp (-4 * Real.log (1 / p)) := by
              rw [hp4]
              exact div_le_div_of_nonneg_right hle_exp (Real.exp_pos _).le
        _ = Real.exp (-p * ((primeWindow p).card : ℝ) + 4 * Real.log (1 / p)) := by
              rw [← Real.exp_sub]
              congr 1
              ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (1 / p)) := by
              apply Real.exp_le_exp.mpr
              linarith
  exact isLittleO_of_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with p hp h0
    have hp_pos : (0 : ℝ) < p := hp
    exact absurd h0 (pow_ne_zero 4 hp_pos.ne')) hratio

/-- Whenever `0 < p < 1` and `(primeWindow p).Nonempty`, `eventD1 p` has strictly positive
probability under `unconstrainedErGeneratorMeasure p`. -/
theorem measureReal_eventD1_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hne : (primeWindow p).Nonempty) :
    0 < (unconstrainedErGeneratorMeasure p).real (eventD1 p) := by
  have hcompl : (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ =
      (1 - p) ^ (primeWindow p).card :=
    unconstrainedErGeneratorMeasure_real_compl_eventD1 ⟨hp.1.le, hp.2.le⟩
  have h1p_lt : 1 - p < 1 := by linarith [hp.1]
  have h1p_nn : 0 ≤ 1 - p := by linarith [hp.2]
  have hpow_lt : (1 - p) ^ (primeWindow p).card < 1 :=
    pow_lt_one₀ h1p_nn h1p_lt hne.card_pos.ne'
  have hprob : (unconstrainedErGeneratorMeasure p).real (eventD1 p) +
      (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (measurableSet_eventD1 p), probReal_univ]
  linarith

/-- Consequently, `ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)` is a
probability measure whenever `p ∈ Set.Ioo 0 1` and `(primeWindow p).Nonempty`. -/
theorem isProbabilityMeasure_cond_eventD1 {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hne : (primeWindow p).Nonempty) :
    IsProbabilityMeasure
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure ?_
  intro h0
  have hpos := measureReal_eventD1_pos hp hne
  rw [measureReal_def, h0] at hpos
  simp at hpos

/-- As `p → 0⁺`, `(unconstrainedErGeneratorMeasure p).real (eventD1 p) → 1`. -/
theorem tendsto_measureReal_eventD1_one :
    Tendsto (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD1 p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hcompl : Tendsto (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hpow : Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h0 : Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 4).tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    exact measureReal_compl_eventD1_isLittleO.tendsto_zero_of_tendsto hpow
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
  rw [sub_zero] at hsub
  refine hsub.congr fun p ↦ ?_
  have hadd := measureReal_add_measureReal_compl
    (μ := unconstrainedErGeneratorMeasure p) (measurableSet_eventD1 p)
  rw [probReal_univ] at hadd
  linarith

/-! ### 2. Fiber Independence and Conditional Expectation of `G` -/

/-- Exact probability of the fiber `{A | largestSelectedPrime p A = q₀}` for `q₀ ∈ primeWindow p`
and `p ∈ [0, 1]`. -/
theorem measureReal_largestSelectedPrime_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    (unconstrainedErGeneratorMeasure p).real {A : Set ℕ | largestSelectedPrime p A = q₀} =
      p * (1 - p) ^ ((primeWindow p).filter (q₀ < ·)).card := by
  have hset : {A : Set ℕ | largestSelectedPrime p A = q₀} =
      {A : Set ℕ | (∀ i ∈ ({q₀} : Finset ℕ), i ∈ A) ∧
        (∀ r ∈ (primeWindow p).filter (q₀ < ·), r ∉ A)} := by
    ext A
    simp only [Set.mem_ofPred_eq, largestSelectedPrime_eq_iff hq₀, Finset.mem_singleton,
      forall_eq, Finset.mem_filter]
    tauto
  have hI : ∀ i ∈ ({q₀} : Finset ℕ), 1 ≤ i := fun i hi ↦ by
    rw [Finset.mem_singleton] at hi
    subst hi
    exact (mem_primeWindow_iff.mp hq₀).1.one_lt.le
  have hJ : ∀ r ∈ (primeWindow p).filter (q₀ < ·), 1 ≤ r := fun r hr ↦
    (mem_primeWindow_iff.mp (Finset.mem_filter.mp hr).1).1.one_lt.le
  have hdisj : Disjoint ({q₀} : Finset ℕ) ((primeWindow p).filter (q₀ < ·)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    intro h
    exact lt_irrefl q₀ h.2
  rw [hset, unconstrainedErGeneratorMeasure_real_cylinder hI hJ hdisj hp]
  simp

/-- For `p ∈ (0, 1)` and `q₀ ∈ primeWindow p`, `{A | largestSelectedPrime p A = q₀}` has strictly
positive probability. -/
theorem measureReal_largestSelectedPrime_eq_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    0 < (unconstrainedErGeneratorMeasure p).real {A : Set ℕ | largestSelectedPrime p A = q₀} := by
  rw [measureReal_largestSelectedPrime_eq ⟨hp.1.le, hp.2.le⟩ hq₀]
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  exact mul_pos hp.1 (pow_pos h1p _)

/-- Conditional measure `ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
{A | largestSelectedPrime p A = q₀}` is a probability measure for `p ∈ (0, 1)` and
`q₀ ∈ primeWindow p`. -/
theorem isProbabilityMeasure_cond_largestSelectedPrime_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    IsProbabilityMeasure (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
      {A : Set ℕ | largestSelectedPrime p A = q₀}) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure ?_
  intro h0
  have hpos := measureReal_largestSelectedPrime_eq_pos hp hq₀
  rw [measureReal_def, h0] at hpos
  simp at hpos

/-- For `p ∈ (0, 1)` and `q₀ ∈ primeWindow p`, the cylinder-set probability of
`{A | selectedBelowFinset q₀ A = T}` (for `T ⊆ Finset.Icc 1 (q₀ - 1)`) under the conditional
measure given `largestSelectedPrime p A = q₀` equals its unconditional probability under
`unconstrainedErGeneratorMeasure p`. -/
theorem cond_largestSelectedPrime_real_selectedBelowFinset_eq {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ} (hq₀ : q₀ ∈ primeWindow p) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (q₀ - 1)) :
    (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}).real
        {A : Set ℕ | selectedBelowFinset q₀ A = T} =
      p ^ T.card * (1 - p) ^ ((Finset.Icc 1 (q₀ - 1) \ T).card) := by
  let S₀ : Set (Set ℕ) := {A : Set ℕ | largestSelectedPrime p A = q₀}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurable_largestSelectedPrime p) (MeasurableSet.singleton q₀)
  let I₁ : Finset ℕ := insert q₀ T
  let J₁ : Finset ℕ := (Finset.Icc 1 (q₀ - 1) \ T) ∪ ((primeWindow p).filter (q₀ < ·))
  have hinter : S₀ ∩ {A : Set ℕ | selectedBelowFinset q₀ A = T} =
      {A : Set ℕ | (∀ i ∈ I₁, i ∈ A) ∧ (∀ j ∈ J₁, j ∉ A)} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S₀, largestSelectedPrime_eq_iff hq₀,
      Finset.ext_iff, mem_selectedBelowFinset_iff, I₁, J₁, Finset.mem_insert, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq₀A, hmax⟩, hsel⟩
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rcases hi with rfl | hiT
        · exact hq₀A
        · have hi_Icc := Finset.mem_Icc.mp (hT hiT)
          exact ((hsel i).mpr hiT).1
      · rcases hj with ⟨hj_Icc, hjT⟩ | ⟨hj_win, hj_gt⟩
        · intro hjA
          exact hjT ((hsel j).mp ⟨hjA, hj_Icc⟩)
        · exact hmax j hj_win hj_gt
    · rintro ⟨hI, hJ⟩
      refine ⟨⟨hI q₀ (Or.inl rfl), fun r hr hgt ↦ hJ r (Or.inr ⟨hr, hgt⟩)⟩, fun x ↦ ?_⟩
      constructor
      · rintro ⟨hxA, hx1, hxq⟩
        by_contra hxT
        exact hJ x (Or.inl ⟨⟨hx1, hxq⟩, hxT⟩) hxA
      · intro hxT
        have hx_Icc := Finset.mem_Icc.mp (hT hxT)
        exact ⟨hI x (Or.inr hxT), hx_Icc⟩
  have hq₀_ge2 : 2 ≤ q₀ := (mem_primeWindow_iff.mp hq₀).1.two_le
  have hI₁ : ∀ i ∈ I₁, 1 ≤ i := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · omega
    · exact (Finset.mem_Icc.mp (hT hiT)).1
  have hJ₁ : ∀ j ∈ J₁, 1 ≤ j := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hj1 | hj2
    · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj1).1).1
    · exact (mem_primeWindow_iff.mp (Finset.mem_filter.mp hj2).1).1.one_lt.le
  have hq₀_notMem_T : q₀ ∉ T := fun h ↦ by
    have := (Finset.mem_Icc.mp (hT h)).2
    omega
  have hdisj_TJ : Disjoint (Finset.Icc 1 (q₀ - 1) \ T) ((primeWindow p).filter (q₀ < ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx_le := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx1).1).2
    have hx_gt := (Finset.mem_filter.mp hx2).2
    omega
  have hdisj : Disjoint I₁ J₁ := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rcases Finset.mem_insert.mp hxI with rfl | hxT
    · rcases Finset.mem_union.mp hxJ with hx1 | hx2
      · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx1).1).2
        omega
      · exact lt_irrefl _ (Finset.mem_filter.mp hx2).2
    · rcases Finset.mem_union.mp hxJ with hx1 | hx2
      · exact (Finset.mem_sdiff.mp hx1).2 hxT
      · have := (Finset.mem_Icc.mp (hT hxT)).2
        have := (Finset.mem_filter.mp hx2).2
        omega
  have hcond : (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) S₀).real
      {A : Set ℕ | selectedBelowFinset q₀ A = T} =
      (unconstrainedErGeneratorMeasure p).real (S₀ ∩ {A : Set ℕ | selectedBelowFinset q₀ A = T}) /
        (unconstrainedErGeneratorMeasure p).real S₀ := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hS₀_meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
  rw [hcond, hinter, unconstrainedErGeneratorMeasure_real_cylinder hI₁ hJ₁ hdisj ⟨hp.1.le, hp.2.le⟩,
    Finset.card_insert_of_notMem hq₀_notMem_T, Finset.card_union_of_disjoint hdisj_TJ,
    pow_add, pow_add, pow_one, measureReal_largestSelectedPrime_eq ⟨hp.1.le, hp.2.le⟩ hq₀]
  have hp_ne : p ≠ 0 := hp.1.ne'
  have h1p_ne : (1 - p) ^ ((primeWindow p).filter (q₀ < ·)).card ≠ 0 :=
    pow_ne_zero _ (sub_pos.mpr hp.2).ne'
  field_simp [hp_ne, h1p_ne]

private lemma measurable_selectedBelowFinset (q₀ : ℕ) :
    Measurable (selectedBelowFinset q₀) := by
  rw [measurable_finset_iff]
  intro x
  change Measurable (fun A : Set ℕ ↦ x ∈ selectedBelowFinset q₀ A)
  simp_rw [mem_selectedBelowFinset_iff]
  exact (measurable_set_mem x).and (measurable_const.and measurable_const)

/-- Exact distribution of `selectedBelowFinset q₀` under the conditioned probability measure given
`largestSelectedPrime p A = q₀`: it equals the pushforward of `unconstrainedErGeneratorMeasure p`
under `selectedBelowFinset q₀` (which is `setBernoulli (Set.Icc 1 (q₀ - 1)) p`). -/
theorem map_selectedBelowFinset_cond_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}).map (selectedBelowFinset q₀) =
      (unconstrainedErGeneratorMeasure p).map (selectedBelowFinset q₀) := by
  have hmeas_sel := measurable_selectedBelowFinset q₀
  refine Measure.ext_of_singleton fun T ↦ ?_
  rw [Measure.map_apply hmeas_sel (MeasurableSet.singleton T),
    Measure.map_apply hmeas_sel (MeasurableSet.singleton T)]
  by_cases hT : T ⊆ Finset.Icc 1 (q₀ - 1)
  · have hpre : selectedBelowFinset q₀ ⁻¹' {T} = {A : Set ℕ | selectedBelowFinset q₀ A = T} := by
      ext A; simp
    have hcond_real := cond_largestSelectedPrime_real_selectedBelowFinset_eq hp hq₀ hT
    have hunc_real : (unconstrainedErGeneratorMeasure p).real
        {A : Set ℕ | selectedBelowFinset q₀ A = T} =
        p ^ T.card * (1 - p) ^ ((Finset.Icc 1 (q₀ - 1) \ T).card) := by
      have hset : {A : Set ℕ | selectedBelowFinset q₀ A = T} =
          {A : Set ℕ | (∀ i ∈ T, i ∈ A) ∧ (∀ j ∈ Finset.Icc 1 (q₀ - 1) \ T, j ∉ A)} := by
        ext A
        simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_selectedBelowFinset_iff,
          Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · intro hsel
          refine ⟨fun i hi ↦ ((hsel i).mpr hi).1, fun j hj hjA ↦ hj.2 ((hsel j).mp ⟨hjA, hj.1⟩)⟩
        · rintro ⟨h1, h2⟩ x
          constructor
          · rintro ⟨hxA, hx1, hxq⟩
            by_contra hxT
            exact h2 x ⟨⟨hx1, hxq⟩, hxT⟩ hxA
          · intro hxT
            exact ⟨h1 x hxT, Finset.mem_Icc.mp (hT hxT)⟩
      rw [hset]
      exact unconstrainedErGeneratorMeasure_real_cylinder
        (fun i hi ↦ (Finset.mem_Icc.mp (hT hi)).1)
        (fun j hj ↦ (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1)
        disjoint_sdiff_self_right ⟨hp.1.le, hp.2.le⟩
    have : IsProbabilityMeasure
        (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
          {A : Set ℕ | largestSelectedPrime p A = q₀}) :=
      isProbabilityMeasure_cond_largestSelectedPrime_eq hp hq₀
    rw [hpre]
    have h1 : ((ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}).real
        {A : Set ℕ | selectedBelowFinset q₀ A = T}) =
        (unconstrainedErGeneratorMeasure p).real {A : Set ℕ | selectedBelowFinset q₀ A = T} :=
      hcond_real.trans hunc_real.symm
    simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff'] using h1
  · have hemp : selectedBelowFinset q₀ ⁻¹' {T} = ∅ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hEq
      apply hT
      intro x hx
      rw [← hEq, mem_selectedBelowFinset_iff] at hx
      exact Finset.mem_Icc.mpr hx.2
    rw [hemp, measure_empty, measure_empty]

/-- Mutual independence of the coordinate events `(fun A ↦ (i : ℕ) ∈ A)` (`i ∈ Set.Icc 1 (q₀ - 1)`)
under the conditional measure given `largestSelectedPrime p A = q₀`. -/
theorem iIndepFun_mem_cond_largestSelectedPrime_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    ProbabilityTheory.iIndepFun
      (fun (i : Set.Icc 1 (q₀ - 1)) (A : Set ℕ) ↦ (i : ℕ) ∈ A)
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}) := by
  have : IsProbabilityMeasure
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}) :=
    isProbabilityMeasure_cond_largestSelectedPrime_eq hp hq₀
  have hmeas_sel := measurable_selectedBelowFinset q₀
  let f : Set.Icc 1 (q₀ - 1) → Finset ℕ → Prop := fun i T ↦ (i : ℕ) ∈ T
  have hf_meas : ∀ i, Measurable (f i) := fun _ ↦ Measurable.of_discrete
  have hEq : (fun (i : Set.Icc 1 (q₀ - 1)) (A : Set ℕ) ↦ (i : ℕ) ∈ A) =
      fun i ↦ f i ∘ selectedBelowFinset q₀ := by
    ext i A
    simp [f, mem_selectedBelowFinset_iff, Set.mem_Icc.mp i.2]
  have hunc : ProbabilityTheory.iIndepFun (fun i ↦ f i ∘ selectedBelowFinset q₀)
      (unconstrainedErGeneratorMeasure p) := by
    rw [← hEq]
    exact (iIndepFun_mem_unconstrainedErGeneratorMeasure p).precomp
      (g := fun i : Set.Icc 1 (q₀ - 1) ↦ (i : ℕ)) Subtype.val_injective
  rw [hEq, ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ ((hf_meas i).comp hmeas_sel).aemeasurable)]
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ ((hf_meas i).comp hmeas_sel).aemeasurable)] at hunc
  have h_comp1 : (fun A i ↦ (f i ∘ selectedBelowFinset q₀) A) =
      (fun T i ↦ f i T) ∘ selectedBelowFinset q₀ := rfl
  rw [h_comp1, ← Measure.map_map (measurable_pi_iff.mpr hf_meas) hmeas_sel,
    map_selectedBelowFinset_cond_eq hp hq₀,
    Measure.map_map (measurable_pi_iff.mpr hf_meas) hmeas_sel]
  simp_rw [← Measure.map_map (hf_meas _) hmeas_sel,
    map_selectedBelowFinset_cond_eq hp hq₀, Measure.map_map (hf_meas _) hmeas_sel]
  exact hunc

/-- Helper: Bochner integral of `(selectedBelowCount q₀ A : ℝ)` under
`unconstrainedErGeneratorMeasure p` equals `((q₀ - 1 : ℕ) : ℝ) * p` for `p ∈ [0, 1]`. -/
private lemma integral_selectedBelowCount_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) (q₀ : ℕ) :
    ∫ A : Set ℕ, (selectedBelowCount q₀ A : ℝ) ∂(unconstrainedErGeneratorMeasure p) =
      ((q₀ - 1 : ℕ) : ℝ) * p := by
  classical
  have hsum : (fun A : Set ℕ ↦ (selectedBelowCount q₀ A : ℝ)) =
      fun A : Set ℕ ↦ ∑ k ∈ Finset.Icc 1 (q₀ - 1),
        ({B : Set ℕ | k ∈ B} : Set (Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) A := by
    ext A
    rw [selectedBelowCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Set.indicator_apply]
  rw [hsum, integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.Icc 1 (q₀ - 1),
        (∫ A : Set ℕ,
          ({B : Set ℕ | k ∈ B} : Set (Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) A
            ∂(unconstrainedErGeneratorMeasure p)) = p := by
      intro k hk
      rw [integral_indicator (measurableSet_setOfPred.mpr (measurable_set_mem k)),
        setIntegral_const, smul_eq_mul, mul_one,
        unconstrainedErGeneratorMeasure_real_mem (Finset.mem_Icc.mp hk).1 hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  · intro k _
    exact Integrable.indicator (integrable_const (1 : ℝ))
      (measurableSet_setOfPred.mpr (measurable_set_mem k))

/-- Fiberwise conditional expectation: for every `p ∈ (0, 1)` and `q₀ ∈ primeWindow p`,
`E[G | q = q₀] = (q₀ - 1) * p`. -/
theorem integral_cond_selectedBelowCount_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    ∫ A : Set ℕ, (selectedBelowCount (largestSelectedPrime p A) A : ℝ)
        ∂(ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
          {A : Set ℕ | largestSelectedPrime p A = q₀}) =
      ((q₀ - 1 : ℕ) : ℝ) * p := by
  let μq₀ := ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
    {A : Set ℕ | largestSelectedPrime p A = q₀}
  have hae : (fun A : Set ℕ ↦ (selectedBelowCount (largestSelectedPrime p A) A : ℝ)) =ᵐ[μq₀]
      fun A : Set ℕ ↦ (selectedBelowCount q₀ A : ℝ) := by
    have hmem := ProbabilityTheory.ae_cond_mem (μ := unconstrainedErGeneratorMeasure p)
      ((measurable_largestSelectedPrime p) (MeasurableSet.singleton q₀))
    filter_upwards [hmem] with A hA
    rw [Set.mem_ofPred_eq] at hA
    rw [hA]
  rw [integral_congr_ae hae]
  have hmeas_sel := measurable_selectedBelowFinset q₀
  let g : Finset ℕ → ℝ := fun T ↦ (T.card : ℝ)
  have hg_meas : Measurable g := Measurable.of_discrete
  simp_rw [← card_selectedBelowFinset]
  change ∫ A : Set ℕ, g (selectedBelowFinset q₀ A) ∂μq₀ = ((q₀ - 1 : ℕ) : ℝ) * p
  rw [← integral_map hmeas_sel.aemeasurable hg_meas.aestronglyMeasurable,
    map_selectedBelowFinset_cond_eq hp hq₀,
    integral_map hmeas_sel.aemeasurable hg_meas.aestronglyMeasurable]
  simpa only [g, card_selectedBelowFinset] using
    integral_selectedBelowCount_eq ⟨hp.1.le, hp.2.le⟩ q₀

/-- Conditional expectation averaged over `D₁`: for every `p ∈ (0, 1)`,
`E[G | D₁] = E[(q - 1) * p | D₁]`. -/
theorem integral_cond_eventD1_selectedBelowCount_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ A : Set ℕ, (selectedBelowCount (largestSelectedPrime p A) A : ℝ)
        ∂(ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)) =
      ∫ A : Set ℕ, ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p
        ∂(ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)) := by
  let μ := unconstrainedErGeneratorMeasure p
  have hpart : eventD1 p = ⋃ q₀ ∈ primeWindow p, {A : Set ℕ | largestSelectedPrime p A = q₀} := by
    ext A
    simp only [mem_eventD1_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hA ↦ ⟨largestSelectedPrime p A, largestSelectedPrime_mem_primeWindow hA, rfl⟩,
      fun ⟨q₀, hq₀, hEq⟩ ↦ ⟨q₀, hq₀, ((largestSelectedPrime_eq_iff hq₀).mp hEq).1⟩⟩
  have hdisj : Set.PairwiseDisjoint (primeWindow p : Set ℕ)
      fun q₀ ↦ {A : Set ℕ | largestSelectedPrime p A = q₀} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_fib : ∀ q₀ ∈ primeWindow p,
      MeasurableSet {A : Set ℕ | largestSelectedPrime p A = q₀} := fun q₀ _ ↦
    (measurable_largestSelectedPrime p) (MeasurableSet.singleton q₀)
  have hintG : Integrable (fun A : Set ℕ ↦ (selectedBelowCount (largestSelectedPrime p A) A : ℝ))
      (μ.restrict (eventD1 p)) := by
    let B : ℝ := ((Finset.sup (primeWindow p) id : ℕ) : ℝ)
    refine Integrable.of_bound ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)).comp
      (measurable_selectedBelowLargestPrime p)).aestronglyMeasurable) B ?_
    filter_upwards [ae_restrict_mem (measurableSet_eventD1 p)] with A hA
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ← card_selectedBelowFinset]
    have hsub : selectedBelowFinset (largestSelectedPrime p A) A ⊆
        Finset.Icc 1 (largestSelectedPrime p A) := fun x hx ↦
      Finset.mem_Icc.mpr ⟨(mem_selectedBelowFinset_iff.mp hx).2.1,
        Nat.le_trans (mem_selectedBelowFinset_iff.mp hx).2.2 (Nat.sub_le _ 1)⟩
    have hle1 : (selectedBelowFinset (largestSelectedPrime p A) A).card ≤
        largestSelectedPrime p A :=
      (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 _)
    have hle2 : largestSelectedPrime p A ≤ Finset.sup (primeWindow p) id :=
      Finset.le_sup (f := id) (largestSelectedPrime_mem_primeWindow hA)
    exact Nat.cast_le.mpr (hle1.trans hle2)
  have hintQ : Integrable (fun A : Set ℕ ↦ ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p)
      (μ.restrict (eventD1 p)) := by
    let B : ℝ := ((Finset.sup (primeWindow p) id : ℕ) : ℝ)
    refine Integrable.of_bound (((Measurable.of_discrete
      (f := fun q : ℕ ↦ ((q - 1 : ℕ) : ℝ))).comp
      (measurable_largestSelectedPrime p)).mul_const p).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (measurableSet_eventD1 p)] with A hA
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1.le)]
    have hle1 : ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ≤
        ((largestSelectedPrime p A : ℕ) : ℝ) := by
      have h1 : ((largestSelectedPrime p A - 1 : ℕ) : ℝ) ≤ (largestSelectedPrime p A : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      nlinarith [hp.1, hp.2]
    have hle2 : ((largestSelectedPrime p A : ℕ) : ℝ) ≤ B :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) (largestSelectedPrime_mem_primeWindow hA))
    exact hle1.trans hle2
  have hLHS : ∫ A in eventD1 p, (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂μ =
      ∑ q₀ ∈ primeWindow p,
        ∫ A in {A : Set ℕ | largestSelectedPrime p A = q₀},
          (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂μ := by
    rw [hpart]
    exact integral_biUnion_finset (primeWindow p) hmeas_fib hdisj fun q₀ hq₀ ↦
      hintG.mono_measure (Measure.restrict_mono (fun A hA ↦ by
        rw [hpart]
        exact Set.mem_iUnion₂.mpr ⟨q₀, hq₀, hA⟩) le_rfl)
  have hRHS : ∫ A in eventD1 p, ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ∂μ =
      ∑ q₀ ∈ primeWindow p,
        ∫ A in {A : Set ℕ | largestSelectedPrime p A = q₀},
          ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ∂μ := by
    rw [hpart]
    exact integral_biUnion_finset (primeWindow p) hmeas_fib hdisj fun q₀ hq₀ ↦
      hintQ.mono_measure (Measure.restrict_mono (fun A hA ↦ by
        rw [hpart]
        exact Set.mem_iUnion₂.mpr ⟨q₀, hq₀, hA⟩) le_rfl)
  have hfib : ∀ q₀ ∈ primeWindow p,
      ∫ A in {A : Set ℕ | largestSelectedPrime p A = q₀},
        (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂μ =
      ∫ A in {A : Set ℕ | largestSelectedPrime p A = q₀},
        ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ∂μ := by
    intro q₀ hq₀
    let S₀ : Set (Set ℕ) := {A : Set ℕ | largestSelectedPrime p A = q₀}
    have hS₀_meas : MeasurableSet S₀ := hmeas_fib q₀ hq₀
    have hcond_eq := integral_cond_selectedBelowCount_eq hp hq₀
    have hcond_rw : ∫ A, (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂(μ[|S₀]) =
        (μ.real S₀)⁻¹ * ∫ A in S₀, (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂μ := by
      change ∫ A, (selectedBelowCount (largestSelectedPrime p A) A : ℝ)
          ∂((μ S₀)⁻¹ • μ.restrict S₀) = _
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
    have hmul_lhs : ∫ A in S₀, (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂μ =
        μ.real S₀ * (((q₀ - 1 : ℕ) : ℝ) * p) := by
      have hne_real : μ.real S₀ ≠ 0 := (measureReal_largestSelectedPrime_eq_pos hp hq₀).ne'
      rw [hcond_rw, inv_mul_eq_div, div_eq_iff hne_real] at hcond_eq
      linarith
    have hmul_rhs : ∫ A in S₀, ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ∂μ =
        μ.real S₀ * (((q₀ - 1 : ℕ) : ℝ) * p) := by
      have hae : (fun A : Set ℕ ↦ ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p) =ᵐ[μ.restrict S₀]
          fun _ ↦ ((q₀ - 1 : ℕ) : ℝ) * p := by
        filter_upwards [ae_restrict_mem hS₀_meas] with A hA
        rw [Set.mem_ofPred_eq] at hA
        rw [hA]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]
    exact hmul_lhs.trans hmul_rhs.symm
  change ∫ A, (selectedBelowCount (largestSelectedPrime p A) A : ℝ) ∂((μ (eventD1 p))⁻¹ •
      μ.restrict (eventD1 p)) =
    ∫ A, ((largestSelectedPrime p A - 1 : ℕ) : ℝ) * p ∂((μ (eventD1 p))⁻¹ •
      μ.restrict (eventD1 p))
  rw [integral_smul_measure, integral_smul_measure, hLHS, hRHS, Finset.sum_congr rfl hfib]

/-! ### 3. Multiplicative Lower-Tail Chernoff Bound and `Pr[¬ D₂ | D₁]` -/

/-- Elementary exponential quadratic bound `Real.exp (-t) ≤ 1 - t + t ^ 2 / 2` for all `0 ≤ t`. -/
private lemma exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x * x / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have hd := (((hasDerivAt_id' x).const_sub (1 : ℝ)).add
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const (2 : ℝ))).sub (hasDerivAt_neg' x).exp
    exact hd.congr_deriv (by ring)
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
    rw [(hderiv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hg0 : g 0 = 0 := by simp [g]
  have h0t : g 0 ≤ g t := hmono ht
  dsimp only [g] at hg0 h0t
  rw [sq]
  linarith

/-- Elementary Bernoulli lower-tail MGF bound: for all `p ∈ [0, 1]` and `0 ≤ t`,
`(1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p)) ≤ Real.exp (p * t ^ 2 / 2)`. -/
private lemma bernoulli_lower_tail_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (ht : 0 ≤ t) :
    (1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p)) ≤ Real.exp (p * t ^ 2 / 2) := by
  have hexp : Real.exp (-t) - 1 ≤ -t + t ^ 2 / 2 := by
    linarith [exp_neg_le_one_sub_add_sq_div_two ht]
  have h1 : (1 - p) + p * Real.exp (-t) ≤ Real.exp (p * (Real.exp (-t) - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp (-t) - 1))]
  have h2 : Real.exp (p * (Real.exp (-t) - 1)) ≤ Real.exp (p * (-t + t ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp hp0)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (t * p)).le
  have hexp_split : Real.exp (-t * (1 - p)) = Real.exp (t * p) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 - p) * Real.exp (t * p) + p * Real.exp (-t * (1 - p))
      = Real.exp (t * p) * ((1 - p) + p * Real.exp (-t)) := by
          rw [hexp_split]
          ring
    _ ≤ Real.exp (t * p) * Real.exp (p * (-t + t ^ 2 / 2)) := h3
    _ = Real.exp (p * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- Multiplicative lower-tail Chernoff bound for `selectedBelowCount q₀` under
`unconstrainedErGeneratorMeasure p`: for all `q₀ : ℕ`, `p ∈ [0, 1]`, and `0 ≤ lam`,
`Pr[selectedBelowCount q₀ A ≤ (q₀ - 1) * p - lam] ≤ Real.exp (- lam ^ 2 / (2 * ((q₀ - 1) * p)))`. -/
theorem measureReal_selectedBelowCount_le_sub_le {q₀ : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hlam : 0 ≤ lam) :
    (unconstrainedErGeneratorMeasure p).real
        {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p - lam} ≤
      Real.exp (- lam ^ 2 / (2 * (((q₀ - 1 : ℕ) : ℝ) * p))) := by
  classical
  let μ := unconstrainedErGeneratorMeasure p
  let m : ℕ := q₀ - 1
  rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg m) hp.1) with hmp0 | hmp_pos
  · have hRHS : Real.exp (- lam ^ 2 / (2 * ((m : ℝ) * p))) = 1 := by
      rw [← hmp0, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ.trans hRHS.symm)
  · let t : ℝ := lam / ((m : ℝ) * p)
    have ht : 0 ≤ t := div_nonneg hlam hmp_pos.le
    let X : ℕ → Set ℕ → ℝ := fun k A ↦
      ({B : Set ℕ | k ∈ B} : Set (Set ℕ)).indicator (1 : Set ℕ → ℝ) A
    have hmem_meas : ∀ k : ℕ, MeasurableSet ({B : Set ℕ | k ∈ B} : Set (Set ℕ)) := fun k ↦
      measurableSet_setOfPred.mpr (measurable_set_mem k)
    have hX_meas : ∀ k, Measurable (X k) := fun k ↦
      measurable_const.indicator (hmem_meas k)
    have hX_indep : ProbabilityTheory.iIndepFun X μ :=
      iIndepFun_indicator_unconstrainedErGeneratorMeasure p
    let S : Finset ℕ := Finset.Icc 1 m
    have hS_card : S.card = m := by simp [S]
    have hG_eq : (fun A : Set ℕ ↦ (selectedBelowCount q₀ A : ℝ)) = ∑ k ∈ S, X k := by
      ext A
      simp only [Finset.sum_apply, X, S]
      rw [selectedBelowCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp
    let Y : ℕ → Set ℕ → ℝ := fun k A ↦ X k A - p
    have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (hX_meas k).sub measurable_const
    have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
      hX_indep.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub measurable_const)
    have hmgf_Y : ∀ k ∈ S, ProbabilityTheory.mgf (Y k) μ (-t) ≤ Real.exp (p * t ^ 2 / 2) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ProbabilityTheory.mgf]
      have hset : MeasurableSet ({A : Set ℕ | k ∈ A} : Set (Set ℕ)) := hmem_meas k
      have hcompl : {A : Set ℕ | k ∉ A} = ({A : Set ℕ | k ∈ A})ᶜ := rfl
      have hsplit : ∫ A : Set ℕ, Real.exp (-t * Y k A) ∂μ =
          (∫ A in {A : Set ℕ | k ∈ A}, Real.exp (-t * Y k A) ∂μ) +
          (∫ A in ({A : Set ℕ | k ∈ A})ᶜ, Real.exp (-t * Y k A) ∂μ) := by
        refine (integral_add_compl hset ?_).symm
        refine Integrable.of_bound (by fun_prop) (Real.exp t) ?_
        filter_upwards with A
        have hY_abs : |Y k A| ≤ 1 := by
          dsimp [Y, X]
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        nlinarith [abs_le.mp hY_abs, ht]
      have hae1 : (fun A : Set ℕ ↦ Real.exp (-t * Y k A)) =ᵐ[μ.restrict {A | k ∈ A}]
          fun _ ↦ Real.exp (-t * (1 - p)) := by
        filter_upwards [ae_restrict_mem hset] with A hA
        have hmemA : A ∈ ({B : Set ℕ | k ∈ B} : Set (Set ℕ)) := hA
        dsimp [Y, X]
        rw [Set.indicator_of_mem hmemA, Pi.one_apply]
      have hae0 : (fun A : Set ℕ ↦ Real.exp (-t * Y k A)) =ᵐ[μ.restrict ({A | k ∈ A})ᶜ]
          fun _ ↦ Real.exp (t * p) := by
        filter_upwards [ae_restrict_mem hset.compl] with A hA
        have hnot : A ∉ ({B : Set ℕ | k ∈ B} : Set (Set ℕ)) := hA
        dsimp [Y, X]
        rw [Set.indicator_of_notMem hnot, zero_sub]
        ring_nf
      rw [hsplit, integral_congr_ae hae1, integral_congr_ae hae0, setIntegral_const,
        setIntegral_const, smul_eq_mul, smul_eq_mul,
        unconstrainedErGeneratorMeasure_real_mem hk1 hp, ← hcompl,
        unconstrainedErGeneratorMeasure_real_notMem hk1 hp]
      linarith [bernoulli_lower_tail_mgf_le hp.1 ht]
    have hsumY_eq : (∑ k ∈ S, Y k) = fun A : Set ℕ ↦
        (selectedBelowCount q₀ A : ℝ) - (m : ℝ) * p := by
      ext A
      simp only [Finset.sum_apply, Y, Finset.sum_sub_distrib, Finset.sum_const, hS_card,
        nsmul_eq_mul]
      rw [← Finset.sum_apply (a := A) (s := S) (g := X), ← hG_eq]
    have hset_eq : {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ (m : ℝ) * p - lam} =
        {A : Set ℕ | (∑ k ∈ S, Y k) A ≤ -lam} := by
      ext A
      rw [hsumY_eq]
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    have hint_exp : Integrable (fun A : Set ℕ ↦ Real.exp (-t * (∑ k ∈ S, Y k) A)) μ := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (t * (m : ℝ))) ?_
      filter_upwards with A
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hG0 : 0 ≤ (selectedBelowCount q₀ A : ℝ) := Nat.cast_nonneg _
      have hmp_le : (m : ℝ) * p ≤ (m : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg m) hp.2
      rw [hsumY_eq]
      nlinarith [ht, hG0, hmp_le]
    have hcher := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := μ)
      (X := ∑ k ∈ S, Y k) (t := -t) (-lam) (neg_nonpos.mpr ht) hint_exp
    rw [hset_eq]
    refine hcher.trans ?_
    rw [hY_indep.mgf_sum hY_meas S]
    have hprod_le : ∏ k ∈ S, ProbabilityTheory.mgf (Y k) μ (-t) ≤
        ∏ _k ∈ S, Real.exp (p * t ^ 2 / 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ ProbabilityTheory.mgf_nonneg) fun k hk ↦ hmgf_Y k hk
    have hprod_eq : ∏ _k ∈ S, Real.exp (p * t ^ 2 / 2) =
        Real.exp ((m : ℝ) * (p * t ^ 2 / 2)) := by
      rw [Finset.prod_const, hS_card, ← Real.exp_nat_mul]
    calc Real.exp (-(-t) * (-lam)) * ∏ k ∈ S, ProbabilityTheory.mgf (Y k) μ (-t)
        ≤ Real.exp (-(-t) * (-lam)) * ∏ _k ∈ S, Real.exp (p * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-(-t) * (-lam) + (m : ℝ) * (p * t ^ 2 / 2)) := by
            rw [hprod_eq, ← Real.exp_add]
      _ = Real.exp (- lam ^ 2 / (2 * ((m : ℝ) * p))) := by
            congr 1
            dsimp [t]
            field_simp [hmp_pos.ne']
            ring

/-- Conditional lower-tail Chernoff bound on each fiber `{A | largestSelectedPrime p A = q₀}`
for `p ∈ (0, 1)` and `q₀ ∈ primeWindow p`:
`Pr[selectedBelowCount q₀ A ≤ (q₀ - 1) * p / 2 | q = q₀] ≤ Real.exp (- ((q₀ - 1 : ℕ) * p) / 8)`. -/
theorem measureReal_cond_selectedBelowCount_le_half_mean {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q₀ : ℕ}
    (hq₀ : q₀ ∈ primeWindow p) :
    (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
        {A : Set ℕ | largestSelectedPrime p A = q₀}).real
        {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2} ≤
      Real.exp (- (((q₀ - 1 : ℕ) : ℝ) * p) / 8) := by
  let μq₀ := ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p)
    {A : Set ℕ | largestSelectedPrime p A = q₀}
  have : IsProbabilityMeasure μq₀ := isProbabilityMeasure_cond_largestSelectedPrime_eq hp hq₀
  have hmeas_sel := measurable_selectedBelowFinset q₀
  let E : Set (Finset ℕ) := {T : Finset ℕ | (T.card : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2}
  have hpre : {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2} =
      selectedBelowFinset q₀ ⁻¹' E := by
    ext A
    simp [E, card_selectedBelowFinset]
  have hcond_eq : μq₀.real (selectedBelowFinset q₀ ⁻¹' E) =
      (unconstrainedErGeneratorMeasure p).real (selectedBelowFinset q₀ ⁻¹' E) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply hmeas_sel (.of_discrete),
      ← Measure.map_apply hmeas_sel (.of_discrete),
      map_selectedBelowFinset_cond_eq hp hq₀]
  rw [hpre, hcond_eq, ← hpre]
  have hq₀_ge2 : 2 ≤ q₀ := (mem_primeWindow_iff.mp hq₀).1.two_le
  have hmp_pos : 0 < ((q₀ - 1 : ℕ) : ℝ) * p := by
    have h1 : (0 : ℝ) < (q₀ - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q₀ - 1)
    exact mul_pos h1 hp.1
  have hlam : 0 ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2 := by positivity
  have hEq : {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2} =
      {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤
        ((q₀ - 1 : ℕ) : ℝ) * p - ((q₀ - 1 : ℕ) : ℝ) * p / 2} := by
    ext A
    simp only [Set.mem_ofPred_eq]
    ring_nf
  rw [hEq]
  refine (measureReal_selectedBelowCount_le_sub_le ⟨hp.1.le, hp.2.le⟩ hlam).trans_eq ?_
  congr 1
  field_simp [hmp_pos.ne']
  ring

/-- Eventually as `p → 0⁺`, for every `q₀ ∈ primeWindow p`,
`2 * ⌈(6 : ℝ) * Real.logb 2 q₀⌉₊ ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2`. -/
theorem eventually_two_mul_ceil_le_half_mean :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q₀ ∈ primeWindow p,
      (2 * ⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2 := by
  have hL_atTop := tendsto_log_one_div_atTop
  let C : ℝ := 72 / Real.log 2 + 24
  have hIoo : Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-1)), isOpen_Iio, Real.exp_pos (-1),
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo, hL_atTop.eventually_ge_atTop (2 * C)] with p ⟨hp0, hp_exp⟩ hL_ge q₀ hq₀
  let L : ℝ := Real.log (1 / p)
  have hexp1 : Real.exp 1 ≤ 1 / p := by
    rw [Real.exp_neg] at hp_exp
    exact (le_div_iff₀ hp0).mpr ((mul_le_mul_of_nonneg_left hp_exp.le (Real.exp_pos 1).le).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos 1).ne'))
  have hL_ge1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hq_win := mem_primeWindow_iff.mp hq₀
  have hq_ge2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq_win.1.two_le
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_log (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  have hlog6_le : Real.log 6 ≤ 3 * L := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  have hlog_L2 : Real.log (L ^ 2) ≤ 2 * L := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h6f : 6 * aperyScale p = 6 * (1 / p) * L ^ 2 := by rw [aperyScale_def]; dsimp [L]; ring
  have hlog_6f : Real.log (6 * aperyScale p) ≤ 6 * L := by
    rw [h6f, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlogb_q : Real.logb 2 (q₀ : ℝ) ≤ (6 / Real.log 2) * L := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq_pos hq_win.2.2
    rw [Real.logb, div_eq_mul_inv] at hle
    exact hle.trans (by
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hlog_6f (inv_nonneg.mpr hlog2_pos.le))
  have hceil_lt : (⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ : ℝ) < (6 : ℝ) * Real.logb 2 (q₀ : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith)))
  have hLHS : (2 * ⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ : ℝ) ≤ C * L := by
    have h1 : (2 * ⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ : ℝ) ≤
        12 * Real.logb 2 (q₀ : ℝ) + 2 := by
      linarith
    have h12 : 12 * Real.logb 2 (q₀ : ℝ) ≤ (72 / Real.log 2) * L := by
      calc 12 * Real.logb 2 (q₀ : ℝ)
          ≤ 12 * ((6 / Real.log 2) * L) := mul_le_mul_of_nonneg_left hlogb_q (by norm_num)
        _ = (72 / Real.log 2) * L := by ring
    have h2 : 12 * Real.logb 2 (q₀ : ℝ) + 2 ≤ (72 / Real.log 2) * L + 2 * L := by
      linarith [hL_ge1, h12]
    dsimp [C]
    linarith
  have hq1_cast : ((q₀ - 1 : ℕ) : ℝ) = (q₀ : ℝ) - 1 := by
    have h1 : 1 ≤ q₀ := hq_win.1.one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hRHS : C * L ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2 := by
    have hL2_ge : 2 * C * L ≤ L ^ 2 := by
      nlinarith [hL_ge, hL_pos]
    have hpq : L ^ 2 ≤ ((q₀ - 1 : ℕ) : ℝ) * p := by
      calc L ^ 2 = p * aperyScale p := (mul_aperyScale hp0.ne').symm
        _ ≤ p * ((q₀ - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by
            rw [hq1_cast]
            linarith [hq_win.2.1]) hp0.le
        _ = ((q₀ - 1 : ℕ) : ℝ) * p := mul_comm _ _
    linarith
  exact hLHS.trans hRHS

/-- Eventually as `p → 0⁺`, for every `q₀ ∈ primeWindow p`,
`Real.exp (- (((q₀ - 1 : ℕ) : ℝ) * p) / 8) ≤ p ^ ((1 / 8 : ℝ) * Real.log (1 / p))`. -/
private lemma eventually_exp_neg_quarter_mean_le_rpow :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q₀ ∈ primeWindow p,
      Real.exp (- (((q₀ - 1 : ℕ) : ℝ) * p) / 8) ≤ p ^ ((1 / 8 : ℝ) * Real.log (1 / p)) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo] with p ⟨hp0, _⟩ q₀ hq₀
  have hq_win := mem_primeWindow_iff.mp hq₀
  have hq1_cast : ((q₀ - 1 : ℕ) : ℝ) = (q₀ : ℝ) - 1 := by
    rw [Nat.cast_sub hq_win.1.one_lt.le, Nat.cast_one]
  have hmp_ge : (Real.log (1 / p)) ^ 2 ≤ ((q₀ - 1 : ℕ) : ℝ) * p := by
    calc (Real.log (1 / p)) ^ 2 = p * aperyScale p := (mul_aperyScale hp0.ne').symm
      _ ≤ p * ((q₀ - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by
          rw [hq1_cast]
          linarith [hq_win.2.1]) hp0.le
      _ = ((q₀ - 1 : ℕ) : ℝ) * p := mul_comm _ _
  have hrpow : p ^ ((1 / 8 : ℝ) * Real.log (1 / p)) =
      Real.exp (- (Real.log (1 / p)) ^ 2 / 8) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    have hlogp : Real.log p = -Real.log (1 / p) := by simp
    rw [hlogp]
    ring
  rw [hrpow, Real.exp_le_exp]
  linarith

/-- Eventually as `p → 0⁺`,
`(ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real (eventD2Ceil p)ᶜ ≤
p ^ ((1 / 8 : ℝ) * Real.log (1 / p))`. -/
theorem eventually_measureReal_cond_compl_eventD2Ceil_le :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2Ceil p)ᶜ ≤ p ^ ((1 / 8 : ℝ) * Real.log (1 / p)) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo, eventually_primeWindow_nonempty, eventually_two_mul_ceil_le_half_mean,
    eventually_exp_neg_quarter_mean_le_rpow] with p hp hne hceil_le hexp_le
  let μ := unconstrainedErGeneratorMeasure p
  have hpart : eventD1 p = ⋃ q₀ ∈ primeWindow p, {A : Set ℕ | largestSelectedPrime p A = q₀} := by
    ext A
    simp only [mem_eventD1_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hA ↦ ⟨largestSelectedPrime p A, largestSelectedPrime_mem_primeWindow hA, rfl⟩,
      fun ⟨q₀, hq₀, hEq⟩ ↦ ⟨q₀, hq₀, ((largestSelectedPrime_eq_iff hq₀).mp hEq).1⟩⟩
  have hdisj : Set.PairwiseDisjoint (primeWindow p : Set ℕ)
      fun q₀ ↦ {A : Set ℕ | largestSelectedPrime p A = q₀} :=
    fun _ _ _ _ hne' ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne' (h1.symm.trans h2)
  have hmeas_fib : ∀ q₀ ∈ primeWindow p,
      MeasurableSet {A : Set ℕ | largestSelectedPrime p A = q₀} := fun q₀ _ ↦
    (measurable_largestSelectedPrime p) (MeasurableSet.singleton q₀)
  have hD1_sum : μ.real (eventD1 p) =
      ∑ q₀ ∈ primeWindow p, μ.real {A : Set ℕ | largestSelectedPrime p A = q₀} := by
    rw [hpart]
    exact measureReal_biUnion_finset hdisj hmeas_fib
  have hinter_eq : eventD1 p ∩ (eventD2Ceil p)ᶜ =
      ⋃ q₀ ∈ primeWindow p,
        ({A : Set ℕ | largestSelectedPrime p A = q₀} ∩ (eventD2Ceil p)ᶜ) := by
    rw [hpart, Set.iUnion₂_inter]
  have hinter_disj : Set.PairwiseDisjoint (primeWindow p : Set ℕ)
      (fun q₀ ↦ {A : Set ℕ | largestSelectedPrime p A = q₀} ∩ (eventD2Ceil p)ᶜ) :=
    hdisj.mono fun _ ↦ Set.inter_subset_left
  have hmeas_inter : ∀ q₀ ∈ primeWindow p,
      MeasurableSet ({A : Set ℕ | largestSelectedPrime p A = q₀} ∩ (eventD2Ceil p)ᶜ) :=
    fun q₀ hq₀ ↦ (hmeas_fib q₀ hq₀).inter (measurableSet_eventD2Ceil p).compl
  have hinter_sum : μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) =
      ∑ q₀ ∈ primeWindow p,
        μ.real ({A : Set ℕ | largestSelectedPrime p A = q₀} ∩ (eventD2Ceil p)ᶜ) := by
    rw [hinter_eq]
    exact measureReal_biUnion_finset hinter_disj hmeas_inter
  have hfib_le : ∀ q₀ ∈ primeWindow p,
      μ.real ({A : Set ℕ | largestSelectedPrime p A = q₀} ∩ (eventD2Ceil p)ᶜ) ≤
        p ^ ((1 / 8 : ℝ) * Real.log (1 / p)) *
          μ.real {A : Set ℕ | largestSelectedPrime p A = q₀} := by
    intro q₀ hq₀
    let S₀ : Set (Set ℕ) := {A : Set ℕ | largestSelectedPrime p A = q₀}
    have hS₀_meas : MeasurableSet S₀ := hmeas_fib q₀ hq₀
    have hcond_eq : (μ[|S₀]).real (eventD2Ceil p)ᶜ =
        μ.real (S₀ ∩ (eventD2Ceil p)ᶜ) / μ.real S₀ := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hS₀_meas, ENNReal.toReal_mul,
        ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
    have hsub : S₀ ∩ (eventD2Ceil p)ᶜ ⊆
        {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2} := by
      intro A ⟨hAq₀, hA2⟩
      simp only [Set.mem_compl_iff, mem_eventD2Ceil_iff] at hA2
      have hA1 : A ∈ eventD1 p := ⟨q₀, hq₀, ((largestSelectedPrime_eq_iff hq₀).mp hAq₀).1⟩
      have hlt : selectedBelowCount q₀ A < 2 * ⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ := by
        by_contra! hge
        exact hA2 ⟨hA1, by simpa only [Set.mem_ofPred_eq.mp hAq₀] using hge⟩
      have hlt_real : (selectedBelowCount q₀ A : ℝ) <
          (2 * ⌈(6 : ℝ) * Real.logb 2 (q₀ : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast hlt
      exact le_trans hlt_real.le (hceil_le q₀ hq₀)
    have hmono : (μ[|S₀]).real (eventD2Ceil p)ᶜ ≤
        (μ[|S₀]).real
          {A : Set ℕ | (selectedBelowCount q₀ A : ℝ) ≤ ((q₀ - 1 : ℕ) : ℝ) * p / 2} := by
      have hm : (μ[|S₀]).real (eventD2Ceil p)ᶜ = (μ[|S₀]).real (S₀ ∩ (eventD2Ceil p)ᶜ) := by
        rw [measureReal_def, measureReal_def]
        exact congrArg ENNReal.toReal (ProbabilityTheory.cond_inter_self hS₀_meas _ _).symm
      rw [hm]
      exact measureReal_mono hsub
    have hcher : (μ[|S₀]).real (eventD2Ceil p)ᶜ ≤ p ^ ((1 / 8 : ℝ) * Real.log (1 / p)) :=
      hmono.trans ((measureReal_cond_selectedBelowCount_le_half_mean hp hq₀).trans
        (hexp_le q₀ hq₀))
    have hS₀_pos := measureReal_largestSelectedPrime_eq_pos hp hq₀
    rw [hcond_eq, div_le_iff₀ hS₀_pos] at hcher
    exact hcher
  have hD1_pos := measureReal_eventD1_pos hp hne
  have hcond_D1 : (μ[|eventD1 p]).real (eventD2Ceil p)ᶜ =
      μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) / μ.real (eventD1 p) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_eventD1 p), ENNReal.toReal_mul,
      ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
  rw [hcond_D1, div_le_iff₀ hD1_pos, hinter_sum, hD1_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hfib_le

/-- Ceiling-form lower-tail rate:
`Pr[¬ D₂ᶜᵉⁱˡ | D₁] = O(p ^ ((1 / 8) * Real.log (1 / p)))` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2Ceil_isBigO :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2Ceil p)ᶜ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ ((1 / 8 : ℝ) * Real.log (1 / p))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, eventually_measureReal_cond_compl_eventD2Ceil_le]
    with p hp hle
  have hp_pos : (0 : ℝ) < p := hp
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
  exact hle

/-- Conditional failure rate for `eventD2`:
`Pr[¬ D₂ | D₁] = O(p ^ ((1 / 8) * Real.log (1 / p)))` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2_isBigO :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2 p)ᶜ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ ((1 / 8 : ℝ) * Real.log (1 / p))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, eventually_measureReal_cond_compl_eventD2Ceil_le]
    with p hp hle
  have hp_pos : (0 : ℝ) < p := hp
  have hmono : (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
      (eventD2 p)ᶜ ≤
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2Ceil p)ᶜ :=
    measureReal_mono (Set.compl_subset_compl.mpr (eventD2Ceil_subset_eventD2 p))
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
  exact hmono.trans hle

/-- Super-polynomial conditional decay for `eventD2Ceil`: for every real `m : ℝ`,
`Pr[¬ D₂ᶜᵉⁱˡ | D₁] = o(p ^ m)` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2Ceil_isLittleO_rpow (m : ℝ) :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2Ceil p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ m) := by
  have hrpow_o : (fun p : ℝ ↦ p ^ ((1 / 8 : ℝ) * Real.log (1 / p)))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ m) := by
    have hexp_o : (fun x : ℝ ↦ Real.exp (- (1 / 8 : ℝ) * x ^ 2))
        =o[atTop] (fun x : ℝ ↦ Real.exp (-m * x)) := by
      refine isLittleO_of_tendsto (fun x hx ↦ absurd hx (Real.exp_ne_zero _)) ?_
      have harg : Tendsto (fun x : ℝ ↦ - (1 / 8 : ℝ) * x ^ 2 - (-m * x)) atTop atBot := by
        have hfact : (fun x : ℝ ↦ - (1 / 8 : ℝ) * x ^ 2 - (-m * x)) =
            fun x : ℝ ↦ x * (m + (- (1 / 8 : ℝ)) * x) := by ext x; ring
        rw [hfact]
        refine Tendsto.atTop_mul_atBot₀ tendsto_id ?_
        exact Filter.tendsto_atBot_add_const_left _ m
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (- (1 / 8 : ℝ)) < 0))
      have hexp := Real.tendsto_exp_atBot.comp harg
      simpa only [Function.comp_def, ← Real.exp_sub] using hexp
    have hcomp := hexp_o.comp_tendsto tendsto_log_one_div_atTop
    refine hcomp.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_pos : (0 : ℝ) < p := hp
      simp only [Function.comp_apply, Real.rpow_def_of_pos hp_pos]
      have hlogp : Real.log p = -Real.log (1 / p) := by simp
      rw [hlogp]
      congr 1
      ring
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_pos : (0 : ℝ) < p := hp
      simp only [Function.comp_apply, Real.rpow_def_of_pos hp_pos]
      have hlogp : Real.log p = -Real.log (1 / p) := by simp
      rw [hlogp]
      congr 1
      ring
  exact measureReal_cond_compl_eventD2Ceil_isBigO.trans_isLittleO hrpow_o

/-- Natural-exponent conditional decay for `eventD2Ceil`: for every `k : ℕ`,
`Pr[¬ D₂ᶜᵉⁱˡ | D₁] = o(p ^ k)` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2Ceil_isLittleO_pow (k : ℕ) :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2Ceil p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ k) := by
  simpa only [Real.rpow_natCast] using measureReal_cond_compl_eventD2Ceil_isLittleO_rpow (k : ℝ)

/-- Super-polynomial conditional decay for `eventD2`: for every real `m : ℝ`,
`Pr[¬ D₂ | D₁] = o(p ^ m)` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2_isLittleO_rpow (m : ℝ) :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ m) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
    (measureReal_cond_compl_eventD2Ceil_isLittleO_rpow m)
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.compl_subset_compl.mpr (eventD2Ceil_subset_eventD2 p))

/-- Natural-exponent conditional decay for `eventD2`: for every `k : ℕ`,
`Pr[¬ D₂ | D₁] = o(p ^ k)` as `p → 0⁺`. -/
theorem measureReal_cond_compl_eventD2_isLittleO_pow (k : ℕ) :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond (unconstrainedErGeneratorMeasure p) (eventD1 p)).real
        (eventD2 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ k) := by
  simpa only [Real.rpow_natCast] using measureReal_cond_compl_eventD2_isLittleO_rpow (k : ℝ)

/-! ### 4. Coupled Floor Event `eventD3Floor` and Bridge to `eventAperyBounded` -/

/-- Floor-rounded coupled Apéry event `D₃`: `A ∈ eventD2 p`, `B` is a uniformly sampled
`⌊12 * log₂ q⌋₊`-element subset of `selectedBelowFinset q A`, and the Apéry set of `⟨B ∪ {q}⟩`
with respect to `q` has maximum at most `6 * q * log₂ q`. -/
@[expose] noncomputable def eventD3Floor (p : ℝ) : Set (Set ℕ × Finset ℕ) :=
  {ω : Set ℕ × Finset ℕ | ω.1 ∈ eventD2 p ∧
    ω.2 ∈ Finset.powersetCard ⌊(12 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)⌋₊
      (selectedBelowFinset (largestSelectedPrime p ω.1) ω.1) ∧
    ((sSup ((AddSubmonoid.closure
        (insert (largestSelectedPrime p ω.1) (ω.2 : Set ℕ))).aperySet
        (largestSelectedPrime p ω.1)) : ℕ) : ℝ) ≤
      (6 : ℝ) * (largestSelectedPrime p ω.1 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)}

/-- Definitional unfolding of `eventD3Floor`. -/
theorem eventD3Floor_def (p : ℝ) :
    eventD3Floor p =
      {ω : Set ℕ × Finset ℕ | ω.1 ∈ eventD2 p ∧
        ω.2 ∈ Finset.powersetCard ⌊(12 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)⌋₊
          (selectedBelowFinset (largestSelectedPrime p ω.1) ω.1) ∧
        ((sSup ((AddSubmonoid.closure
            (insert (largestSelectedPrime p ω.1) (ω.2 : Set ℕ))).aperySet
            (largestSelectedPrime p ω.1)) : ℕ) : ℝ) ≤
          (6 : ℝ) * (largestSelectedPrime p ω.1 : ℝ) *
            Real.logb 2 (largestSelectedPrime p ω.1)} := by rfl

/-- Membership characterization for `eventD3Floor p`. -/
@[simp, grind =] theorem mem_eventD3Floor_iff {p : ℝ} {ω : Set ℕ × Finset ℕ} :
    ω ∈ eventD3Floor p ↔ ω.1 ∈ eventD2 p ∧
      ω.2 ∈ Finset.powersetCard ⌊(12 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)⌋₊
        (selectedBelowFinset (largestSelectedPrime p ω.1) ω.1) ∧
      ((sSup ((AddSubmonoid.closure
          (insert (largestSelectedPrime p ω.1) (ω.2 : Set ℕ))).aperySet
          (largestSelectedPrime p ω.1)) : ℕ) : ℝ) ≤
        (6 : ℝ) * (largestSelectedPrime p ω.1 : ℝ) *
          Real.logb 2 (largestSelectedPrime p ω.1) := by rfl

/-- Measurability of `eventD3Floor p` on `Set ℕ × Finset ℕ`. -/
theorem measurableSet_eventD3Floor (p : ℝ) : MeasurableSet (eventD3Floor p) := by
  let φ : Set ℕ × Finset ℕ → ℕ × Finset ℕ × Finset ℕ := fun ω ↦
    (largestSelectedPrime p ω.1, selectedBelowFinset (largestSelectedPrime p ω.1) ω.1, ω.2)
  have hφ : Measurable φ :=
    ((measurable_largestSelectedPrime p).comp measurable_fst).prodMk
      (((measurable_selectedBelowLargestPrimeFinset p).comp measurable_fst).prodMk measurable_snd)
  let P : ℕ × Finset ℕ × Finset ℕ → Prop := fun t ↦
    t.2.2 ∈ Finset.powersetCard ⌊(12 : ℝ) * Real.logb 2 t.1⌋₊ t.2.1 ∧
      ((sSup ((AddSubmonoid.closure (insert t.1 (t.2.2 : Set ℕ))).aperySet t.1) : ℕ) : ℝ) ≤
        (6 : ℝ) * (t.1 : ℝ) * Real.logb 2 t.1
  have hEq : eventD3Floor p = (Prod.fst ⁻¹' eventD2 p) ∩ (φ ⁻¹' {t | P t}) := by
    ext ⟨A, B⟩
    simp [eventD3Floor, φ, P, and_assoc]
  rw [hEq]
  exact ((measurableSet_eventD2 p).preimage measurable_fst).inter
    ((Set.to_countable _).measurableSet.preimage hφ)

/-- Whenever `(A, B) ∈ eventD3Floor p`, `AddSubmonoid.closure A` is a numerical semigroup and
`A ∈ eventAperyBounded p`. -/
theorem fst_mem_eventAperyBounded_of_mem_eventD3Floor {p : ℝ} {ω : Set ℕ × Finset ℕ}
    (hω : ω ∈ eventD3Floor p) :
    (AddSubmonoid.closure ω.1).IsNumericalSemigroup ∧ ω.1 ∈ eventAperyBounded p := by
  rcases ω with ⟨A, B⟩
  obtain ⟨hA2, hB_pow, hB_apery⟩ := hω
  dsimp only at *
  have hA1 : A ∈ eventD1 p := (mem_eventD2_iff.mp hA2).1
  let q := largestSelectedPrime p A
  have hq_prime : q.Prime := largestSelectedPrime_prime hA1
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
  have hlog : 1 ≤ Real.logb 2 (q : ℝ) :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq_ge2)
  have h12 : (1 : ℝ) ≤ (12 : ℝ) * Real.logb 2 (q : ℝ) := by linarith
  have hfloor_pos : 1 ≤ ⌊(12 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h12)
  rw [Finset.mem_powersetCard] at hB_pow
  have hcard_pos : 0 < B.card := by
    rw [hB_pow.2]
    exact hfloor_pos
  obtain ⟨b, hbB⟩ := Finset.card_pos.mp hcard_pos
  have hb_sel := mem_selectedBelowFinset_iff.mp (hB_pow.1 hbB)
  have hcop : Nat.Coprime q b := hq_prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hb_sel.2.1 (by omega))
  have hS_pair : (AddSubmonoid.closure ({q, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff q b).mpr hcop
  let S' := AddSubmonoid.closure (insert q (B : Set ℕ))
  have hpair_le : AddSubmonoid.closure ({q, b} : Set ℕ) ≤ S' :=
    AddSubmonoid.closure_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hbB))
  have hS' : S'.IsNumericalSemigroup := isNumericalSemigroup_of_le hpair_le hS_pair
  have hle_S : S' ≤ AddSubmonoid.closure A := AddSubmonoid.closure_le.mpr fun x hx ↦ by
    rcases hx with rfl | hxB
    · exact AddSubmonoid.subset_closure (largestSelectedPrime_mem hA1)
    · exact AddSubmonoid.subset_closure (mem_selectedBelowFinset_iff.mp (hB_pow.1 hxB)).1
  have hanti := sSup_aperySet_anti hle_S hS'
    (AddSubmonoid.subset_closure (Set.mem_insert q _)) hq_prime.pos
  exact ⟨isNumericalSemigroup_of_le hle_S hS',
    mem_eventAperyBounded_iff.mpr ⟨hA1, (Nat.cast_le.mpr hanti).trans hB_apery⟩⟩

end Papers.arxiv_2411_13767
