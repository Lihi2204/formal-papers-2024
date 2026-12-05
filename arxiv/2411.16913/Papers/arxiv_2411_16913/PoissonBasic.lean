module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2411_16913.GeneralEntropies

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Poisson Distribution, Entropy Series Representations, and Mode Estimates

This module develops `poissonProb`, its bridges to `ProbabilityTheory.poissonMeasure` and
`PMF ℕ`, summability of power and power-logarithmic Poisson series for `α > 0`, the Poisson
mode, `poissonPsi`, and six discrete entropies, their explicit series formulas and `ψ`
identities, and the exact formula and Stirling--Robbins upper bounds for the Poisson mode in
`arXiv:2411.16913v1`. All results are proved under standard Lean axioms.

## Main declarations
- `poissonProb`, `poissonProb_coe_nnreal`, `poissonProb_eq_poissonMeasure_real`,
  `isNonDegenDiscrete_poissonProb`, `toMeasure_toPMF_poissonProb`, `sum_poissonProb_mul`.
- `summable_rpow_div_factorial_rpow`, `summable_nat_mul_rpow_div_factorial_rpow`,
  `summable_log_factorial_mul_rpow_div_factorial_rpow`, `summable_poissonProb_rpow`,
  `summable_poissonProb_rpow_mul_log`, `summable_poissonProb_mul_log`.
- `poissonMode`, `poissonPsi`, `poissonShannonEntropy`, `poissonRenyiEntropy`,
  `poissonGenRenyiOne`, `poissonGenRenyiTwo`, `poissonTsallisEntropy`,
  `poissonSharmaMittalEntropy`, and unconditional mode/positivity bounds.
- `poissonPsi_eq_exp_mul_tsum`, `poissonShannonEntropy_eq`, `poissonRenyiEntropy_eq_series`,
  `poissonGenRenyiOne_eq_series`, `poissonGenRenyiTwo_eq_series`,
  `poissonTsallisEntropy_eq_series`, `poissonSharmaMittalEntropy_eq_series`.
- `poissonMode_eq`, `poissonMode_eq_floor_formula`, `poissonMode_lt_inv_sqrt_floor_mul_exp`,
  `poissonMode_lt_inv_sqrt_floor`, `tendsto_poissonMode_atTop`, `poissonMode_lt_enhanced`.

## Source correspondence
In `entropies.tex`:
- `\label{sec:computation}`: `poissonProb` and the six `poisson*Entropy` definitions.
- `\label{prop:entropies-poisson}` (`\label{eq:exprSH}`, `(i)`--`(vi)`):
  `poissonShannonEntropy_eq`, `poissonShannonEntropy_eq_tsum_from_one`,
  `poissonShannonEntropy_eq_tsum_from_zero`, `poissonRenyiEntropy_eq_series`,
  `poissonGenRenyiOne_eq_series`, `poissonGenRenyiOne_eq_series_from_zero`,
  `poissonGenRenyiTwo_eq_series`, `poissonTsallisEntropy_eq_series`,
  `poissonSharmaMittalEntropy_eq_series`.
- `\label{psifunction}`, `\label{eq:entR-psi}`--`\label{eq:entSM-psi}`:
  `poissonPsi_eq_exp_mul_tsum`, `poissonRenyiEntropy_eq_log_poissonPsi`,
  `poissonTsallisEntropy_eq_poissonPsi`, `poissonGenRenyiTwo_eq_log_poissonPsi`,
  `poissonSharmaMittalEntropy_eq_poissonPsi`.
- `\label{l:max-poisson}`: `poissonMode_eq`,
  `poissonMode_eq_floor_formula`, `poissonMode_lt_inv_sqrt_floor_mul_exp`,
  `poissonMode_lt_inv_sqrt_floor`, `tendsto_poissonMode_atTop`, `poissonMode_lt_enhanced`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal
open Filter MeasureTheory

namespace Papers.arxiv_2411_16913

/-! ### 1. Poisson distribution and `poissonMeasure` / `PMF ℕ` bridges -/

/-- Poisson probability mass `p_i(λ) = exp(-λ) * λ^i / i!` at `i : ℕ`. -/
def poissonProb (lam : ℝ) (i : ℕ) : ℝ := Real.exp (-lam) * lam ^ i / (i.factorial : ℝ)
lemma poissonProb_def (lam : ℝ) (i : ℕ) :
    poissonProb lam i = Real.exp (-lam) * lam ^ i / (i.factorial : ℝ) := by rfl
@[simp] lemma poissonProb_zero (lam : ℝ) : poissonProb lam 0 = Real.exp (-lam) := by
  simp [poissonProb_def]
/-- Agreement of `poissonProb r` for `r : NNReal` with `ProbabilityTheory.poissonMeasure r`. -/
theorem poissonProb_coe_nnreal (r : NNReal) (i : ℕ) :
    poissonProb r i = (ProbabilityTheory.poissonMeasure r).real {i} := by
  rw [poissonProb_def, ProbabilityTheory.poissonMeasure_real_singleton]
/-- Agreement of `poissonProb lam` (`0 ≤ lam`) with `ProbabilityTheory.poissonMeasure`. -/
theorem poissonProb_eq_poissonMeasure_real {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    poissonProb lam i = (ProbabilityTheory.poissonMeasure ⟨lam, hlam⟩).real {i} :=
  poissonProb_coe_nnreal ⟨lam, hlam⟩ i
/-- Strict positivity of `poissonProb lam i` for `0 < lam`. -/
lemma poissonProb_pos {lam : ℝ} (hlam : 0 < lam) (i : ℕ) : 0 < poissonProb lam i := by
  rw [poissonProb_def]; positivity
/-- Nonnegativity of `poissonProb lam i` for `0 ≤ lam`. -/
lemma poissonProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : 0 ≤ poissonProb lam i := by
  rw [poissonProb_def]; positivity
/-- The Poisson probabilities `poissonProb lam` sum to `1` for every `lam : ℝ`. -/
theorem hasSum_poissonProb (lam : ℝ) : HasSum (poissonProb lam) 1 := by
  have hexp : HasSum (fun i : ℕ ↦ lam ^ i / (i.factorial : ℝ)) (Real.exp lam) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp lam
  have hmul := hexp.mul_left (Real.exp (-lam))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  exact hmul.congr_fun fun i ↦ by rw [poissonProb_def, mul_div_assoc]
/-- The series `∑' i, poissonProb lam i` equals `1` for every `lam : ℝ`. -/
@[simp] theorem tsum_poissonProb (lam : ℝ) : (∑' i : ℕ, poissonProb lam i) = 1 :=
  (hasSum_poissonProb lam).tsum_eq
/-- Strict upper bound `poissonProb lam i < 1` for `0 < lam`. -/
lemma poissonProb_lt_one {lam : ℝ} (hlam : 0 < lam) (i : ℕ) : poissonProb lam i < 1 := by
  have hpair : poissonProb lam i + poissonProb lam (i + 1) ≤ ∑' j : ℕ, poissonProb lam j := by
    simpa [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self i))] using
      (hasSum_poissonProb lam).summable.sum_le_tsum ({i, i + 1} : Finset ℕ)
        (fun j _ ↦ poissonProb_nonneg hlam.le j)
  rw [tsum_poissonProb] at hpair; linarith [poissonProb_pos hlam (i + 1)]
/-- For `0 < lam`, `poissonProb lam` is a non-degenerate discrete distribution on `ℕ`. -/
theorem isNonDegenDiscrete_poissonProb {lam : ℝ} (hlam : 0 < lam) :
    IsNonDegenDiscrete (poissonProb lam) :=
  isNonDegenDiscrete_iff.mpr ⟨fun i ↦ ⟨poissonProb_pos hlam i, poissonProb_lt_one hlam i⟩,
    hasSum_poissonProb lam⟩
/-- The measure of `(isNonDegenDiscrete_poissonProb hlam).toPMF` is `poissonMeasure`. -/
theorem toMeasure_toPMF_poissonProb {lam : ℝ} (hlam : 0 < lam) :
    (isNonDegenDiscrete_poissonProb hlam).toPMF.toMeasure =
      ProbabilityTheory.poissonMeasure ⟨lam, hlam.le⟩ := by
  let r : NNReal := ⟨lam, hlam.le⟩
  change (isNonDegenDiscrete_poissonProb hlam).toPMF.toMeasure = ProbabilityTheory.poissonMeasure r
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
    IsNonDegenDiscrete.toPMF_apply, ProbabilityTheory.poissonMeasure_singleton r i, poissonProb_def]
  rfl

/-- Logarithm `log (poissonProb lam i) = -lam + i * log lam - log (i!)` for `0 < lam`. -/
lemma log_poissonProb {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    Real.log (poissonProb lam i) = -lam + (i : ℝ) * Real.log lam - Real.log (i.factorial : ℝ) := by
  rw [poissonProb_def, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
/-- Recurrence `(i + 1) * poissonProb lam (i + 1) = lam * poissonProb lam i`. -/
lemma poissonProb_succ_mul (lam : ℝ) (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1) = lam * poissonProb lam i := by
  rw [poissonProb_def, poissonProb_def, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [show ((i + 1 : ℕ) : ℝ) ≠ 0 by positivity, show (i.factorial : ℝ) ≠ 0 by positivity]

/-- Binomial convolution identity `∑ k ∈ range (n + 1), p_k(a) * p_{n - k}(b) = p_n(a + b)`. -/
theorem sum_poissonProb_mul (a b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), poissonProb a k * poissonProb b (n - k)) =
      poissonProb (a + b) n := by
  rw [poissonProb_def, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [poissonProb_def, poissonProb_def, show -(a + b) = -a + -b by ring, Real.exp_add]
  field_simp [show (k.factorial : ℝ) ≠ 0 by positivity,
    show ((n - k).factorial : ℝ) ≠ 0 by positivity, show (n.factorial : ℝ) ≠ 0 by positivity]
  rw [← hchoose]; ring

/-- First moment `HasSum`: `∑' i, i * poissonProb lam i = lam`. -/
theorem hasSum_nat_mul_poissonProb (lam : ℝ) :
    HasSum (fun i : ℕ ↦ (i : ℝ) * poissonProb lam i) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  simpa [mul_one] using
    ((hasSum_poissonProb lam).mul_left lam).congr_fun fun i ↦ poissonProb_succ_mul lam i
/-- First moment identity `∑' i, i * poissonProb lam i = lam`. -/
@[simp] theorem tsum_nat_mul_poissonProb (lam : ℝ) :
    (∑' i : ℕ, (i : ℝ) * poissonProb lam i) = lam :=
  (hasSum_nat_mul_poissonProb lam).tsum_eq

/-! ### 2. Summability of Poisson power and power-logarithmic series -/

private lemma rpow_div_factorial_rpow_le_geom {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (i : ℕ) :
    lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α ≤
      Real.exp (2 * lam) ^ α * ((2⁻¹ : ℝ) ^ α) ^ i := by
  have hterm : poissonProb (2 * lam) i ≤ 1 := by
    rw [← tsum_poissonProb (2 * lam)]
    exact (hasSum_poissonProb (2 * lam)).summable.le_tsum i
      fun j _ ↦ poissonProb_nonneg (by positivity) j
  rw [poissonProb_def, mul_pow] at hterm
  have hbase : lam ^ i / (i.factorial : ℝ) ≤ Real.exp (2 * lam) * (2⁻¹ : ℝ) ^ i := by
    have hmul : Real.exp (-(2 * lam)) * ((2 : ℝ) ^ i * (lam ^ i / (i.factorial : ℝ))) ≤ 1 := by
      simpa [mul_div_assoc, mul_assoc] using hterm
    have hmul2 : (2 : ℝ) ^ i * (lam ^ i / (i.factorial : ℝ)) ≤ Real.exp (2 * lam) := by
      have := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (2 * lam))
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
    have hiden : lam ^ i / (i.factorial : ℝ) =
        ((2 : ℝ) ^ i * (lam ^ i / (i.factorial : ℝ))) * (2⁻¹ : ℝ) ^ i := by
      rw [inv_pow]; field_simp [show ((2 : ℝ) ^ i) ≠ 0 by positivity]
    exact hiden.trans_le (mul_le_mul_of_nonneg_right hmul2 (by positivity))
  have hlhs : lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α = (lam ^ i / (i.factorial : ℝ)) ^ α := by
    rw [Real.rpow_mul hlam, Real.rpow_natCast, Real.div_rpow (pow_nonneg hlam i) (by positivity) α]
  have hrhs : (Real.exp (2 * lam) * (2⁻¹ : ℝ) ^ i) ^ α =
      Real.exp (2 * lam) ^ α * ((2⁻¹ : ℝ) ^ α) ^ i := by
    rw [Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ α),
      ← Real.rpow_mul (by positivity), mul_comm α (i : ℝ), Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [hlhs, ← hrhs]; exact Real.rpow_le_rpow (by positivity) hbase hα.le

private lemma log_factorial_le_sq (i : ℕ) : Real.log (i.factorial : ℝ) ≤ (i : ℝ) ^ 2 := by
  have hfac_le : (i.factorial : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left (Nat.le_succ i) i)
  have hlog_pow : Real.log (i.factorial : ℝ) ≤ (i : ℝ) * Real.log ((i : ℝ) + 1) := by
    have hle := Real.log_le_log (by positivity) hfac_le
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hle
  have hlog_succ : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
  exact hlog_pow.trans ((mul_le_mul_of_nonneg_left hlog_succ (Nat.cast_nonneg i)).trans_eq
    (sq (i : ℝ)).symm)

/-- Summability of `∑' i, lam ^ (i * α) / (i!) ^ α` for `0 < α` and `0 ≤ lam`. -/
theorem summable_rpow_div_factorial_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Summable (fun i : ℕ ↦ lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (rpow_div_factorial_rpow_le_geom hα hlam)
    ((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)).mul_left _)
/-- Summability of `∑' i, i * (lam ^ (i * α) / (i!) ^ α)` for `0 < α` and `0 ≤ lam`. -/
theorem summable_nat_mul_rpow_div_factorial_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Summable (fun i : ℕ ↦ (i : ℝ) * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α)) := by
  have hr : ‖(2⁻¹ : ℝ) ^ α‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (Real.exp (2 * lam) ^ α))
  exact (mul_le_mul_of_nonneg_left (rpow_div_factorial_rpow_le_geom hα hlam i)
    (Nat.cast_nonneg i)).trans_eq (by ring)
/-- Summability of `∑' i, log (i!) * (lam ^ (i * α) / (i!) ^ α)` for `0 < α` and `0 ≤ lam`. -/
theorem summable_log_factorial_mul_rpow_div_factorial_rpow {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) : Summable (fun i : ℕ ↦
      Real.log (i.factorial : ℝ) * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α)) := by
  have hr : ‖(2⁻¹ : ℝ) ^ α‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos i)))
      (by positivity)) (fun i ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left (Real.exp (2 * lam) ^ α))
  exact (mul_le_mul (log_factorial_le_sq i) (rpow_div_factorial_rpow_le_geom hα hlam i)
    (by positivity) (by positivity)).trans_eq (by ring)

private lemma poissonProb_rpow_eq {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) (i : ℕ) :
    poissonProb lam i ^ α =
      Real.exp (-lam * α) * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) := by
  rw [poissonProb_def, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.exp_nonneg _) (pow_nonneg hlam i), ← Real.exp_mul,
    Real.rpow_mul hlam, Real.rpow_natCast, mul_div_assoc]

/-- Summability of `∑' i, poissonProb lam i ^ α` for `0 < α` and `0 < lam`. -/
theorem summable_poissonProb_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ poissonProb lam i ^ α) :=
  ((summable_rpow_div_factorial_rpow hα hlam.le).mul_left (Real.exp (-lam * α))).congr fun i ↦
    (poissonProb_rpow_eq hlam.le α i).symm
/-- Summability of `∑' i, poissonProb lam i ^ α * log (poissonProb lam i)` (`0 < α`, `0 < lam`). -/
theorem summable_poissonProb_rpow_mul_log {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ poissonProb lam i ^ α * Real.log (poissonProb lam i)) := by
  have hs1 := (summable_rpow_div_factorial_rpow hα hlam.le).mul_left (-lam * Real.exp (-lam * α))
  have hs2 := (summable_nat_mul_rpow_div_factorial_rpow hα hlam.le).mul_left
    (Real.log lam * Real.exp (-lam * α))
  have hs3 := (summable_log_factorial_mul_rpow_div_factorial_rpow hα hlam.le).mul_left
    (Real.exp (-lam * α))
  refine ((hs1.add hs2).sub hs3).congr fun i ↦ ?_
  rw [poissonProb_rpow_eq hlam.le α i, log_poissonProb hlam i]; ring
/-- Summability of `∑' i, poissonProb lam i * log (poissonProb lam i)` for `0 < lam`. -/
theorem summable_poissonProb_mul_log {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ poissonProb lam i * Real.log (poissonProb lam i)) :=
  (summable_poissonProb_rpow_mul_log zero_lt_one hlam).congr fun i ↦ by rw [Real.rpow_one]

/-! ### 3. Poisson mode, `poissonPsi`, six entropies, and unconditional bounds -/

/-- Mode `μ(λ) = ⨆ i, p_i(λ)` of the Poisson distribution. -/
def poissonMode (lam : ℝ) : ℝ := discreteMode (poissonProb lam)
lemma poissonMode_def (lam : ℝ) : poissonMode lam = discreteMode (poissonProb lam) := by rfl
/-- Power-sum functional `ψ(α, λ) = ∑' i, p_i(λ) ^ α` of the Poisson distribution. -/
def poissonPsi (α lam : ℝ) : ℝ := discretePsi α (poissonProb lam)
lemma poissonPsi_def (α lam : ℝ) : poissonPsi α lam = discretePsi α (poissonProb lam) := by rfl
/-- Shannon entropy `H_SH(λ)` of the Poisson distribution. -/
def poissonShannonEntropy (lam : ℝ) : ℝ := shannonEntropy (poissonProb lam)
lemma poissonShannonEntropy_def (lam : ℝ) :
    poissonShannonEntropy lam = shannonEntropy (poissonProb lam) := by rfl
/-- Rényi entropy `H_R(α, λ)` of the Poisson distribution. -/
def poissonRenyiEntropy (α lam : ℝ) : ℝ := renyiEntropy α (poissonProb lam)
lemma poissonRenyiEntropy_def (α lam : ℝ) :
    poissonRenyiEntropy α lam = renyiEntropy α (poissonProb lam) := by rfl
/-- One-parameter generalized Rényi entropy `H_GR(α, λ)` of the Poisson distribution. -/
def poissonGenRenyiOne (α lam : ℝ) : ℝ := genRenyiEntropyOne α (poissonProb lam)
lemma poissonGenRenyiOne_def (α lam : ℝ) :
    poissonGenRenyiOne α lam = genRenyiEntropyOne α (poissonProb lam) := by rfl
/-- Two-parameter generalized Rényi entropy `H_GR(α, β, λ)` of the Poisson distribution. -/
def poissonGenRenyiTwo (α β lam : ℝ) : ℝ := genRenyiEntropyTwo α β (poissonProb lam)
lemma poissonGenRenyiTwo_def (α β lam : ℝ) :
    poissonGenRenyiTwo α β lam = genRenyiEntropyTwo α β (poissonProb lam) := by rfl
/-- Tsallis entropy `H_T(α, λ)` of the Poisson distribution. -/
def poissonTsallisEntropy (α lam : ℝ) : ℝ := tsallisEntropy α (poissonProb lam)
lemma poissonTsallisEntropy_def (α lam : ℝ) :
    poissonTsallisEntropy α lam = tsallisEntropy α (poissonProb lam) := by rfl
/-- Sharma--Mittal entropy `H_SM(α, β, λ)` of the Poisson distribution. -/
def poissonSharmaMittalEntropy (α β lam : ℝ) : ℝ := sharmaMittalEntropy α β (poissonProb lam)
lemma poissonSharmaMittalEntropy_def (α β lam : ℝ) :
    poissonSharmaMittalEntropy α β lam = sharmaMittalEntropy α β (poissonProb lam) := by rfl

/-- Strict positivity of `poissonMode lam` for `0 < lam`. -/
lemma poissonMode_pos {lam : ℝ} (hlam : 0 < lam) : 0 < poissonMode lam :=
  poissonMode_def lam ▸ (isNonDegenDiscrete_poissonProb hlam).discreteMode_pos
/-- Strict upper bound `poissonMode lam < 1` for `0 < lam`. -/
lemma poissonMode_lt_one {lam : ℝ} (hlam : 0 < lam) : poissonMode lam < 1 :=
  poissonMode_def lam ▸ (isNonDegenDiscrete_poissonProb hlam).discreteMode_lt_one
/-- Upper bound `poissonProb lam i ≤ poissonMode lam` for `0 < lam`. -/
lemma le_poissonMode {lam : ℝ} (hlam : 0 < lam) (i : ℕ) : poissonProb lam i ≤ poissonMode lam :=
  poissonMode_def lam ▸ (isNonDegenDiscrete_poissonProb hlam).le_discreteMode i

/-- Strict positivity of `poissonPsi α lam` for `0 < α` and `0 < lam`. -/
theorem poissonPsi_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) : 0 < poissonPsi α lam :=
  poissonPsi_def α lam ▸
    (isNonDegenDiscrete_poissonProb hlam).discretePsi_pos (summable_poissonProb_rpow hα hlam)
/-- Normalization `poissonPsi 1 lam = 1` for `0 < lam`. -/
@[simp] theorem poissonPsi_one {lam : ℝ} (hlam : 0 < lam) : poissonPsi 1 lam = 1 :=
  poissonPsi_def 1 lam ▸ (isNonDegenDiscrete_poissonProb hlam).discretePsi_one
/-- Strict antitonicity of `α ↦ poissonPsi α lam` on `(0, ∞)` for `0 < lam`. -/
theorem poissonPsi_strictAnti_alpha {α β lam : ℝ} (hα : 0 < α) (hαβ : α < β) (hlam : 0 < lam) :
    poissonPsi β lam < poissonPsi α lam := by
  rw [poissonPsi_def, poissonPsi_def]
  exact (isNonDegenDiscrete_poissonProb hlam).discretePsi_strictAnti hαβ
    (summable_poissonProb_rpow hα hlam)
/-- Mode upper bound `ψ(α, λ) ≤ μ(λ) ^ (α - 1)` for `1 < α` and `0 < lam`. -/
theorem poissonPsi_le_poissonMode_rpow {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    poissonPsi α lam ≤ poissonMode lam ^ (α - 1) := by
  rw [poissonPsi_def, poissonMode_def]
  exact (isNonDegenDiscrete_poissonProb hlam).discretePsi_le_discreteMode_rpow hα
/-- Mode lower bound `μ(λ) ^ (α - 1) ≤ ψ(α, λ)` for `0 < α < 1` and `0 < lam`. -/
theorem poissonMode_rpow_le_poissonPsi {α lam : ℝ} (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    poissonMode lam ^ (α - 1) ≤ poissonPsi α lam := by
  rw [poissonPsi_def, poissonMode_def]
  exact (isNonDegenDiscrete_poissonProb hlam).discreteMode_rpow_le_discretePsi hα1
    (summable_poissonProb_rpow hα hlam)
/-- Unified mode bound `μ(λ)⁻¹ ≤ ψ(α, λ) ^ (1 - α)⁻¹` for `0 < α`, `α ≠ 1`, `0 < lam`. -/
theorem poissonPsi_rpow_inv_one_sub_ge {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hlam : 0 < lam) :
    (poissonMode lam)⁻¹ ≤ poissonPsi α lam ^ (1 - α)⁻¹ := by
  rw [poissonPsi_def, poissonMode_def]
  exact (isNonDegenDiscrete_poissonProb hlam).discretePsi_rpow_inv_one_sub_ge hα1
    (summable_poissonProb_rpow hα hlam)

/-- Expression of Poisson Rényi entropy in terms of `poissonPsi`. -/
theorem poissonRenyiEntropy_eq_log_poissonPsi (α lam : ℝ) :
    poissonRenyiEntropy α lam = (1 - α)⁻¹ * Real.log (poissonPsi α lam) := by
  rw [poissonRenyiEntropy_def, renyiEntropy_def, poissonPsi_def]
/-- Expression of Poisson Tsallis entropy in terms of `poissonPsi`. -/
theorem poissonTsallisEntropy_eq_poissonPsi (α lam : ℝ) :
    poissonTsallisEntropy α lam = (1 - α)⁻¹ * (poissonPsi α lam - 1) := by
  rw [poissonTsallisEntropy_def, tsallisEntropy_def, poissonPsi_def]
/-- Expression of two-parameter Poisson generalized Rényi entropy in terms of `poissonPsi`. -/
theorem poissonGenRenyiTwo_eq_log_poissonPsi (α β lam : ℝ) :
    poissonGenRenyiTwo α β lam = (β - α)⁻¹ * Real.log (poissonPsi α lam / poissonPsi β lam) := by
  rw [poissonGenRenyiTwo_def, genRenyiEntropyTwo_def, poissonPsi_def, poissonPsi_def]
/-- Expression of Poisson Sharma--Mittal entropy in terms of `poissonPsi`. -/
theorem poissonSharmaMittalEntropy_eq_poissonPsi (α β lam : ℝ) :
    poissonSharmaMittalEntropy α β lam =
      (1 - β)⁻¹ * (poissonPsi α lam ^ ((1 - β) / (1 - α)) - 1) := by
  rw [poissonSharmaMittalEntropy_def, sharmaMittalEntropy_def, poissonPsi_def]
/-- Specialization `H_GR(1, λ) = H_SH(λ)` for `0 < lam`. -/
@[simp] theorem poissonGenRenyiOne_one {lam : ℝ} (hlam : 0 < lam) :
    poissonGenRenyiOne 1 lam = poissonShannonEntropy lam := by
  rw [poissonGenRenyiOne_def, poissonShannonEntropy_def]
  exact genRenyiEntropyOne_one (isNonDegenDiscrete_poissonProb hlam)

/-- Mode lower bound `-log μ(λ) ≤ H_SH(λ)` for `0 < lam`. -/
theorem neg_log_poissonMode_le_poissonShannonEntropy {lam : ℝ} (hlam : 0 < lam) :
    -Real.log (poissonMode lam) ≤ poissonShannonEntropy lam := by
  rw [poissonMode_def, poissonShannonEntropy_def]
  exact neg_log_discreteMode_le_shannonEntropy (isNonDegenDiscrete_poissonProb hlam)
    (summable_poissonProb_mul_log hlam)
/-- Strict positivity `0 < H_SH(λ)` for `0 < lam`. -/
theorem poissonShannonEntropy_pos {lam : ℝ} (hlam : 0 < lam) : 0 < poissonShannonEntropy lam :=
  poissonShannonEntropy_def lam ▸ shannonEntropy_pos (isNonDegenDiscrete_poissonProb hlam)
    (summable_poissonProb_mul_log hlam)
/-- Mode lower bound `-log μ(λ) ≤ H_R(α, λ)` for `0 < α`, `α ≠ 1`, `0 < lam`. -/
theorem neg_log_poissonMode_le_poissonRenyiEntropy {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : 0 < lam) : -Real.log (poissonMode lam) ≤ poissonRenyiEntropy α lam := by
  rw [poissonMode_def, poissonRenyiEntropy_def]
  exact neg_log_discreteMode_le_renyiEntropy (isNonDegenDiscrete_poissonProb hlam) hα1
    (summable_poissonProb_rpow hα hlam)
/-- Strict positivity `0 < H_R(α, λ)` for `0 < α`, `α ≠ 1`, `0 < lam`. -/
theorem poissonRenyiEntropy_pos {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hlam : 0 < lam) :
    0 < poissonRenyiEntropy α lam :=
  poissonRenyiEntropy_def α lam ▸ renyiEntropy_pos (isNonDegenDiscrete_poissonProb hlam) hα1
    (summable_poissonProb_rpow hα hlam)
/-- Mode lower bound `-log μ(λ) ≤ H_GR(α, λ)` for `0 < α` and `0 < lam`. -/
theorem neg_log_poissonMode_le_poissonGenRenyiOne {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    -Real.log (poissonMode lam) ≤ poissonGenRenyiOne α lam := by
  rw [poissonMode_def, poissonGenRenyiOne_def]
  exact neg_log_discreteMode_le_genRenyiEntropyOne (isNonDegenDiscrete_poissonProb hlam) α
    (summable_poissonProb_rpow_mul_log hα hlam)
/-- Strict positivity `0 < H_GR(α, λ)` for `0 < α` and `0 < lam`. -/
theorem poissonGenRenyiOne_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    0 < poissonGenRenyiOne α lam :=
  poissonGenRenyiOne_def α lam ▸ genRenyiEntropyOne_pos (isNonDegenDiscrete_poissonProb hlam) α
    (summable_poissonProb_rpow_mul_log hα hlam)
/-- Mode lower bound `-log μ(λ) ≤ H_GR(α, β, λ)` for `0 < α, β`, `α ≠ β`, `0 < lam`. -/
theorem neg_log_poissonMode_le_poissonGenRenyiTwo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : α ≠ β) (hlam : 0 < lam) :
    -Real.log (poissonMode lam) ≤ poissonGenRenyiTwo α β lam := by
  rw [poissonMode_def, poissonGenRenyiTwo_def]
  exact neg_log_discreteMode_le_genRenyiEntropyTwo (isNonDegenDiscrete_poissonProb hlam) hne
    (summable_poissonProb_rpow hα hlam) (summable_poissonProb_rpow hβ hlam)
/-- Strict positivity `0 < H_GR(α, β, λ)` for `0 < α, β`, `α ≠ β`, `0 < lam`. -/
theorem poissonGenRenyiTwo_pos {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β)
    (hlam : 0 < lam) : 0 < poissonGenRenyiTwo α β lam :=
  poissonGenRenyiTwo_def α β lam ▸ genRenyiEntropyTwo_pos (isNonDegenDiscrete_poissonProb hlam) hne
    (summable_poissonProb_rpow hα hlam) (summable_poissonProb_rpow hβ hlam)
/-- Mode lower bound `(1 - α)⁻¹ * (μ(λ) ^ (α - 1) - 1) ≤ H_T(α, λ)` for `0 < α`, `α ≠ 1`. -/
theorem poissonTsallisEntropy_ge_poissonMode_bound {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : 0 < lam) :
    (1 - α)⁻¹ * (poissonMode lam ^ (α - 1) - 1) ≤ poissonTsallisEntropy α lam := by
  rw [poissonMode_def, poissonTsallisEntropy_def]
  exact tsallisEntropy_ge_discreteMode_bound (isNonDegenDiscrete_poissonProb hlam) hα1
    (summable_poissonProb_rpow hα hlam)
/-- Strict positivity `0 < H_T(α, λ)` for `0 < α`, `α ≠ 1`, `0 < lam`. -/
theorem poissonTsallisEntropy_pos {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hlam : 0 < lam) :
    0 < poissonTsallisEntropy α lam :=
  poissonTsallisEntropy_def α lam ▸ tsallisEntropy_pos (isNonDegenDiscrete_poissonProb hlam) hα1
    (summable_poissonProb_rpow hα hlam)
/-- Parameter upper bound `H_T(α, λ) < (α - 1)⁻¹` for `1 < α` and `0 < lam`. -/
theorem poissonTsallisEntropy_lt_inv_sub_one {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    poissonTsallisEntropy α lam < (α - 1)⁻¹ :=
  poissonTsallisEntropy_def α lam ▸
    tsallisEntropy_lt_inv_sub_one (isNonDegenDiscrete_poissonProb hlam) hα
/-- Mode lower bound `(1 - β)⁻¹ * (μ(λ) ^ (β - 1) - 1) ≤ H_SM(α, β, λ)` (`0 < α`, `α, β ≠ 1`). -/
theorem poissonSharmaMittalEntropy_ge_poissonMode_bound {α β lam : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hlam : 0 < lam) :
    (1 - β)⁻¹ * (poissonMode lam ^ (β - 1) - 1) ≤ poissonSharmaMittalEntropy α β lam := by
  rw [poissonMode_def, poissonSharmaMittalEntropy_def]
  exact sharmaMittalEntropy_ge_discreteMode_bound (isNonDegenDiscrete_poissonProb hlam) hα1 hβ1
    (summable_poissonProb_rpow hα hlam)
/-- Strict positivity `0 < H_SM(α, β, λ)` for `0 < α`, `α ≠ 1`, `β ≠ 1`, `0 < lam`. -/
theorem poissonSharmaMittalEntropy_pos {α β lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hβ1 : β ≠ 1)
    (hlam : 0 < lam) : 0 < poissonSharmaMittalEntropy α β lam :=
  poissonSharmaMittalEntropy_def α β lam ▸
    sharmaMittalEntropy_pos (isNonDegenDiscrete_poissonProb hlam) hα1 hβ1
      (summable_poissonProb_rpow hα hlam)
/-- Parameter upper bound `H_SM(α, β, λ) < (β - 1)⁻¹` for `0 < α`, `1 < β`, `0 < lam`. -/
theorem poissonSharmaMittalEntropy_lt_inv_sub_one {α β lam : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hlam : 0 < lam) : poissonSharmaMittalEntropy α β lam < (β - 1)⁻¹ :=
  poissonSharmaMittalEntropy_def α β lam ▸
    sharmaMittalEntropy_lt_inv_sub_one (isNonDegenDiscrete_poissonProb hlam) hβ
      (summable_poissonProb_rpow hα hlam)

/-! ### 4. Explicit series representations for `poissonPsi` and the six Poisson entropies -/

/-- Factored power-series formula `ψ(α, λ) = exp(-λ * α) * ∑' i, λ ^ (i * α) / (i!) ^ α`. -/
theorem poissonPsi_eq_exp_mul_tsum {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonPsi α lam =
      Real.exp (-lam * α) * ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α := by
  rw [poissonPsi_def, discretePsi_def]
  exact (((summable_rpow_div_factorial_rpow hα hlam.le).hasSum.mul_left
    (Real.exp (-lam * α))).congr_fun fun i ↦ poissonProb_rpow_eq hlam.le α i).tsum_eq

private lemma summable_pow_mul_log_factorial_div_factorial {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (fun i : ℕ ↦ lam ^ i * Real.log (i.factorial : ℝ) / (i.factorial : ℝ)) := by
  refine (summable_log_factorial_mul_rpow_div_factorial_rpow zero_lt_one hlam).congr fun i ↦ ?_
  rw [mul_one, Real.rpow_natCast, Real.rpow_one]; ring

/-- Series formula for Poisson Shannon entropy indexed from `i = 0` (`0 < lam`). -/
theorem poissonShannonEntropy_eq_tsum_from_zero {lam : ℝ} (hlam : 0 < lam) :
    poissonShannonEntropy lam = -lam * Real.log (lam / Real.exp 1) +
      Real.exp (-lam) * ∑' i : ℕ, lam ^ i * Real.log (i.factorial : ℝ) / (i.factorial : ℝ) := by
  rw [poissonShannonEntropy_def, shannonEntropy_def]
  have hs1 := (hasSum_poissonProb lam).summable.mul_left (-lam)
  have hs2 := (hasSum_nat_mul_poissonProb lam).summable.mul_left (Real.log lam)
  have hs3 := (summable_pow_mul_log_factorial_div_factorial hlam.le).mul_left (Real.exp (-lam))
  have hterm : (fun i : ℕ ↦ poissonProb lam i * Real.log (poissonProb lam i)) =
      fun i : ℕ ↦ (-lam) * poissonProb lam i + Real.log lam * ((i : ℝ) * poissonProb lam i) -
        Real.exp (-lam) * (lam ^ i * Real.log (i.factorial : ℝ) / (i.factorial : ℝ)) := by
    ext i; rw [log_poissonProb hlam i, poissonProb_def]; ring
  rw [hterm, (hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_poissonProb, tsum_nat_mul_poissonProb,
    Real.log_div hlam.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring

/-- Series formula for Poisson Shannon entropy indexed from `k = 1` (`0 < lam`). -/
theorem poissonShannonEntropy_eq_tsum_from_one {lam : ℝ} (hlam : 0 < lam) :
    poissonShannonEntropy lam = -lam * Real.log (lam / Real.exp 1) + Real.exp (-lam) * ∑' i : ℕ,
      lam ^ (i + 1) * Real.log ((i + 1).factorial : ℝ) / ((i + 1).factorial : ℝ) := by
  rw [poissonShannonEntropy_eq_tsum_from_zero hlam,
    (summable_pow_mul_log_factorial_div_factorial hlam.le).tsum_eq_zero_add]
  simp [Nat.factorial_zero]

/-- Series formula for Poisson Shannon entropy indexed from `k = 2` (`0 < lam`). -/
theorem poissonShannonEntropy_eq {lam : ℝ} (hlam : 0 < lam) :
    poissonShannonEntropy lam = -lam * Real.log (lam / Real.exp 1) + Real.exp (-lam) * ∑' i : ℕ,
      lam ^ (i + 2) * Real.log ((i + 2).factorial : ℝ) / ((i + 2).factorial : ℝ) := by
  have hs1 := (summable_nat_add_iff 1).mpr (summable_pow_mul_log_factorial_div_factorial hlam.le)
  rw [poissonShannonEntropy_eq_tsum_from_one hlam, hs1.tsum_eq_zero_add]; simp [Nat.factorial_one]

/-- Series formula for Poisson Rényi entropy (`0 < α`, `α ≠ 1`, `0 < lam`). -/
theorem poissonRenyiEntropy_eq_series {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hlam : 0 < lam) :
    poissonRenyiEntropy α lam = (1 - α)⁻¹ * Real.log (Real.exp (-α * lam) *
      ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) := by
  rw [eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hα1.symm), poissonRenyiEntropy_eq_log_poissonPsi,
    mul_inv_cancel_left₀ (sub_ne_zero.mpr hα1.symm), poissonPsi_eq_exp_mul_tsum hα hlam,
    show -lam * α = -α * lam by ring]

private lemma summable_genRenyiOne_num_diff {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    Summable (fun i : ℕ ↦ lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α *
      (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)) :=
  ((summable_log_factorial_mul_rpow_div_factorial_rpow hα hlam).sub
    ((summable_nat_mul_rpow_div_factorial_rpow hα hlam).mul_right (Real.log lam))).congr
    fun _ ↦ by ring

private lemma tsum_rpow_div_factorial_rpow_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    0 < ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α :=
  pos_of_mul_pos_right (poissonPsi_eq_exp_mul_tsum hα hlam ▸ poissonPsi_pos hα hlam)
    (Real.exp_nonneg _)

/-- Series formula for `poissonGenRenyiOne` indexed from `i = 0` (`0 < α`, `0 < lam`). -/
theorem poissonGenRenyiOne_eq_series_from_zero {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonGenRenyiOne α lam =
      (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α *
        (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)) /
      (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) + lam := by
  have hs_den := summable_rpow_div_factorial_rpow hα hlam.le
  have hs_diff := summable_genRenyiOne_num_diff hα hlam.le
  have hden_pos := tsum_rpow_div_factorial_rpow_pos hα hlam
  rw [poissonGenRenyiOne_def, genRenyiEntropyOne_def, ← poissonPsi_def,
    poissonPsi_eq_exp_mul_tsum hα hlam]
  have hnum : -(∑' i : ℕ, poissonProb lam i ^ α * Real.log (poissonProb lam i)) =
      Real.exp (-lam * α) * ((∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α *
        (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)) +
        lam * ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) := by
    have hcongr : (fun i : ℕ ↦ -(poissonProb lam i ^ α * Real.log (poissonProb lam i))) =
        fun i : ℕ ↦ Real.exp (-lam * α) * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α *
          (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam) +
          lam * (lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α)) := by
      ext i; rw [poissonProb_rpow_eq hlam.le α i, log_poissonProb hlam i]; ring
    rw [← tsum_neg, hcongr, tsum_mul_left, hs_diff.tsum_add (hs_den.mul_left lam), tsum_mul_left]
  rw [hnum]
  set N := ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α *
    (Real.log (i.factorial : ℝ) - (i : ℝ) * Real.log lam)
  set D := ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α
  field_simp [(Real.exp_pos (-lam * α)).ne', hden_pos.ne']

/-- Series formula for `poissonGenRenyiOne` indexed from `k = 1` (`0 < α`, `0 < lam`). -/
theorem poissonGenRenyiOne_eq_series {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonGenRenyiOne α lam =
      (∑' i : ℕ, lam ^ (((i + 1 : ℕ) : ℝ) * α) / ((i + 1).factorial : ℝ) ^ α *
        (Real.log ((i + 1).factorial : ℝ) - ((i + 1 : ℕ) : ℝ) * Real.log lam)) /
      (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) + lam := by
  rw [poissonGenRenyiOne_eq_series_from_zero hα hlam,
    (summable_genRenyiOne_num_diff hα hlam.le).tsum_eq_zero_add]
  simp [Nat.factorial_zero]

/-- Series formula for `poissonGenRenyiTwo` (`0 < α, β`, `α ≠ β`, `0 < lam`). -/
theorem poissonGenRenyiTwo_eq_series {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β)
    (hlam : 0 < lam) : poissonGenRenyiTwo α β lam = lam + (β - α)⁻¹ * Real.log
      ((∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) /
        (∑' i : ℕ, lam ^ ((i : ℝ) * β) / (i.factorial : ℝ) ^ β)) := by
  have hSα_pos := tsum_rpow_div_factorial_rpow_pos hα hlam
  have hSβ_pos := tsum_rpow_div_factorial_rpow_pos hβ hlam
  rw [poissonGenRenyiTwo_eq_log_poissonPsi, poissonPsi_eq_exp_mul_tsum hα hlam,
    poissonPsi_eq_exp_mul_tsum hβ hlam]
  have hratio : (Real.exp (-lam * α) * ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) /
      (Real.exp (-lam * β) * ∑' i : ℕ, lam ^ ((i : ℝ) * β) / (i.factorial : ℝ) ^ β) =
      Real.exp (lam * (β - α)) * ((∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) /
        (∑' i : ℕ, lam ^ ((i : ℝ) * β) / (i.factorial : ℝ) ^ β)) := by
    rw [show lam * (β - α) = (-lam * α) - (-lam * β) by ring, Real.exp_sub]
    field_simp [(Real.exp_pos (-lam * β)).ne', hSβ_pos.ne']
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (div_pos hSα_pos hSβ_pos).ne', Real.log_exp,
    mul_add, ← mul_assoc, mul_comm (β - α)⁻¹ lam, mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), mul_one]

/-- Series formula for Poisson Tsallis entropy (`0 < α`, `α ≠ 1`, `0 < lam`). -/
theorem poissonTsallisEntropy_eq_series {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hlam : 0 < lam) :
    poissonTsallisEntropy α lam = (1 - α)⁻¹ * (Real.exp (-lam * α) *
      (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) - 1) := by
  rw [eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hα1.symm), poissonTsallisEntropy_eq_poissonPsi,
    mul_inv_cancel_left₀ (sub_ne_zero.mpr hα1.symm), poissonPsi_eq_exp_mul_tsum hα hlam]

/-- Series formula for Poisson Sharma--Mittal entropy (`0 < α, β`, `α ≠ 1`, `β ≠ 1`, `0 < lam`). -/
theorem poissonSharmaMittalEntropy_eq_series {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hlam : 0 < lam) :
    poissonSharmaMittalEntropy α β lam = (1 - β)⁻¹ * (Real.exp (-lam * α * (1 - β) / (1 - α)) *
      (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) ^ ((1 - β) / (1 - α)) - 1) := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  by_cases hαβ : α = β
  · rw [hαβ]
    have hsm_eq_ts : poissonSharmaMittalEntropy β β lam = poissonTsallisEntropy β lam := by
      rw [poissonSharmaMittalEntropy_eq_poissonPsi, poissonTsallisEntropy_eq_poissonPsi,
        div_self h1b, Real.rpow_one]
    rw [hsm_eq_ts, poissonTsallisEntropy_eq_series hβ hβ1 hlam, mul_div_cancel_right₀ _ h1b,
      div_self h1b, Real.rpow_one]
  · set S := ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α
    have hS_pos : 0 < S := tsum_rpow_div_factorial_rpow_pos hα hlam
    have hren := congrArg (fun x ↦ Real.exp ((1 - β) * x))
      (poissonRenyiEntropy_eq_series hα hα1 hlam)
    have hlhs : Real.exp ((1 - β) * poissonRenyiEntropy α lam) =
        poissonPsi α lam ^ ((1 - β) / (1 - α)) := by
      rw [poissonRenyiEntropy_eq_log_poissonPsi, Real.rpow_def_of_pos (poissonPsi_pos hα hlam)]
      congr 1; ring
    have hrhs : Real.exp ((1 - β) * ((1 - α)⁻¹ * Real.log (Real.exp (-α * lam) * S))) =
        Real.exp (-lam * α * (1 - β) / (1 - α)) * S ^ ((1 - β) / (1 - α)) := by
      rw [show (1 - β) * ((1 - α)⁻¹ * Real.log (Real.exp (-α * lam) * S)) =
          Real.log (Real.exp (-α * lam) * S) * ((1 - β) / (1 - α)) by ring,
        ← Real.rpow_def_of_pos (mul_pos (Real.exp_pos _) hS_pos),
        Real.mul_rpow (Real.exp_nonneg _) hS_pos.le, ← Real.exp_mul]
      congr 2; ring
    rw [hlhs, hrhs] at hren; rw [poissonSharmaMittalEntropy_eq_poissonPsi, ← hren]

/-! ### 5. Exact formula and Stirling--Robbins estimates for the Poisson mode -/

private lemma poissonProb_le_floor {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    poissonProb lam i ≤ poissonProb lam (Nat.floor lam) := by
  rcases le_or_gt i (Nat.floor lam) with hle | hgt
  · have hup : ∀ d : ℕ, i + d ≤ Nat.floor lam → poissonProb lam i ≤ poissonProb lam (i + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hcast : ((i + d + 1 : ℕ) : ℝ) ≤ lam := (Nat.cast_le.mpr hd).trans (Nat.floor_le hlam)
        have hmul : ((i + d + 1 : ℕ) : ℝ) * poissonProb lam (i + d) ≤
            ((i + d + 1 : ℕ) : ℝ) * poissonProb lam (i + d + 1) := by
          rw [poissonProb_succ_mul]
          exact mul_le_mul_of_nonneg_right hcast (poissonProb_nonneg hlam (i + d))
        refine (ih (by omega)).trans ?_
        simpa [Nat.add_assoc] using le_of_mul_le_mul_left hmul (by positivity)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    exact hd ▸ hup d (by omega)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    rw [hd]; clear hgt hd; induction d with
    | zero => simp
    | succ d ih =>
      have hcast : lam < ((Nat.floor lam + d + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one lam; push_cast; linarith
      have hmul : ((Nat.floor lam + d + 1 : ℕ) : ℝ) * poissonProb lam (Nat.floor lam + d + 1) ≤
          ((Nat.floor lam + d + 1 : ℕ) : ℝ) * poissonProb lam (Nat.floor lam + d) := by
        rw [poissonProb_succ_mul]
        exact mul_le_mul_of_nonneg_right hcast.le (poissonProb_nonneg hlam (Nat.floor lam + d))
      refine le_trans ?_ ih
      simpa [Nat.add_assoc] using le_of_mul_le_mul_left hmul (by positivity)

/-- For `0 < lam`, the Poisson mode is attained at `⌊lam⌋₊`: `μ(λ) = p_{⌊λ⌋₊}(λ)`. -/
theorem poissonMode_eq {lam : ℝ} (hlam : 0 < lam) :
    poissonMode lam = poissonProb lam (Nat.floor lam) := by
  refine le_antisymm ?_ (le_poissonMode hlam (Nat.floor lam))
  rw [poissonMode_def, discreteMode_def]; exact ciSup_le (poissonProb_le_floor hlam.le)

/-- Explicit floor formula `μ(λ) = λ ^ ⌊λ⌋₊ / ⌊λ⌋₊! * exp(-λ)` for `0 < lam`. -/
theorem poissonMode_eq_floor_formula {lam : ℝ} (hlam : 0 < lam) :
    poissonMode lam =
      lam ^ (Nat.floor lam) / ((Nat.floor lam).factorial : ℝ) * Real.exp (-lam) := by
  rw [poissonMode_eq hlam, poissonProb_def]; ring

private lemma div_pow_mul_exp_sub_le_one {lam : ℝ} {n : ℕ} (hlam : 0 < lam) (hn : 1 ≤ n) :
    (lam / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - lam) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (n : ℝ) * Real.log (lam / (n : ℝ)) ≤ lam - (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hlam hn_pos)) hn_pos.le
    rwa [show (n : ℝ) * (lam / (n : ℝ) - 1) = lam - (n : ℝ) by field_simp [hn_pos.ne']] at h
  have hexp : Real.exp ((n : ℝ) * Real.log (lam / (n : ℝ)) + ((n : ℝ) - lam)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hlam hn_pos)] at hexp

/-- Robbins upper bound `μ(λ) < 1 / √(2 * π * ⌊λ⌋₊) * exp(-1 / (12 * ⌊λ⌋₊ + 1))` for `1 ≤ lam`. -/
theorem poissonMode_lt_inv_sqrt_floor_mul_exp {lam : ℝ} (hlam : 1 ≤ lam) :
    poissonMode lam < 1 / Real.sqrt (2 * Real.pi * (Nat.floor lam : ℝ)) *
      Real.exp (-1 / (12 * (Nat.floor lam : ℝ) + 1)) := by
  set n := Nat.floor lam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hlam)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlhs_pos : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (1 / (12 * (n : ℝ) + 1)) := by positivity
  rw [poissonMode_eq_floor_formula hlam_pos, div_mul_eq_mul_div]
  have hdiv_lt := div_lt_div_of_pos_left (by positivity : 0 < lam ^ n * Real.exp (-lam))
    hlhs_pos (Real.stirling_robbins_lt_factorial hn)
  have halg : (lam ^ n * Real.exp (-lam)) / (Real.sqrt (2 * Real.pi * n) *
        ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ) + 1))) =
      (1 / Real.sqrt (2 * Real.pi * n) * Real.exp (-1 / (12 * (n : ℝ) + 1))) *
        ((lam / (n : ℝ)) ^ n * Real.exp ((n : ℝ) - lam)) := by
    rw [div_pow, show (Real.exp 1) ^ n = Real.exp (n : ℝ) by rw [← Real.exp_nat_mul, mul_one],
      div_pow, show (n : ℝ) - lam = (n : ℝ) + (-lam) by ring, Real.exp_add,
      show Real.exp (-1 / (12 * (n : ℝ) + 1)) = (Real.exp (1 / (12 * (n : ℝ) + 1)))⁻¹ by
        rw [neg_div, Real.exp_neg]]
    field_simp [show Real.sqrt (2 * Real.pi * n) ≠ 0 by positivity,
      show ((n : ℝ) ^ n : ℝ) ≠ 0 by positivity, (Real.exp_pos (n : ℝ)).ne',
      (Real.exp_pos (1 / (12 * (n : ℝ) + 1))).ne']
  rw [halg] at hdiv_lt
  exact hdiv_lt.trans_le ((mul_le_mul_of_nonneg_left (div_pow_mul_exp_sub_le_one hlam_pos hn)
    (by positivity)).trans_eq (mul_one _))

/-- Upper bound `μ(λ) < 1 / √(2 * π * ⌊λ⌋₊)` for `1 ≤ lam`. -/
theorem poissonMode_lt_inv_sqrt_floor {lam : ℝ} (hlam : 1 ≤ lam) :
    poissonMode lam < 1 / Real.sqrt (2 * Real.pi * (Nat.floor lam : ℝ)) := by
  have hn_pos : (0 : ℝ) < Nat.floor lam := by
    exact_mod_cast (Nat.le_floor (by exact_mod_cast hlam) : 1 ≤ Nat.floor lam)
  have hexp_lt : Real.exp (-1 / (12 * (Nat.floor lam : ℝ) + 1)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div]; exact neg_neg_of_pos (by positivity)
  exact (poissonMode_lt_inv_sqrt_floor_mul_exp hlam).trans
    ((mul_lt_mul_of_pos_left hexp_lt (by positivity)).trans_eq (mul_one _))

/-- The Poisson mode `μ(λ)` tends to `0` as `λ → ∞`. -/
theorem tendsto_poissonMode_atTop : Tendsto poissonMode atTop (nhds 0) := by
  have hmul : Tendsto (fun lam : ℝ ↦ Real.pi * lam) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos tendsto_id
  have h_upper : Tendsto (fun lam : ℝ ↦ 1 / Real.sqrt (Real.pi * lam)) atTop (nhds 0) :=
    ((Real.tendsto_sqrt_atTop.comp hmul).inv_tendsto_atTop).congr fun _ ↦ by simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with lam hlam
    exact (poissonMode_pos (by linarith)).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with lam hlam
    have hlt := poissonMode_lt_inv_sqrt_floor (by linarith : 1 ≤ lam)
    have hfloor : lam / 2 ≤ (Nat.floor lam : ℝ) := by linarith [Nat.lt_floor_add_one lam]
    have hsqrt_le : Real.sqrt (Real.pi * lam) ≤ Real.sqrt (2 * Real.pi * (Nat.floor lam : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    exact hlt.le.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le)

/-- Enhanced continuous upper bound on `poissonMode` for `1 < lam`. -/
theorem poissonMode_lt_enhanced {lam : ℝ} (hlam : 1 < lam) :
    poissonMode lam < 1 / Real.sqrt (2 * Real.pi * lam) *
      (1 + 1 / max (lam - 1) 1) ^ (1 / 2 : ℝ) * Real.exp (-1 / (12 * lam + 1)) := by
  set n := Nat.floor lam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hlam.le)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_le : (n : ℝ) ≤ lam := Nat.floor_le hlam_pos.le
  have hmax_le : max (lam - 1) 1 ≤ (n : ℝ) :=
    max_le (by linarith [Nat.lt_floor_add_one lam]) (by exact_mod_cast hn)
  have hratio_lt : lam / (n : ℝ) < 1 + 1 / max (lam - 1) 1 := by
    have hlt : lam / (n : ℝ) < ((n : ℝ) + 1) / (n : ℝ) :=
      div_lt_div_of_pos_right (Nat.lt_floor_add_one lam) hn_pos
    exact (hlt.trans_eq (by field_simp [hn_pos.ne'])).trans_le
      (add_le_add_right (one_div_le_one_div_of_le (lt_max_of_lt_right zero_lt_one) hmax_le) 1)
  have hrpow_lt : (lam / (n : ℝ)) ^ (1 / 2 : ℝ) < (1 + 1 / max (lam - 1) 1) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hratio_lt (by norm_num)
  have hsqrt_id : 1 / Real.sqrt (2 * Real.pi * (n : ℝ)) =
      1 / Real.sqrt (2 * Real.pi * lam) * (lam / (n : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlam_pos.le,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) lam,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (n : ℝ)]
    field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity,
      show Real.sqrt lam ≠ 0 by positivity, show Real.sqrt (n : ℝ) ≠ 0 by positivity]
  have hexp_le : Real.exp (-1 / (12 * (n : ℝ) + 1)) ≤ Real.exp (-1 / (12 * lam + 1)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc poissonMode lam
      < 1 / Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-1 / (12 * (n : ℝ) + 1)) :=
        poissonMode_lt_inv_sqrt_floor_mul_exp hlam.le
    _ = 1 / Real.sqrt (2 * Real.pi * lam) * (lam / (n : ℝ)) ^ (1 / 2 : ℝ) *
        Real.exp (-1 / (12 * (n : ℝ) + 1)) := by rw [hsqrt_id]
    _ < 1 / Real.sqrt (2 * Real.pi * lam) * (1 + 1 / max (lam - 1) 1) ^ (1 / 2 : ℝ) *
        Real.exp (-1 / (12 * (n : ℝ) + 1)) := by gcongr
    _ ≤ 1 / Real.sqrt (2 * Real.pi * lam) * (1 + 1 / max (lam - 1) 1) ^ (1 / 2 : ℝ) *
        Real.exp (-1 / (12 * lam + 1)) := by gcongr

end Papers.arxiv_2411_16913

end
