module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Cannon, Daryl DeFord, Moon Duchin,
   "Repetition effects in a Sequential Monte Carlo sampler", arXiv:2409.19017,
   https://arxiv.org/abs/2409.19017v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2409_19017.CoalescentMarkovChain
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limiting Behavior of Surviving Ancestors and Non-Uniform Parent Weighting

This module formalizes Sections 2.2 and 2.3 of Cannon–DeFord–Duchin (`arXiv:2409.19017v1`) under
standard Lean axioms:

- The recursive approximations $a_{S, i}$ (`coeffSeq`) and $b_i$ (`expCoeffSeq`), Equation (1)
  (`neg_one_sub_inv_mul_log_pow_lt_one`), and Lemma 2.2 (`tendsto_coeffSeq`:
  $\lim_{i \to \infty} a_{S, i} = 1/S$ for fixed $S > 1$).
- Proposition 2.3 (`expectedActiveCount_le_coeffSeq` and
  `expectedSurvivingAncestors_le_coeffSeq`): via Jensen's inequality on the active-node tower,
  $\mathbb{E}[X_{m + 1}] \le a_{S, m} S$ and $A(S, k) \le a_{S, k - 2} S$, yielding
  $\lim_{k \to \infty} A(S, k) = 1$, together with a compiling counterexample showing that the
  literal index-shifted bound $A(S, k) \le a_{S, k} S$ fails at $S = 3, k = 3$
  (`not_expectedSurvivingAncestors_le_coeffSeq_three_three`).
- Weighted descendancy diagrams (`LevelParentWeights`, `diagramWeight`, `weightedDiagramProb`,
  `weightedCondExpActiveCount`) and Lemma 2.6 (`sum_one_sub_one_sub_pow_le` and
  `weightedCondExpActiveCount_succ_le_uniform`): uniform parent selection maximizes the expected
  number of active ancestors at every generation.

## Main declarations

- `Papers.arxiv_2409_19017.coeffSeq`, `Papers.arxiv_2409_19017.expCoeffSeq`: recursive
  sequences $a_{S, i}$ and $b_i$ approximating the active-node fraction.
- `Papers.arxiv_2409_19017.neg_one_sub_inv_mul_log_pow_lt_one`: Equation (1),
  $-(1 - 1/S)\ln((1 - 1/S)^S) < 1$ for $S > 1$.
- `Papers.arxiv_2409_19017.one_div_le_coeffSeq`,
  `Papers.arxiv_2409_19017.coeffSeq_strictAnti`,
  `Papers.arxiv_2409_19017.tendsto_coeffSeq`: Lemma 2.2 ($\lim_{i \to \infty} a_{S, i} = 1/S$).
- `Papers.arxiv_2409_19017.expectedActiveCount_le_coeffSeq`,
  `Papers.arxiv_2409_19017.expectedSurvivingAncestors_le_coeffSeq`,
  `Papers.arxiv_2409_19017.tendsto_expectedSurvivingAncestors_atTop`,
  `Papers.arxiv_2409_19017.not_expectedSurvivingAncestors_le_coeffSeq_three_three`:
  Proposition 2.3 upper bound, large-$k$ limit $\lim_{k \to \infty} A(S, k) = 1$, and
  $S = 3, k = 3$ index-shift counterexample.
- `Papers.arxiv_2409_19017.LevelParentWeights`, `Papers.arxiv_2409_19017.diagramWeight`,
  `Papers.arxiv_2409_19017.weightedDiagramProb`,
  `Papers.arxiv_2409_19017.weightedCondExpActiveCount`,
  `Papers.arxiv_2409_19017.sum_one_sub_one_sub_pow_le`,
  `Papers.arxiv_2409_19017.weightedCondExpActiveCount_succ_le_uniform`: weighted descendancy
  model and Lemma 2.6 showing uniform weights minimize ancestor collapse.

## Source correspondence

- `aoas-template.tex` (`arXiv:2409.19017v1`):
  - Section 2.2, lines 326–337: `coeffSeq`, `expCoeffSeq`,
    `one_sub_inv_pow_lt_exp_neg_one`, `tendsto_one_sub_inv_pow_exp_neg_one`.
  - Section 2.2, Equation (1) (`\label{eqn:S-bound}`, lines 380–383):
    `neg_one_sub_inv_mul_log_pow_lt_one`.
  - Section 2.2, Lemma 2.2 (`\label{lem:ak_limit}`, lines 370–406):
    `one_div_le_coeffSeq`, `coeffSeq_strictAnti`, `tendsto_coeffSeq`.
  - Section 2.2, Proposition 2.3 (`\label{prop:exact_exp_limit}`, lines 410–433) & line 327:
    `expectedActiveCount_le_coeffSeq`, `expectedSurvivingAncestors_le_coeffSeq`,
    `tendsto_expectedSurvivingAncestors_atTop`.
  - Section 2.3, Lemma 2.6 (`\label{lem:unif}`, lines 555–576):
    `LevelParentWeights`, `diagramWeight`, `weightedDiagramProb`, `weightedCondExpActiveCount`,
    `sum_one_sub_one_sub_pow_le`, `weightedCondExpActiveCount_succ_le_uniform`.

## Formalization Notes

- In `arXiv:2409.19017v1`, Section 2.2, Proposition 2.3 (`\label{prop:exact_exp_limit}`, line 412)
  states $A(S, k) \le a_k S$ where $a_0 = 1$ and $a_{i+1} = 1 - (1 - 1/S)^{a_i S}$. In the proof
  (lines 415–432), bottom level $1$ has $X_1 \equiv S = a_0 S$ active nodes, so induction on the
  level index gives $\mathbb{E}[X_i] \le a_{i-1} S$ for $1 \le i \le k - 1$ and hence
  $A(S, k) = \mathbb{E}[X_{k-1}] \le a_{k-2} S$ (`expectedSurvivingAncestors_le_coeffSeq`). Because
  $a_i$ is strictly decreasing for $S > 1$ (`coeffSeq_strictAnti`), the stated bound $a_k S$ is
  strictly smaller than $a_{k-2} S$ and fails already at $S = 3, k = 3$, where $A(3, 3) = 19/9 =
  a_{3,1} \cdot 3 > a_{3,3} \cdot 3$ (`not_expectedSurvivingAncestors_le_coeffSeq_three_three`).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2409_19017

/-! ### 1. Recursive Sequences $a_{S, i}$ and $b_i$, Equation (1), and Lemma 2.2 -/

/-- Recursive active-share sequence $a_{S, i}$ defined by $a_{S, 0} = 1$ and
$a_{S, i + 1} = 1 - (1 - 1 / S)^{a_{S, i} S}$. -/
noncomputable def coeffSeq (S : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => 1 - (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ))

@[simp, grind =]
theorem coeffSeq_zero (S : ℕ) : coeffSeq S 0 = 1 := rfl

@[simp, grind =]
theorem coeffSeq_succ (S i : ℕ) :
    coeffSeq S (i + 1) = 1 - (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ)) := rfl

/-- Exponential limit recursive sequence $b_i$ defined by $b_0 = 1$ and
$b_{i + 1} = 1 - e^{-b_i}$. -/
noncomputable def expCoeffSeq : ℕ → ℝ
  | 0 => 1
  | i + 1 => 1 - Real.exp (-expCoeffSeq i)

@[simp, grind =]
theorem expCoeffSeq_zero : expCoeffSeq 0 = 1 := rfl

@[simp, grind =]
theorem expCoeffSeq_succ (i : ℕ) : expCoeffSeq (i + 1) = 1 - Real.exp (-expCoeffSeq i) := rfl

/-- For `1 < S`, $(1 - 1/S)^S < e^{-1}$. -/
theorem one_sub_inv_pow_lt_exp_neg_one {S : ℕ} (hS : 1 < S) :
    (1 - 1 / (S : ℝ)) ^ S < Real.exp (-1) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hbase_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  have hne : -(1 / (S : ℝ)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hSpos.ne')
  have hlt : 1 - 1 / (S : ℝ) < Real.exp (-(1 / (S : ℝ))) := by
    have h := Real.add_one_lt_exp hne
    linarith
  calc (1 - 1 / (S : ℝ)) ^ S
      < (Real.exp (-(1 / (S : ℝ)))) ^ S := pow_lt_pow_left₀ hlt hbase_pos.le (by omega)
    _ = Real.exp ((S : ℝ) * -(1 / (S : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by congr 1; field_simp [hSpos.ne']

/-- As $S \to \infty$, $(1 - 1/S)^S \to e^{-1}$. -/
theorem tendsto_one_sub_inv_pow_exp_neg_one :
    Tendsto (fun S : ℕ ↦ (1 - 1 / (S : ℝ)) ^ S) atTop (𝓝 (Real.exp (-1))) := by
  have hlog : Tendsto (fun S : ℕ ↦ (S : ℝ) * Real.log (1 - 1 / (S : ℝ))) atTop (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      simpa using hlin.log (by norm_num)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul] at hslope
    have hinv : Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
      exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero hSpos.ne')
    refine (hslope.comp hinv).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S _
    simp [div_eq_mul_inv]
  have hexp : Tendsto (fun S : ℕ ↦ Real.exp ((S : ℝ) * Real.log (1 - 1 / (S : ℝ))))
      atTop (𝓝 (Real.exp (-1))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with S hS
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hbase_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  rw [mul_comm, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]

/-- **Equation (1)**: for $S > 1$,
$$-\left(1 - \frac{1}{S}\right) \ln\left(\left(1 - \frac{1}{S}\right)^S\right) < 1.$$ -/
theorem neg_one_sub_inv_mul_log_pow_lt_one {S : ℕ} (hS : 1 < S) :
    -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S) < 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSm1 : 0 < (S : ℝ) - 1 := by linarith
  have hq_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  have hc_ne : 1 / ((S : ℝ) - 1) ≠ 0 := by positivity
  have hexp_lt : (1 - 1 / (S : ℝ))⁻¹ < Real.exp (1 / ((S : ℝ) - 1)) := by
    have h1 := Real.add_one_lt_exp hc_ne
    have heq : 1 / ((S : ℝ) - 1) + 1 = (1 - 1 / (S : ℝ))⁻¹ := by
      field_simp [hSpos.ne', hSm1.ne']; ring
    rwa [heq] at h1
  have hlog_lt : -Real.log (1 - 1 / (S : ℝ)) < 1 / ((S : ℝ) - 1) := by
    rw [← Real.log_inv]
    exact (Real.log_lt_log (inv_pos.mpr hq_pos) hexp_lt).trans_eq (Real.log_exp _)
  rw [Real.log_pow]
  have hprod_eq : (1 - 1 / (S : ℝ)) * (S : ℝ) = (S : ℝ) - 1 := by
    field_simp [hSpos.ne']
  calc -(1 - 1 / (S : ℝ)) * ((S : ℝ) * Real.log (1 - 1 / (S : ℝ)))
      = ((S : ℝ) - 1) * (-Real.log (1 - 1 / (S : ℝ))) := by
          rw [← hprod_eq]; ring
    _ < ((S : ℝ) - 1) * (1 / ((S : ℝ) - 1)) := mul_lt_mul_of_pos_left hlog_lt hSm1
    _ = 1 := mul_one_div_cancel hSm1.ne'

/-- Lower bound $a_{S, i} \ge 1 / S$ for all $S > 1$ and $i \in \mathbb{N}$. -/
theorem one_div_le_coeffSeq {S : ℕ} (hS : 1 < S) (i : ℕ) :
    1 / (S : ℝ) ≤ coeffSeq S i := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hq_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  have hq_le_one : 1 - 1 / (S : ℝ) ≤ 1 := by linarith [div_pos zero_lt_one hSpos]
  induction i with
  | zero =>
    rw [coeffSeq_zero, div_le_one hSpos]
    exact h1ltS.le
  | succ i ih =>
    rw [coeffSeq_succ]
    have hexp_ge : 1 ≤ coeffSeq S i * (S : ℝ) := by
      have h := (div_le_iff₀ hSpos).mp ih
      linarith
    have hrpow_le : (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ)) ≤ 1 - 1 / (S : ℝ) := by
      calc (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ))
          ≤ (1 - 1 / (S : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le_one hexp_ge
        _ = 1 - 1 / (S : ℝ) := Real.rpow_one _
    linarith

/-- Upper bound $a_{S, i} \le 1$ for all $S > 1$ and $i \in \mathbb{N}$. -/
theorem coeffSeq_le_one {S : ℕ} (hS : 1 < S) (i : ℕ) :
    coeffSeq S i ≤ 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hq_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  cases i with
  | zero => simp
  | succ i =>
    rw [coeffSeq_succ]
    linarith [Real.rpow_nonneg hq_pos.le (coeffSeq S i * (S : ℝ))]

/-- Tangent-line upper bound for $f_S(x) = 1 - (1 - 1/S)^{x S}$ at $x > 1/S$:
$$1 - \left(1 - \frac{1}{S}\right)^{x S} < \frac{1}{S} + r_S \left(x - \frac{1}{S}\right)$$
where $r_S = -(1 - 1/S)\ln((1 - 1/S)^S) \in (0, 1)$. -/
private lemma one_sub_rpow_lt_tangent {S : ℕ} (hS : 1 < S) {x : ℝ} (hx : 1 / (S : ℝ) < x) :
    1 - (1 - 1 / (S : ℝ)) ^ (x * (S : ℝ)) <
      1 / (S : ℝ) +
        (-(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S)) * (x - 1 / (S : ℝ)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hq_pos : 0 < 1 - 1 / (S : ℝ) := by rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  have hq_lt_one : 1 - 1 / (S : ℝ) < 1 := by linarith [div_pos zero_lt_one hSpos]
  let L : ℝ := (S : ℝ) * Real.log (1 - 1 / (S : ℝ))
  have hL_neg : L < 0 := mul_neg_of_pos_of_neg hSpos (Real.log_neg hq_pos hq_lt_one)
  have hdiff_ne : (x - 1 / (S : ℝ)) * L ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx.ne') hL_neg.ne
  have hexp_base : Real.exp ((1 / (S : ℝ)) * L) = 1 - 1 / (S : ℝ) := by
    have h1 : (1 / (S : ℝ)) * L = Real.log (1 - 1 / (S : ℝ)) := by
      dsimp [L]; field_simp [hSpos.ne']
    rw [h1, Real.exp_log hq_pos]
  have htan_exp : 1 + (x - 1 / (S : ℝ)) * L < Real.exp ((x - 1 / (S : ℝ)) * L) := by
    linarith [Real.add_one_lt_exp hdiff_ne]
  have hmul_exp : (1 - 1 / (S : ℝ)) * (1 + (x - 1 / (S : ℝ)) * L) <
      (1 - 1 / (S : ℝ)) ^ (x * (S : ℝ)) := by
    calc (1 - 1 / (S : ℝ)) * (1 + (x - 1 / (S : ℝ)) * L)
        < (1 - 1 / (S : ℝ)) * Real.exp ((x - 1 / (S : ℝ)) * L) :=
          mul_lt_mul_of_pos_left htan_exp hq_pos
      _ = Real.exp ((1 / (S : ℝ)) * L + (x - 1 / (S : ℝ)) * L) := by
          rw [← hexp_base, ← Real.exp_add]
      _ = Real.exp (Real.log (1 - 1 / (S : ℝ)) * (x * (S : ℝ))) := by
          congr 1; dsimp [L]; ring
      _ = (1 - 1 / (S : ℝ)) ^ (x * (S : ℝ)) := by
          rw [← Real.rpow_def_of_pos hq_pos]
  rw [Real.log_pow]
  have hid : (1 - 1 / (S : ℝ)) * (1 + (x - 1 / (S : ℝ)) * L) =
      1 - (1 / (S : ℝ) +
        (-(1 - 1 / (S : ℝ)) * ((S : ℝ) * Real.log (1 - 1 / (S : ℝ)))) * (x - 1 / (S : ℝ))) := by
    dsimp [L]; ring
  linarith

private lemma one_sub_inv_bounds {S : ℕ} (hS : 1 < S) :
    0 < 1 - 1 / (S : ℝ) ∧ 1 - 1 / (S : ℝ) < 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  refine ⟨?_, ?_⟩
  · rw [sub_pos, div_lt_one hSpos]; exact h1ltS
  · linarith [div_pos zero_lt_one hSpos]

private lemma contraction_rate_bounds {S : ℕ} (hS : 1 < S) :
    0 < -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S) ∧
      -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S) < 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  obtain ⟨hq_pos, hq_lt_one⟩ := one_sub_inv_bounds hS
  refine ⟨?_, neg_one_sub_inv_mul_log_pow_lt_one hS⟩
  have hlog_neg : Real.log (1 - 1 / (S : ℝ)) < 0 := Real.log_neg hq_pos hq_lt_one
  have hprod_neg : (1 - 1 / (S : ℝ)) * ((S : ℝ) * Real.log (1 - 1 / (S : ℝ))) < 0 :=
    mul_neg_of_pos_of_neg hq_pos (mul_neg_of_pos_of_neg hSpos hlog_neg)
  have hr_eq : -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S) =
      -((1 - 1 / (S : ℝ)) * ((S : ℝ) * Real.log (1 - 1 / (S : ℝ)))) := by
    rw [Real.log_pow]; ring
  rw [hr_eq]; exact neg_pos.mpr hprod_neg

/-- Strict monotone decrease of $a_{S, i}$ in $i$ for fixed $S > 1$. -/
theorem coeffSeq_strictAnti {S : ℕ} (hS : 1 < S) : StrictAnti (coeffSeq S) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  obtain ⟨hq_pos, hq_lt_one⟩ := one_sub_inv_bounds hS
  obtain ⟨hr_pos, hr_lt_one⟩ := contraction_rate_bounds hS
  set q : ℝ := 1 - 1 / (S : ℝ)
  set r : ℝ := -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S)
  have hgt_all : ∀ i : ℕ, 1 / (S : ℝ) < coeffSeq S i := by
    intro i
    induction i with
    | zero =>
      rw [coeffSeq_zero, div_lt_one hSpos]; exact h1ltS
    | succ i ih =>
      rw [coeffSeq_succ]
      have hexp_gt : 1 < coeffSeq S i * (S : ℝ) := by
        have := (div_lt_iff₀ hSpos).mp ih; linarith
      have hrpow_lt : (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ)) < 1 - 1 / (S : ℝ) := by
        calc (1 - 1 / (S : ℝ)) ^ (coeffSeq S i * (S : ℝ))
            < (1 - 1 / (S : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt_one hexp_gt
          _ = 1 - 1 / (S : ℝ) := Real.rpow_one _
      linarith
  refine strictAnti_nat_of_succ_lt fun i ↦ ?_
  have hi := hgt_all i
  have htan := one_sub_rpow_lt_tangent hS hi
  have hr_mul : r * (coeffSeq S i - 1 / (S : ℝ)) < coeffSeq S i - 1 / (S : ℝ) := by
    nlinarith
  rw [coeffSeq_succ]
  dsimp [r] at htan hr_mul
  linarith

/-- **Lemma 2.2**: for fixed $S > 1$,
$\lim_{i \to \infty} a_{S, i} = 1 / S$. -/
theorem tendsto_coeffSeq {S : ℕ} (hS : 1 < S) :
    Tendsto (coeffSeq S) atTop (𝓝 (1 / (S : ℝ))) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  obtain ⟨hq_pos, _⟩ := one_sub_inv_bounds hS
  obtain ⟨hr_pos, hr_lt_one⟩ := contraction_rate_bounds hS
  set r : ℝ := -(1 - 1 / (S : ℝ)) * Real.log ((1 - 1 / (S : ℝ)) ^ S)
  have hgeom_bound : ∀ i : ℕ, coeffSeq S i - 1 / (S : ℝ) ≤ r ^ i * (1 - 1 / (S : ℝ)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hge := one_div_le_coeffSeq hS i
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hsucc_eq : coeffSeq S (i + 1) = 1 / (S : ℝ) := by
          rw [coeffSeq_succ, ← heq, one_div_mul_cancel hSpos.ne', Real.rpow_one]
          ring
        rw [hsucc_eq, sub_self]
        exact mul_nonneg (pow_nonneg hr_pos.le _) hq_pos.le
      · have htan := one_sub_rpow_lt_tangent hS hlt
        rw [coeffSeq_succ, pow_succ']
        have hmul : r * (coeffSeq S i - 1 / (S : ℝ)) ≤ r * (r ^ i * (1 - 1 / (S : ℝ))) :=
          mul_le_mul_of_nonneg_left ih hr_pos.le
        dsimp [r] at htan hmul
        linarith
  have hdiff_lim : Tendsto (fun i : ℕ ↦ coeffSeq S i - 1 / (S : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ sub_nonneg.mpr (one_div_le_coeffSeq hS i)) hgeom_bound ?_
    have hpow : Tendsto (fun i : ℕ ↦ r ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
    simpa only [zero_mul] using hpow.mul_const (1 - 1 / (S : ℝ))
  have hadd := hdiff_lim.add_const (1 / (S : ℝ))
  simpa only [sub_add_cancel, zero_add] using hadd

/-! ### 2. Proposition 2.3 Upper Bound, Large-$k$ Limit, and Index-Shift Counterexample -/

/-- **Proposition 2.3 (`\label{prop:exact_exp_limit}`, levelwise induction)**: for `1 < S` and any
valid level `m + 1 ≤ k - 1`, $\mathbb{E}[X_{m + 1}] \le a_{S, m} S$. -/
theorem expectedActiveCount_le_coeffSeq {S k m : ℕ} (hS : 1 < S) (hm : m + 1 ≤ k - 1) :
    expectedActiveCount S k (m + 1) ≤ coeffSeq S m * (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  obtain ⟨hq_pos, hq_lt_one⟩ := one_sub_inv_bounds hS
  set q : ℝ := 1 - 1 / (S : ℝ)
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (t * Real.log q)) :=
      convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (Real.log q))
    let N : ℝ := (Fintype.card (DescendancyDiagram S k) : ℝ)
    have hNpos : 0 < N := by dsimp [N]; exact_mod_cast card_descendancyDiagram_pos S k
    have hjensen := hconv.map_sum_le
      (t := (Finset.univ : Finset (DescendancyDiagram S k)))
      (w := fun _ ↦ N⁻¹)
      (p := fun D ↦ (activeCount D (m + 1) : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hNpos.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hNpos.ne')
      (fun _ _ ↦ Set.mem_univ _)
    have hsum_eq : (∑ D : DescendancyDiagram S k, N⁻¹ • (activeCount D (m + 1) : ℝ)) =
        expectedActiveCount S k (m + 1) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, expectedActiveCount_def, div_eq_inv_mul, N]
    have hrhs_eq :
        (∑ D : DescendancyDiagram S k, N⁻¹ • Real.exp ((activeCount D (m + 1) : ℝ) * Real.log q)) =
          (∑ D : DescendancyDiagram S k, q ^ activeCount D (m + 1)) / N := by
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
    rw [hsum_eq, hrhs_eq, mul_comm, ← Real.rpow_def_of_pos hq_pos] at hjensen
    have hmon : q ^ (coeffSeq S m * (S : ℝ)) ≤ q ^ expectedActiveCount S k (m + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt_one.le (ih (by omega))
    rw [expectedActiveCount_succ_eq hm1 hm, ← Finset.sum_div]
    have hnum : (∑ D : DescendancyDiagram S k, ((S : ℝ) - (S : ℝ) * q ^ activeCount D (m + 1))) =
        (S : ℝ) * N - (S : ℝ) * (∑ D : DescendancyDiagram S k, q ^ activeCount D (m + 1)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, N, mul_comm]
    have hq_avg : N * q ^ (coeffSeq S m * (S : ℝ)) ≤
        ∑ D : DescendancyDiagram S k, q ^ activeCount D (m + 1) := by
      have h1 := (le_div_iff₀ hNpos).mp (le_trans hmon hjensen)
      linarith
    have hq_sum : (S : ℝ) * (N * q ^ (coeffSeq S m * (S : ℝ))) ≤
        (S : ℝ) * (∑ D : DescendancyDiagram S k, q ^ activeCount D (m + 1)) :=
      mul_le_mul_of_nonneg_left hq_avg hSpos.le
    rw [hnum, div_le_iff₀ hNpos, coeffSeq_succ]
    dsimp [q] at hq_sum
    nlinarith

/-- **Proposition 2.3 (`\label{prop:exact_exp_limit}`, repaired sharp statement)**: for `1 < S` and
`2 ≤ k`, the expected number of surviving top-level ancestors satisfies
$$A(S, k) \le a_{S, k - 2} S.$$ -/
theorem expectedSurvivingAncestors_le_coeffSeq {S k : ℕ} (hS : 1 < S) (hk : 2 ≤ k) :
    expectedSurvivingAncestors S k ≤ coeffSeq S (k - 2) * (S : ℝ) := by
  rw [expectedSurvivingAncestors_def]
  have heq : k - 1 = (k - 2) + 1 := by omega
  rw [heq]
  exact expectedActiveCount_le_coeffSeq hS (by omega)

/-- **Large-$k$ ancestor collapse limit (Section 2.2, line 327)**: for fixed $S > 1$,
$$\lim_{k \to \infty} A(S, k) = 1.$$ -/
theorem tendsto_expectedSurvivingAncestors_atTop {S : ℕ} (hS : 1 < S) :
    Tendsto (fun k : ℕ ↦ expectedSurvivingAncestors S k) atTop (𝓝 1) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hshift : Tendsto (fun k : ℕ ↦ k - 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b + 2, fun k hk ↦ by omega⟩
  have hupp : Tendsto (fun k : ℕ ↦ coeffSeq S (k - 2) * (S : ℝ)) atTop (𝓝 1) := by
    have hlim := ((tendsto_coeffSeq hS).comp hshift).mul_const (S : ℝ)
    have h1 : (1 / (S : ℝ)) * (S : ℝ) = 1 := one_div_mul_cancel hSpos.ne'
    rwa [h1] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k _
    exact one_le_expectedSurvivingAncestors (by omega : 1 ≤ S) k
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact expectedSurvivingAncestors_le_coeffSeq hS hk

/-- **Counterexample to literal Proposition 2.3 ($A(S, k) \le a_{S, k} S$)**: at $S = 3$ and
$k = 3$, $A(3, 3) = 19/9 = a_{3, 1} \cdot 3 > a_{3, 3} \cdot 3$. -/
theorem not_expectedSurvivingAncestors_le_coeffSeq_three_three :
    ¬ expectedSurvivingAncestors 3 3 ≤ coeffSeq 3 3 * (3 : ℝ) := by
  have ha1 : coeffSeq 3 1 * (3 : ℝ) = 19 / 9 := by
    rw [coeffSeq_succ, coeffSeq_zero, one_mul, Real.rpow_natCast]
    norm_num
  have hlt : coeffSeq 3 3 < coeffSeq 3 1 := coeffSeq_strictAnti (by norm_num) (by norm_num : 1 < 3)
  rw [expectedSurvivingAncestors_three_three]
  linarith

/-! ### 3. Weighted Descendancy Diagrams and Lemma 2.6 -/

/-- Levelwise parent-selection probability distributions `(p_{s, j})` for a $k$-district
descendancy diagram of width $S$. -/
structure LevelParentWeights (S k : ℕ) where
  /-- Probability `prob s j` that a node at level `s.1 + 1` selects node `j : Fin S` at level
  `s.1 + 2` as its parent. -/
  prob : Fin (k - 2) → Fin S → ℝ
  /-- Every parent selection probability is nonnegative. -/
  nonneg : ∀ s j, 0 ≤ prob s j
  /-- At each transition level `s`, parent selection probabilities sum to `1`. -/
  sum_eq_one : ∀ s, ∑ j : Fin S, prob s j = 1

/-- Uniform levelwise parent weights `1 / S` (`1 ≤ S`). -/
noncomputable def uniformLevelParentWeights (S k : ℕ) (hS : 1 ≤ S) : LevelParentWeights S k where
  prob _ _ := 1 / (S : ℝ)
  nonneg _ _ := by positivity
  sum_eq_one _ := by
    have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hSpos.ne']

/-- Probability weight of a descendancy diagram `D` under independent parent draws from
`w : LevelParentWeights S k`. -/
noncomputable def diagramWeight {S k : ℕ} (w : LevelParentWeights S k)
    (D : DescendancyDiagram S k) : ℝ :=
  ∏ s : Fin (k - 2), ∏ u : Fin S, w.prob s (D.parent s u)

theorem diagramWeight_def {S k : ℕ} (w : LevelParentWeights S k) (D : DescendancyDiagram S k) :
    diagramWeight w D = ∏ s : Fin (k - 2), ∏ u : Fin S, w.prob s (D.parent s u) := rfl

/-- Every diagram weight is nonnegative. -/
theorem diagramWeight_nonneg {S k : ℕ} (w : LevelParentWeights S k)
    (D : DescendancyDiagram S k) : 0 ≤ diagramWeight w D :=
  Finset.prod_nonneg fun s _ ↦ Finset.prod_nonneg fun u _ ↦ w.nonneg s (D.parent s u)

/-- Diagram weights sum to `1` over `DescendancyDiagram S k`. -/
theorem sum_diagramWeight_eq_one {S k : ℕ} (w : LevelParentWeights S k) :
    ∑ D : DescendancyDiagram S k, diagramWeight w D = 1 := by
  have heq : ∑ D : DescendancyDiagram S k, diagramWeight w D =
      ∑ p : Fin (k - 2) → Fin S → Fin S, ∏ s : Fin (k - 2), ∏ u : Fin S, w.prob s (p s u) :=
    Equiv.sum_comp (descendancyDiagramEquiv S k)
      (fun p ↦ ∏ s : Fin (k - 2), ∏ u : Fin S, w.prob s (p s u))
  rw [heq, ← Fintype.prod_sum (fun (s : Fin (k - 2)) (f : Fin S → Fin S) ↦
    ∏ u : Fin S, w.prob s (f u))]
  refine Finset.prod_eq_one fun s _ ↦ ?_
  rw [← Fintype.prod_sum (fun (_ : Fin S) (j : Fin S) ↦ w.prob s j)]
  exact Finset.prod_eq_one fun u _ ↦ w.sum_eq_one s

/-- Under `uniformLevelParentWeights`, every diagram has weight `(Fintype.card _)⁻¹`. -/
theorem diagramWeight_uniformLevelParentWeights_eq {S k : ℕ} (hS : 1 ≤ S)
    (D : DescendancyDiagram S k) :
    diagramWeight (uniformLevelParentWeights S k hS) D =
      (Fintype.card (DescendancyDiagram S k) : ℝ)⁻¹ := by
  rw [diagramWeight_def, uniformLevelParentWeights]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    card_descendancyDiagram, Nat.cast_pow, one_div, inv_pow, mul_comm S (k - 2)]

/-- Event probability on `DescendancyDiagram S k` under `w : LevelParentWeights S k`. -/
noncomputable def weightedDiagramProb {S k : ℕ} (w : LevelParentWeights S k)
    (P : DescendancyDiagram S k → Prop) [DecidablePred P] : ℝ :=
  ∑ D ∈ Finset.univ.filter P, diagramWeight w D

theorem weightedDiagramProb_def {S k : ℕ} (w : LevelParentWeights S k)
    (P : DescendancyDiagram S k → Prop) [DecidablePred P] :
    weightedDiagramProb w P = ∑ D ∈ Finset.univ.filter P, diagramWeight w D := rfl

/-- Conditional expectation $\mathbb{E}_w[X_j \mid X_i = t]$ under `w : LevelParentWeights S k`. -/
noncomputable def weightedCondExpActiveCount {S k : ℕ} (w : LevelParentWeights S k)
    (j i t : ℕ) : ℝ :=
  (∑ D ∈ Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t),
      diagramWeight w D * (activeCount D j : ℝ)) /
    weightedDiagramProb w (fun D ↦ activeCount D i = t)

theorem weightedCondExpActiveCount_def {S k : ℕ} (w : LevelParentWeights S k) (j i t : ℕ) :
    weightedCondExpActiveCount w j i t =
      (∑ D ∈ Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t),
        diagramWeight w D * (activeCount D j : ℝ)) /
      weightedDiagramProb w (fun D ↦ activeCount D i = t) := rfl

/-- Truncated level parent weights on the bottom `m` transitions (`m ≤ k - 2`). -/
def truncateLevelParentWeights {S k m : ℕ} (hm : m ≤ k - 2) (w : LevelParentWeights S k) :
    LevelParentWeights S (m + 2) where
  prob s := w.prob ⟨s.1, by omega⟩
  nonneg s j := w.nonneg ⟨s.1, by omega⟩ j
  sum_eq_one s := w.sum_eq_one ⟨s.1, by omega⟩

private lemma diagramWeight_split {S k m : ℕ} (hm : m ≤ k - 2) (w : LevelParentWeights S k)
    (D : DescendancyDiagram S k) :
    diagramWeight w D =
      diagramWeight (truncateLevelParentWeights hm w) (truncateDiagram hm D) *
        ∏ r : Fin (k - 2 - m), ∏ u : Fin S,
          w.prob ⟨m + r.1, by omega⟩ (D.parent ⟨m + r.1, by omega⟩ u) := by
  rw [diagramWeight_def, diagramWeight_def]
  let e : Fin (k - 2) ≃ Fin m ⊕ Fin (k - 2 - m) :=
    (finCongr (by omega : k - 2 = m + (k - 2 - m))).trans finSumFinEquiv.symm
  rw [← Equiv.prod_comp e.symm (fun s ↦ ∏ u : Fin S, w.prob s (D.parent s u)),
    Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have he : e.symm (Sum.inl s) = ⟨s.1, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]
    rw [he]
    rfl
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have he : e.symm (Sum.inr r) = ⟨m + r.1, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]
    rw [he]

private lemma diagramWeight_step {S m : ℕ} (w : LevelParentWeights S (m + 3))
    (D : DescendancyDiagram S (m + 3)) :
    diagramWeight w D =
      diagramWeight (truncateLevelParentWeights (by omega : m ≤ (m + 3) - 2) w)
          (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) *
        ∏ u : Fin S, w.prob ⟨m, by omega⟩ (D.parent ⟨m, by omega⟩ u) := by
  have h := diagramWeight_split (by omega : m ≤ (m + 3) - 2) w D
  have htail :
      (∏ r : Fin ((m + 3) - 2 - m), ∏ u : Fin S,
        w.prob ⟨m + r.1, by omega⟩ (D.parent ⟨m + r.1, by omega⟩ u)) =
      ∏ u : Fin S, w.prob ⟨m, by omega⟩ (D.parent ⟨m, by omega⟩ u) := by
    let e : Fin ((m + 3) - 2 - m) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, by omega⟩, fun r ↦ Fin.ext (by have := r.isLt; dsimp; omega),
        fun _ ↦ rfl⟩
    rw [← Equiv.prod_comp e.symm (fun r : Fin ((m + 3) - 2 - m) ↦
      ∏ u : Fin S, w.prob ⟨m + r.1, by omega⟩ (D.parent ⟨m + r.1, by omega⟩ u))]
    rw [Fintype.prod_unique]
    simp [e]
  rwa [htail] at h

private lemma sum_weighted_card_image_eq {S : ℕ} (p : Fin S → ℝ)
    (hp_sum : ∑ j : Fin S, p j = 1) (U : Finset (Fin S)) :
    ∑ f : Fin S → Fin S, (∏ u : Fin S, p (f u)) * ((U.image f).card : ℝ) =
      ∑ j : Fin S, (1 - (1 - p j) ^ U.card) := by
  have hind : ∀ f : Fin S → Fin S,
      ((U.image f).card : ℝ) = ∑ j : Fin S, (1 - if ∀ u ∈ U, f u ≠ j then (1 : ℝ) else 0) := by
    intro f
    have hcard : ((U.image f).card : ℝ) = ∑ j : Fin S, if j ∈ U.image f then (1 : ℝ) else 0 := by
      have hflt : Finset.univ.filter (fun j : Fin S ↦ j ∈ U.image f) = U.image f := by ext j; simp
      rw [Finset.sum_boole, hflt]
    rw [hcard]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ U.image f
    · have hnot : ¬ ∀ u ∈ U, f u ≠ j := by
        obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hj
        exact fun h ↦ h u huU rfl
      rw [ite_eq_left hj, ite_eq_right hnot, sub_zero]
    · have hall : ∀ u ∈ U, f u ≠ j := fun u huU heq ↦ hj (Finset.mem_image.mpr ⟨u, huU, heq⟩)
      rw [ite_eq_right hj, ite_eq_left hall, sub_self]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have htot : ∑ f : Fin S → Fin S, ∏ u : Fin S, p (f u) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin S) (x : Fin S) ↦ p x)]
    exact Finset.prod_eq_one fun _ _ ↦ hp_sum
  rw [htot]
  congr 1
  have havoid :
      (∑ f : Fin S → Fin S, (∏ u : Fin S, p (f u)) * if ∀ u ∈ U, f u ≠ j then (1 : ℝ) else 0) =
        ∑ f : Fin S → Fin S, ∏ u : Fin S,
          if u ∈ U then (if f u ≠ j then p (f u) else 0) else p (f u) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hall : ∀ u ∈ U, f u ≠ j
    · rw [ite_eq_left hall, mul_one]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      split_ifs with hu hne
      · rfl
      · exact (hne (hall u hu)).elim
      · rfl
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall
      obtain ⟨u₀, hu₀U, hu₀_eq⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      simp [hu₀U, hu₀_eq]
  rw [havoid, ← Fintype.prod_sum (fun (u : Fin S) (x : Fin S) ↦
    if u ∈ U then (if x ≠ j then p x else 0) else p x)]
  have hfactor : ∀ u : Fin S,
      (∑ x : Fin S, if u ∈ U then (if x ≠ j then p x else 0) else p x) =
        if u ∈ U then 1 - p j else 1 := by
    intro u
    split_ifs with hu
    · have hsum_ne : (∑ x : Fin S, if x ≠ j then p x else 0) + p j = ∑ x : Fin S, p x := by
        rw [← Finset.sum_erase_add Finset.univ p (Finset.mem_univ j), Finset.sum_ite]
        simp [Finset.filter_ne']
      linarith [hp_sum]
    · exact hp_sum
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp

/-- **Lemma 2.6 (`\label{lem:unif}`, core convexity inequality)**: for `1 ≤ S`, `1 ≤ a`, and any
probability vector `p : Fin S → ℝ`,
$$\sum_{j = 1}^S \bigl(1 - (1 - p_j)^a\bigr) \le
S \left(1 - \left(1 - \frac{1}{S}\right)^a\right).$$ -/
theorem sum_one_sub_one_sub_pow_le {S a : ℕ} (hS : 1 ≤ S) (p : Fin S → ℝ)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin S, p j = 1) :
    ∑ j : Fin S, (1 - (1 - p j) ^ a) ≤
      (S : ℝ) * (1 - (1 - 1 / (S : ℝ)) ^ a) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hp_le_one : ∀ j : Fin S, p j ≤ 1 := fun j ↦ by
    calc p j ≤ ∑ i : Fin S, p i :=
          Finset.single_le_sum (fun i _ ↦ hp_nonneg i) (Finset.mem_univ j)
      _ = 1 := hp_sum
  have haff : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ 1 - x) :=
    (convexOn_const (1 : ℝ) (convex_Icc (0 : ℝ) 1)).sub (concaveOn_id (convex_Icc (0 : ℝ) 1))
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (1 - x) ^ a) :=
    haff.pow (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) ↦ sub_nonneg.mpr hx.2) a
  have hjensen := hconv.map_sum_le
    (t := (Finset.univ : Finset (Fin S)))
    (w := fun _ ↦ (S : ℝ)⁻¹)
    (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hSpos.le)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hSpos.ne')
    (fun j _ ↦ ⟨hp_nonneg j, hp_le_one j⟩)
  have havg : (∑ j : Fin S, (S : ℝ)⁻¹ • p j) = 1 / (S : ℝ) := by
    rw [← Finset.smul_sum, hp_sum, smul_eq_mul, mul_one, one_div]
  rw [havg] at hjensen
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmul : (S : ℝ) * (1 - 1 / (S : ℝ)) ^ a ≤ ∑ j : Fin S, (1 - p j) ^ a := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hSpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul] at h1
  linarith

/-- **Lemma 2.6 (`\label{lem:unif}`, Uniform descendancy minimizes ancestor collapse)**: for
`1 ≤ i`, `i + 1 ≤ k - 1`, and any levelwise parent-weight assignment `w : LevelParentWeights S k`,
$$\mathbb{E}_w[Y_{i + 1} \mid Y_i = a] \le \mathbb{E}[X_{i + 1} \mid X_i = a].$$ -/
theorem weightedCondExpActiveCount_succ_le_uniform {S k i a : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k - 1)
    (w : LevelParentWeights S k)
    (hw_pos : 0 < weightedDiagramProb w (fun D ↦ activeCount D i = a))
    (hu_pos : 0 < uniformDiagramProb S k (fun D ↦ activeCount D i = a)) :
    weightedCondExpActiveCount w (i + 1) i a ≤ uniformCondExpActiveCount S k (i + 1) i a := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hzero : ∀ D : DescendancyDiagram 0 k, ∀ r, activeCount D r = 0 := by
      intro D r; simp [activeCount_def, activeNodes_def]
    simp [weightedCondExpActiveCount_def, uniformCondExpActiveCount_def, hzero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hm_split : m + 1 ≤ k - 2 := by omega
  let w₁ : LevelParentWeights S (m + 3) := truncateLevelParentWeights hm_split w
  let tailSum : ℝ :=
    ∑ rest : Fin (k - 2 - (m + 1)) → Fin S → Fin S,
      ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (rest r u)
  have htail_eq : tailSum = 1 := by
    dsimp [tailSum]
    rw [← Fintype.prod_sum (fun (r : Fin (k - 2 - (m + 1))) (f : Fin S → Fin S) ↦
      ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (f u))]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [← Fintype.prod_sum (fun (_ : Fin S) (j : Fin S) ↦ w.prob ⟨m + 1 + r.1, by omega⟩ j)]
    exact Finset.prod_eq_one fun u _ ↦ w.sum_eq_one _
  have hden_split :
      weightedDiagramProb w (fun D ↦ activeCount D (m + 1) = a) =
        weightedDiagramProb w₁ (fun D₁ ↦ activeCount D₁ (m + 1) = a) := by
    rw [weightedDiagramProb_def, weightedDiagramProb_def, Finset.sum_filter, Finset.sum_filter]
    have heq : (∑ D : DescendancyDiagram S k,
          if activeCount D (m + 1) = a then diagramWeight w D else 0) =
        ∑ p : DescendancyDiagram S (m + 3) × (Fin (k - 2 - (m + 1)) → Fin S → Fin S),
          if activeCount p.1 (m + 1) = a then
            diagramWeight w₁ p.1 *
              ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (p.2 r u)
          else 0 := by
      rw [← Equiv.sum_comp (splitDiagramEquiv S hm_split) (fun p ↦
        if activeCount p.1 (m + 1) = a then
          diagramWeight w₁ p.1 *
            ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (p.2 r u)
        else 0)]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      simp only [splitDiagramEquiv_fst, splitDiagramEquiv_snd,
        activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1)]
      dsimp [w₁]
      rw [diagramWeight_split hm_split w D]
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ D₁ : DescendancyDiagram S (m + 3),
        (∑ rest : Fin (k - 2 - (m + 1)) → Fin S → Fin S,
          if activeCount D₁ (m + 1) = a then
            diagramWeight w₁ D₁ *
              ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (rest r u)
          else 0) =
        if activeCount D₁ (m + 1) = a then diagramWeight w₁ D₁ else 0 := by
      intro D₁; split_ifs with hD₁
      · rw [← Finset.mul_sum, show (∑ rest : Fin (k - 2 - (m + 1)) → Fin S → Fin S,
          ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (rest r u)) =
          tailSum from rfl, htail_eq, mul_one]
      · simp
    simp_rw [hinner]
  have hnum_split :
      (∑ D ∈ Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = a),
          diagramWeight w D * (activeCount D (m + 1 + 1) : ℝ)) =
        ∑ D₁ ∈ Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = a),
          diagramWeight w₁ D₁ * (activeCount D₁ (m + 2) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have heq : (∑ D : DescendancyDiagram S k,
          if activeCount D (m + 1) = a then
            diagramWeight w D * (activeCount D (m + 1 + 1) : ℝ) else 0) =
        ∑ p : DescendancyDiagram S (m + 3) × (Fin (k - 2 - (m + 1)) → Fin S → Fin S),
          if activeCount p.1 (m + 1) = a then
            (diagramWeight w₁ p.1 * (activeCount p.1 (m + 2) : ℝ)) *
              ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (p.2 r u)
          else 0 := by
      rw [← Equiv.sum_comp (splitDiagramEquiv S hm_split) (fun p ↦
        if activeCount p.1 (m + 1) = a then
          (diagramWeight w₁ p.1 * (activeCount p.1 (m + 2) : ℝ)) *
            ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (p.2 r u)
        else 0)]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      simp only [splitDiagramEquiv_fst, splitDiagramEquiv_snd,
        activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1),
        activeCount_truncateDiagram hm_split D (by omega : m + 2 ≤ m + 1 + 1)]
      dsimp [w₁]
      rw [diagramWeight_split hm_split w D]
      split_ifs <;> ring
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ D₁ : DescendancyDiagram S (m + 3),
        (∑ rest : Fin (k - 2 - (m + 1)) → Fin S → Fin S,
          if activeCount D₁ (m + 1) = a then
            (diagramWeight w₁ D₁ * (activeCount D₁ (m + 2) : ℝ)) *
              ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (rest r u)
          else 0) =
        if activeCount D₁ (m + 1) = a then
          diagramWeight w₁ D₁ * (activeCount D₁ (m + 2) : ℝ) else 0 := by
      intro D₁; split_ifs with hD₁
      · rw [← Finset.mul_sum, show (∑ rest : Fin (k - 2 - (m + 1)) → Fin S → Fin S,
          ∏ r : Fin (k - 2 - (m + 1)), ∏ u : Fin S, w.prob ⟨m + 1 + r.1, by omega⟩ (rest r u)) =
          tailSum from rfl, htail_eq, mul_one]
      · simp
    simp_rw [hinner]
  let w₀ : LevelParentWeights S (m + 2) :=
    truncateLevelParentWeights (by omega : m ≤ (m + 3) - 2) w₁
  let p_step : Fin S → ℝ := w.prob ⟨m, by omega⟩
  have hstep_den :
      weightedDiagramProb w₁ (fun D₁ ↦ activeCount D₁ (m + 1) = a) =
        weightedDiagramProb w₀ (fun D₀ ↦ activeCount D₀ (m + 1) = a) := by
    rw [weightedDiagramProb_def, weightedDiagramProb_def, Finset.sum_filter, Finset.sum_filter]
    have heq : (∑ D₁ : DescendancyDiagram S (m + 3),
          if activeCount D₁ (m + 1) = a then diagramWeight w₁ D₁ else 0) =
        ∑ q : DescendancyDiagram S (m + 2) × (Fin S → Fin S),
          if activeCount q.1 (m + 1) = a then
            diagramWeight w₀ q.1 * ∏ u : Fin S, p_step (q.2 u)
          else 0 := by
      rw [← Equiv.sum_comp (stepDiagramEquiv S m) (fun q ↦
        if activeCount q.1 (m + 1) = a then
          diagramWeight w₀ q.1 * ∏ u : Fin S, p_step (q.2 u)
        else 0)]
      refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
      simp only [stepDiagramEquiv_fst, stepDiagramEquiv_snd,
        activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl]
      dsimp [w₀, p_step]
      rw [diagramWeight_step w₁ D₁]
      rfl
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ D₀ : DescendancyDiagram S (m + 2),
        (∑ f : Fin S → Fin S, if activeCount D₀ (m + 1) = a then
            diagramWeight w₀ D₀ * ∏ u : Fin S, p_step (f u) else 0) =
          if activeCount D₀ (m + 1) = a then diagramWeight w₀ D₀ else 0 := by
      intro D₀; split_ifs with hD₀
      · rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin S) (j : Fin S) ↦ p_step j)]
        have hprod1 : (∏ _ : Fin S, ∑ j : Fin S, p_step j) = 1 :=
          Finset.prod_eq_one fun _ _ ↦ w.sum_eq_one _
        rw [hprod1, mul_one]
      · simp
    simp_rw [hinner]
  have hstep_num :
      (∑ D₁ ∈ Finset.univ.filter
          (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = a),
          diagramWeight w₁ D₁ * (activeCount D₁ (m + 2) : ℝ)) =
        weightedDiagramProb w₀ (fun D₀ ↦ activeCount D₀ (m + 1) = a) *
          ∑ j : Fin S, (1 - (1 - p_step j) ^ a) := by
    rw [Finset.sum_filter]
    have heq : (∑ D₁ : DescendancyDiagram S (m + 3),
          if activeCount D₁ (m + 1) = a then
            diagramWeight w₁ D₁ * (activeCount D₁ (m + 2) : ℝ) else 0) =
        ∑ q : DescendancyDiagram S (m + 2) × (Fin S → Fin S),
          if activeCount q.1 (m + 1) = a then
            diagramWeight w₀ q.1 * ((∏ u : Fin S, p_step (q.2 u)) *
              (((activeNodes q.1 (m + 1)).image q.2).card : ℝ))
          else 0 := by
      rw [← Equiv.sum_comp (stepDiagramEquiv S m) (fun q ↦
        if activeCount q.1 (m + 1) = a then
          diagramWeight w₀ q.1 * ((∏ u : Fin S, p_step (q.2 u)) *
            (((activeNodes q.1 (m + 1)).image q.2).card : ℝ))
        else 0)]
      refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
      simp only [stepDiagramEquiv_fst, stepDiagramEquiv_snd,
        activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl]
      dsimp [w₀, p_step]
      rw [diagramWeight_step w₁ D₁, activeCount_def D₁ (m + 2), activeNodes_step_top D₁]
      split_ifs
      · dsimp [w₀, truncateLevelParentWeights, p_step, w₁]; ring
      · rfl
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ D₀ : DescendancyDiagram S (m + 2),
        (∑ f : Fin S → Fin S, if activeCount D₀ (m + 1) = a then
            diagramWeight w₀ D₀ * ((∏ u : Fin S, p_step (f u)) *
              (((activeNodes D₀ (m + 1)).image f).card : ℝ))
          else 0) =
          if activeCount D₀ (m + 1) = a then
            diagramWeight w₀ D₀ * ∑ j : Fin S, (1 - (1 - p_step j) ^ a)
          else 0 := by
      intro D₀; split_ifs with hD₀
      · rw [← Finset.mul_sum,
          sum_weighted_card_image_eq p_step (w.sum_eq_one _) (activeNodes D₀ (m + 1)),
          ← activeCount_def D₀ (m + 1), hD₀]
      · simp
    simp_rw [hinner, ← Finset.sum_filter, ← Finset.sum_mul, weightedDiagramProb_def]
  have hw₀_pos : 0 < weightedDiagramProb w₀ (fun D₀ ↦ activeCount D₀ (m + 1) = a) := by
    rwa [← hstep_den, ← hden_split]
  have hw_eq : weightedCondExpActiveCount w (m + 1 + 1) (m + 1) a =
      ∑ j : Fin S, (1 - (1 - p_step j) ^ a) := by
    rw [weightedCondExpActiveCount_def, hnum_split, hden_split, hstep_num, hstep_den]
    exact mul_div_cancel_left₀ _ hw₀_pos.ne'
  rw [hw_eq, uniformCondExpActiveCount_succ hi hk hu_pos]
  have hle := sum_one_sub_one_sub_pow_le (a := a) hS p_step (w.nonneg _) (w.sum_eq_one _)
  linarith

end Papers.arxiv_2409_19017
