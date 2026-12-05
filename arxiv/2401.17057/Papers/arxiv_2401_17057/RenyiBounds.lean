module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_17057.Defs
public import Papers.arxiv_2401_17057.Conditional
public import Papers.arxiv_2401_17057.RenyiGibbs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Parametric Lower Bounds on $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$

This module formalizes Section III-C, Theorem 3 (`\label{th:GrhoHalpha}`, eqs. (10)–(11),
`main.tex` lines 364–389 and 412–472) of Julien Béguinot and Olivier Rioul, *"What can Information
Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages"* (`arXiv:2401.17057v1`):
- Optimal parametric distributions `subRenyiOptPMF` (`0 < α < 1`, `γ ≥ 0`) and `superRenyiOptPMF`
  (`α > 1`, `γ < 1`, using canonical `max x 0`), their closed-form guessing and Rényi entropies,
  and unconditional and conditional linear Rényi-norm bounds.
- Theorem 3 (`eq:GrhoHalpha<1` and `eq:GrhoHalpha>1`) in both `PMF` form
  (`optimal_lower_bound_GrhoHalpha_of_lt_one_of_optPMF`,
  `optimal_lower_bound_GrhoHalpha_of_one_lt_of_optPMF`) and explicit closed-form parametric form
  (`optimal_lower_bound_GrhoHalpha_of_lt_one`, `optimal_lower_bound_GrhoHalpha_of_one_lt`),
  together with constant-posterior attainment theorems
  (`optimal_lower_bound_GrhoHalpha_of_lt_one_attained`,
  `optimal_lower_bound_GrhoHalpha_of_one_lt_attained`).
- Uniform limits at `γ = 0` and `γ → 0⁺`, Dirac limits (`γ → +∞` for `0 < α < 1`, and
  `γ ∈ [2^(-ρ), 1)` / `γ → 1⁻` for `1 < α`), full entropy-range attainability on `(0, log M)`
  (`0 < α < 1`) and `[0, log M)` (`1 < α`), and a standing-hypothesis non-vacuity witness
  `nonvacuity_renyiBounds`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2401_17057.subRenyiTerm`, `Papers.arxiv_2401_17057.subRenyiDenom`,
  `Papers.arxiv_2401_17057.subRenyiNum`, `Papers.arxiv_2401_17057.subRenyiNorm`,
  `Papers.arxiv_2401_17057.subRenyiOptPMF`
- `Papers.arxiv_2401_17057.guessingEntropy_subRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.renyiEntropy_subRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.renyiNorm_le_subRenyiOpt`,
  `Papers.arxiv_2401_17057.condRenyiNorm_le_subRenyiOpt`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_lt_one_of_optPMF`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_lt_one`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_lt_one_attained`
- `Papers.arxiv_2401_17057.superRenyiTerm`, `Papers.arxiv_2401_17057.superRenyiDenom`,
  `Papers.arxiv_2401_17057.superRenyiNum`, `Papers.arxiv_2401_17057.superRenyiNorm`,
  `Papers.arxiv_2401_17057.superRenyiOptPMF`
- `Papers.arxiv_2401_17057.guessingEntropy_superRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.renyiEntropy_superRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.renyiNorm_ge_superRenyiOpt`,
  `Papers.arxiv_2401_17057.condRenyiNorm_ge_superRenyiOpt`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_one_lt_of_optPMF`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_one_lt`,
  `Papers.arxiv_2401_17057.optimal_lower_bound_GrhoHalpha_of_one_lt_attained`,
  `Papers.arxiv_2401_17057.superRenyiOptPMF_eq_pure_zero_of_two_rpow_neg_le`
- `Papers.arxiv_2401_17057.exists_gamma_renyiEntropy_subRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.exists_gamma_renyiEntropy_superRenyiOptPMF_eq`,
  `Papers.arxiv_2401_17057.nonvacuity_renyiBounds`

## Source correspondence

- Section III-C, Theorem 3, eq. (10) (`\label{eq:GrhoHalpha<1}`, `main.tex` lines 364–376,
  419–423, 445–457): `subRenyiTerm`, `subRenyiDenom`, `subRenyiNum`, `subRenyiNorm`,
  `subRenyiOptPMF`, `guessingEntropy_subRenyiOptPMF_eq`, `renyiEntropy_subRenyiOptPMF_eq`,
  `renyiNorm_le_subRenyiOpt`, `condRenyiNorm_le_subRenyiOpt`,
  `optimal_lower_bound_GrhoHalpha_of_lt_one_of_optPMF`,
  `optimal_lower_bound_GrhoHalpha_of_lt_one`, `optimal_lower_bound_GrhoHalpha_of_lt_one_attained`,
  `exists_gamma_renyiEntropy_subRenyiOptPMF_eq`.
- Section III-C, Theorem 3, eq. (11) (`\label{eq:GrhoHalpha>1}`, `main.tex` lines 377–389,
  425–435, 458–471): `superRenyiTerm`, `superRenyiDenom`, `superRenyiNum`, `superRenyiNorm`,
  `superRenyiOptPMF`, `guessingEntropy_superRenyiOptPMF_eq`, `renyiEntropy_superRenyiOptPMF_eq`,
  `renyiNorm_ge_superRenyiOpt`, `condRenyiNorm_ge_superRenyiOpt`,
  `optimal_lower_bound_GrhoHalpha_of_one_lt_of_optPMF`,
  `optimal_lower_bound_GrhoHalpha_of_one_lt`, `optimal_lower_bound_GrhoHalpha_of_one_lt_attained`,
  `superRenyiOptPMF_eq_pure_zero_of_two_rpow_neg_le`,
  `exists_gamma_renyiEntropy_superRenyiOptPMF_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Optimal Parametric Bounds for `0 < α < 1` -/

section ParametricBoundsSub

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Base term `1 - γ + γ * rankVal i ^ ρ` appearing in the optimal Rényi distribution for
`0 < α < 1`. -/
def subRenyiTerm (ρ γ : ℝ) (i : Fin M) : ℝ := 1 - γ + γ * rankVal i ^ ρ

/-- Definitional unfolding of `subRenyiTerm`. -/
lemma subRenyiTerm_def (ρ γ : ℝ) (i : Fin M) :
    subRenyiTerm ρ γ i = 1 - γ + γ * rankVal i ^ ρ := by rw [subRenyiTerm]

/-- Pointwise evaluation of `subRenyiTerm`. -/
@[simp, grind =]
lemma subRenyiTerm_apply (ρ γ : ℝ) (i : Fin M) :
    subRenyiTerm ρ γ i = 1 - γ + γ * rankVal i ^ ρ := subRenyiTerm_def ρ γ i

private lemma one_le_subRenyiTerm {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (i : Fin M) :
    1 ≤ subRenyiTerm ρ γ i := by
  have hr : 1 ≤ rankVal i ^ ρ := Real.one_le_rpow (one_le_rankVal i) hρ
  calc (1 : ℝ) ≤ 1 + γ * (rankVal i ^ ρ - 1) :=
        le_add_of_nonneg_right (mul_nonneg hγ (sub_nonneg.mpr hr))
    _ = subRenyiTerm ρ γ i := by rw [subRenyiTerm_def]; ring

/-- For `ρ ≥ 0` and `γ ≥ 0`, every term `subRenyiTerm ρ γ i` is strictly positive. -/
theorem subRenyiTerm_pos {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (i : Fin M) :
    0 < subRenyiTerm ρ γ i := lt_of_lt_of_le zero_lt_one (one_le_subRenyiTerm hρ hγ i)

/-- Partition sum `∑ i : Fin M, (1 - γ + γ i^ρ)^(α' - 1)` for `0 < α < 1`. -/
def subRenyiDenom (M : ℕ) (α ρ γ : ℝ) : ℝ :=
  ∑ i : Fin M, subRenyiTerm ρ γ i ^ (holderConj α - 1)

/-- Definitional unfolding of `subRenyiDenom`. -/
lemma subRenyiDenom_def (M : ℕ) (α ρ γ : ℝ) :
    subRenyiDenom M α ρ γ = ∑ i : Fin M, subRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [subRenyiDenom]

/-- Auxiliary power sum `∑ i : Fin M, (1 - γ + γ i^ρ)^(α')` for `0 < α < 1`. -/
def subRenyiNum (M : ℕ) (α ρ γ : ℝ) : ℝ := ∑ i : Fin M, subRenyiTerm ρ γ i ^ holderConj α

/-- Definitional unfolding of `subRenyiNum`. -/
lemma subRenyiNum_def (M : ℕ) (α ρ γ : ℝ) :
    subRenyiNum M α ρ γ = ∑ i : Fin M, subRenyiTerm ρ γ i ^ holderConj α := by
  rw [subRenyiNum]

/-- Normalization constant `c_γ = (subRenyiDenom M α ρ γ)⁻¹` for `0 < α < 1`. -/
def subRenyiNorm (M : ℕ) (α ρ γ : ℝ) : ℝ := (subRenyiDenom M α ρ γ)⁻¹

/-- Definitional unfolding of `subRenyiNorm`. -/
lemma subRenyiNorm_def (M : ℕ) (α ρ γ : ℝ) :
    subRenyiNorm M α ρ γ = (subRenyiDenom M α ρ γ)⁻¹ := by
  rw [subRenyiNorm]

/-- For `[NeZero M]`, `ρ ≥ 0`, and `γ ≥ 0`, `subRenyiDenom M α ρ γ` is strictly positive. -/
theorem subRenyiDenom_pos [NeZero M] (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    0 < subRenyiDenom M α ρ γ :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (subRenyiTerm_pos hρ hγ i) _)
    ⟨0, Finset.mem_univ 0⟩

/-- For `[NeZero M]`, `ρ ≥ 0`, and `γ ≥ 0`, `subRenyiNum M α ρ γ` is strictly positive. -/
theorem subRenyiNum_pos [NeZero M] (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    0 < subRenyiNum M α ρ γ :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (subRenyiTerm_pos hρ hγ i) _)
    ⟨0, Finset.mem_univ 0⟩

/-- For `[NeZero M]`, `ρ ≥ 0`, and `γ ≥ 0`, `subRenyiNorm M α ρ γ` is strictly positive. -/
theorem subRenyiNorm_pos [NeZero M] (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    0 < subRenyiNorm M α ρ γ := inv_pos.mpr (subRenyiDenom_pos α hρ hγ)

/-- The optimal parametric probability mass function `q(i) = c_γ (1 - γ + γ i^ρ)^(α' - 1)` for
`0 < α < 1`, `ρ ≥ 0`, and `γ ≥ 0`. -/
def subRenyiOptPMF [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    PMF (Fin M) :=
  PMF.ofFintype
    (fun i ↦ ENNReal.ofReal (subRenyiNorm M α ρ γ * subRenyiTerm ρ γ i ^ (holderConj α - 1)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (subRenyiNorm_pos (M := M) α hρ hγ).le
          (Real.rpow_nonneg (subRenyiTerm_pos hρ hγ i).le _),
        ← Finset.mul_sum, ← subRenyiDenom_def, subRenyiNorm_def,
        inv_mul_cancel₀ (subRenyiDenom_pos (M := M) α hρ hγ).ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `subRenyiOptPMF`. -/
lemma subRenyiOptPMF_def [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    subRenyiOptPMF (M := M) α hρ hγ =
      PMF.ofFintype
        (fun i ↦ ENNReal.ofReal (subRenyiNorm M α ρ γ * subRenyiTerm ρ γ i ^ (holderConj α - 1)))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (subRenyiNorm_pos (M := M) α hρ hγ).le
              (Real.rpow_nonneg (subRenyiTerm_pos hρ hγ i).le _),
            ← Finset.mul_sum, ← subRenyiDenom_def, subRenyiNorm_def,
            inv_mul_cancel₀ (subRenyiDenom_pos (M := M) α hρ hγ).ne', ENNReal.ofReal_one]) := by
  rw [subRenyiOptPMF]

/-- Pointwise `ℝ≥0∞` evaluation of `subRenyiOptPMF`. -/
@[simp, grind =]
lemma subRenyiOptPMF_apply [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ)
    (i : Fin M) :
    subRenyiOptPMF (M := M) α hρ hγ i =
      ENNReal.ofReal (subRenyiNorm M α ρ γ * subRenyiTerm ρ γ i ^ (holderConj α - 1)) := by
  rw [subRenyiOptPMF_def, PMF.ofFintype_apply]

/-- Real probability mass of `subRenyiOptPMF α hρ hγ` at `i : Fin M`. -/
@[grind =]
theorem prob_subRenyiOptPMF [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ)
    (i : Fin M) :
    prob (subRenyiOptPMF (M := M) α hρ hγ) i =
      subRenyiNorm M α ρ γ * subRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [prob_def, subRenyiOptPMF_apply]
  exact ENNReal.toReal_ofReal <| mul_nonneg (subRenyiNorm_pos (M := M) α hρ hγ).le
    (Real.rpow_nonneg (subRenyiTerm_pos hρ hγ i).le _)

/-- Every outcome of `Fin M` has strictly positive probability under `subRenyiOptPMF α hρ hγ`. -/
theorem prob_subRenyiOptPMF_pos [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ)
    (i : Fin M) : 0 < prob (subRenyiOptPMF (M := M) α hρ hγ) i := by
  rw [prob_subRenyiOptPMF]
  exact mul_pos (subRenyiNorm_pos α hρ hγ) (Real.rpow_pos_of_pos (subRenyiTerm_pos hρ hγ i) _)

/-- For `α < 1`, `ρ ≥ 0`, and `γ ≥ 0`, `subRenyiOptPMF` is nonincreasing. -/
theorem isNonincreasingPMF_subRenyiOptPMF [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsNonincreasingPMF (subRenyiOptPMF (M := M) α hρ hγ) := by
  rw [isNonincreasingPMF_iff]
  intro i j hij; rw [prob_subRenyiOptPMF, prob_subRenyiOptPMF]
  have hmono : subRenyiTerm ρ γ i ≤ subRenyiTerm ρ γ j := by
    rw [subRenyiTerm_def, subRenyiTerm_def]
    linarith [mul_le_mul_of_nonneg_left (rankVal_rpow_mono hρ hij) hγ]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (subRenyiTerm_pos hρ hγ i)
      hmono (holderConj_sub_one_neg_of_lt_one hα1).le)
    (subRenyiNorm_pos α hρ hγ).le

private lemma subRenyiNum_eq (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    subRenyiNum M α ρ γ =
      (1 - γ) * subRenyiDenom M α ρ γ +
        γ * ∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [subRenyiNum_def, subRenyiDenom_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos := subRenyiTerm_pos hρ hγ i
  have hexp : holderConj α = (holderConj α - 1) + 1 := by ring
  have h1 : subRenyiTerm ρ γ i ^ holderConj α =
      subRenyiTerm ρ γ i ^ (holderConj α - 1) * subRenyiTerm ρ γ i := by
    conv_lhs => rw [hexp, Real.rpow_add hpos, Real.rpow_one]
  rw [h1, subRenyiTerm_def]; ring

private lemma subRenyiNum_div_subRenyiDenom_eq [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    subRenyiNum M α ρ γ / subRenyiDenom M α ρ γ =
      1 - γ + γ * guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ hγ) := by
  have hD := (subRenyiDenom_pos (M := M) α hρ hγ).ne'
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ
    (isNonincreasingPMF_subRenyiOptPMF hα1 hρ hγ),
    subRenyiNum_eq α hρ hγ, add_div, mul_div_cancel_right₀ _ hD]
  congr 1; rw [mul_div_assoc, div_eq_inv_mul, ← subRenyiNorm_def, Finset.mul_sum]
  exact congrArg (γ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [prob_subRenyiOptPMF]; ring)

/-- Quotient formula for the `ρ`-guessing entropy of `subRenyiOptPMF` for `α < 1`, `ρ ≥ 0`,
and `γ ≥ 0`. -/
theorem guessingEntropy_subRenyiOptPMF_eq_div [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ hγ) =
      (∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ γ i ^ (holderConj α - 1)) /
        subRenyiDenom M α ρ γ := by
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ
    (isNonincreasingPMF_subRenyiOptPMF hα1 hρ hγ),
    div_eq_inv_mul, ← subRenyiNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [prob_subRenyiOptPMF]; ring

/-- Closed-form parametric `ρ`-guessing entropy of `subRenyiOptPMF` for `0 < α < 1` and `γ > 0`. -/
theorem guessingEntropy_subRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ : 0 < γ) :
    guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ hγ.le) =
      1 + γ⁻¹ * (subRenyiNum M α ρ γ / subRenyiDenom M α ρ γ - 1) := by
  rw [subRenyiNum_div_subRenyiDenom_eq hα1 hρ hγ.le]; have hγ0 : γ ≠ 0 := hγ.ne'; field_simp; ring

private lemma renyiNorm_rpow_subRenyiOptPMF [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) ^ α =
      subRenyiNorm M α ρ γ ^ α * subRenyiNum M α ρ γ := by
  rw [renyiNorm_rpow hα0, subRenyiNum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prob_subRenyiOptPMF, Real.mul_rpow (subRenyiNorm_pos α hρ hγ).le
    (Real.rpow_nonneg (subRenyiTerm_pos hρ hγ i).le _),
    ← Real.rpow_mul (subRenyiTerm_pos hρ hγ i).le,
    holderConj_sub_one hα1.ne, inv_mul_eq_div, ← holderConj_def]

/-- Closed-form parametric Rényi entropy of `subRenyiOptPMF` for `0 < α < 1`. -/
theorem renyiEntropy_subRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    renyiEntropy α (subRenyiOptPMF (M := M) α hρ hγ) =
      holderConj α * Real.log (subRenyiDenom M α ρ γ) +
        (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ) := by
  rw [renyiEntropy_eq_div_log_sum hα0 hα1.ne, ← renyiNorm_rpow hα0,
    renyiNorm_rpow_subRenyiOptPMF hα0 hα1 hρ hγ,
    Real.log_mul (Real.rpow_pos_of_pos (subRenyiNorm_pos α hρ hγ) α).ne'
      (subRenyiNum_pos α hρ hγ).ne',
    Real.log_rpow (subRenyiNorm_pos α hρ hγ), subRenyiNorm_def, Real.log_inv,
    ← one_sub_holderConj hα1.ne]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
  rw [holderConj_def]; field_simp; ring

private lemma subRenyiOpt_linear_bound_eq_self [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (subRenyiNorm M α ρ γ ^ (α - 1) /
        renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) ^ (α - 1)) *
      (1 - γ + γ * guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ hγ)) =
      renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) := by
  let q := subRenyiOptPMF (M := M) α hρ hγ
  have h1 : 1 - γ + γ * guessingEntropy ρ q = subRenyiNorm M α ρ γ * subRenyiNum M α ρ γ := by
    rw [← subRenyiNum_div_subRenyiDenom_eq hα1 hρ hγ, div_eq_inv_mul, subRenyiNorm_def]
  have h2 : subRenyiNorm M α ρ γ ^ (α - 1) * (subRenyiNorm M α ρ γ * subRenyiNum M α ρ γ) =
      renyiNorm α q ^ α := by
    rw [← mul_assoc, ← Real.rpow_add_one (subRenyiNorm_pos α hρ hγ).ne', sub_add_cancel,
      renyiNorm_rpow_subRenyiOptPMF hα0 hα1 hρ hγ]
  rw [h1, div_mul_eq_mul_div, h2, ← Real.rpow_sub (renyiNorm_pos α q)]
  ring_nf; exact Real.rpow_one _

/-- **Unconditional linear Rényi-norm upper bound (`0 < α < 1`)**: for any `p : PMF (Fin M)`,
`renyiNorm α p ≤ (c_γ^(α - 1) / ‖q‖_α^(α - 1)) * (1 - γ + γ * G_ρ(p))`. -/
theorem renyiNorm_le_subRenyiOpt [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) (p : PMF (Fin M)) :
    renyiNorm α p ≤
      (subRenyiNorm M α ρ γ ^ (α - 1) /
          renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) ^ (α - 1)) *
        (1 - γ + γ * guessingEntropy ρ p) := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob p
  let q := subRenyiOptPMF (M := M) α hρ hγ
  have hgibbs := renyiGibbs_norm_le_of_lt_one hα0 hα1 (permPMF p σ) q
    (prob_subRenyiOptPMF_pos α hρ hγ)
  rw [renyiNorm_permPMF] at hgibbs; refine hgibbs.trans_eq ?_
  have hqpow : ∀ i : Fin M,
      prob q i ^ (α - 1) = subRenyiNorm M α ρ γ ^ (α - 1) * subRenyiTerm ρ γ i := fun i ↦ by
    rw [prob_subRenyiOptPMF, Real.mul_rpow (subRenyiNorm_pos α hρ hγ).le
      (Real.rpow_nonneg (subRenyiTerm_pos hρ hγ i).le _),
      ← Real.rpow_mul (subRenyiTerm_pos hρ hγ i).le,
      holderConj_sub_one_mul_sub_one hα1.ne, Real.rpow_one]
  have hsum : ∑ i : Fin M, prob (permPMF p σ) i * prob q i ^ (α - 1) =
      subRenyiNorm M α ρ γ ^ (α - 1) * (1 - γ + γ * guessingEntropy ρ p) := by
    simp_rw [prob_permPMF, hqpow, subRenyiTerm_def]
    have hlin : ∀ i : Fin M,
        prob p (σ i) * (subRenyiNorm M α ρ γ ^ (α - 1) * (1 - γ + γ * rankVal i ^ ρ)) =
          subRenyiNorm M α ρ γ ^ (α - 1) *
            ((1 - γ) * prob p (σ i) + γ * (prob p (σ i) * rankVal i ^ ρ)) := fun _ ↦ by ring
    simp_rw [hlin, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsp : ∑ i : Fin M, prob p (σ i) = 1 := by
      rw [Equiv.Perm.sum_comp σ Finset.univ (prob p) (by simp), sum_prob]
    rw [hsp, mul_one, guessingEntropy_eq_of_antitone_perm hρ p hσ, guessingMomentPerm_def]
  rw [hsum, div_mul_eq_mul_div]

/-- **Conditional linear Rényi-norm upper bound (`0 < α < 1`)**: for a measurable posterior `p`,
`condRenyiNorm α ν p ≤ (c_γ^(α - 1) / ‖q‖_α^(α - 1)) * (1 - γ + γ * condGuessingEntropy ρ ν p)`. -/
theorem condRenyiNorm_le_subRenyiOpt [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    condRenyiNorm α ν p ≤
      (subRenyiNorm M α ρ γ ^ (α - 1) /
          renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) ^ (α - 1)) *
        (1 - γ + γ * condGuessingEntropy ρ ν p) := by
  let C := subRenyiNorm M α ρ γ ^ (α - 1) /
    renyiNorm α (subRenyiOptPMF (M := M) α hρ hγ) ^ (α - 1)
  have hint : Integrable (fun y ↦ C * (1 - γ + γ * guessingEntropy ρ (p y))) ν :=
    ((integrable_const (1 - γ)).add ((hp.integrable_guessingEntropy ρ).const_mul γ)).const_mul C
  calc
    condRenyiNorm α ν p = ∫ y, renyiNorm α (p y) ∂ν := condRenyiNorm_def α ν p
    _ ≤ ∫ y, C * (1 - γ + γ * guessingEntropy ρ (p y)) ∂ν :=
      integral_mono (hp.integrable_renyiNorm hα0) hint
        fun y ↦ renyiNorm_le_subRenyiOpt hα0 hα1 hρ hγ (p y)
    _ = C * (1 - γ + γ * condGuessingEntropy ρ ν p) := by
      rw [integral_const_mul,
        integral_add (integrable_const (1 - γ)) ((hp.integrable_guessingEntropy ρ).const_mul γ),
        integral_const, probReal_univ, one_smul, integral_const_mul, condGuessingEntropy_def]

/-- **Optimal lower bound on $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$ for `0 < α < 1` (`PMF` form)**:
if `H_α(q_{α,ρ,γ}) ≤ H_α(X|Y)` for `γ > 0`, then `G_ρ(q_{α,ρ,γ}) ≤ G_ρ(X|Y)`. -/
theorem optimal_lower_bound_GrhoHalpha_of_lt_one_of_optPMF [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 < γ)
    (hH : renyiEntropy α (subRenyiOptPMF (M := M) α hρ hγ.le) ≤ condRenyiEntropy α ν p) :
    1 + γ⁻¹ * (subRenyiNum M α ρ γ / subRenyiDenom M α ρ γ - 1) ≤
      condGuessingEntropy ρ ν p := by
  let q := subRenyiOptPMF (M := M) α hρ hγ.le
  rw [← guessingEntropy_subRenyiOptPMF_eq hα1 hρ hγ]
  have hcoeff : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
  have hK : renyiNorm α q ≤ condRenyiNorm α ν p := by
    rw [← exp_one_sub_div_mul_renyiEntropy hα0 hα1.ne q,
      ← exp_one_sub_div_mul_condRenyiEntropy ν hp hα0 hα1.ne]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hcoeff.le)
  have hbound :
      (subRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1)) *
        (1 - γ + γ * guessingEntropy ρ q) ≤
      (subRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1)) *
        (1 - γ + γ * condGuessingEntropy ρ ν p) :=
    (subRenyiOpt_linear_bound_eq_self hα0 hα1 hρ hγ.le).trans_le
      (hK.trans (condRenyiNorm_le_subRenyiOpt ν hp hα0 hα1 hρ hγ.le))
  have hC : 0 < subRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1) :=
    div_pos (Real.rpow_pos_of_pos (subRenyiNorm_pos α hρ hγ.le) _)
      (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)
  have hlin := le_of_mul_le_mul_left hbound hC
  exact le_of_mul_le_mul_left (by linarith) hγ

/-- **Optimal lower bound on $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$ for `0 < α < 1` (Theorem 3,
eq. (10))**: closed-form parametric curve for `γ ∈ (0, ∞)`. -/
theorem optimal_lower_bound_GrhoHalpha_of_lt_one [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 < γ)
    (hH : holderConj α * Real.log (subRenyiDenom M α ρ γ) +
        (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ) ≤
      condRenyiEntropy α ν p) :
    1 + γ⁻¹ * (subRenyiNum M α ρ γ / subRenyiDenom M α ρ γ - 1) ≤
      condGuessingEntropy ρ ν p := by
  rw [← renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ hγ.le] at hH
  exact optimal_lower_bound_GrhoHalpha_of_lt_one_of_optPMF ν hp hα0 hα1 hρ hγ hH

/-- Constant posterior `fun _ ↦ subRenyiOptPMF α hρ hγ.le` attains the parametric curve (10)
for `0 < α < 1` and `γ > 0`. -/
theorem optimal_lower_bound_GrhoHalpha_of_lt_one_attained [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ : 0 < γ) :
    condRenyiEntropy α ν (fun _ ↦ subRenyiOptPMF (M := M) α hρ hγ.le) =
        holderConj α * Real.log (subRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ) ∧
      condGuessingEntropy ρ ν (fun _ ↦ subRenyiOptPMF (M := M) α hρ hγ.le) =
        1 + γ⁻¹ * (subRenyiNum M α ρ γ / subRenyiDenom M α ρ γ - 1) := by
  rw [condRenyiEntropy_const, condGuessingEntropy_const]
  exact ⟨renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ hγ.le,
    guessingEntropy_subRenyiOptPMF_eq hα1 hρ hγ⟩

end ParametricBoundsSub

/-! ### Optimal Parametric Bounds for `1 < α` -/

section ParametricBoundsSuper

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

private lemma max_zero_rpow_add_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    max x 0 ^ (a + 1) = max x 0 ^ a * x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [Real.zero_rpow (by linarith), mul_zero]
    · rw [Real.rpow_add hpos, Real.rpow_one]
  · rw [max_eq_right hx.le, Real.zero_rpow (by linarith), Real.zero_rpow ha.ne', zero_mul]

/-- Base term `max (1 - γ * rankVal i ^ ρ) 0` appearing in the optimal Rényi distribution for
`α > 1`. -/
def superRenyiTerm (ρ γ : ℝ) (i : Fin M) : ℝ := max (1 - γ * rankVal i ^ ρ) 0

/-- Definitional unfolding of `superRenyiTerm`. -/
lemma superRenyiTerm_def (ρ γ : ℝ) (i : Fin M) :
    superRenyiTerm ρ γ i = max (1 - γ * rankVal i ^ ρ) 0 := by rw [superRenyiTerm]

/-- Pointwise evaluation of `superRenyiTerm`. -/
@[simp, grind =]
lemma superRenyiTerm_apply (ρ γ : ℝ) (i : Fin M) :
    superRenyiTerm ρ γ i = max (1 - γ * rankVal i ^ ρ) 0 := superRenyiTerm_def ρ γ i

/-- Every term `superRenyiTerm ρ γ i` is nonnegative. -/
theorem superRenyiTerm_nonneg (ρ γ : ℝ) (i : Fin M) : 0 ≤ superRenyiTerm ρ γ i := by
  rw [superRenyiTerm_def]; exact le_max_right _ 0

private lemma superRenyiTerm_zero_pos [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 < superRenyiTerm (M := M) ρ γ 0 := by
  have h0 : rankVal (0 : Fin M) ^ ρ = 1 := by simp
  have hpos : 0 < 1 - γ * rankVal (0 : Fin M) ^ ρ := by rw [h0, mul_one]; linarith
  rw [superRenyiTerm_def, max_eq_left hpos.le]; exact hpos

/-- Partition sum `∑ i : Fin M, (1 - γ i^ρ)_+^(α' - 1)` for `α > 1`. -/
def superRenyiDenom (M : ℕ) (α ρ γ : ℝ) : ℝ :=
  ∑ i : Fin M, superRenyiTerm ρ γ i ^ (holderConj α - 1)

/-- Definitional unfolding of `superRenyiDenom`. -/
lemma superRenyiDenom_def (M : ℕ) (α ρ γ : ℝ) :
    superRenyiDenom M α ρ γ = ∑ i : Fin M, superRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [superRenyiDenom]

/-- Auxiliary power sum `∑ i : Fin M, (1 - γ i^ρ)_+^(α')` for `α > 1`. -/
def superRenyiNum (M : ℕ) (α ρ γ : ℝ) : ℝ :=
  ∑ i : Fin M, superRenyiTerm ρ γ i ^ holderConj α

/-- Definitional unfolding of `superRenyiNum`. -/
lemma superRenyiNum_def (M : ℕ) (α ρ γ : ℝ) :
    superRenyiNum M α ρ γ = ∑ i : Fin M, superRenyiTerm ρ γ i ^ holderConj α := by
  rw [superRenyiNum]

/-- Normalization constant `c_γ = (superRenyiDenom M α ρ γ)⁻¹` for `α > 1`. -/
def superRenyiNorm (M : ℕ) (α ρ γ : ℝ) : ℝ := (superRenyiDenom M α ρ γ)⁻¹

/-- Definitional unfolding of `superRenyiNorm`. -/
lemma superRenyiNorm_def (M : ℕ) (α ρ γ : ℝ) :
    superRenyiNorm M α ρ γ = (superRenyiDenom M α ρ γ)⁻¹ := by
  rw [superRenyiNorm]

/-- For `[NeZero M]` and `γ < 1`, `superRenyiDenom M α ρ γ` is strictly positive. -/
theorem superRenyiDenom_pos [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 < superRenyiDenom M α ρ γ :=
  Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _)
    ⟨0, Finset.mem_univ 0, Real.rpow_pos_of_pos (superRenyiTerm_zero_pos ρ hγ1) _⟩

/-- For `[NeZero M]` and `γ < 1`, `superRenyiNum M α ρ γ` is strictly positive. -/
theorem superRenyiNum_pos [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 < superRenyiNum M α ρ γ :=
  Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _)
    ⟨0, Finset.mem_univ 0, Real.rpow_pos_of_pos (superRenyiTerm_zero_pos ρ hγ1) _⟩

/-- For `[NeZero M]` and `γ < 1`, `superRenyiNorm M α ρ γ` is strictly positive. -/
theorem superRenyiNorm_pos [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    0 < superRenyiNorm M α ρ γ := inv_pos.mpr (superRenyiDenom_pos α ρ hγ1)

/-- The optimal parametric probability mass function `q(i) = c_γ (1 - γ i^ρ)_+^(α' - 1)` for
`α > 1` and `γ < 1`. -/
def superRenyiOptPMF [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) : PMF (Fin M) :=
  PMF.ofFintype
    (fun i ↦ ENNReal.ofReal (superRenyiNorm M α ρ γ * superRenyiTerm ρ γ i ^ (holderConj α - 1)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (superRenyiNorm_pos (M := M) α ρ hγ1).le
          (Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _),
        ← Finset.mul_sum, ← superRenyiDenom_def, superRenyiNorm_def,
        inv_mul_cancel₀ (superRenyiDenom_pos (M := M) α ρ hγ1).ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `superRenyiOptPMF`. -/
lemma superRenyiOptPMF_def [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    superRenyiOptPMF (M := M) α ρ hγ1 =
      PMF.ofFintype
        (fun i ↦
          ENNReal.ofReal (superRenyiNorm M α ρ γ * superRenyiTerm ρ γ i ^ (holderConj α - 1)))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (superRenyiNorm_pos (M := M) α ρ hγ1).le
              (Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _),
            ← Finset.mul_sum, ← superRenyiDenom_def, superRenyiNorm_def,
            inv_mul_cancel₀ (superRenyiDenom_pos (M := M) α ρ hγ1).ne', ENNReal.ofReal_one]) := by
  rw [superRenyiOptPMF]

/-- Pointwise `ℝ≥0∞` evaluation of `superRenyiOptPMF`. -/
@[simp, grind =]
lemma superRenyiOptPMF_apply [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) (i : Fin M) :
    superRenyiOptPMF (M := M) α ρ hγ1 i =
      ENNReal.ofReal (superRenyiNorm M α ρ γ * superRenyiTerm ρ γ i ^ (holderConj α - 1)) := by
  rw [superRenyiOptPMF_def, PMF.ofFintype_apply]

/-- Real probability mass of `superRenyiOptPMF α ρ hγ1` at `i : Fin M`. -/
@[grind =]
theorem prob_superRenyiOptPMF [NeZero M] (α ρ : ℝ) {γ : ℝ} (hγ1 : γ < 1) (i : Fin M) :
    prob (superRenyiOptPMF (M := M) α ρ hγ1) i =
      superRenyiNorm M α ρ γ * superRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [prob_def, superRenyiOptPMF_apply]
  exact ENNReal.toReal_ofReal <| mul_nonneg (superRenyiNorm_pos (M := M) α ρ hγ1).le
    (Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _)

/-- For `1 < α`, `ρ ≥ 0`, and `0 ≤ γ < 1`, `superRenyiOptPMF` is nonincreasing. -/
theorem isNonincreasingPMF_superRenyiOptPMF [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsNonincreasingPMF (superRenyiOptPMF (M := M) α ρ hγ1) := by
  rw [isNonincreasingPMF_iff]
  intro i j hij; rw [prob_superRenyiOptPMF, prob_superRenyiOptPMF]
  have hanti : superRenyiTerm ρ γ j ≤ superRenyiTerm ρ γ i := by
    rw [superRenyiTerm_def, superRenyiTerm_def]
    exact max_le_max_right 0 (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (rankVal_rpow_mono hρ hij) hγ0) 1)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (superRenyiTerm_nonneg ρ γ j)
      hanti (holderConj_sub_one_pos_of_one_lt hα).le)
    (superRenyiNorm_pos α ρ hγ1).le

private lemma superRenyiNum_eq {α : ℝ} (hα : 1 < α) (ρ γ : ℝ) :
    superRenyiNum M α ρ γ =
      superRenyiDenom M α ρ γ -
        γ * ∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ γ i ^ (holderConj α - 1) := by
  rw [superRenyiNum_def, superRenyiDenom_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : holderConj α = (holderConj α - 1) + 1 := by ring
  conv_lhs =>
    rw [hexp, superRenyiTerm_def,
      max_zero_rpow_add_one (holderConj_sub_one_pos_of_one_lt hα), ← superRenyiTerm_def]
  ring

private lemma superRenyiNum_div_superRenyiDenom_eq [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    superRenyiNum M α ρ γ / superRenyiDenom M α ρ γ =
      1 - γ * guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ1) := by
  have hD := (superRenyiDenom_pos (M := M) α ρ hγ1).ne'
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ
    (isNonincreasingPMF_superRenyiOptPMF hα hρ hγ0 hγ1),
    superRenyiNum_eq hα ρ γ, sub_div, div_self hD]
  congr 1; rw [mul_div_assoc, div_eq_inv_mul, ← superRenyiNorm_def, Finset.mul_sum]
  exact congrArg (γ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [prob_superRenyiOptPMF]; ring)

/-- Quotient formula for the `ρ`-guessing entropy of `superRenyiOptPMF` for `1 < α`, `ρ ≥ 0`,
and `0 ≤ γ < 1`. -/
theorem guessingEntropy_superRenyiOptPMF_eq_div [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ1) =
      (∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ γ i ^ (holderConj α - 1)) /
        superRenyiDenom M α ρ γ := by
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ
    (isNonincreasingPMF_superRenyiOptPMF hα hρ hγ0 hγ1),
    div_eq_inv_mul, ← superRenyiNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [prob_superRenyiOptPMF]; ring

/-- Closed-form parametric `ρ`-guessing entropy of `superRenyiOptPMF` for `1 < α` and
`γ ∈ (0, 1)`. -/
theorem guessingEntropy_superRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ1) =
      γ⁻¹ * (1 - superRenyiNum M α ρ γ / superRenyiDenom M α ρ γ) := by
  rw [superRenyiNum_div_superRenyiDenom_eq hα hρ hγ0.le hγ1]
  have hγ : γ ≠ 0 := hγ0.ne'; field_simp; ring

private lemma renyiNorm_rpow_superRenyiOptPMF [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) {γ : ℝ}
    (hγ1 : γ < 1) :
    renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) ^ α =
      superRenyiNorm M α ρ γ ^ α * superRenyiNum M α ρ γ := by
  rw [renyiNorm_rpow (zero_lt_one.trans hα), superRenyiNum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prob_superRenyiOptPMF, Real.mul_rpow (superRenyiNorm_pos α ρ hγ1).le
    (Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _),
    ← Real.rpow_mul (superRenyiTerm_nonneg ρ γ i),
    holderConj_sub_one hα.ne', inv_mul_eq_div, ← holderConj_def]

/-- Closed-form parametric Rényi entropy of `superRenyiOptPMF` for `1 < α`. -/
theorem renyiEntropy_superRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) {γ : ℝ}
    (hγ1 : γ < 1) :
    renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ1) =
      holderConj α * Real.log (superRenyiDenom M α ρ γ) +
        (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [renyiEntropy_eq_div_log_sum hα0 hα.ne', ← renyiNorm_rpow hα0,
    renyiNorm_rpow_superRenyiOptPMF hα ρ hγ1,
    Real.log_mul (Real.rpow_pos_of_pos (superRenyiNorm_pos α ρ hγ1) α).ne'
      (superRenyiNum_pos α ρ hγ1).ne',
    Real.log_rpow (superRenyiNorm_pos α ρ hγ1), superRenyiNorm_def, Real.log_inv,
    ← one_sub_holderConj hα.ne']
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  rw [holderConj_def]; field_simp; ring

private lemma superRenyiOpt_linear_bound_eq_self [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (superRenyiNorm M α ρ γ ^ (α - 1) /
        renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) ^ (α - 1)) *
      (1 - γ * guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ1)) =
      renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) := by
  let q := superRenyiOptPMF (M := M) α ρ hγ1
  have h1 : 1 - γ * guessingEntropy ρ q = superRenyiNorm M α ρ γ * superRenyiNum M α ρ γ := by
    rw [← superRenyiNum_div_superRenyiDenom_eq hα hρ hγ0 hγ1, div_eq_inv_mul, superRenyiNorm_def]
  have h2 : superRenyiNorm M α ρ γ ^ (α - 1) * (superRenyiNorm M α ρ γ * superRenyiNum M α ρ γ) =
      renyiNorm α q ^ α := by
    rw [← mul_assoc, ← Real.rpow_add_one (superRenyiNorm_pos α ρ hγ1).ne', sub_add_cancel,
      renyiNorm_rpow_superRenyiOptPMF hα ρ hγ1]
  rw [h1, div_mul_eq_mul_div, h2, ← Real.rpow_sub (renyiNorm_pos α q)]
  ring_nf; exact Real.rpow_one _

/-- **Unconditional linear Rényi-norm lower bound (`1 < α`)**: for any `p : PMF (Fin M)`,
`(c_γ^(α - 1) / ‖q‖_α^(α - 1)) * (1 - γ * G_ρ(p)) ≤ renyiNorm α p`. -/
theorem renyiNorm_ge_superRenyiOpt [NeZero M] {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ1 : γ < 1) (p : PMF (Fin M)) :
    (superRenyiNorm M α ρ γ ^ (α - 1) /
        renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) ^ (α - 1)) *
      (1 - γ * guessingEntropy ρ p) ≤
      renyiNorm α p := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob p
  let q := superRenyiOptPMF (M := M) α ρ hγ1
  have hgibbs := renyiGibbs_norm_ge_of_one_lt hα (permPMF p σ) q
  rw [renyiNorm_permPMF] at hgibbs; refine le_trans ?_ hgibbs; rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (renyiNorm_nonneg α q) _)
  have hqpow : ∀ i : Fin M,
      superRenyiNorm M α ρ γ ^ (α - 1) * (1 - γ * rankVal i ^ ρ) ≤ prob q i ^ (α - 1) := fun i ↦ by
    rw [prob_superRenyiOptPMF, Real.mul_rpow (superRenyiNorm_pos α ρ hγ1).le
      (Real.rpow_nonneg (superRenyiTerm_nonneg ρ γ i) _),
      ← Real.rpow_mul (superRenyiTerm_nonneg ρ γ i),
      holderConj_sub_one_mul_sub_one hα.ne', Real.rpow_one, superRenyiTerm_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ 0)
      (Real.rpow_nonneg (superRenyiNorm_pos α ρ hγ1).le _)
  have hsum :
      ∑ i : Fin M,
          prob (permPMF p σ) i * (superRenyiNorm M α ρ γ ^ (α - 1) * (1 - γ * rankVal i ^ ρ)) ≤
        ∑ i : Fin M, prob (permPMF p σ) i * prob q i ^ (α - 1) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hqpow i) (prob_nonneg (permPMF p σ) i)
  refine le_trans (le_of_eq ?_) hsum; simp_rw [prob_permPMF]
  have hlin : ∀ i : Fin M,
      prob p (σ i) * (superRenyiNorm M α ρ γ ^ (α - 1) * (1 - γ * rankVal i ^ ρ)) =
        superRenyiNorm M α ρ γ ^ (α - 1) *
          (prob p (σ i) - γ * (prob p (σ i) * rankVal i ^ ρ)) := fun _ ↦ by ring
  simp_rw [hlin, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsp : ∑ i : Fin M, prob p (σ i) = 1 := by
    rw [Equiv.Perm.sum_comp σ Finset.univ (prob p) (by simp), sum_prob]
  rw [hsp, guessingEntropy_eq_of_antitone_perm hρ p hσ, guessingMomentPerm_def]

/-- **Conditional linear Rényi-norm lower bound (`1 < α`)**: for a measurable posterior `p`,
`(c_γ^(α - 1) / ‖q‖_α^(α - 1)) * (1 - γ * condGuessingEntropy ρ ν p) ≤ condRenyiNorm α ν p`. -/
theorem condRenyiNorm_ge_superRenyiOpt [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ1 : γ < 1) :
    (superRenyiNorm M α ρ γ ^ (α - 1) /
        renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) ^ (α - 1)) *
      (1 - γ * condGuessingEntropy ρ ν p) ≤
      condRenyiNorm α ν p := by
  let C := superRenyiNorm M α ρ γ ^ (α - 1) /
    renyiNorm α (superRenyiOptPMF (M := M) α ρ hγ1) ^ (α - 1)
  have hint : Integrable (fun y ↦ C * (1 - γ * guessingEntropy ρ (p y))) ν :=
    ((integrable_const (1 : ℝ)).sub ((hp.integrable_guessingEntropy ρ).const_mul γ)).const_mul C
  calc
    C * (1 - γ * condGuessingEntropy ρ ν p) =
        ∫ y, C * (1 - γ * guessingEntropy ρ (p y)) ∂ν := by
      rw [integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) ((hp.integrable_guessingEntropy ρ).const_mul γ),
        integral_const, probReal_univ, one_smul, integral_const_mul, condGuessingEntropy_def]
    _ ≤ ∫ y, renyiNorm α (p y) ∂ν :=
      integral_mono hint (hp.integrable_renyiNorm (zero_lt_one.trans hα))
        fun y ↦ renyiNorm_ge_superRenyiOpt hα hρ hγ1 (p y)
    _ = condRenyiNorm α ν p := (condRenyiNorm_def α ν p).symm

/-- **Optimal lower bound on $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$ for `1 < α` (`PMF` form)**:
if `H_α(q_{α,ρ,γ}) ≤ H_α(X|Y)` for `γ ∈ (0, 1)`, then `G_ρ(q_{α,ρ,γ}) ≤ G_ρ(X|Y)`. -/
theorem optimal_lower_bound_GrhoHalpha_of_one_lt_of_optPMF [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hH : renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ1) ≤ condRenyiEntropy α ν p) :
    γ⁻¹ * (1 - superRenyiNum M α ρ γ / superRenyiDenom M α ρ γ) ≤
      condGuessingEntropy ρ ν p := by
  let q := superRenyiOptPMF (M := M) α ρ hγ1
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [← guessingEntropy_superRenyiOptPMF_eq hα hρ hγ0 hγ1]
  have hcoeff : (1 - α) / α < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hα) hα0
  have hK : condRenyiNorm α ν p ≤ renyiNorm α q := by
    rw [← exp_one_sub_div_mul_renyiEntropy hα0 hα.ne' q,
      ← exp_one_sub_div_mul_condRenyiEntropy ν hp hα0 hα.ne']
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hH hcoeff.le)
  have hbound :
      (superRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1)) *
        (1 - γ * condGuessingEntropy ρ ν p) ≤
      (superRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1)) *
        (1 - γ * guessingEntropy ρ q) :=
    ((condRenyiNorm_ge_superRenyiOpt ν hp hα hρ hγ1).trans hK).trans_eq
      (superRenyiOpt_linear_bound_eq_self hα hρ hγ0.le hγ1).symm
  have hC : 0 < superRenyiNorm M α ρ γ ^ (α - 1) / renyiNorm α q ^ (α - 1) :=
    div_pos (Real.rpow_pos_of_pos (superRenyiNorm_pos α ρ hγ1) _)
      (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)
  have hlin := le_of_mul_le_mul_left hbound hC
  exact le_of_mul_le_mul_left (by linarith) hγ0

/-- **Optimal lower bound on $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$ for `1 < α` (Theorem 3,
eq. (11))**: closed-form parametric curve for `γ ∈ (0, 1)`. -/
theorem optimal_lower_bound_GrhoHalpha_of_one_lt [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hH : holderConj α * Real.log (superRenyiDenom M α ρ γ) +
        (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ) ≤
      condRenyiEntropy α ν p) :
    γ⁻¹ * (1 - superRenyiNum M α ρ γ / superRenyiDenom M α ρ γ) ≤
      condGuessingEntropy ρ ν p := by
  rw [← renyiEntropy_superRenyiOptPMF_eq hα ρ hγ1] at hH
  exact optimal_lower_bound_GrhoHalpha_of_one_lt_of_optPMF ν hp hα hρ hγ0 hγ1 hH

/-- Constant posterior `fun _ ↦ superRenyiOptPMF α ρ hγ1` attains the parametric curve (11)
for `1 < α` and `γ ∈ (0, 1)`. -/
theorem optimal_lower_bound_GrhoHalpha_of_one_lt_attained [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    condRenyiEntropy α ν (fun _ ↦ superRenyiOptPMF (M := M) α ρ hγ1) =
        holderConj α * Real.log (superRenyiDenom M α ρ γ) +
          (1 - holderConj α) * Real.log (superRenyiNum M α ρ γ) ∧
      condGuessingEntropy ρ ν (fun _ ↦ superRenyiOptPMF (M := M) α ρ hγ1) =
        γ⁻¹ * (1 - superRenyiNum M α ρ γ / superRenyiDenom M α ρ γ) := by
  rw [condRenyiEntropy_const, condGuessingEntropy_const]
  exact ⟨renyiEntropy_superRenyiOptPMF_eq hα ρ hγ1,
    guessingEntropy_superRenyiOptPMF_eq hα hρ hγ0 hγ1⟩

/-- For `1 < α`, `ρ ≥ 0`, and `γ ∈ [2^(-ρ), 1)`, `superRenyiOptPMF α ρ hγ1` coincides with the
Dirac distribution `PMF.pure 0` concentrated at the top rank `0 : Fin M`. -/
theorem superRenyiOptPMF_eq_pure_zero_of_two_rpow_neg_le [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : (2 : ℝ) ^ (-ρ) ≤ γ) (hγ1 : γ < 1) :
    superRenyiOptPMF (M := M) α ρ hγ1 = PMF.pure 0 := by
  have hzero : ∀ i : Fin M, i ≠ 0 → superRenyiTerm ρ γ i ^ (holderConj α - 1) = 0 := fun i hi ↦ by
    have hi2 : (2 : ℝ) ≤ rankVal i := by
      rw [rankVal_def]
      exact_mod_cast Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi))
    have hrpow : (2 : ℝ) ^ ρ ≤ rankVal i ^ ρ := Real.rpow_le_rpow (by norm_num) hi2 hρ
    have hmul : 1 ≤ γ * rankVal i ^ ρ := by
      calc (1 : ℝ) = (2 : ℝ) ^ (-ρ) * (2 : ℝ) ^ ρ := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
        _ ≤ γ * rankVal i ^ ρ := mul_le_mul hγ hrpow (Real.rpow_nonneg (by norm_num) ρ)
            ((Real.rpow_pos_of_pos (by norm_num) (-ρ)).le.trans hγ)
    rw [superRenyiTerm_def, max_eq_right (by linarith),
      Real.zero_rpow (holderConj_sub_one_pos_of_one_lt hα).ne']
  have hdenom : superRenyiDenom M α ρ γ = superRenyiTerm (M := M) ρ γ 0 ^ (holderConj α - 1) := by
    rw [superRenyiDenom_def]; exact Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) (by simp)
  refine prob_eq_of_ext fun i ↦ ?_; rw [prob_superRenyiOptPMF, prob_def, PMF.pure_apply]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte, ENNReal.toReal_one, superRenyiNorm_def, hdenom]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (superRenyiTerm_zero_pos ρ hγ1) _).ne'
  · simp only [hi, ↓reduceIte, ENNReal.toReal_zero, hzero i hi, mul_zero]

end ParametricBoundsSuper

/-! ### Uniform Limits, Dirac Limits, Full Entropy-Range Attainability, and Non-Vacuity -/

section LimitsAndAttainability

variable {M : ℕ}

private lemma tendsto_finset_sum_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- At `γ = 0`, `subRenyiOptPMF` reduces to the uniform distribution on `Fin M`. -/
@[simp]
theorem subRenyiOptPMF_zero [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    subRenyiOptPMF (M := M) α hρ le_rfl = PMF.uniformFintype (Fin M) := by
  refine prob_eq_of_ext fun i ↦ ?_
  rw [prob_subRenyiOptPMF, prob_uniformFintype, subRenyiNorm_def, subRenyiDenom_def]
  simp

/-- At `γ = 0`, the Rényi entropy of `subRenyiOptPMF` equals `log M`. -/
theorem renyiEntropy_subRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα0 : 0 < α) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    renyiEntropy α (subRenyiOptPMF (M := M) α hρ le_rfl) = Real.log M := by
  rw [subRenyiOptPMF_zero, renyiEntropy_uniformFintype hα0]

/-- At `γ = 0`, the `ρ`-guessing entropy of `subRenyiOptPMF` equals `G_ρ(M)`. -/
theorem guessingEntropy_subRenyiOptPMF_zero [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ le_rfl) = uniformGuessingEntropy ρ M := by
  rw [subRenyiOptPMF_zero, guessingEntropy_uniformFintype hρ]

/-- At `γ = 0`, `superRenyiOptPMF` reduces to the uniform distribution on `Fin M`. -/
@[simp]
theorem superRenyiOptPMF_zero [NeZero M] (α ρ : ℝ) :
    superRenyiOptPMF (M := M) α ρ zero_lt_one = PMF.uniformFintype (Fin M) := by
  refine prob_eq_of_ext fun i ↦ ?_
  rw [prob_superRenyiOptPMF, prob_uniformFintype, superRenyiNorm_def, superRenyiDenom_def]
  simp

/-- At `γ = 0`, the Rényi entropy of `superRenyiOptPMF` equals `log M`. -/
theorem renyiEntropy_superRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα : 0 < α) (ρ : ℝ) :
    renyiEntropy α (superRenyiOptPMF (M := M) α ρ zero_lt_one) = Real.log M := by
  rw [superRenyiOptPMF_zero, renyiEntropy_uniformFintype hα]

/-- At `γ = 0`, the `ρ`-guessing entropy of `superRenyiOptPMF` equals `G_ρ(M)`. -/
theorem guessingEntropy_superRenyiOptPMF_zero [NeZero M] (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ zero_lt_one) =
      uniformGuessingEntropy ρ M := by
  rw [superRenyiOptPMF_zero, guessingEntropy_uniformFintype hρ]

private lemma continuousAt_subRenyiTerm (ρ γ : ℝ) (i : Fin M) :
    ContinuousAt (fun t : ℝ ↦ subRenyiTerm (M := M) ρ t i) γ := by
  simp_rw [subRenyiTerm_def]
  exact ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousAt

private lemma continuousAt_subRenyiDenom (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    ContinuousAt (subRenyiDenom M α ρ) γ := by
  have heq : subRenyiDenom M α ρ = fun t ↦ ∑ i : Fin M, subRenyiTerm ρ t i ^ (holderConj α - 1) :=
    funext (subRenyiDenom_def M α ρ)
  rw [heq]
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦
    (continuousAt_subRenyiTerm ρ γ i).rpow_const (Or.inl (subRenyiTerm_pos hρ hγ i).ne')

private lemma continuousAt_subRenyiNum (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    ContinuousAt (subRenyiNum M α ρ) γ := by
  have heq : subRenyiNum M α ρ = fun t ↦ ∑ i : Fin M, subRenyiTerm ρ t i ^ holderConj α :=
    funext (subRenyiNum_def M α ρ)
  rw [heq]
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦
    (continuousAt_subRenyiTerm ρ γ i).rpow_const (Or.inl (subRenyiTerm_pos hρ hγ i).ne')

private lemma continuousAt_subRenyiEntropyExpr [NeZero M] (α : ℝ) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) :
    ContinuousAt (fun t : ℝ ↦
      holderConj α * Real.log (subRenyiDenom M α ρ t) +
        (1 - holderConj α) * Real.log (subRenyiNum M α ρ t)) γ :=
  ((continuousAt_subRenyiDenom α hρ hγ).log (subRenyiDenom_pos α hρ hγ).ne').const_mul _ |>.add
    (((continuousAt_subRenyiNum α hρ hγ).log (subRenyiNum_pos α hρ hγ).ne').const_mul _)

/-- **Uniform limit as `γ → 0⁺` (`0 < α < 1`)**: `H_α(subRenyiOptPMF α hρ hγ) → log M`. -/
theorem tendsto_renyiEntropy_subRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 ≤ γ then renyiEntropy α (subRenyiOptPMF (M := M) α hρ hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log M)) := by
  have htend := (continuousAt_subRenyiEntropyExpr (M := M) α hρ le_rfl).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [← renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ le_rfl,
    renyiEntropy_subRenyiOptPMF_zero hα0 hρ] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [dite_eq_left_of_eq_true (eq_true hγ.le), renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ hγ.le]

/-- **Uniform limit as `γ → 0⁺` (`0 < α < 1`)**: `G_ρ(subRenyiOptPMF α hρ hγ) → G_ρ(M)`. -/
theorem tendsto_guessingEntropy_subRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 ≤ γ then guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (uniformGuessingEntropy ρ M)) := by
  have hnum : ContinuousAt
      (fun t : ℝ ↦ ∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ t i ^ (holderConj α - 1)) 0 :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      ((continuousAt_subRenyiTerm ρ 0 i).rpow_const
        (Or.inl (subRenyiTerm_pos hρ le_rfl i).ne')).const_mul _
  have hcont : ContinuousAt
      (fun t : ℝ ↦
        (∑ i : Fin M, rankVal i ^ ρ * subRenyiTerm ρ t i ^ (holderConj α - 1)) /
          subRenyiDenom M α ρ t) 0 :=
    hnum.div (continuousAt_subRenyiDenom α hρ le_rfl) (subRenyiDenom_pos α hρ le_rfl).ne'
  have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [← guessingEntropy_subRenyiOptPMF_eq_div hα1 hρ le_rfl,
    guessingEntropy_subRenyiOptPMF_zero α hρ] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [dite_eq_left_of_eq_true (eq_true hγ.le), guessingEntropy_subRenyiOptPMF_eq_div hα1 hρ hγ.le]

private lemma continuousAt_superRenyiTerm (ρ γ : ℝ) (i : Fin M) :
    ContinuousAt (fun t : ℝ ↦ superRenyiTerm (M := M) ρ t i) γ := by
  simp_rw [superRenyiTerm_def]
  exact
    ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousAt

private lemma continuousAt_superRenyiDenom {α : ℝ} (hα : 1 < α) (ρ γ : ℝ) :
    ContinuousAt (superRenyiDenom M α ρ) γ := by
  have heq : superRenyiDenom M α ρ =
      fun t ↦ ∑ i : Fin M, superRenyiTerm ρ t i ^ (holderConj α - 1) :=
    funext (superRenyiDenom_def M α ρ)
  rw [heq]
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦
    (continuousAt_superRenyiTerm ρ γ i).rpow_const
      (Or.inr (holderConj_sub_one_pos_of_one_lt hα).le)

private lemma continuousAt_superRenyiNum {α : ℝ} (hα : 1 < α) (ρ γ : ℝ) :
    ContinuousAt (superRenyiNum M α ρ) γ := by
  have heq : superRenyiNum M α ρ = fun t ↦ ∑ i : Fin M, superRenyiTerm ρ t i ^ holderConj α :=
    funext (superRenyiNum_def M α ρ)
  rw [heq]
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦
    (continuousAt_superRenyiTerm ρ γ i).rpow_const (Or.inr (holderConj_pos_of_one_lt hα).le)

private lemma continuousAt_superRenyiEntropyExpr [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ)
    {γ : ℝ} (hγ1 : γ < 1) :
    ContinuousAt (fun t : ℝ ↦
      holderConj α * Real.log (superRenyiDenom M α ρ t) +
        (1 - holderConj α) * Real.log (superRenyiNum M α ρ t)) γ :=
  ((continuousAt_superRenyiDenom hα ρ γ).log (superRenyiDenom_pos α ρ hγ1).ne').const_mul _ |>.add
    (((continuousAt_superRenyiNum hα ρ γ).log (superRenyiNum_pos α ρ hγ1).ne').const_mul _)

/-- **Uniform limit as `γ → 0⁺` (`1 < α`)**: `H_α(superRenyiOptPMF α ρ hγ) → log M`. -/
theorem tendsto_renyiEntropy_superRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα : 1 < α) (ρ : ℝ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : γ < 1 then renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log M)) := by
  have htend := (continuousAt_superRenyiEntropyExpr (M := M) hα ρ zero_lt_one).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [← renyiEntropy_superRenyiOptPMF_eq hα ρ zero_lt_one,
    renyiEntropy_superRenyiOptPMF_zero (zero_lt_one.trans hα) ρ] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ.2), renyiEntropy_superRenyiOptPMF_eq hα ρ hγ.2]

/-- **Uniform limit as `γ → 0⁺` (`1 < α`)**: `G_ρ(superRenyiOptPMF α ρ hγ) → G_ρ(M)`. -/
theorem tendsto_guessingEntropy_superRenyiOptPMF_zero [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : γ < 1 then guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (uniformGuessingEntropy ρ M)) := by
  have hnum : ContinuousAt
      (fun t : ℝ ↦ ∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ t i ^ (holderConj α - 1)) 0 :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      ((continuousAt_superRenyiTerm ρ 0 i).rpow_const
        (Or.inr (holderConj_sub_one_pos_of_one_lt hα).le)).const_mul _
  have hcont : ContinuousAt
      (fun t : ℝ ↦
        (∑ i : Fin M, rankVal i ^ ρ * superRenyiTerm ρ t i ^ (holderConj α - 1)) /
          superRenyiDenom M α ρ t) 0 :=
    hnum.div (continuousAt_superRenyiDenom hα ρ 0) (superRenyiDenom_pos α ρ zero_lt_one).ne'
  have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [← guessingEntropy_superRenyiOptPMF_eq_div hα hρ le_rfl zero_lt_one,
    guessingEntropy_superRenyiOptPMF_zero α hρ] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ.2),
    guessingEntropy_superRenyiOptPMF_eq_div hα hρ hγ.1.le hγ.2]

private lemma tendsto_subRenyiTerm_rpow_atTop_of_ne_zero [NeZero M] {ρ : ℝ} (hρ : 0 < ρ)
    {c : ℝ} (hc : c < 0) {i : Fin M} (hi : i ≠ 0) :
    Tendsto (fun γ : ℝ ↦ subRenyiTerm ρ γ i ^ c) atTop (𝓝 0) := by
  have hi2 : (2 : ℝ) ≤ rankVal i := by
    rw [rankVal_def]
    exact_mod_cast Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi))
  have hgt : (1 : ℝ) < rankVal i ^ ρ :=
    lt_of_lt_of_le (Real.one_lt_rpow one_lt_two hρ) (Real.rpow_le_rpow (by norm_num) hi2 hρ.le)
  have hslope : 0 < rankVal i ^ ρ - 1 := sub_pos.mpr hgt
  have hterm : Tendsto (fun γ : ℝ ↦ subRenyiTerm ρ γ i) atTop atTop := by
    have heq : (fun γ : ℝ ↦ subRenyiTerm ρ γ i) = fun γ ↦ 1 + γ * (rankVal i ^ ρ - 1) := by
      ext γ; rw [subRenyiTerm_def]; ring
    rw [heq]
    exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hslope)
  have hrpow : Tendsto (fun γ : ℝ ↦ subRenyiTerm ρ γ i ^ (-c)) atTop atTop :=
    (tendsto_rpow_atTop (neg_pos.mpr hc)).comp hterm
  refine (tendsto_inv_atTop_zero.comp hrpow).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [Function.comp_apply, ← Real.rpow_neg (subRenyiTerm_pos hρ.le hγ i).le, neg_neg]

private lemma tendsto_subRenyiDenom_atTop [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (subRenyiDenom M α ρ) atTop (𝓝 1) := by
  have heq : subRenyiDenom M α ρ =
      fun γ ↦ ∑ i : Fin M, subRenyiTerm ρ γ i ^ (holderConj α - 1) :=
    funext (subRenyiDenom_def M α ρ)
  rw [heq]
  have hsum : (∑ i : Fin M, if i = 0 then (1 : ℝ) else 0) = 1 := by simp
  conv_rhs => rw [← hsum]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    exact tendsto_subRenyiTerm_rpow_atTop_of_ne_zero hρ (holderConj_sub_one_neg_of_lt_one hα1) hi

private lemma tendsto_subRenyiNum_atTop [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (subRenyiNum M α ρ) atTop (𝓝 1) := by
  have heq : subRenyiNum M α ρ = fun γ ↦ ∑ i : Fin M, subRenyiTerm ρ γ i ^ holderConj α :=
    funext (subRenyiNum_def M α ρ)
  rw [heq]
  have hsum : (∑ i : Fin M, if i = 0 then (1 : ℝ) else 0) = 1 := by simp
  conv_rhs => rw [← hsum]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    exact tendsto_subRenyiTerm_rpow_atTop_of_ne_zero hρ (holderConj_neg_of_lt_one hα0 hα1) hi

/-- **Dirac limit as `γ → +∞` (`0 < α < 1`)**: `subRenyiOptPMF` converges pointwise to
`PMF.pure 0`. -/
theorem tendsto_prob_subRenyiOptPMF_atTop [NeZero M] {α : ℝ} (hα1 : α < 1) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin M) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 ≤ γ then prob (subRenyiOptPMF (M := M) α hρ.le hγ) i else 0)
      atTop (𝓝 (if i = 0 then (1 : ℝ) else 0)) := by
  have hnorm : Tendsto (subRenyiNorm M α ρ) atTop (𝓝 1) := by
    have heq : subRenyiNorm M α ρ = fun γ ↦ (subRenyiDenom M α ρ γ)⁻¹ :=
      funext (subRenyiNorm_def M α ρ)
    rw [heq]; simpa using (tendsto_subRenyiDenom_atTop (M := M) hα1 hρ).inv₀ one_ne_zero
  have hterm : Tendsto (fun γ : ℝ ↦ subRenyiTerm ρ γ i ^ (holderConj α - 1)) atTop
      (𝓝 (if i = 0 then (1 : ℝ) else 0)) := by
    by_cases hi : i = 0
    · subst hi; simp
    · simp only [hi, ↓reduceIte]
      exact tendsto_subRenyiTerm_rpow_atTop_of_ne_zero hρ (holderConj_sub_one_neg_of_lt_one hα1) hi
  have hmul : Tendsto (fun γ : ℝ ↦ subRenyiNorm M α ρ γ * subRenyiTerm ρ γ i ^ (holderConj α - 1))
      atTop (𝓝 (if i = 0 then (1 : ℝ) else 0)) := by
    simpa using hnorm.mul hterm
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ), prob_subRenyiOptPMF]

/-- **Dirac limit as `γ → +∞` (`0 < α < 1`)**: `H_α(subRenyiOptPMF α hρ hγ) → 0`. -/
theorem tendsto_renyiEntropy_subRenyiOptPMF_atTop [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 ≤ γ then renyiEntropy α (subRenyiOptPMF (M := M) α hρ.le hγ) else 0)
      atTop (𝓝 0) := by
  have hlogD : Tendsto (fun γ : ℝ ↦ Real.log (subRenyiDenom M α ρ γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_subRenyiDenom_atTop (M := M) hα1 hρ).log one_ne_zero)
  have hlogN : Tendsto (fun γ : ℝ ↦ Real.log (subRenyiNum M α ρ γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_subRenyiNum_atTop (M := M) hα0 hα1 hρ).log one_ne_zero)
  have hexpr : Tendsto (fun γ : ℝ ↦
      holderConj α * Real.log (subRenyiDenom M α ρ γ) +
        (1 - holderConj α) * Real.log (subRenyiNum M α ρ γ)) atTop (𝓝 0) := by
    simpa using (hlogD.const_mul (holderConj α)).add (hlogN.const_mul (1 - holderConj α))
  refine hexpr.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ), renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ.le hγ]

/-- **Dirac limit as `γ → +∞` (`0 < α < 1`)**: `G_ρ(subRenyiOptPMF α hρ hγ) → 1`. -/
theorem tendsto_guessingEntropy_subRenyiOptPMF_atTop [NeZero M] {α : ℝ} (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦
        if hγ : 0 ≤ γ then guessingEntropy ρ (subRenyiOptPMF (M := M) α hρ.le hγ) else 0)
      atTop (𝓝 1) := by
  have hsum : Tendsto (fun γ : ℝ ↦ ∑ i : Fin M,
      (if hγ : 0 ≤ γ then prob (subRenyiOptPMF (M := M) α hρ.le hγ) i else 0) * rankVal i ^ ρ)
      atTop (𝓝 1) := by
    have h1 : (∑ i : Fin M, (if i = 0 then (1 : ℝ) else 0) * rankVal i ^ ρ) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin M)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rw [← h1]
    exact tendsto_finset_sum_real Finset.univ fun i _ ↦
      (tendsto_prob_subRenyiOptPMF_atTop hα1 hρ i).mul_const _
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ),
    guessingEntropy_eq_sum_of_isNonincreasingPMF hρ.le
      (isNonincreasingPMF_subRenyiOptPMF hα1 hρ.le hγ)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left_of_eq_true (eq_true hγ)]

/-- For `1 < α`, `ρ ≥ 0`, and `γ ∈ [2^(-ρ), 1)`, the Rényi entropy of `superRenyiOptPMF` is `0`. -/
theorem renyiEntropy_superRenyiOptPMF_of_two_rpow_neg_le [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : (2 : ℝ) ^ (-ρ) ≤ γ) (hγ1 : γ < 1) :
    renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ1) = 0 := by
  rw [superRenyiOptPMF_eq_pure_zero_of_two_rpow_neg_le hα hρ hγ hγ1,
    renyiEntropy_pure (zero_lt_one.trans hα)]

/-- For `1 < α`, `ρ ≥ 0`, and `γ ∈ [2^(-ρ), 1)`, the `ρ`-guessing entropy of `superRenyiOptPMF`
is `1`. -/
theorem guessingEntropy_superRenyiOptPMF_of_two_rpow_neg_le [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : (2 : ℝ) ^ (-ρ) ≤ γ) (hγ1 : γ < 1) :
    guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ1) = 1 := by
  rw [superRenyiOptPMF_eq_pure_zero_of_two_rpow_neg_le hα hρ hγ hγ1, guessingEntropy_pure hρ]

/-- **Dirac limit as `γ → 1⁻` (`1 < α`, `0 < ρ`)**: `H_α(superRenyiOptPMF α ρ hγ) → 0`. -/
theorem tendsto_renyiEntropy_superRenyiOptPMF_one [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : γ < 1 then renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h2lt : (2 : ℝ) ^ (-ρ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hρ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h2lt] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ.2),
    renyiEntropy_superRenyiOptPMF_of_two_rpow_neg_le hα hρ.le hγ.1.le hγ.2]

/-- **Dirac limit as `γ → 1⁻` (`1 < α`, `0 < ρ`)**: `G_ρ(superRenyiOptPMF α ρ hγ) → 1`. -/
theorem tendsto_guessingEntropy_superRenyiOptPMF_one [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : γ < 1 then guessingEntropy ρ (superRenyiOptPMF (M := M) α ρ hγ) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have h2lt : (2 : ℝ) ^ (-ρ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hρ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h2lt] with γ hγ
  rw [dite_eq_left_of_eq_true (eq_true hγ.2),
    guessingEntropy_superRenyiOptPMF_of_two_rpow_neg_le hα hρ.le hγ.1.le hγ.2]

/-- **Full entropy-range attainability (`0 < α < 1`)**: for every `H ∈ (0, log M)`, there exists
`γ > 0` such that `renyiEntropy α (subRenyiOptPMF α hρ.le hγ0.le) = H`. -/
theorem exists_gamma_renyiEntropy_subRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {ρ : ℝ} (hρ : 0 < ρ) {H : ℝ} (hH : H ∈ Set.Ioo 0 (Real.log M)) :
    ∃ (γ : ℝ) (hγ0 : 0 < γ),
      renyiEntropy α (subRenyiOptPMF (M := M) α hρ.le hγ0.le) = H := by
  let f : ℝ → ℝ := fun γ ↦
    if hγ : 0 ≤ γ then renyiEntropy α (subRenyiOptPMF (M := M) α hρ.le hγ) else 0
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro γ (hγ : 0 < γ)
    refine ((continuousAt_subRenyiEntropyExpr (M := M) α hρ.le hγ.le).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hγ] with t (ht : 0 < t)
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true ht.le), renyiEntropy_subRenyiOptPMF_eq hα0 hα1 hρ.le ht.le]
  have htop_le : (atTop : Filter ℝ) ≤ 𝓟 (Set.Ioi (0 : ℝ)) :=
    le_principal_iff.mpr (eventually_gt_atTop 0)
  have hgt_le : (𝓝[>] (0 : ℝ)) ≤ 𝓟 (Set.Ioi (0 : ℝ)) := inf_le_right
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := IsPreconnected.intermediate_value_Ioo isPreconnected_Ioi
    htop_le hgt_le hf_cont (tendsto_renyiEntropy_subRenyiOptPMF_atTop hα0 hα1 hρ)
    (tendsto_renyiEntropy_subRenyiOptPMF_zero hα0 hα1 hρ.le) hH
  exact ⟨γ, hγ_mem, by simpa [f, hγ_mem.le] using hγ_eq⟩

/-- **Full entropy-range attainability (`1 < α`)**: for every `H ∈ [0, log M)`, there exists
`γ ∈ (0, 1)` such that `renyiEntropy α (superRenyiOptPMF α ρ hγ1) = H`. -/
theorem exists_gamma_renyiEntropy_superRenyiOptPMF_eq [NeZero M] {α : ℝ} (hα : 1 < α)
    {ρ : ℝ} (hρ : 0 < ρ) {H : ℝ} (hH : H ∈ Set.Ico 0 (Real.log M)) :
    ∃ (γ : ℝ) (_hγ0 : 0 < γ) (hγ1 : γ < 1),
      renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ1) = H := by
  rcases eq_or_lt_of_le hH.1 with rfl | hH0
  · have h2pos : 0 < (2 : ℝ) ^ (-ρ) := Real.rpow_pos_of_pos (by norm_num) (-ρ)
    have h2lt : (2 : ℝ) ^ (-ρ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hρ)
    exact ⟨(2 : ℝ) ^ (-ρ), h2pos, h2lt,
      renyiEntropy_superRenyiOptPMF_of_two_rpow_neg_le hα hρ.le le_rfl h2lt⟩
  · let f : ℝ → ℝ := fun γ ↦
      if hγ : γ < 1 then renyiEntropy α (superRenyiOptPMF (M := M) α ρ hγ) else 0
    have hf_cont : ContinuousOn f (Set.Ioo 0 1) := by
      intro γ hγ
      refine ((continuousAt_superRenyiEntropyExpr (M := M) hα ρ hγ.2).congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds hγ.2] with t (ht : t < 1)
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true ht), renyiEntropy_superRenyiOptPMF_eq hα ρ ht]
    obtain ⟨γ, hγ_mem, hγ_eq⟩ := IsPreconnected.intermediate_value_Ioo isPreconnected_Ioo
      (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))
      (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)) hf_cont
      (tendsto_renyiEntropy_superRenyiOptPMF_one hα hρ)
      (tendsto_renyiEntropy_superRenyiOptPMF_zero hα ρ) ⟨hH0, hH.2⟩
    exact ⟨γ, hγ_mem.1, hγ_mem.2, by simpa [f, hγ_mem.2] using hγ_eq⟩

/-- **Non-vacuity witness** verifying that on `M = 2` and `Y = Unit` with Dirac marginal
`Measure.dirac ()`, the constant posteriors `subRenyiOptPMF (1/2) ...` (at `γ = 1`) and
`superRenyiOptPMF 2 1 ...` (at `γ = 1/4`) satisfy all standing and local hypotheses of Theorem 3,
are nonincreasing, non-uniform, non-Dirac, and attain both parametric curves (10)–(11). -/
theorem nonvacuity_renyiBounds :
    let qSub : PMF (Fin 2) := subRenyiOptPMF (1 / 2) zero_le_one zero_le_one
    let qSuper : PMF (Fin 2) := superRenyiOptPMF 2 1 (by norm_num : (1 / 4 : ℝ) < 1)
    let pSub : Unit → PMF (Fin 2) := fun _ ↦ qSub
    let pSuper : Unit → PMF (Fin 2) := fun _ ↦ qSuper
    IsProbabilityMeasure (Measure.dirac ()) ∧
      IsMeasurablePosterior pSub ∧ IsMeasurablePosterior pSuper ∧
      IsNonincreasingPMF qSub ∧ IsNonincreasingPMF qSuper ∧
      qSub ≠ PMF.uniformFintype (Fin 2) ∧ qSuper ≠ PMF.uniformFintype (Fin 2) ∧
      qSuper ≠ PMF.pure 0 ∧
      condRenyiEntropy (1 / 2) (Measure.dirac ()) pSub =
        holderConj (1 / 2) * Real.log (subRenyiDenom 2 (1 / 2) 1 1) +
          (1 - holderConj (1 / 2)) * Real.log (subRenyiNum 2 (1 / 2) 1 1) ∧
      condGuessingEntropy 1 (Measure.dirac ()) pSub =
        1 + (1 : ℝ)⁻¹ * (subRenyiNum 2 (1 / 2) 1 1 / subRenyiDenom 2 (1 / 2) 1 1 - 1) ∧
      condRenyiEntropy 2 (Measure.dirac ()) pSuper =
        holderConj 2 * Real.log (superRenyiDenom 2 2 1 (1 / 4)) +
          (1 - holderConj 2) * Real.log (superRenyiNum 2 2 1 (1 / 4)) ∧
      condGuessingEntropy 1 (Measure.dirac ()) pSuper =
        (1 / 4 : ℝ)⁻¹ * (1 - superRenyiNum 2 2 1 (1 / 4) / superRenyiDenom 2 2 1 (1 / 4)) := by
  dsimp only
  have hSub_ne : subRenyiOptPMF (M := 2) (1 / 2) zero_le_one zero_le_one ≠
      PMF.uniformFintype (Fin 2) := by
    intro h
    have h01 : prob (subRenyiOptPMF (M := 2) (1 / 2) zero_le_one zero_le_one) 0 =
        prob (subRenyiOptPMF (M := 2) (1 / 2) zero_le_one zero_le_one) 1 := by
      rw [h, prob_uniformFintype, prob_uniformFintype]
    have hconj : holderConj (1 / 2 : ℝ) - 1 = -2 := by rw [holderConj_def]; norm_num
    rw [prob_subRenyiOptPMF, prob_subRenyiOptPMF, subRenyiTerm_def, subRenyiTerm_def,
      rankVal_def, rankVal_def, hconj] at h01
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add, Nat.cast_one,
      one_add_one_eq_two, Real.one_rpow, Real.rpow_one, sub_self, mul_one, zero_add] at h01
    have hD := (subRenyiNorm_pos (M := 2) (1 / 2) zero_le_one zero_le_one).ne'
    have h01' : subRenyiNorm 2 (1 / 2) 1 1 * 1 =
        subRenyiNorm 2 (1 / 2) 1 1 * ((2 : ℝ) ^ (-2 : ℝ)) := by simpa using h01
    have hpow := mul_left_cancel₀ hD h01'
    norm_num at hpow
  have hSuper_ne_unif : superRenyiOptPMF (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1) ≠
      PMF.uniformFintype (Fin 2) := by
    intro h
    have h01 : prob (superRenyiOptPMF (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1)) 0 =
        prob (superRenyiOptPMF (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1)) 1 := by
      rw [h, prob_uniformFintype, prob_uniformFintype]
    have hconj : holderConj (2 : ℝ) - 1 = 1 := by rw [holderConj_def]; norm_num
    rw [prob_superRenyiOptPMF, prob_superRenyiOptPMF, superRenyiTerm_def, superRenyiTerm_def,
      rankVal_def, rankVal_def, hconj] at h01
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add, Nat.cast_one,
      one_add_one_eq_two, Real.rpow_one, mul_one] at h01
    have hD := (superRenyiNorm_pos (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1)).ne'
    have hpow := mul_left_cancel₀ hD h01
    norm_num at hpow
  have hSuper_ne_pure : superRenyiOptPMF (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1) ≠
      PMF.pure 0 := by
    intro h
    have h1 : prob (superRenyiOptPMF (M := 2) 2 1 (by norm_num : (1 / 4 : ℝ) < 1)) 1 =
        prob (PMF.pure (0 : Fin 2)) 1 := by rw [h]
    have hconj : holderConj (2 : ℝ) - 1 = 1 := by rw [holderConj_def]; norm_num
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [prob_superRenyiOptPMF, prob_def, PMF.pure_apply, superRenyiTerm_def, rankVal_def,
      hconj] at h1
    simp only [hne, ↓reduceIte, ENNReal.toReal_zero, Fin.val_one, Nat.cast_one,
      one_add_one_eq_two, Real.rpow_one] at h1
    have hpos : 0 < superRenyiNorm 2 2 1 (1 / 4) * max (1 - 1 / 4 * (2 : ℝ)) 0 :=
      mul_pos (superRenyiNorm_pos 2 1 (by norm_num : (1 / 4 : ℝ) < 1)) (by norm_num)
    linarith
  have hAttSub := optimal_lower_bound_GrhoHalpha_of_lt_one_attained (M := 2) (Measure.dirac ())
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_le_one zero_lt_one
  have hAttSuper := optimal_lower_bound_GrhoHalpha_of_one_lt_attained (M := 2) (Measure.dirac ())
    (by norm_num : (1 : ℝ) < 2) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  exact ⟨inferInstance, isMeasurablePosterior_const _, isMeasurablePosterior_const _,
    isNonincreasingPMF_subRenyiOptPMF (by norm_num) zero_le_one zero_le_one,
    isNonincreasingPMF_superRenyiOptPMF (by norm_num) zero_le_one (by norm_num) (by norm_num),
    hSub_ne, hSuper_ne_unif, hSuper_ne_pure, hAttSub.1, hAttSub.2, hAttSuper.1, hAttSuper.2⟩

end LimitsAndAttainability

end Papers.arxiv_2401_17057

end
