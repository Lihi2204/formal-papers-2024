module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Root, Mark Kon, "Classifying the
   Concentration of the Boolean Cube for Dependent Distributions", arXiv:2408.02540,
   https://arxiv.org/abs/2408.02540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02540.InductiveError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Small-Variance Concentration Bound on the Boolean Cube

This module formalizes Section 2.2.3 of Jonathan Root and Mark Kon,
*Classifying the Concentration of the Boolean Cube for Dependent Distributions*
(`arXiv:2408.02540`), deriving the product-form small-variance concentration inequality for the
centered exponential Hamming distance under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02540.prod_add_exp_sq_div_two_eq`: algebraic product-sum expansion for
  `∏ j ∈ Finset.Icc 2 n, (b j + Real.exp (t ^ 2 / 2))`.
* `Papers.arxiv_2408_02540.condDevSupNorm`, `Papers.arxiv_2408_02540.smallVarFactor`, and
  `Papers.arxiv_2408_02540.smallVarCoeff`: `L^∞` supremum norm of conditional deviations from
  independence, level-wise small-variance error factors, and 1-based sequence coefficients, with
  `_def`, nonnegativity, finite-supremum (`condDevSupNorm_eq_sup'`), pointwise bound
  (`abs_condDev_le_condDevSupNorm`), and prefix-marginal compatibility lemmas.
* `Papers.arxiv_2408_02540.abs_inductiveErrorTerm_one_le` and
  `Papers.arxiv_2408_02540.abs_inductiveErrorTerm_le`: recursive upper bounds on the magnitudes
  `|inductiveErrorTerm|` of the inductive error terms for `m = 1` and `m ≥ 2`.
* `Papers.arxiv_2408_02540.integral_centeredExpHamming_le_smallVariance`: product-form
  small-variance exponential concentration bound for Hamming distance on `Fin n → Bool`.
* `Papers.arxiv_2408_02540.exists_nontrivial_smallVariance_witness`: explicit non-product
  probability distribution on `Fin 3 → Bool` with strictly positive small-variance coefficients
  `smallVarCoeff μ y t 2` and `smallVarCoeff μ y t 3`, witnessing the small-variance bound.

## Source correspondence

* Section 2.2.3, Lemma `productformulasmallvariance`: `prod_add_exp_sq_div_two_eq`.
* Section 2.2.3, small-variance error coefficients `b_j`: `condDevSupNorm`, `smallVarFactor`,
  `smallVarCoeff`.
* Section 2.2.3, Proposition `boundonerror`: `abs_inductiveErrorTerm_one_le` and
  `abs_inductiveErrorTerm_le`.
* Section 2.2.3, Theorem `smallvariancebound`: `integral_centeredExpHamming_le_smallVariance`.

## Formalization Notes

None in Section 2.2.3.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2408_02540

/-! ### Algebraic product-sum expansion -/

/-- Algebraic expansion of `∏ j ∈ Finset.Icc 2 n, (b j + Real.exp (t ^ 2 / 2))` into weighted
partial products for `2 ≤ n`. -/
theorem prod_add_exp_sq_div_two_eq {n : ℕ} (hn : 2 ≤ n) (b : ℕ → ℝ) (t : ℝ) :
    ∏ j ∈ Finset.Icc 2 n, (b j + Real.exp (t ^ 2 / 2)) =
      Real.exp (((n - 1 : ℕ) : ℝ) * t ^ 2 / 2) +
        Real.exp (((n - 2 : ℕ) : ℝ) * t ^ 2 / 2) * b 2 +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
            ∏ j ∈ Finset.Icc 2 k, (b j + Real.exp (t ^ 2 / 2)) := by
  let c : ℝ := Real.exp (t ^ 2 / 2)
  change ∏ j ∈ Finset.Icc 2 n, (b j + c) =
    Real.exp (((n - 1 : ℕ) : ℝ) * t ^ 2 / 2) +
      Real.exp (((n - 2 : ℕ) : ℝ) * t ^ 2 / 2) * b 2 +
      ∑ k ∈ Finset.Icc 2 (n - 1),
        Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
          ∏ j ∈ Finset.Icc 2 k, (b j + c)
  induction n, hn using Nat.le_induction with
  | base =>
    have hicc2 : Finset.Icc 2 2 = {2} := by decide
    have hicc1 : Finset.Icc 2 (2 - 1) = ∅ := by decide
    rw [hicc2, Finset.prod_singleton, hicc1, Finset.sum_empty, add_zero]
    norm_num [c]
    ring
  | succ n hn ih =>
    have hIcc_succ : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot_mem : n + 1 ∉ Finset.Icc 2 n := by simp
    have hlead :
        c * Real.exp (((n - 1 : ℕ) : ℝ) * t ^ 2 / 2) =
          Real.exp ((((n + 1) - 1 : ℕ) : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : (((n + 1) - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
      rw [hcast1, hcast2]
      ring
    have hsecond :
        c * (Real.exp (((n - 2 : ℕ) : ℝ) * t ^ 2 / 2) * b 2) =
          Real.exp ((((n + 1) - 2 : ℕ) : ℝ) * t ^ 2 / 2) * b 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      have hcast1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub hn, Nat.cast_ofNat]
      have hcast2 : (((n + 1) - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have hsub : (n + 1) - 2 = n - 1 := by omega
        rw [hsub, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast1, hcast2]
      ring
    have hsum_shift :
        c * ∑ k ∈ Finset.Icc 2 (n - 1),
            Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (b j + c) =
          ∑ k ∈ Finset.Icc 2 (n - 1),
            Real.exp ((((n + 1) - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (b j + c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hcast1 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : (((n + 1) - k - 1 : ℕ) : ℝ) = (n : ℝ) - k := by
        have hsub : (n + 1) - k - 1 = n - k := by omega
        rw [hsub, Nat.cast_sub (by omega)]
      have hexp :
          c * Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) =
            Real.exp ((((n + 1) - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        rw [hcast1, hcast2]
        ring
      calc
        c * (Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
            ∏ j ∈ Finset.Icc 2 k, (b j + c))
          = (c * Real.exp (((n - k - 1 : ℕ) : ℝ) * t ^ 2 / 2)) * b (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (b j + c) := by ring
        _ = Real.exp ((((n + 1) - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (b j + c) := by rw [hexp]
    have hIcc_top : Finset.Icc 2 ((n + 1) - 1) = insert n (Finset.Icc 2 (n - 1)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hn_not_mem : n ∉ Finset.Icc 2 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have htop_term :
        (∏ j ∈ Finset.Icc 2 n, (b j + c)) * b (n + 1) =
          Real.exp ((((n + 1) - n - 1 : ℕ) : ℝ) * t ^ 2 / 2) * b (n + 1) *
            ∏ j ∈ Finset.Icc 2 n, (b j + c) := by
      have hzero : (n + 1) - n - 1 = 0 := by omega
      rw [hzero]
      simp [mul_comm]
    rw [hIcc_succ, Finset.prod_insert hnot_mem, add_mul, mul_comm (b (n + 1))]
    nth_rw 2 [ih]
    rw [mul_add, mul_add, hlead, hsecond, hsum_shift, htop_term, hIcc_top,
      Finset.sum_insert hn_not_mem]
    ring

/-! ### Conditional deviation sup-norm and small-variance error coefficients -/

/-- `L^∞` essential supremum norm of the level-`k` conditional deviation `condDev hk μ x' (y_k)`
with respect to the `k`-prefix marginal measure. -/
@[expose]
def condDevSupNorm {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) : ℝ :=
  (eLpNorm (fun x' ↦ condDev hk μ x' (y ⟨k, hk⟩)) ⊤
    (prefixMeasure (Nat.le_of_succ_le hk) μ)).toReal

/-- Definitional unfolding of `condDevSupNorm`. -/
theorem condDevSupNorm_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) :
    condDevSupNorm hk μ y =
      (eLpNorm (fun x' ↦ condDev hk μ x' (y ⟨k, hk⟩)) ⊤
        (prefixMeasure (Nat.le_of_succ_le hk) μ)).toReal :=
  rfl

/-- `condDevSupNorm` is always nonnegative. -/
theorem condDevSupNorm_nonneg {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) :
    0 ≤ condDevSupNorm hk μ y :=
  ENNReal.toReal_nonneg

/-- On any finite measure `μ`, `condDevSupNorm` equals the finite maximum of `|condDev|` over
all length-`k` prefixes. -/
theorem condDevSupNorm_eq_sup' {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    [IsFiniteMeasure μ] (y : Fin n → Bool) :
    condDevSupNorm hk μ y =
      Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ |condDev hk μ x' (y ⟨k, hk⟩)|) := by
  let ν : Measure (Fin k → Bool) := prefixMeasure (Nat.le_of_succ_le hk) μ
  let f : (Fin k → Bool) → ℝ := fun x' ↦ condDev hk μ x' (y ⟨k, hk⟩)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ |f x'|)
  have h0M : 0 ≤ M :=
    (abs_nonneg (f (fun _ ↦ false))).trans
      (Finset.le_sup' (fun x' ↦ |f x'|) (Finset.mem_univ _))
  have hf_meas : AEStronglyMeasurable f ν := Measurable.of_discrete.aestronglyMeasurable
  have htop_eq : eLpNorm f ⊤ ν = eLpNormEssSup f ν := eLpNorm_exponent_top hf_meas
  have hle_ofReal : eLpNorm f ⊤ ν ≤ ENNReal.ofReal M := by
    rw [htop_eq]
    refine essSup_le_of_ae_le _ (ae_of_all ν fun x' ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ x'))
  have hf_ne_top : eLpNorm f ⊤ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ofReal
  refine le_antisymm ?_ ?_
  · rw [condDevSupNorm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal).trans_eq
      (ENNReal.toReal_ofReal h0M)
  · obtain ⟨x₀, _, hx₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x' ↦ |f x'|)
    change M = |f x₀| at hx₀_eq
    change M ≤ condDevSupNorm hk μ y
    rw [hx₀_eq]
    by_cases hzero : ν.real {x₀} = 0
    · have hf0 : f x₀ = 0 := condDev_eq_zero_of_prefixMeasure_eq_zero hk μ x₀ (y ⟨k, hk⟩) hzero
      rw [hf0, abs_zero]
      exact condDevSupNorm_nonneg hk μ y
    · have hfin_ν : IsFiniteMeasure ν := by
        change IsFiniteMeasure (prefixMeasure (Nat.le_of_succ_le hk) μ)
        rw [prefixMeasure_def]
        infer_instance
      have hmeas_ne_zero : ν {x₀} ≠ 0 := by
        intro h0
        apply hzero
        rw [Measure.real_def, h0, ENNReal.toReal_zero]
      have hae : ν {x' | ¬ (‖f x'‖ₑ ≤ eLpNormEssSup f ν)} = 0 :=
        ae_iff.mp (ae_le_eLpNormEssSup (f := f) (μ := ν))
      have hx₀_le : ‖f x₀‖ₑ ≤ eLpNorm f ⊤ ν := by
        rw [htop_eq]
        by_contra hnot
        have hsub : ({x₀} : Set (Fin k → Bool)) ⊆ {x' | ¬ (‖f x'‖ₑ ≤ eLpNormEssSup f ν)} :=
          Set.singleton_subset_iff.mpr hnot
        exact hmeas_ne_zero (le_antisymm ((measure_mono hsub).trans_eq hae) bot_le)
      have htoReal := ENNReal.toReal_mono hf_ne_top hx₀_le
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal
      exact htoReal

/-- Pointwise bound on `|condDev|` in terms of `condDevSupNorm`. -/
theorem abs_condDev_le_condDevSupNorm {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    (y : Fin n → Bool) (x' : Fin k → Bool) :
    |condDev hk μ x' (y ⟨k, hk⟩)| ≤ condDevSupNorm hk μ y := by
  rw [condDevSupNorm_eq_sup']
  exact Finset.le_sup' (fun z ↦ |condDev hk μ z (y ⟨k, hk⟩)|) (Finset.mem_univ x')

/-- Conditional deviation sup-norm under a prefix marginal agrees with that under `μ`. -/
@[simp]
theorem condDevSupNorm_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) :
    condDevSupNorm hm (prefixMeasure hkn μ) (prefixProj k n hkn y) =
      condDevSupNorm (hm.trans hkn) μ y := by
  rw [condDevSupNorm_def, condDevSupNorm_def, prefixMeasure_prefixMeasure]
  simp only [prefixProj_apply, condDev_prefixMeasure]
  rfl

/-- At level `0`, `condDevSupNorm` vanishes identically. -/
@[simp]
theorem condDevSupNorm_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (y : Fin n → Bool) :
    condDevSupNorm hk μ y = 0 := by
  rw [condDevSupNorm_eq_sup']
  simp

/-- Under `uniformCubeMeasure n`, `condDevSupNorm` vanishes identically. -/
@[simp]
theorem condDevSupNorm_uniformCubeMeasure {n k : ℕ} (hk : k + 1 ≤ n) (y : Fin n → Bool) :
    condDevSupNorm hk (uniformCubeMeasure n) y = 0 := by
  rw [condDevSupNorm_eq_sup']
  simp

/-- Level-`k` small-variance error factor
`exp (-t * μ^(k)(x_k ≠ y_k)) * (exp t - 1) * condDevSupNorm hk μ y`. -/
@[expose]
def smallVarFactor {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) : ℝ :=
  Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) *
    (Real.exp t - 1) * condDevSupNorm hk μ y

/-- Definitional unfolding of `smallVarFactor`. -/
theorem smallVarFactor_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    smallVarFactor hk μ y t =
      Real.exp (-t * (coordMeasure μ ⟨k, hk⟩).real {(!y ⟨k, hk⟩)}) *
        (Real.exp t - 1) * condDevSupNorm hk μ y :=
  rfl

/-- For `0 ≤ t`, `smallVarFactor` is nonnegative. -/
theorem smallVarFactor_nonneg {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smallVarFactor hk μ y t := by
  rw [smallVarFactor_def]
  exact mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp ht)))
    (condDevSupNorm_nonneg hk μ y)

/-- Small-variance error factor under a prefix marginal agrees with that under `μ`. -/
@[simp]
theorem smallVarFactor_prefixMeasure {n k m : ℕ} (hm : m + 1 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) :
    smallVarFactor hm (prefixMeasure hkn μ) (prefixProj k n hkn y) t =
      smallVarFactor (hm.trans hkn) μ y t := by
  rw [smallVarFactor_def, smallVarFactor_def, coordMeasure_prefixMeasure,
    condDevSupNorm_prefixMeasure]
  rfl

/-- At level `0`, `smallVarFactor` vanishes identically. -/
@[simp]
theorem smallVarFactor_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    smallVarFactor hk μ y t = 0 := by
  rw [smallVarFactor_def, condDevSupNorm_zero_prefix, mul_zero]

/-- At parameter `t = 0`, `smallVarFactor` vanishes identically. -/
@[simp]
theorem smallVarFactor_zero_right {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) :
    smallVarFactor hk μ y 0 = 0 := by
  rw [smallVarFactor_def]
  simp

/-- Under `uniformCubeMeasure n`, `smallVarFactor` vanishes identically. -/
@[simp]
theorem smallVarFactor_uniformCubeMeasure {n k : ℕ} (hk : k + 1 ≤ n)
    (y : Fin n → Bool) (t : ℝ) :
    smallVarFactor hk (uniformCubeMeasure n) y t = 0 := by
  rw [smallVarFactor_def, condDevSupNorm_uniformCubeMeasure, mul_zero]

/-- 1-based small-variance coefficient `b_j` for `j : ℕ`, equal to `smallVarFactor` at index
`j - 1` when `1 ≤ j ≤ n` and `0` otherwise. -/
@[expose]
def smallVarCoeff {n : ℕ} (μ : Measure (Fin n → Bool)) (y : Fin n → Bool)
    (t : ℝ) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ n then
    smallVarFactor (Nat.sub_add_cancel hj.1 ▸ hj.2) μ y t
  else 0

/-- Definitional unfolding of `smallVarCoeff`. -/
theorem smallVarCoeff_def {n : ℕ} (μ : Measure (Fin n → Bool)) (y : Fin n → Bool)
    (t : ℝ) (j : ℕ) :
    smallVarCoeff μ y t j =
      if hj : 1 ≤ j ∧ j ≤ n then
        smallVarFactor (Nat.sub_add_cancel hj.1 ▸ hj.2) μ y t
      else 0 :=
  rfl

/-- Evaluation of `smallVarCoeff` at successor index `k + 1 ≤ n`. -/
@[simp]
theorem smallVarCoeff_succ {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    smallVarCoeff μ y t (k + 1) = smallVarFactor hk μ y t := by
  rw [smallVarCoeff_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨Nat.succ_pos k, hk⟩)

/-- For `0 ≤ t`, `smallVarCoeff` is nonnegative for all `j : ℕ`. -/
theorem smallVarCoeff_nonneg {n : ℕ} (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ smallVarCoeff μ y t j := by
  rw [smallVarCoeff_def]
  split_ifs
  · exact smallVarFactor_nonneg _ μ y ht
  · exact le_rfl

/-- Small-variance coefficient under a prefix marginal agrees with that under `μ` for `j ≤ k`. -/
@[simp]
theorem smallVarCoeff_prefixMeasure {n k : ℕ} (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) (y : Fin n → Bool) (t : ℝ) {j : ℕ} (hj : j ≤ k) :
    smallVarCoeff (prefixMeasure hkn μ) (prefixProj k n hkn y) t j =
      smallVarCoeff μ y t j := by
  rw [smallVarCoeff_def, smallVarCoeff_def]
  by_cases h1 : 1 ≤ j ∧ j ≤ k
  · have h2 : 1 ≤ j ∧ j ≤ n := ⟨h1.1, hj.trans hkn⟩
    simp only [h1, h2]
    exact smallVarFactor_prefixMeasure _ hkn μ y t
  · have h2 : ¬ (1 ≤ j ∧ j ≤ n) := fun h ↦ h1 ⟨h.1, hj⟩
    simp [h1, h2]

/-- At index `0`, `smallVarCoeff` vanishes. -/
@[simp]
theorem smallVarCoeff_zero {n : ℕ} (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) :
    smallVarCoeff μ y t 0 = 0 := by
  rw [smallVarCoeff_def]
  split_ifs with h
  · omega
  · rfl

/-- At index `1`, `smallVarCoeff` vanishes for any probability measure. -/
@[simp]
theorem smallVarCoeff_one {n : ℕ} (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) (t : ℝ) :
    smallVarCoeff μ y t 1 = 0 := by
  rw [smallVarCoeff_def]
  split_ifs with h
  · exact smallVarFactor_zero_prefix h.2 μ y t
  · rfl

/-- Beyond dimension `n`, `smallVarCoeff` vanishes. -/
@[simp]
theorem smallVarCoeff_of_lt {n : ℕ} (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (t : ℝ) {j : ℕ} (hj : n < j) :
    smallVarCoeff μ y t j = 0 := by
  rw [smallVarCoeff_def]
  split_ifs with h
  · omega
  · rfl

/-- At parameter `t = 0`, `smallVarCoeff` vanishes. -/
@[simp]
theorem smallVarCoeff_zero_right {n : ℕ} (μ : Measure (Fin n → Bool))
    (y : Fin n → Bool) (j : ℕ) :
    smallVarCoeff μ y 0 j = 0 := by
  rw [smallVarCoeff_def]
  split_ifs
  · exact smallVarFactor_zero_right _ μ y
  · rfl

/-- Under `uniformCubeMeasure n`, `smallVarCoeff` vanishes identically. -/
@[simp]
theorem smallVarCoeff_uniformCubeMeasure {n : ℕ} (y : Fin n → Bool) (t : ℝ) (j : ℕ) :
    smallVarCoeff (uniformCubeMeasure n) y t j = 0 := by
  rw [smallVarCoeff_def]
  split_ifs
  · exact smallVarFactor_uniformCubeMeasure _ y t
  · rfl

/-! ### Recursive bounds on inductive error terms and small-variance concentration -/

private lemma abs_inductiveErrorTerm_le_mul_integral {n m : ℕ} (hm : m + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    |inductiveErrorTerm hm μ y t| ≤
      smallVarCoeff μ y t (m + 1) *
        ∫ x', centeredExpHamming (prefixMeasure (Nat.le_of_succ_le hm) μ) x'
          (prefixProj m n (Nat.le_of_succ_le hm) y) t
          ∂(prefixMeasure (Nat.le_of_succ_le hm) μ) := by
  let μm := prefixMeasure (Nat.le_of_succ_le hm) μ
  let ym := prefixProj m n (Nat.le_of_succ_le hm) y
  rw [inductiveErrorTerm_def, smallVarCoeff_succ hm, smallVarFactor_def,
    abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hone : |1 - Real.exp t| = Real.exp t - 1 := by
    rw [abs_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr ht))]
    ring
  rw [hone]
  have hmul_rhs :
      Real.exp (-t * (coordMeasure μ ⟨m, hm⟩).real {(!y ⟨m, hm⟩)}) *
          (Real.exp t - 1) * condDevSupNorm hm μ y *
          ∫ x', centeredExpHamming μm x' ym t ∂μm =
        (Real.exp (-t * (coordMeasure μ ⟨m, hm⟩).real {(!y ⟨m, hm⟩)}) *
          (Real.exp t - 1)) *
          (condDevSupNorm hm μ y * ∫ x', centeredExpHamming μm x' ym t ∂μm) := by
    ring
  rw [hmul_rhs]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp ht.le)))
  have hint_abs :
      |∫ x', centeredExpHamming μm x' ym t * condDev hm μ x' (y ⟨m, hm⟩) ∂μm| ≤
        ∫ x', |centeredExpHamming μm x' ym t * condDev hm μ x' (y ⟨m, hm⟩)| ∂μm :=
    abs_integral_le_integral_abs
  have hint_mono :
      ∫ x', |centeredExpHamming μm x' ym t * condDev hm μ x' (y ⟨m, hm⟩)| ∂μm ≤
        ∫ x', centeredExpHamming μm x' ym t * condDevSupNorm hm μ y ∂μm := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x' ↦ ?_
    rw [abs_mul, abs_of_nonneg (centeredExpHamming_nonneg μm x' ym t)]
    exact mul_le_mul_of_nonneg_left (abs_condDev_le_condDevSupNorm hm μ y x')
      (centeredExpHamming_nonneg μm x' ym t)
  rw [integral_mul_const] at hint_mono
  exact hint_abs.trans (hint_mono.trans_eq (mul_comm _ _))

private lemma integral_centeredExpHamming_le_of_error_bounds {m : ℕ} (hm1 : 1 ≤ m)
    (μm : Measure (Fin m → Bool)) [IsProbabilityMeasure μm]
    (ym : Fin m → Bool) (t : ℝ)
    (herr : ∀ (k : ℕ) (hk : k + 1 ≤ m), 1 ≤ k →
      |inductiveErrorTerm hk μm ym t| ≤
        smallVarCoeff μm ym t (k + 1) * Real.exp (t ^ 2 / 2) *
          ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + Real.exp (t ^ 2 / 2))) :
    ∫ x', centeredExpHamming μm x' ym t ∂μm ≤
      Real.exp (t ^ 2 / 2) *
        ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μm ym t j + Real.exp (t ^ 2 / 2)) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hle := integral_centeredExpHamming_le μm ym t
    rw [weightedInductiveErrorSum_one, add_zero] at hle
    have hicc : Finset.Icc 2 1 = ∅ := by decide
    rw [hicc, Finset.prod_empty, mul_one]
    simpa using hle
  · let c : ℝ := Real.exp (t ^ 2 / 2)
    change ∫ x', centeredExpHamming μm x' ym t ∂μm ≤
      c * ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μm ym t j + c)
    have hbase := integral_centeredExpHamming_le μm ym t
    have hsum_abs :
        weightedInductiveErrorSum m μm ym t ≤
          ∑ k ∈ (Finset.Ico 1 m).attach,
            Real.exp (((m : ℝ) - k.1 - 1) * t ^ 2 / 2) *
              |inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μm ym t| := by
      refine (le_abs_self _).trans ?_
      rw [weightedInductiveErrorSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum_dite :
        (∑ k ∈ (Finset.Ico 1 m).attach,
            Real.exp (((m : ℝ) - k.1 - 1) * t ^ 2 / 2) *
              |inductiveErrorTerm (Finset.mem_Ico.mp k.2).2 μm ym t|) =
          ∑ k ∈ Finset.Ico 1 m,
            if hk : k + 1 ≤ m then
              Real.exp (((m : ℝ) - k - 1) * t ^ 2 / 2) *
                |inductiveErrorTerm hk μm ym t|
            else 0 := by
      rw [← Finset.sum_attach (Finset.Ico 1 m)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_Ico.mp k.2).2)
    have hIco_split : Finset.Ico 1 m = insert 1 (Finset.Icc 2 (m - 1)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have h1_not_mem : 1 ∉ Finset.Icc 2 (m - 1) := by simp
    have hk1_le : 1 + 1 ≤ m := hm2
    have hterm1 :
        (if hk : 1 + 1 ≤ m then
          Real.exp (((m : ℝ) - (1 : ℕ) - 1) * t ^ 2 / 2) *
            |inductiveErrorTerm hk μm ym t|
        else 0) ≤
          c * (Real.exp (((m - 2 : ℕ) : ℝ) * t ^ 2 / 2) * smallVarCoeff μm ym t 2) := by
      split_ifs
      have herr1 := herr 1 hk1_le (le_refl 1)
      have hicc1 : Finset.Icc 2 1 = ∅ := by decide
      rw [hicc1, Finset.prod_empty, mul_one] at herr1
      have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ) - 1 := by
        rw [Nat.cast_sub hm2]
        norm_num
        ring
      rw [hcast]
      calc
        Real.exp (((m : ℝ) - (1 : ℕ) - 1) * t ^ 2 / 2) *
            |inductiveErrorTerm hk1_le μm ym t|
          ≤ Real.exp (((m : ℝ) - (1 : ℕ) - 1) * t ^ 2 / 2) *
              (smallVarCoeff μm ym t (1 + 1) * c) :=
            mul_le_mul_of_nonneg_left herr1 (Real.exp_pos _).le
        _ = c * (Real.exp (((m : ℝ) - (1 : ℕ) - 1) * t ^ 2 / 2) *
              smallVarCoeff μm ym t 2) := by
            ring
    have hrest :
        (∑ k ∈ Finset.Icc 2 (m - 1),
          if hk : k + 1 ≤ m then
            Real.exp (((m : ℝ) - k - 1) * t ^ 2 / 2) *
              |inductiveErrorTerm hk μm ym t|
          else 0) ≤
          c * ∑ k ∈ Finset.Icc 2 (m - 1),
            Real.exp (((m - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) * smallVarCoeff μm ym t (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_le : k + 1 ≤ m := by omega
      split_ifs
      have herrk := herr k hk_le (by omega)
      have hcast : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      calc
        Real.exp (((m : ℝ) - k - 1) * t ^ 2 / 2) * |inductiveErrorTerm hk_le μm ym t|
          ≤ Real.exp (((m : ℝ) - k - 1) * t ^ 2 / 2) *
              (smallVarCoeff μm ym t (k + 1) * c *
                ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + c)) :=
            mul_le_mul_of_nonneg_left herrk (Real.exp_pos _).le
        _ = c * (Real.exp (((m : ℝ) - k - 1) * t ^ 2 / 2) * smallVarCoeff μm ym t (k + 1) *
              ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + c)) := by
            ring
    have hlead :
        Real.exp ((m : ℝ) * t ^ 2 / 2) =
          c * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      ring
    rw [hsum_dite, hIco_split, Finset.sum_insert h1_not_mem] at hsum_abs
    have hcomb :
        Real.exp ((m : ℝ) * t ^ 2 / 2) + weightedInductiveErrorSum m μm ym t ≤
          c * (Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 2) +
            Real.exp (((m - 2 : ℕ) : ℝ) * t ^ 2 / 2) * smallVarCoeff μm ym t 2 +
            ∑ k ∈ Finset.Icc 2 (m - 1),
              Real.exp (((m - k - 1 : ℕ) : ℝ) * t ^ 2 / 2) *
                smallVarCoeff μm ym t (k + 1) *
                ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + c)) := by
      linarith [hlead, hsum_abs, hterm1, hrest]
    rw [← prod_add_exp_sq_div_two_eq hm2 (smallVarCoeff μm ym t) t] at hcomb
    exact hbase.trans hcomb

private lemma abs_inductiveErrorTerm_le_prod {n m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    |inductiveErrorTerm hm μ y t| ≤
      smallVarCoeff μ y t (m + 1) * Real.exp (t ^ 2 / 2) *
        ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let μm := prefixMeasure (Nat.le_of_succ_le hm) μ
    let ym := prefixProj m n (Nat.le_of_succ_le hm) y
    have hint_le :
        ∫ x', centeredExpHamming μm x' ym t ∂μm ≤
          Real.exp (t ^ 2 / 2) *
            ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) := by
      have hprefix := integral_centeredExpHamming_le_of_error_bounds hm1 μm ym t ?_
      · have hprod :
            (∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μm ym t j + Real.exp (t ^ 2 / 2))) =
              ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [smallVarCoeff_prefixMeasure (Nat.le_of_succ_le hm) μ y t (Finset.mem_Icc.mp hj).2]
        rwa [hprod] at hprefix
      · intro k hk hk1
        have hk_n : k + 1 ≤ n := hk.trans (Nat.le_of_succ_le hm)
        rw [inductiveErrorTerm_prefixMeasure hk (Nat.le_of_succ_le hm) μ y t,
          smallVarCoeff_prefixMeasure (Nat.le_of_succ_le hm) μ y t hk]
        have hprod :
            (∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μm ym t j + Real.exp (t ^ 2 / 2))) =
              ∏ j ∈ Finset.Icc 2 k, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          rw [smallVarCoeff_prefixMeasure (Nat.le_of_succ_le hm) μ y t (by omega)]
        rw [hprod]
        exact ih k hk hk1 hk_n
    have hstep := abs_inductiveErrorTerm_le_mul_integral hm μ y ht
    have hcoeff_nonneg : 0 ≤ smallVarCoeff μ y t (m + 1) :=
      smallVarCoeff_nonneg μ y ht.le (m + 1)
    calc
      |inductiveErrorTerm hm μ y t|
        ≤ smallVarCoeff μ y t (m + 1) * ∫ x', centeredExpHamming μm x' ym t ∂μm := hstep
      _ ≤ smallVarCoeff μ y t (m + 1) *
            (Real.exp (t ^ 2 / 2) *
              ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hint_le hcoeff_nonneg
      _ = smallVarCoeff μ y t (m + 1) * Real.exp (t ^ 2 / 2) *
            ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) := by
          ring

/-- Base-level bound (`m = 1`) on the magnitude of the inductive error term for `t > 0`. -/
theorem abs_inductiveErrorTerm_one_le {n : ℕ} (hm : 1 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    |inductiveErrorTerm hm μ y t| ≤ smallVarCoeff μ y t 2 * Real.exp (t ^ 2 / 2) := by
  have h := abs_inductiveErrorTerm_le_prod (le_refl 1) hm μ y ht
  have hicc : Finset.Icc 2 1 = ∅ := by decide
  rw [hicc, Finset.prod_empty, mul_one] at h
  exact h

/-- Recursive product bound (`m ≥ 2`) on the magnitude of the inductive error term for `t > 0`. -/
theorem abs_inductiveErrorTerm_le {n m : ℕ} (hm2 : 2 ≤ m) (hm : m + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    |inductiveErrorTerm hm μ y t| ≤
      smallVarCoeff μ y t (m + 1) * Real.exp (t ^ 2 / 2) *
        ∏ j ∈ Finset.Icc 2 m, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) :=
  abs_inductiveErrorTerm_le_prod (by omega) hm μ y ht

/-- Small-variance exponential concentration bound for Hamming distance on `Fin n → Bool`. -/
theorem integral_centeredExpHamming_le_smallVariance {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    ∫ x, centeredExpHamming μ x y t ∂μ ≤
      Real.exp (t ^ 2 / 2) *
        ∏ j ∈ Finset.Icc 2 n, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2)) :=
  integral_centeredExpHamming_le_of_error_bounds hn μ y t
    fun _ hk hk1 ↦ abs_inductiveErrorTerm_le_prod hk1 hk μ y ht

/-- Specialization of the small-variance bound to `uniformCubeMeasure n`, recovering the exact
sub-Gaussian bound `exp (n * t ^ 2 / 2)`. -/
theorem integral_centeredExpHamming_uniformCubeMeasure_le {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    ∫ x, centeredExpHamming (uniformCubeMeasure n) x y t ∂(uniformCubeMeasure n) ≤
      Real.exp (n * t ^ 2 / 2) := by
  have h := integral_centeredExpHamming_le_smallVariance hn (uniformCubeMeasure n) y ht
  simp only [smallVarCoeff_uniformCubeMeasure, zero_add, Finset.prod_const,
    Nat.card_Icc, ← Real.exp_nat_mul] at h
  rw [← Real.exp_add] at h
  have hcast : (((n + 1 - 2 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    have hsub : n + 1 - 2 = n - 1 := by omega
    rw [hsub, Nat.cast_sub hn, Nat.cast_one]
  rw [hcast] at h
  have hexp : t ^ 2 / 2 + ((n : ℝ) - 1) * (t ^ 2 / 2) = (n : ℝ) * t ^ 2 / 2 := by ring
  rwa [hexp] at h

/-! ### Non-vacuity and intended-domain witness on `Fin 3 → Bool` -/

private def snoc3 (a b c : Bool) : Fin 3 → Bool :=
  Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c

private lemma snoc3_zero (a b c : Bool) : snoc3 a b c 0 = a := rfl
private lemma snoc3_one (a b c : Bool) : snoc3 a b c 1 = b := rfl
private lemma snoc3_two (a b c : Bool) : snoc3 a b c 2 = c := rfl

private lemma snoc3_apply (a b c : Bool) (i : Fin 3) :
    snoc3 a b c i = if i = 0 then a else if i = 1 then b else c := by
  fin_cases i <;> rfl

private lemma prefixProj_1_3_snoc3 (a b c : Bool) :
    prefixProj 1 3 (by decide) (snoc3 a b c) = Fin.snoc Fin.elim0 a := by
  ext i
  fin_cases i
  rfl

private lemma prefixProj_2_3_snoc3 (a b c : Bool) :
    prefixProj 2 3 (by decide) (snoc3 a b c) = Fin.snoc (Fin.snoc Fin.elim0 a) b := by
  ext i
  fin_cases i <;> rfl

private lemma sum_boolCube_succ {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (k + 1) → Bool) → M) :
    ∑ x : Fin (k + 1) → Bool, f x =
      ∑ x' : Fin k → Bool, ∑ b : Bool, f (Fin.snoc x' b) := by
  let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun x ↦ (prefixProj k (k + 1) (Nat.le_succ k) x, x (Fin.last k))
      left_inv := fun ⟨x', b⟩ ↦ Prod.ext (prefixProj_snoc (Nat.le_succ k) x' b) (by simp)
      right_inv := fun x ↦ by
        ext i
        refine Fin.lastCases (Fin.snoc_last _ _) (fun j ↦ ?_) i
        dsimp only
        rw [Fin.snoc_castSucc]
        rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (Fin.snoc p.1 p.2)) f (fun _ ↦ rfl)]
  exact Fintype.sum_prod_type _

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f (snoc3 a b c) := by
  rw [sum_boolCube_succ]
  simp_rw [sum_boolCube_succ]
  have h0 : ∀ g : (Fin 0 → Bool) → M, ∑ x0 : Fin 0 → Bool, g x0 = g Fin.elim0 :=
    fun g ↦ Fintype.sum_eq_single Fin.elim0 fun y hy ↦ (hy (Subsingleton.elim y _)).elim
  simp_rw [h0, Fintype.sum_bool]
  ac_rfl

private def witnessNNWeight (x : Fin 3 → Bool) : NNReal :=
  (1 / 2) *
    (if x 0 = x 1 then 3 / 4 else 1 / 4) *
    (if x 1 = x 2 then 2 / 3 else 1 / 3)

private lemma witnessNNWeight_sum : ∑ x : Fin 3 → Bool, witnessNNWeight x = 1 := by
  rw [sum_fin3_bool]
  simp only [Fintype.sum_bool, witnessNNWeight, snoc3_zero, snoc3_one, snoc3_two]
  norm_num

private def witnessWeight (x : Fin 3 → Bool) : ENNReal :=
  (witnessNNWeight x : ENNReal)

private lemma witnessWeight_sum : ∑ x : Fin 3 → Bool, witnessWeight x = 1 := by
  have hsum : (↑(∑ x : Fin 3 → Bool, witnessNNWeight x) : ENNReal) =
      ∑ x : Fin 3 → Bool, witnessWeight x := by
    simp only [witnessWeight]
    push_cast
    rfl
  rw [← hsum, witnessNNWeight_sum, ENNReal.coe_one]

private def witnessPMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype witnessWeight witnessWeight_sum

private def witnessMeasure : Measure (Fin 3 → Bool) :=
  witnessPMF.toMeasure

private lemma witnessMeasure_def : witnessMeasure = witnessPMF.toMeasure :=
  rfl

private instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure :=
  PMF.toMeasure.isProbabilityMeasure witnessPMF

private lemma witnessMeasure_real_singleton (x : Fin 3 → Bool) :
    witnessMeasure.real {x} = (1 / 2 : ℝ) *
      (if x 0 = x 1 then 3 / 4 else 1 / 4) *
      (if x 1 = x 2 then 2 / 3 else 1 / 3) := by
  rw [Measure.real_def, witnessMeasure_def,
    PMF.toMeasure_apply_singleton witnessPMF x (measurableSet_singleton x)]
  change (PMF.ofFintype witnessWeight witnessWeight_sum x).toReal = _
  rw [PMF.ofFintype_apply, witnessWeight, ENNReal.coe_toReal, witnessNNWeight]
  rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2 <;> simp

private lemma witnessMeasure_real_set (S : Set (Fin 3 → Bool)) :
    witnessMeasure.real S =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        S.indicator (fun _ ↦ (1 : ℝ)) (snoc3 a b c) *
          ((1 / 2 : ℝ) * (if a = b then 3 / 4 else 1 / 4) *
            (if b = c then 2 / 3 else 1 / 3)) := by
  have hmeas : MeasurableSet S := MeasurableSet.of_discrete
  have hind : witnessMeasure.real S =
      ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂witnessMeasure := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, integral_boolCube_eq_sum, sum_fin3_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two, mul_comm]

private lemma witness_prefix1_apply (a : Bool) :
    (prefixMeasure (by decide : 1 ≤ 3) witnessMeasure).real {Fin.snoc Fin.elim0 a} = 1 / 2 := by
  classical
  rw [prefixMeasure_def, Measure.real_def,
    Measure.map_apply (f := prefixProj 1 3 (by decide))
      (measurable_prefixProj 1 3 (by decide)) (measurableSet_singleton _),
    ← Measure.real_def, witnessMeasure_real_set]
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, prefixProj_1_3_snoc3,
    Fin.snoc_inj, true_and]
  cases a <;> simp only [Fintype.sum_bool] <;> norm_num

private lemma witness_prefix2_apply (a b : Bool) :
    (prefixMeasure (by decide : 2 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 := by
  classical
  rw [prefixMeasure_def, Measure.real_def,
    Measure.map_apply (f := prefixProj 2 3 (by decide))
      (measurable_prefixProj 2 3 (by decide)) (measurableSet_singleton _),
    ← Measure.real_def, witnessMeasure_real_set]
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, prefixProj_2_3_snoc3,
    Fin.snoc_inj, true_and]
  cases a <;> cases b <;> simp only [Fintype.sum_bool] <;> norm_num

private lemma witness_coord (i : Fin 3) :
    (coordMeasure witnessMeasure i).real {false} = 1 / 2 := by
  classical
  rw [coordMeasure_def, Measure.real_def,
    Measure.map_apply (f := fun x : Fin 3 → Bool ↦ x i)
      (measurable_pi_apply i) (measurableSet_singleton false),
    ← Measure.real_def, witnessMeasure_real_set]
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, snoc3_apply]
  fin_cases i <;> simp only [Fintype.sum_bool] <;> norm_num

private lemma witness_coord_true (i : Fin 3) :
    (coordMeasure witnessMeasure i).real {true} = 1 / 2 := by
  have h := coordMeasure_real_not witnessMeasure i false
  rw [witness_coord i] at h
  norm_num at h
  exact h

private lemma witness_condDev_1 (a b : Bool) :
    condDev (by decide : 1 + 1 ≤ 3) witnessMeasure (Fin.snoc Fin.elim0 a) b =
      if a = b then 1 / 4 else -1 / 4 := by
  rw [condDev_def, condProbBit_def]
  have h1 : (prefixMeasure (Nat.le_of_succ_le (by decide : 1 + 1 ≤ 3)) witnessMeasure).real
      {Fin.snoc Fin.elim0 a} = 1 / 2 := witness_prefix1_apply a
  have h2 : (prefixMeasure (by decide : 1 + 1 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 :=
    witness_prefix2_apply a b
  rw [h1, h2]
  cases b
  · rw [witness_coord ⟨1, by decide⟩]
    cases a <;> norm_num
  · rw [witness_coord_true ⟨1, by decide⟩]
    cases a <;> norm_num

private lemma witness_condDev_2 (a b d : Bool) :
    condDev (by decide : 2 + 1 ≤ 3) witnessMeasure
      (Fin.snoc (Fin.snoc Fin.elim0 a) b) d = if b = d then 1 / 6 else -1 / 6 := by
  rw [condDev_def, condProbBit_def]
  have h1 : (prefixMeasure (Nat.le_of_succ_le (by decide : 2 + 1 ≤ 3)) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 :=
    witness_prefix2_apply a b
  have h2 : (prefixMeasure (by decide : 2 + 1 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) d} =
      witnessMeasure.real {snoc3 a b d} := by
    rw [prefixMeasure_le_refl]
    rfl
  rw [h1, h2, witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two]
  cases d
  · rw [witness_coord ⟨2, by decide⟩]
    cases a <;> cases b <;> norm_num
  · rw [witness_coord_true ⟨2, by decide⟩]
    cases a <;> cases b <;> norm_num

private lemma witness_condDevSupNorm_1 :
    condDevSupNorm (by decide : 1 + 1 ≤ 3) witnessMeasure (fun _ ↦ false) = 1 / 4 := by
  rw [condDevSupNorm_eq_sup']
  have hconst : ∀ x' : Fin 1 → Bool,
      |condDev (by decide : 1 + 1 ≤ 3) witnessMeasure x' false| = 1 / 4 := by
    intro x'
    have hx' : x' = Fin.snoc Fin.elim0 (x' 0) := by
      ext i
      fin_cases i
      rfl
    rw [hx', witness_condDev_1]
    cases x' 0 <;> norm_num
  refine le_antisymm (Finset.sup'_le _ _ fun x' _ ↦ (hconst x').le) ?_
  have hmem := Finset.mem_univ (fun _ : Fin 1 ↦ false)
  exact (hconst (fun _ ↦ false)).symm.le.trans
    (Finset.le_sup' (fun x' : Fin 1 → Bool ↦
      |condDev (by decide : 1 + 1 ≤ 3) witnessMeasure x' false|) hmem)

private lemma witness_condDevSupNorm_2 :
    condDevSupNorm (by decide : 2 + 1 ≤ 3) witnessMeasure (fun _ ↦ false) = 1 / 6 := by
  rw [condDevSupNorm_eq_sup']
  have hconst : ∀ x' : Fin 2 → Bool,
      |condDev (by decide : 2 + 1 ≤ 3) witnessMeasure x' false| = 1 / 6 := by
    intro x'
    have hx' : x' = Fin.snoc (Fin.snoc Fin.elim0 (x' 0)) (x' 1) := by
      ext i
      fin_cases i <;> rfl
    rw [hx', witness_condDev_2]
    cases x' 1 <;> norm_num
  refine le_antisymm (Finset.sup'_le _ _ fun x' _ ↦ (hconst x').le) ?_
  have hmem := Finset.mem_univ (fun _ : Fin 2 ↦ false)
  exact (hconst (fun _ ↦ false)).symm.le.trans
    (Finset.le_sup' (fun x' : Fin 2 → Bool ↦
      |condDev (by decide : 2 + 1 ≤ 3) witnessMeasure x' false|) hmem)

private lemma witness_smallVarCoeff_2 (t : ℝ) :
    smallVarCoeff witnessMeasure (fun _ ↦ false) t 2 =
      Real.exp (-t * (1 / 2)) * (Real.exp t - 1) * (1 / 4) := by
  rw [smallVarCoeff_succ (by decide : 1 + 1 ≤ 3), smallVarFactor_def, witness_condDevSupNorm_1]
  have hnot : (!(false : Bool)) = true := rfl
  rw [hnot, witness_coord_true ⟨1, by decide⟩]

private lemma witness_smallVarCoeff_3 (t : ℝ) :
    smallVarCoeff witnessMeasure (fun _ ↦ false) t 3 =
      Real.exp (-t * (1 / 2)) * (Real.exp t - 1) * (1 / 6) := by
  rw [smallVarCoeff_succ (by decide : 2 + 1 ≤ 3), smallVarFactor_def, witness_condDevSupNorm_2]
  have hnot : (!(false : Bool)) = true := rfl
  rw [hnot, witness_coord_true ⟨2, by decide⟩]

private lemma witness_integral_centeredExpHamming_at_one :
    ∫ x, centeredExpHamming witnessMeasure x (fun _ ↦ false) 1 ∂witnessMeasure =
      (1 / 4 : ℝ) * Real.exp (-3 / 2) *
        (1 + Real.exp 1 + Real.exp 1 ^ 2 + Real.exp 1 ^ 3) := by
  let y₀ : Fin 3 → Bool := fun _ ↦ false
  have hexp_mean : ∫ z, (hammingDist z y₀ : ℝ) ∂witnessMeasure = 3 / 2 := by
    rw [integral_hammingDist_eq_sum_coordMeasure witnessMeasure y₀, Fin.sum_univ_three]
    have hnot : (!(false : Bool)) = true := rfl
    simp only [y₀, hnot, witness_coord_true]
    norm_num
  rw [integral_boolCube_eq_sum, sum_fin3_bool]
  have hterm : ∀ a b c : Bool,
      witnessMeasure.real {snoc3 a b c} * centeredExpHamming witnessMeasure (snoc3 a b c) y₀ 1 =
        witnessMeasure.real {snoc3 a b c} *
          Real.exp (-3 / 2) * (Real.exp 1) ^ (hammingDist (snoc3 a b c) y₀) := by
    intro a b c
    have harg : 1 * ((hammingDist (snoc3 a b c) y₀ : ℝ) - 3 / 2) =
        (-3 / 2 : ℝ) + ((hammingDist (snoc3 a b c) y₀ : ℕ) : ℝ) * 1 := by ring
    rw [centeredExpHamming_def, hexp_mean, harg, Real.exp_add, Real.exp_nat_mul]
    ring
  have hsum :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        witnessMeasure.real {snoc3 a b c} *
          centeredExpHamming witnessMeasure (snoc3 a b c) (fun _ ↦ false) 1) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          witnessMeasure.real {snoc3 a b c} *
            Real.exp (-3 / 2) * (Real.exp 1) ^ (hammingDist (snoc3 a b c) y₀) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ hterm a b c
  rw [hsum]
  simp_rw [witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two]
  have hd0 : hammingDist (snoc3 false false false) y₀ = 0 := by decide
  have hd1 : hammingDist (snoc3 false false true) y₀ = 1 := by decide
  have hd2 : hammingDist (snoc3 false true false) y₀ = 1 := by decide
  have hd3 : hammingDist (snoc3 false true true) y₀ = 2 := by decide
  have hd4 : hammingDist (snoc3 true false false) y₀ = 1 := by decide
  have hd5 : hammingDist (snoc3 true false true) y₀ = 2 := by decide
  have hd6 : hammingDist (snoc3 true true false) y₀ = 2 := by decide
  have hd7 : hammingDist (snoc3 true true true) y₀ = 3 := by decide
  simp only [Fintype.sum_bool, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  norm_num
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he2, he3]
  ring

/-- Nontrivial dependent-distribution witness on `Fin 3 → Bool`: constructs an explicit
non-product probability measure `μ` and center `y` with `condDevSupNorm = 1 / 4` at level `1` and
`1 / 6` at level `2`, strictly positive small-variance coefficients `smallVarCoeff μ y t 2` and
`smallVarCoeff μ y t 3` for all `t > 0`, and strict concentration at `t = 1`. -/
theorem exists_nontrivial_smallVariance_witness :
    ∃ (μ : Measure (Fin 3 → Bool)) (_ : IsProbabilityMeasure μ) (y : Fin 3 → Bool),
      (∃ x : Fin 3 → Bool, μ.real {x} ≠ ∏ i : Fin 3, (coordMeasure μ i).real {x i}) ∧
      (∃ (x' : Fin 1 → Bool) (b : Bool),
        condDev (by decide : 1 + 1 ≤ 3) μ x' b ≠ 0) ∧
      condDevSupNorm (by decide : 1 + 1 ≤ 3) μ y = 1 / 4 ∧
      condDevSupNorm (by decide : 2 + 1 ≤ 3) μ y = 1 / 6 ∧
      (∀ t : ℝ, 0 < t →
        0 < smallVarCoeff μ y t 2 ∧
        0 < smallVarCoeff μ y t 3 ∧
        ∫ x, centeredExpHamming μ x y t ∂μ ≤
          Real.exp (t ^ 2 / 2) *
            ∏ j ∈ Finset.Icc 2 3, (smallVarCoeff μ y t j + Real.exp (t ^ 2 / 2))) ∧
      (∫ x, centeredExpHamming μ x y 1 ∂μ <
        Real.exp ((1 : ℝ) ^ 2 / 2) *
          ∏ j ∈ Finset.Icc 2 3, (smallVarCoeff μ y 1 j + Real.exp ((1 : ℝ) ^ 2 / 2))) := by
  let y₀ : Fin 3 → Bool := fun _ ↦ false
  refine ⟨witnessMeasure, instIsProbabilityMeasureWitness, y₀, ?_, ?_,
    witness_condDevSupNorm_1, witness_condDevSupNorm_2, ?_, ?_⟩
  · refine ⟨y₀, ?_⟩
    rw [witnessMeasure_real_singleton, Fin.prod_univ_three]
    simp only [y₀, witness_coord]
    norm_num
  · refine ⟨Fin.snoc Fin.elim0 false, false, ?_⟩
    rw [witness_condDev_1]
    norm_num
  · intro t ht
    have h2 : 0 < smallVarCoeff witnessMeasure y₀ t 2 := by
      rw [witness_smallVarCoeff_2]
      exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
        (by norm_num)
    have h3 : 0 < smallVarCoeff witnessMeasure y₀ t 3 := by
      rw [witness_smallVarCoeff_3]
      exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
        (by norm_num)
    exact ⟨h2, h3, integral_centeredExpHamming_le_smallVariance (by decide) witnessMeasure y₀ ht⟩
  · rw [witness_integral_centeredExpHamming_at_one]
    have hicc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hicc, Finset.prod_pair (by decide)]
    have h2 : 0 < smallVarCoeff witnessMeasure y₀ 1 2 := by
      rw [witness_smallVarCoeff_2]
      exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)))
        (by norm_num)
    have h3 : 0 < smallVarCoeff witnessMeasure y₀ 1 3 := by
      rw [witness_smallVarCoeff_3]
      exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)))
        (by norm_num)
    have hcosh : (Real.exp (1 / 2) + Real.exp (-1 / 2)) / 2 ≤
        Real.exp ((1 / 2 : ℝ) ^ 2 / 2) := by
      have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by ring
      rw [hneg]
      exact cosh_le_exp_sq_div_two (1 / 2)
    have hcosh_cubed :
        ((Real.exp (1 / 2) + Real.exp (-1 / 2)) / 2) ^ 3 ≤ Real.exp (3 / 8) := by
      have hexp3 : (Real.exp ((1 / 2 : ℝ) ^ 2 / 2)) ^ 3 = Real.exp (3 / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      rw [← hexp3]
      exact pow_le_pow_left₀ (div_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
        (by norm_num)) hcosh 3
    have hlhs_eq :
        (1 / 4 : ℝ) * Real.exp (-3 / 2) * (1 + Real.exp 1) ^ 3 =
          2 * ((Real.exp (1 / 2) + Real.exp (-1 / 2)) / 2) ^ 3 := by
      have hfactor : (Real.exp (1 / 2) + Real.exp (-1 / 2)) / 2 =
          Real.exp (-1 / 2) * (1 + Real.exp 1) / 2 := by
        rw [mul_add, mul_one, ← Real.exp_add]
        have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [hhalf, add_comm]
      have hpow : (Real.exp (-1 / 2)) ^ 3 = Real.exp (-3 / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      rw [hfactor, div_pow, mul_pow, hpow]
      ring
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpoly :
        (1 : ℝ) + Real.exp 1 + Real.exp 1 ^ 2 + Real.exp 1 ^ 3 < (1 + Real.exp 1) ^ 3 := by
      nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    have hlhs_lt :
        (1 / 4 : ℝ) * Real.exp (-3 / 2) *
          (1 + Real.exp 1 + Real.exp 1 ^ 2 + Real.exp 1 ^ 3) < Real.exp (3 / 2) := by
      calc
        (1 / 4 : ℝ) * Real.exp (-3 / 2) *
            (1 + Real.exp 1 + Real.exp 1 ^ 2 + Real.exp 1 ^ 3)
          < (1 / 4 : ℝ) * Real.exp (-3 / 2) * (1 + Real.exp 1) ^ 3 :=
            mul_lt_mul_of_pos_left hpoly (mul_pos (by norm_num) (Real.exp_pos _))
        _ = 2 * ((Real.exp (1 / 2) + Real.exp (-1 / 2)) / 2) ^ 3 := hlhs_eq
        _ ≤ 2 * Real.exp (3 / 8) := mul_le_mul_of_nonneg_left hcosh_cubed (by norm_num)
        _ < Real.exp 1 * Real.exp (3 / 8) := mul_lt_mul_of_pos_right he_gt (Real.exp_pos _)
        _ = Real.exp (11 / 8) := by rw [← Real.exp_add]; congr 1; norm_num
        _ < Real.exp (3 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    have hrhs_gt :
        Real.exp (3 / 2) <
          Real.exp ((1 : ℝ) ^ 2 / 2) *
            ((smallVarCoeff witnessMeasure y₀ 1 2 + Real.exp ((1 : ℝ) ^ 2 / 2)) *
              (smallVarCoeff witnessMeasure y₀ 1 3 + Real.exp ((1 : ℝ) ^ 2 / 2))) := by
      have h32 : Real.exp (3 / 2) =
          Real.exp ((1 : ℝ) ^ 2 / 2) *
            (Real.exp ((1 : ℝ) ^ 2 / 2) * Real.exp ((1 : ℝ) ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        norm_num
      rw [h32]
      refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      exact mul_lt_mul (lt_add_of_pos_left _ h2) (lt_add_of_pos_left _ h3).le
        (Real.exp_pos _) (add_pos h2 (Real.exp_pos _)).le
    exact hlhs_lt.trans hrhs_gt

end Papers.arxiv_2408_02540

end
