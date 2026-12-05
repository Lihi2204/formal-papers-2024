module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import TauCeti.NumberTheory.Pisot.Basic
public import PaperLib.Combinatorics.Enumerative.DominanceComposition.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dominant Root, Pisot Property, and Binet Expansion for $D$-Bounded Compositions

This module studies the characteristic polynomial $P_D(z) = z^D - z^{D-1} - \dots - 1$ of the
$D$-generalized Fibonacci recurrence `Combinatorics.generalizedFib D t` counting $D$-bounded
compositions of $t$ (`Combinatorics.BoundedComposition t D`), its unique positive real root
$\alpha_D$, its leading Binet coefficient
$d_D = (\alpha_D - 1) / (2 + (D + 1)(\alpha_D - 2))$, and its exact Binet expansion over the
$D$ distinct complex roots of $P_D$.

## Main declarations

* `Papers.arxiv_2402_10437.charPoly`, `Papers.arxiv_2402_10437.charPolyC`:
  characteristic polynomial $z^D - z^{D-1} - \dots - 1$ over `ℝ` and `ℂ`.
* `Papers.arxiv_2402_10437.alphaD`: unique positive real root $\alpha_D$ of `charPoly D` for
  $D \ge 2$, with bounds $2(1 - 2^{-D}) \le \alpha_D < 2$, strict monotonicity in $D$, limit
  $\alpha_D \to 2$, and Pisot property (`alphaD_isPisot`).
* `Papers.arxiv_2402_10437.coeffD`: leading Binet coefficient $d_D$, with bounds
  $1/2 < d_D < 1$.
* `Papers.arxiv_2402_10437.binetCoeffC`,
  `Papers.arxiv_2402_10437.generalizedFib_eq_sum_binetCoeffC`: complex Binet expansion of
  `Combinatorics.generalizedFib D t` via Lagrange interpolation.

## Source correspondence

Source file: `Cusp_Excursions_and_Rec_geodesics_Accepted.tex`
(`arXiv:2402.10437v1`), Section 2 (`\label{boundedcompositions}`, lines 324–333):

* Characteristic polynomial $z^D - z^{D-1} - \dots - 1$ and unique positive root $\alpha_D$ with
  $2(1 - 2^{-D}) \le \alpha_D < 2$ and strict monotonicity: `charPoly`, `charPolyC`, `alphaD`,
  `alphaD_pos`, `eval_alphaD`, `alphaD_unique_of_pos`, `two_mul_one_sub_pow_le_alphaD`,
  `alphaD_lt_two`, `alphaD_strictMono`, `tendsto_alphaD_atTop`, `alphaD_isPisot`.
* Leading coefficient $d_D$: `coeffD`, `coeffD_pos`, `half_lt_coeffD`, `coeffD_lt_one`.

## Formalization Notes

None.
-/

public section

open Polynomial Filter Topology

namespace Papers.arxiv_2402_10437

/-! ### Elementary recurrence properties for `Combinatorics.generalizedFib` -/

/-- For `D ≤ t + 1`, `Combinatorics.generalizedFib D (t + 1)` satisfies the full order-`D` linear
recurrence. -/
theorem generalizedFib_recurrence_of_le {D t : ℕ} (h : D ≤ t + 1) :
    Combinatorics.generalizedFib D (t + 1) =
      ∑ i ∈ Finset.Icc 1 D, Combinatorics.generalizedFib D (t + 1 - i) := by
  rw [Combinatorics.generalizedFib_succ, Nat.min_eq_left h]

/-- For `1 ≤ D`, every term of `Combinatorics.generalizedFib D t` is strictly positive. -/
theorem generalizedFib_pos {D : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    0 < Combinatorics.generalizedFib D t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Combinatorics.generalizedFib_succ]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨1, ?_, by simpa using ih⟩
    simp only [Finset.mem_Icc, le_min_iff]
    exact ⟨le_rfl, hD, Nat.succ_pos _⟩

private lemma sum_two_pow_range_add_one (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    omega

/-- When `1 ≤ t ≤ D`, `Combinatorics.generalizedFib D t` equals `2 ^ (t - 1)`. -/
theorem generalizedFib_eq_two_pow_of_le {D t : ℕ} (ht0 : 1 ≤ t) (htD : t ≤ D) :
    Combinatorics.generalizedFib D t = 2 ^ (t - 1) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Combinatorics.generalizedFib_succ, Nat.min_eq_right htD, Finset.sum_Icc_succ_top (by omega),
      Nat.sub_self, Combinatorics.generalizedFib_zero]
    have hsum :
        ∑ i ∈ Finset.Icc 1 m, Combinatorics.generalizedFib D (m + 1 - i) =
          ∑ j ∈ Finset.range m, 2 ^ j := by
      refine Finset.sum_nbij' (fun i ↦ m - i) (fun j ↦ m - j) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro i hi; rw [Finset.mem_Icc] at hi; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [ih (m + 1 - i) (by omega) (by omega) (by omega)]
        congr 1; omega
    rw [hsum]
    simpa using sum_two_pow_range_add_one m

/-! ### Characteristic polynomials over `ℝ` and `ℂ` -/

/-- The characteristic polynomial `P_D(X) = X^D - X^{D-1} - \dots - 1` of the `D`-generalized
Fibonacci recurrence over `ℝ`. -/
noncomputable def charPoly (D : ℕ) : ℝ[X] :=
  X ^ D - ∑ i ∈ Finset.range D, X ^ i

/-- Definitional unfolding of `charPoly`. -/
theorem charPoly_def (D : ℕ) :
    charPoly D = X ^ D - ∑ i ∈ Finset.range D, X ^ i := by rfl

/-- Evaluation formula for `charPoly D`. -/
theorem charPoly_eval (D : ℕ) (x : ℝ) :
    (charPoly D).eval x = x ^ D - ∑ i ∈ Finset.range D, x ^ i := by
  rw [charPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum]
  simp

private lemma degree_sum_X_pow_lt {R : Type*} [Semiring R] [Nontrivial R] (D : ℕ) :
    (∑ i ∈ Finset.range D, (X : R[X]) ^ i).degree < D := by
  refine (degree_sum_le _ _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < (D : WithBot ℕ) := WithBot.bot_lt_coe D
  rw [Finset.sup_lt_iff hbot]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hi

/-- `charPoly D` is monic for every `D : ℕ`. -/
theorem charPoly_monic (D : ℕ) : (charPoly D).Monic := by
  rw [charPoly_def]
  refine (monic_X_pow D).sub_of_left ?_
  simpa using degree_sum_X_pow_lt (R := ℝ) D

/-- `charPoly D` has degree `D` for every `D : ℕ`. -/
theorem charPoly_natDegree (D : ℕ) : (charPoly D).natDegree = D := by
  have hdeg : (charPoly D).degree = D := by
    rw [charPoly_def,
      degree_sub_eq_left_of_degree_lt (by simpa using degree_sum_X_pow_lt (R := ℝ) D),
      degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg

/-- Algebraic identity `(X - 1) * charPoly D = X ^ (D + 1) - 2 * X ^ D + 1`. -/
theorem mul_charPoly_eq (D : ℕ) :
    (X - 1) * charPoly D = X ^ (D + 1) - 2 * X ^ D + 1 := by
  rw [charPoly_def, mul_sub, sub_mul, one_mul, ← pow_succ', mul_geom_sum]
  ring

/-- Step identity `(charPoly (D + 1)).eval x = x * (charPoly D).eval x - 1`. -/
theorem charPoly_succ_eval (D : ℕ) (x : ℝ) :
    (charPoly (D + 1)).eval x = x * (charPoly D).eval x - 1 := by
  simp only [charPoly_eval, Finset.sum_range_succ', pow_zero, pow_succ', mul_sub, Finset.mul_sum]
  ring

/-- The characteristic polynomial `P_D(z) = z^D - z^{D-1} - \dots - 1` over `ℂ`. -/
noncomputable def charPolyC (D : ℕ) : ℂ[X] :=
  X ^ D - ∑ i ∈ Finset.range D, X ^ i

/-- Definitional unfolding of `charPolyC`. -/
theorem charPolyC_def (D : ℕ) :
    charPolyC D = X ^ D - ∑ i ∈ Finset.range D, X ^ i := by rfl

/-- Evaluation formula for `charPolyC D`. -/
theorem charPolyC_eval (D : ℕ) (z : ℂ) :
    (charPolyC D).eval z = z ^ D - ∑ i ∈ Finset.range D, z ^ i := by
  rw [charPolyC_def, eval_sub, eval_pow, eval_X, eval_finsetSum]
  simp

/-- Base change of `charPoly D` from `ℝ` to `ℂ` is `charPolyC D`. -/
theorem charPoly_map_algebraMap (D : ℕ) :
    (charPoly D).map (algebraMap ℝ ℂ) = charPolyC D := by
  simp [charPoly_def, charPolyC_def, Polynomial.map_sum]

/-- `charPolyC D` is monic for every `D : ℕ`. -/
theorem charPolyC_monic (D : ℕ) : (charPolyC D).Monic := by
  rw [charPolyC_def]
  refine (monic_X_pow D).sub_of_left ?_
  simpa using degree_sum_X_pow_lt (R := ℂ) D

/-- `charPolyC D` has degree `D` for every `D : ℕ`. -/
theorem charPolyC_natDegree (D : ℕ) : (charPolyC D).natDegree = D := by
  have hdeg : (charPolyC D).degree = D := by
    rw [charPolyC_def,
      degree_sub_eq_left_of_degree_lt (by simpa using degree_sum_X_pow_lt (R := ℂ) D),
      degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg

/-- Algebraic identity `(X - 1) * charPolyC D = X ^ (D + 1) - 2 * X ^ D + 1`. -/
theorem mul_charPolyC_eq (D : ℕ) :
    (X - 1) * charPolyC D = X ^ (D + 1) - 2 * X ^ D + 1 := by
  rw [charPolyC_def, mul_sub, sub_mul, one_mul, ← pow_succ', mul_geom_sum]
  ring

/-! ### Elementary power & Bernoulli helpers -/

/-- Bernoulli's inequality for `1 - y` when `y ≤ 1`. -/
theorem bernoulli_sub {y : ℝ} (hy1 : y ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * y ≤ (1 - y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1y : 0 ≤ 1 - y := by linarith
    have hk : 0 ≤ (k : ℝ) * y ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    calc 1 - ((k : ℝ) + 1) * y ≤ (1 - (k : ℝ) * y) * (1 - y) := by nlinarith
      _ ≤ (1 - y) ^ k * (1 - y) := mul_le_mul_of_nonneg_right ih h1y

/-- Bernoulli's inequality for `1 + y` when `0 ≤ y`. -/
theorem bernoulli_add {y : ℝ} (hy0 : 0 ≤ y) (n : ℕ) :
    1 + (n : ℝ) * y ≤ (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1y : 0 ≤ 1 + y := by linarith
    have hk : 0 ≤ (k : ℝ) * y ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    calc 1 + ((k : ℝ) + 1) * y ≤ (1 + (k : ℝ) * y) * (1 + y) := by nlinarith
      _ ≤ (1 + y) ^ k * (1 + y) := mul_le_mul_of_nonneg_right ih h1y

/-- Power-of-two cancellation `2 ^ (a - b) * (2⁻¹) ^ a = (2⁻¹) ^ b` for `b ≤ a`. -/
theorem two_pow_sub_mul_inv_pow {a b : ℕ} (hab : b ≤ a) :
    (2 : ℝ) ^ (a - b) * (2 : ℝ)⁻¹ ^ a = (2 : ℝ)⁻¹ ^ b := by
  have ha : a = (a - b) + b := by omega
  have h1 : (2 : ℝ) ^ (a - b) * (2 : ℝ)⁻¹ ^ (a - b) = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (a - b) * (2 : ℝ)⁻¹ ^ a
      = (2 : ℝ) ^ (a - b) * ((2 : ℝ)⁻¹ ^ (a - b) * (2 : ℝ)⁻¹ ^ b) := by
        conv_lhs => rw [ha, pow_add]
        rw [Nat.add_sub_cancel]
    _ = ((2 : ℝ) ^ (a - b) * (2 : ℝ)⁻¹ ^ (a - b)) * (2 : ℝ)⁻¹ ^ b := by ring
    _ = (2 : ℝ)⁻¹ ^ b := by rw [h1, one_mul]

private lemma nat_le_two_pow_sub_one {D : ℕ} (hD : 2 ≤ D) : D ≤ 2 ^ (D - 1) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ k hk _ =>
    have hpow2 : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep : 2 ^ k = 2 ^ (k - 1) * 2 := by conv_lhs => rw [hk1, pow_succ]
    rw [Nat.add_sub_cancel]
    linarith

/-! ### Dominant positive root `α_D` and Pisot property -/

private lemma charPoly_eval_one (D : ℕ) : (charPoly D).eval 1 = 1 - (D : ℝ) := by
  simp [charPoly_eval]

private lemma charPoly_eval_two (D : ℕ) : (charPoly D).eval 2 = 1 := by
  have h := congrArg (eval (2 : ℝ)) (mul_charPoly_eq D)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow] at h
  have hev2 : (2 : ℝ[X]).eval 2 = 2 := by simp
  rw [hev2] at h
  linarith [show (2 : ℝ) ^ (D + 1) = 2 * 2 ^ D by ring]

private lemma charPoly_eval_lower_nonpos {D : ℕ} (hD : 2 ≤ D) :
    (charPoly D).eval (2 * (1 - (2 : ℝ)⁻¹ ^ D)) ≤ 0 := by
  set x : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ D)
  have hpow : (2 : ℝ)⁻¹ ^ D ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      _ = 1 / 4 := by norm_num
  have hx_gt_one : 1 < x := by dsimp [x]; linarith
  have hx_sub : 2 - x = 2 * (2 : ℝ)⁻¹ ^ D := by dsimp [x]; ring
  have hrel := congrArg (eval x) (mul_charPoly_eq D)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow] at hrel
  have hev2 : (2 : ℝ[X]).eval x = 2 := by simp
  rw [hev2] at hrel
  have hx_eq : (x - 1) * (charPoly D).eval x = 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ D) ^ D := by
    have h1 : x ^ (D + 1) - 2 * x ^ D + 1 = 1 - x ^ D * (2 - x) := by ring
    have h2 : x ^ D * (2 - x) = 2 * (1 - (2 : ℝ)⁻¹ ^ D) ^ D := by
      rw [hx_sub]
      calc x ^ D * (2 * (2 : ℝ)⁻¹ ^ D) = 2 * (x ^ D * (2 : ℝ)⁻¹ ^ D) := by ring
        _ = 2 * (x * (2 : ℝ)⁻¹) ^ D := by rw [← mul_pow]
        _ = 2 * (1 - (2 : ℝ)⁻¹ ^ D) ^ D := by congr 2; dsimp [x]; ring
    linarith
  have hbern : 1 ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ D) ^ D := by
    have h1 := bernoulli_sub (y := (2 : ℝ)⁻¹ ^ D) (by linarith) D
    have h2 : (D : ℝ) ≤ (2 : ℝ) ^ (D - 1) := by exact_mod_cast nat_le_two_pow_sub_one hD
    have h3 : (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ 1 / 2 := by
      calc (D : ℝ) * (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ) ^ (D - 1) * (2 : ℝ)⁻¹ ^ D := by gcongr
        _ = (2 : ℝ)⁻¹ ^ 1 := two_pow_sub_mul_inv_pow (by omega)
        _ = 1 / 2 := by norm_num
    linarith
  have hnonpos : (x - 1) * (charPoly D).eval x ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hnonpos (sub_pos.mpr hx_gt_one)

private lemma exists_root_charPoly {D : ℕ} (hD : 2 ≤ D) :
    ∃ x : ℝ, 0 < x ∧ (charPoly D).eval x = 0 := by
  set a : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ D)
  have ha_pos : 0 < a := by
    have : (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
    dsimp [a]; linarith
  have ha_lt_two : a < 2 := by
    have : 0 < (2 : ℝ)⁻¹ ^ D := by positivity
    dsimp [a]; linarith
  have h2_nonneg : (0 : ℝ) ≤ (charPoly D).eval 2 := by
    rw [charPoly_eval_two]; norm_num
  obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc ha_lt_two.le
    (charPoly D).continuous.continuousOn ⟨charPoly_eval_lower_nonpos hD, h2_nonneg⟩
  exact ⟨x, ha_pos.trans_le hxI.1, hx0⟩

/-- The unique positive real root `\alpha_D` of `charPoly D = X^D - X^{D-1} - \dots - 1` for
`2 ≤ D`. -/
noncomputable def alphaD (D : ℕ) : ℝ :=
  Classical.epsilon fun x : ℝ ↦ 0 < x ∧ (charPoly D).eval x = 0

/-- Definitional unfolding of `alphaD`. -/
theorem alphaD_def (D : ℕ) :
    alphaD D = Classical.epsilon fun x : ℝ ↦ 0 < x ∧ (charPoly D).eval x = 0 := by rfl

/-- For `2 ≤ D`, `alphaD D` is strictly positive. -/
theorem alphaD_pos {D : ℕ} (hD : 2 ≤ D) : 0 < alphaD D :=
  (Classical.epsilon_spec (exists_root_charPoly hD)).1

/-- For `2 ≤ D`, `alphaD D` is a root of `charPoly D`. -/
theorem eval_alphaD {D : ℕ} (hD : 2 ≤ D) : (charPoly D).eval (alphaD D) = 0 :=
  (Classical.epsilon_spec (exists_root_charPoly hD)).2

/-- For `2 ≤ D`, `(alphaD D) ^ D = ∑ i ∈ Finset.range D, (alphaD D) ^ i`. -/
theorem alphaD_pow_eq {D : ℕ} (hD : 2 ≤ D) :
    (alphaD D) ^ D = ∑ i ∈ Finset.range D, (alphaD D) ^ i := by
  have h := eval_alphaD hD
  rw [charPoly_eval, sub_eq_zero] at h
  exact h

/-- Any positive root of `charPoly D` for `2 ≤ D` equals `alphaD D`. -/
theorem alphaD_unique_of_pos {D : ℕ} (hD : 2 ≤ D) {x : ℝ} (hx : 0 < x)
    (heval : (charPoly D).eval x = 0) : x = alphaD D := by
  have h_inv_sum : ∀ {y : ℝ}, 0 < y → (charPoly D).eval y = 0 →
      ∑ j ∈ Finset.Icc 1 D, (y⁻¹) ^ j = 1 := by
    intro y hy hy0
    rw [charPoly_eval, sub_eq_zero] at hy0
    have hyD : y ^ D ≠ 0 := pow_ne_zero D hy.ne'
    have hdiv : (∑ i ∈ Finset.range D, y ^ i) / y ^ D = 1 := by rw [← hy0, div_self hyD]
    rw [Finset.sum_div] at hdiv
    rw [← hdiv]
    refine Finset.sum_nbij' (fun j ↦ D - j) (fun i ↦ D - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro i hi; rw [Finset.mem_range] at hi; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjD : D = (D - j) + j := by omega
      have hpow_j : y ^ D = y ^ (D - j) * y ^ j := by conv_lhs => rw [hjD, pow_add]
      rw [hpow_j, div_mul_cancel_left₀ (pow_ne_zero (D - j) hy.ne'), inv_pow]
  have hx_sum := h_inv_sum hx heval
  have ha_sum := h_inv_sum (alphaD_pos hD) (eval_alphaD hD)
  rcases lt_trichotomy x (alphaD D) with hlt | rfl | hgt
  · exfalso
    have hlt_sum : ∑ j ∈ Finset.Icc 1 D, ((alphaD D)⁻¹) ^ j <
        ∑ j ∈ Finset.Icc 1 D, (x⁻¹) ^ j := by
      refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact pow_le_pow_left₀ (inv_nonneg.mpr (alphaD_pos hD).le) (inv_anti₀ hx hlt.le) j
      · simpa using inv_strictAnti₀ hx hlt
    linarith
  · rfl
  · exfalso
    have hlt_sum : ∑ j ∈ Finset.Icc 1 D, (x⁻¹) ^ j <
        ∑ j ∈ Finset.Icc 1 D, ((alphaD D)⁻¹) ^ j := by
      refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact pow_le_pow_left₀ (inv_nonneg.mpr hx.le) (inv_anti₀ (alphaD_pos hD) hgt.le) j
      · simpa using inv_strictAnti₀ (alphaD_pos hD) hgt
    linarith

/-- For `2 ≤ D`, `1 < alphaD D`. -/
theorem one_lt_alphaD {D : ℕ} (hD : 2 ≤ D) : 1 < alphaD D := by
  by_contra hle
  have hle' : alphaD D ≤ 1 := not_lt.mp hle
  rcases eq_or_lt_of_le hle' with ha_eq | ha_lt
  · have h1 := eval_alphaD hD
    rw [ha_eq, charPoly_eval_one] at h1
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  · have h0 : 0 ∈ Finset.range D := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range D := Finset.mem_range.mpr (by omega)
    have hle_sum : (alphaD D) ^ 0 + (alphaD D) ^ 1 ≤
        ∑ i ∈ Finset.range D, (alphaD D) ^ i :=
      Finset.add_le_sum (fun i _ ↦ pow_nonneg (alphaD_pos hD).le i) h0 h1 (by omega)
    have hpow1 : (alphaD D) ^ D ≤ 1 := pow_le_one₀ (alphaD_pos hD).le ha_lt.le
    simp only [pow_zero, pow_one] at hle_sum
    linarith [alphaD_pow_eq hD, alphaD_pos hD]

/-- For `2 ≤ D` and `alphaD D < x`, `charPoly D` evaluates strictly positively at `x`. -/
theorem charPoly_eval_pos_of_gt_alphaD {D : ℕ} (hD : 2 ≤ D) {x : ℝ}
    (hx : alphaD D < x) : 0 < (charPoly D).eval x := by
  by_contra hle
  have hle' : (charPoly D).eval x ≤ 0 := not_lt.mp hle
  have hx_lt_two : x < 2 := by
    by_contra hx2
    have hx2' : 2 ≤ x := not_lt.mp hx2
    rcases eq_or_lt_of_le hx2' with rfl | hgt2
    · rw [charPoly_eval_two] at hle'; linarith
    · have hrel := congrArg (eval x) (mul_charPoly_eq D)
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow] at hrel
      have hev2 : (2 : ℝ[X]).eval x = 2 := by simp
      rw [hev2] at hrel
      have hpow_x : x ^ (D + 1) - 2 * x ^ D + 1 = x ^ D * (x - 2) + 1 := by rw [pow_succ]; ring
      have hpos_rhs : 0 < (x - 1) * (charPoly D).eval x := by
        have : 0 < x ^ D * (x - 2) + 1 := by positivity
        linarith
      nlinarith
  have h2_nonneg : (0 : ℝ) ≤ (charPoly D).eval 2 := by rw [charPoly_eval_two]; norm_num
  obtain ⟨y, hyI, hy0⟩ := intermediate_value_Icc hx_lt_two.le
    (charPoly D).continuous.continuousOn ⟨hle', h2_nonneg⟩
  have hy_eq := alphaD_unique_of_pos hD ((alphaD_pos hD).trans (hx.trans_le hyI.1)) hy0
  linarith [hyI.1]

/-- For `2 ≤ D` and `1 ≤ x < alphaD D`, `charPoly D` evaluates strictly negatively at `x`. -/
theorem charPoly_eval_neg_of_one_le_lt_alphaD {D : ℕ} (hD : 2 ≤ D) {x : ℝ}
    (hx1 : 1 ≤ x) (hx : x < alphaD D) : (charPoly D).eval x < 0 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
  · rw [charPoly_eval_one]
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  · by_contra hge
    have hge' : 0 ≤ (charPoly D).eval x := not_lt.mp hge
    have h1_nonpos : (charPoly D).eval 1 ≤ 0 := by
      rw [charPoly_eval_one]
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    obtain ⟨y, hyI, hy0⟩ := intermediate_value_Icc hx_gt1.le
      (charPoly D).continuous.continuousOn ⟨h1_nonpos, hge'⟩
    have hy_eq := alphaD_unique_of_pos hD (zero_lt_one.trans_le hyI.1) hy0
    linarith [hyI.2]

/-- Lower bound `2 * (1 - 2⁻¹ ^ D) ≤ alphaD D` for `2 ≤ D`. -/
theorem two_mul_one_sub_pow_le_alphaD {D : ℕ} (hD : 2 ≤ D) :
    2 * (1 - (2 : ℝ)⁻¹ ^ D) ≤ alphaD D := by
  by_contra hlt
  have hlt' : alphaD D < 2 * (1 - (2 : ℝ)⁻¹ ^ D) := not_le.mp hlt
  have hpos := charPoly_eval_pos_of_gt_alphaD hD hlt'
  linarith [charPoly_eval_lower_nonpos hD]

/-- Upper bound `alphaD D < 2` for `2 ≤ D`. -/
theorem alphaD_lt_two {D : ℕ} (hD : 2 ≤ D) : alphaD D < 2 := by
  by_contra hge
  have hge' : 2 ≤ alphaD D := not_lt.mp hge
  rcases eq_or_lt_of_le hge' with h2 | h2
  · have h := eval_alphaD hD
    rw [← h2, charPoly_eval_two] at h
    norm_num at h
  · have h := charPoly_eval_neg_of_one_le_lt_alphaD hD (by norm_num) h2
    rw [charPoly_eval_two] at h
    linarith

/-- Lower bound `3 / 2 ≤ alphaD D` for `2 ≤ D`. -/
theorem three_div_two_le_alphaD {D : ℕ} (hD : 2 ≤ D) : (3 : ℝ) / 2 ≤ alphaD D := by
  have hpow : (2 : ℝ)⁻¹ ^ D ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  linarith [two_mul_one_sub_pow_le_alphaD hD]

/-- The sequence `D ↦ alphaD D` is strictly increasing on `{D : ℕ | 2 ≤ D}`. -/
theorem alphaD_strictMono : StrictMonoOn alphaD {D : ℕ | 2 ≤ D} := by
  intro D₁ hD₁ D₂ hD₂ hlt
  have hneg : ∀ k : ℕ, 1 ≤ k → (charPoly (D₁ + k)).eval (alphaD D₁) < 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [charPoly_succ_eval, eval_alphaD hD₁]
      norm_num
    | succ k hk ih =>
      rw [← add_assoc, charPoly_succ_eval]
      have ha1 := one_lt_alphaD hD₁
      nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have heval_neg : (charPoly (D₁ + k + 1)).eval (alphaD D₁) < 0 := by
    rw [add_assoc]
    exact hneg (k + 1) (by omega)
  by_contra hge
  have hge' : alphaD (D₁ + k + 1) ≤ alphaD D₁ := not_lt.mp hge
  rcases eq_or_lt_of_le hge' with heq | hgt
  · have h0 : (charPoly (D₁ + k + 1)).eval (alphaD D₁) = 0 := by
      rw [← heq]
      exact eval_alphaD hD₂
    linarith
  · have hpos := charPoly_eval_pos_of_gt_alphaD hD₂ hgt
    linarith

/-- As `D → ∞`, `alphaD D` converges to `2`. -/
theorem tendsto_alphaD_atTop : Tendsto alphaD atTop (nhds 2) := by
  have hlim : Tendsto (fun D : ℕ ↦ 2 * (1 - (2 : ℝ)⁻¹ ^ D)) atTop (nhds 2) := by
    have h0 : Tendsto (fun D : ℕ ↦ (2 : ℝ)⁻¹ ^ D) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with D hD
    exact two_mul_one_sub_pow_le_alphaD hD
  · filter_upwards [eventually_ge_atTop 2] with D hD
    exact (alphaD_lt_two hD).le

/-- Fundamental identity `(alphaD D) ^ D * (2 - alphaD D) = 1` for `2 ≤ D`. -/
theorem alphaD_pow_mul_two_sub {D : ℕ} (hD : 2 ≤ D) :
    (alphaD D) ^ D * (2 - alphaD D) = 1 := by
  have hrel := congrArg (eval (alphaD D)) (mul_charPoly_eq D)
  rw [eval_mul, eval_alphaD hD, mul_zero] at hrel
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one] at hrel
  have hev2 : (2 : ℝ[X]).eval (alphaD D) = 2 := by simp
  rw [hev2] at hrel
  have hpow : (alphaD D) ^ (D + 1) = (alphaD D) ^ D * alphaD D := pow_succ (alphaD D) D
  linear_combination hrel - hpow

/-- Every complex root `z ≠ alphaD D` of `charPolyC D` lies strictly inside the open unit disk. -/
theorem norm_lt_one_of_root_charPolyC {D : ℕ} (hD : 2 ≤ D) {z : ℂ}
    (hz : (charPolyC D).eval z = 0) (hne : z ≠ (alphaD D : ℂ)) : ‖z‖ < 1 := by
  by_contra hge
  have hge' : 1 ≤ ‖z‖ := not_lt.mp hge
  have hz_ne_one : z ≠ 1 := by
    rintro rfl
    simp only [charPolyC_eval, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hz
    have hD1 : (D : ℂ) = 1 := (sub_eq_zero.mp hz).symm
    have : D = 1 := by exact_mod_cast hD1
    omega
  have hrel := congrArg (eval z) (mul_charPolyC_eq D)
  rw [eval_mul, hz, mul_zero] at hrel
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one] at hrel
  have hev2C : (2 : ℂ[X]).eval z = 2 := by simp
  rw [hev2C] at hrel
  have hzD_mul : z ^ D * (2 - z) = 1 := by
    have hpow : z ^ (D + 1) = z ^ D * z := pow_succ z D
    linear_combination hrel - hpow
  have hnorm_prod : ‖z‖ ^ D * ‖2 - z‖ = 1 := by
    have := congrArg norm hzD_mul
    simpa [norm_mul, norm_pow] using this
  have htri : (charPoly D).eval ‖z‖ ≤ 0 := by
    rw [charPoly_eval, sub_nonpos]
    have hz_pow : z ^ D = ∑ i ∈ Finset.range D, z ^ i := by
      rw [charPolyC_eval, sub_eq_zero] at hz
      exact hz
    calc ‖z‖ ^ D = ‖z ^ D‖ := (norm_pow z D).symm
      _ = ‖∑ i ∈ Finset.range D, z ^ i‖ := by rw [hz_pow]
      _ ≤ ∑ i ∈ Finset.range D, ‖z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range D, ‖z‖ ^ i := by simp [norm_pow]
  have hnorm_le_alpha : ‖z‖ ≤ alphaD D := by
    by_contra hgt
    linarith [charPoly_eval_pos_of_gt_alphaD hD (not_le.mp hgt)]
  have hnorm_lt_two : ‖z‖ < 2 := hnorm_le_alpha.trans_lt (alphaD_lt_two hD)
  have hrev : 2 - ‖z‖ ≤ ‖2 - z‖ := by
    simpa [Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using norm_sub_norm_le (2 : ℂ) z
  have hprod_le : ‖z‖ ^ D * (2 - ‖z‖) ≤ 1 := by
    calc ‖z‖ ^ D * (2 - ‖z‖) ≤ ‖z‖ ^ D * ‖2 - z‖ := by gcongr
      _ = 1 := hnorm_prod
  rcases eq_or_lt_of_le hge' with h1 | h1
  · have h2z : ‖2 - z‖ = 1 := by
      rw [← h1, one_pow, one_mul] at hnorm_prod
      exact hnorm_prod
    have hsq1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) h1.symm
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hsq2 : (2 - z.re) ^ 2 + z.im ^ 2 = 1 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) h2z
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hre : z.re = 1 := by linarith
    have him : z.im = 0 := by nlinarith
    exact hz_ne_one (Complex.ext hre him)
  · have hrel_r := congrArg (eval ‖z‖) (mul_charPoly_eq D)
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow] at hrel_r
    have hev2R : (2 : ℝ[X]).eval ‖z‖ = 2 := by simp
    rw [hev2R] at hrel_r
    have hnonneg : 0 ≤ (‖z‖ - 1) * (charPoly D).eval ‖z‖ := by
      linarith [show ‖z‖ ^ (D + 1) - 2 * ‖z‖ ^ D + 1 = 1 - ‖z‖ ^ D * (2 - ‖z‖) by ring]
    have heval_nonneg : 0 ≤ (charPoly D).eval ‖z‖ :=
      nonneg_of_mul_nonneg_right hnonneg (sub_pos.mpr h1)
    have heval_zero : (charPoly D).eval ‖z‖ = 0 := le_antisymm htri heval_nonneg
    have hnorm_eq : ‖z‖ = alphaD D :=
      alphaD_unique_of_pos hD (zero_lt_one.trans h1) heval_zero
    have h2z_eq : ‖2 - z‖ = 2 - ‖z‖ := by
      have hpos_pow : 0 < ‖z‖ ^ D := by positivity
      have heq1 : ‖z‖ ^ D * ‖2 - z‖ = ‖z‖ ^ D * (2 - ‖z‖) :=
        hnorm_prod.trans (by rw [hnorm_eq, alphaD_pow_mul_two_sub hD])
      exact mul_left_cancel₀ hpos_pow.ne' heq1
    have hsq1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, ← sq]
    have hsq2 : (2 - z.re) ^ 2 + z.im ^ 2 = (2 - ‖z‖) ^ 2 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) h2z_eq
      simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
    have hre : z.re = alphaD D := by linarith
    have him : z.im = 0 := by nlinarith
    exact hne (Complex.ext hre him)

/-- For `2 ≤ D`, the dominant root `alphaD D` is a Pisot number. -/
theorem alphaD_isPisot {D : ℕ} (hD : 2 ≤ D) : TauCeti.IsPisot (alphaD D) := by
  let P : ℤ[X] := X ^ D - ∑ i ∈ Finset.range D, X ^ i
  have hP_monic : P.Monic := by
    refine (monic_X_pow D).sub_of_left ?_
    simpa using degree_sum_X_pow_lt (R := ℤ) D
  have hP_mapR : P.map (algebraMap ℤ ℝ) = charPoly D := by
    simp [P, charPoly_def, Polynomial.map_sum]
  have hP_mapC : P.map (algebraMap ℤ ℂ) = charPolyC D := by
    simp [P, charPolyC_def, Polynomial.map_sum]
  refine TauCeti.IsPisot.of_monic hP_monic ?_ (one_lt_alphaD hD) ?_
  · rw [aeval_def, eval₂_eq_eval_map, hP_mapR]
    exact eval_alphaD hD
  · intro z hz hne
    rw [mem_aroots, aeval_def, eval₂_eq_eval_map, hP_mapC] at hz
    exact norm_lt_one_of_root_charPolyC hD hz.2 hne

/-! ### Leading Binet coefficient `d_D` -/

/-- The leading Binet coefficient `d_D = (\alpha_D - 1) / (2 + (D + 1)(\alpha_D - 2))` in the
asymptotic formula for `Combinatorics.generalizedFib D t`. -/
noncomputable def coeffD (D : ℕ) : ℝ :=
  (alphaD D - 1) / (2 + (D + 1 : ℝ) * (alphaD D - 2))

/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (D : ℕ) :
    coeffD D = (alphaD D - 1) / (2 + (D + 1 : ℝ) * (alphaD D - 2)) := by rfl

/-- For `2 ≤ D`, the denominator `2 + (D + 1) * (alphaD D - 2)` of `coeffD D` is strictly
positive. -/
theorem coeffD_denom_pos {D : ℕ} (hD : 2 ≤ D) :
    0 < 2 + (D + 1 : ℝ) * (alphaD D - 2) := by
  have hstep : (D + 1 : ℝ) < 2 * (3 / 2 : ℝ) ^ D := by
    induction D, hD using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
        calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      push_cast
      rw [pow_succ]
      calc (k : ℝ) + 1 + 1 < 2 * (3 / 2 : ℝ) ^ k + 2 := by linarith
        _ ≤ 2 * ((3 / 2 : ℝ) ^ k * (3 / 2)) := by nlinarith
  have ha_ge := three_div_two_le_alphaD hD
  have ha_lt := alphaD_lt_two hD
  have hpow_le : (3 / 2 : ℝ) ^ D ≤ (alphaD D) ^ D := pow_le_pow_left₀ (by norm_num) ha_ge D
  have hprod_lt : (D + 1 : ℝ) * (2 - alphaD D) < 2 := by
    calc (D + 1 : ℝ) * (2 - alphaD D)
        < (2 * (3 / 2 : ℝ) ^ D) * (2 - alphaD D) :=
          mul_lt_mul_of_pos_right hstep (sub_pos.mpr ha_lt)
      _ ≤ (2 * (alphaD D) ^ D) * (2 - alphaD D) := by gcongr
      _ = 2 * ((alphaD D) ^ D * (2 - alphaD D)) := by ring
      _ = 2 := by rw [alphaD_pow_mul_two_sub hD, mul_one]
  linarith

/-- For `2 ≤ D`, `1 / 2 < coeffD D`. -/
theorem half_lt_coeffD {D : ℕ} (hD : 2 ≤ D) : 1 / 2 < coeffD D := by
  rw [coeffD_def, lt_div_iff₀ (coeffD_denom_pos hD)]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have h2a : 0 < 2 - alphaD D := sub_pos.mpr (alphaD_lt_two hD)
  nlinarith

/-- For `2 ≤ D`, `0 < coeffD D`. -/
theorem coeffD_pos {D : ℕ} (hD : 2 ≤ D) : 0 < coeffD D :=
  lt_trans (by norm_num) (half_lt_coeffD hD)

/-- For `2 ≤ D`, `coeffD D < 1`. -/
theorem coeffD_lt_one {D : ℕ} (hD : 2 ≤ D) : coeffD D < 1 := by
  rw [coeffD_def, div_lt_one (coeffD_denom_pos hD)]
  have hstep : (D : ℝ) < (3 / 2 : ℝ) ^ D := by
    induction D, hD using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
        calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      push_cast
      rw [pow_succ]
      calc (k : ℝ) + 1 < (3 / 2 : ℝ) ^ k + 1 := by linarith
        _ ≤ (3 / 2 : ℝ) ^ k * (3 / 2) := by nlinarith
  have ha_ge := three_div_two_le_alphaD hD
  have ha_lt := alphaD_lt_two hD
  have hpow_le : (3 / 2 : ℝ) ^ D ≤ (alphaD D) ^ D := pow_le_pow_left₀ (by norm_num) ha_ge D
  have hprod_lt : (D : ℝ) * (2 - alphaD D) < 1 := by
    calc (D : ℝ) * (2 - alphaD D)
        < (3 / 2 : ℝ) ^ D * (2 - alphaD D) :=
          mul_lt_mul_of_pos_right hstep (sub_pos.mpr ha_lt)
      _ ≤ (alphaD D) ^ D * (2 - alphaD D) := by gcongr
      _ = 1 := alphaD_pow_mul_two_sub hD
  linarith

/-! ### Complex root expansion (Binet formula) -/

/-- The Binet coefficient `β^(D-1) / P_D'(β)` associated to a complex root `β` of `charPolyC D`. -/
noncomputable def binetCoeffC (D : ℕ) (β : ℂ) : ℂ :=
  β ^ (D - 1) / (derivative (charPolyC D)).eval β

/-- Definitional unfolding of `binetCoeffC`. -/
theorem binetCoeffC_def (D : ℕ) (β : ℂ) :
    binetCoeffC D β = β ^ (D - 1) / (derivative (charPolyC D)).eval β := by rfl

private lemma isCoprime_of_forall_not_eval_eq_zero {f g : ℂ[X]} (hf : f ≠ 0)
    (h : ∀ z : ℂ, f.eval z = 0 → g.eval z ≠ 0) : IsCoprime f g := by
  by_contra hnc
  set d := EuclideanDomain.gcd f g
  have hd_ne : d ≠ 0 := fun h0 ↦ hf (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hd_not_unit : ¬IsUnit d := fun hu ↦ hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have hd_deg : d.degree ≠ 0 := (degree_pos_of_ne_zero_of_nonunit hd_ne hd_not_unit).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hd_deg
  rw [IsRoot.def] at hz
  have hfz : f.eval z = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left f g) hz
  have hgz : g.eval z = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right f g) hz
  exact h z hfz hgz

/-- For `2 ≤ D`, every complex root of `charPolyC D` is simple. -/
theorem charPolyC_derivative_ne_zero {D : ℕ} (hD : 2 ≤ D) {z : ℂ}
    (hz : (charPolyC D).eval z = 0) : (derivative (charPolyC D)).eval z ≠ 0 := by
  intro hderiv
  have hz_ne_zero : z ≠ 0 := by
    rintro rfl
    simp [charPolyC_eval, show D ≠ 0 by omega] at hz
  have hz_ne_one : z ≠ 1 := by
    rintro rfl
    simp only [charPolyC_eval, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hz
    have hD1 : (D : ℂ) = 1 := (sub_eq_zero.mp hz).symm
    have : D = 1 := by exact_mod_cast hD1
    omega
  have hrel := congrArg derivative (mul_charPolyC_eq D)
  have h2C : (2 : ℂ[X]) = C 2 := map_ofNat C 2
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    h2C] at hrel
  have hev := congrArg (eval z) hrel
  rw [eval_add, eval_mul, hz, hderiv, mul_zero, zero_add] at hev
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
    derivative_one, zero_mul, zero_add, add_zero, eval_sub, eval_mul, eval_C, eval_pow,
    eval_X] at hev
  have hcast : ((D + 1 : ℕ) : ℂ) = (D : ℂ) + 1 := Nat.cast_succ D
  rw [Nat.add_sub_cancel, hcast] at hev
  have hzD1 : z ^ (D - 1) ≠ 0 := pow_ne_zero (D - 1) hz_ne_zero
  have hev' : z ^ (D - 1) * ((D + 1 : ℂ) * z - 2 * (D : ℂ)) = 0 := by
    have hD1 : (D - 1) + 1 = D := by omega
    calc z ^ (D - 1) * ((D + 1 : ℂ) * z - 2 * (D : ℂ))
        = (D + 1 : ℂ) * (z ^ (D - 1) * z) - 2 * ((D : ℂ) * z ^ (D - 1)) := by ring
      _ = (D + 1 : ℂ) * z ^ ((D - 1) + 1) - 2 * ((D : ℂ) * z ^ (D - 1)) := by rw [← pow_succ]
      _ = (D + 1 : ℂ) * z ^ D - 2 * ((D : ℂ) * z ^ (D - 1)) := by rw [hD1]
      _ = 0 := by linear_combination -hev
  have hlin : (D + 1 : ℂ) * z = 2 * (D : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hev').resolve_left hzD1)
  have hrel0 := congrArg (eval z) (mul_charPolyC_eq D)
  rw [eval_mul, hz, mul_zero] at hrel0
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one] at hrel0
  have hev2 : (2 : ℂ[X]).eval z = 2 := by simp
  rw [hev2] at hrel0
  have hpow_eq : (D + 1 : ℂ) ^ (D + 1) * (z ^ (D + 1) - 2 * z ^ D + 1) = 0 := by
    rw [← hrel0, mul_zero]
  have hz_pow1 : ((D + 1 : ℂ) * z) ^ (D + 1) = (2 * (D : ℂ)) ^ (D + 1) := by rw [hlin]
  have hz_pow2 : ((D + 1 : ℂ) * z) ^ D = (2 * (D : ℂ)) ^ D := by rw [hlin]
  have hnat_eq : (D + 1 : ℂ) ^ (D + 1) = 2 ^ (D + 1) * (D : ℂ) ^ D := by
    have h1 : (D + 1 : ℂ) ^ (D + 1) * z ^ (D + 1) = ((D + 1 : ℂ) * z) ^ (D + 1) :=
      (mul_pow _ _ _).symm
    have h2 : (D + 1 : ℂ) ^ (D + 1) * (2 * z ^ D) =
        2 * (D + 1 : ℂ) * ((D + 1 : ℂ) * z) ^ D := by rw [mul_pow]; ring
    rw [mul_add, mul_sub, h1, h2, hz_pow1, hz_pow2, mul_one] at hpow_eq
    have h3 : (2 * (D : ℂ)) ^ (D + 1) - 2 * (D + 1 : ℂ) * (2 * (D : ℂ)) ^ D =
        - (2 ^ (D + 1) * (D : ℂ) ^ D) := by
      rw [mul_pow, pow_succ]; ring
    linear_combination hpow_eq - h3
  have hnat : (D + 1) ^ (D + 1) = 2 ^ (D + 1) * D ^ D := by exact_mod_cast hnat_eq
  have hcop : Nat.Coprime ((D + 1) ^ (D + 1)) (D ^ D) :=
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left D)).pow (D + 1) D
  have hdvd : D ^ D ∣ (D + 1) ^ (D + 1) := ⟨2 ^ (D + 1), by linarith⟩
  have hD_one : D ^ D = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd (dvd_refl _)
  have hD_ge4 : 4 ≤ D ^ D := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
      _ ≤ D ^ D := Nat.pow_le_pow_left (by omega) D
  omega

/-- For `2 ≤ D`, `charPolyC D` is separable. -/
theorem charPolyC_separable {D : ℕ} (hD : 2 ≤ D) : (charPolyC D).Separable :=
  isCoprime_of_forall_not_eval_eq_zero (charPolyC_monic D).ne_zero
    fun _ hz ↦ charPolyC_derivative_ne_zero hD hz

/-- For `2 ≤ D`, `charPolyC D` has exactly `D` distinct complex roots. -/
theorem charPolyC_roots_card {D : ℕ} (hD : 2 ≤ D) :
    (charPolyC D).roots.toFinset.card = D := by
  have hdeg := charPolyC_natDegree D
  have hnodup : (charPolyC D).roots.Nodup := nodup_roots (charPolyC_separable hD)
  rw [Multiset.toFinset_card_of_nodup hnodup,
    ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits (charPolyC D)), hdeg]

private lemma nodal_roots_eq_charPolyC {D : ℕ} (hD : 2 ≤ D) :
    Lagrange.nodal (charPolyC D).roots.toFinset id = charPolyC D := by
  have hmonic := charPolyC_monic D
  have hnodup : (charPolyC D).roots.Nodup := nodup_roots (charPolyC_separable hD)
  have hcard : (charPolyC D).roots.card = (charPolyC D).natDegree := by
    rw [← Splits.natDegree_eq_card_roots (IsAlgClosed.splits (charPolyC D))]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have hnodal : Lagrange.nodal (charPolyC D).roots.toFinset id =
      ((charPolyC D).roots.map fun a ↦ X - C a).prod := by
    rw [Lagrange.nodal]
    simp only [id_eq]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
  exact hnodal.trans hprod

private lemma sum_pow_div_derivative {D : ℕ} (hD : 2 ≤ D) {k : ℕ} (hk : k < D) :
    ∑ β ∈ (charPolyC D).roots.toFinset,
      β ^ k / (derivative (charPolyC D)).eval β = if k = D - 1 then 1 else 0 := by
  set S := (charPolyC D).roots.toFinset
  have hcard : S.card = D := charPolyC_roots_card hD
  have hinj : Set.InjOn (id : ℂ → ℂ) S := Function.injective_id.injOn
  have hdeg : ((X : ℂ[X]) ^ k).degree < S.card := by
    rw [hcard, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have hcoeff := Lagrange.coeff_eq_sum hinj (P := (X : ℂ[X]) ^ k) hdeg
  rw [hcard, coeff_X_pow] at hcoeff
  simp only [eq_comm (a := D - 1)] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hnodal := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : ℂ → ℂ)) hβ
  rw [nodal_roots_eq_charPolyC hD, Lagrange.eval_nodal] at hnodal
  simp only [id_eq] at hnodal
  simp [hnodal]

/-- Exact complex Binet formula for `Combinatorics.generalizedFib D t` (`2 ≤ D`). -/
theorem generalizedFib_eq_sum_binetCoeffC {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    (Combinatorics.generalizedFib D t : ℂ) =
      ∑ β ∈ (charPolyC D).roots.toFinset, binetCoeffC D β * β ^ t := by
  set S := (charPolyC D).roots.toFinset
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [Combinatorics.generalizedFib_zero, Nat.cast_one, pow_zero, mul_one,
        binetCoeffC_def]
      have h := sum_pow_div_derivative hD (k := D - 1) (by omega)
      simpa using h.symm
    · have hroot_pow : ∀ β ∈ S, β ^ D = ∑ i ∈ Finset.range D, β ^ i := by
        intro β hβ
        rw [Multiset.mem_toFinset, mem_roots (charPolyC_monic D).ne_zero,
          IsRoot.def, charPolyC_eval, sub_eq_zero] at hβ
        exact hβ
      by_cases htD : t ≤ D - 1
      · have hstep : ∑ β ∈ S, binetCoeffC D β * β ^ t =
            ∑ i ∈ Finset.Icc 1 t, ∑ β ∈ S, binetCoeffC D β * β ^ (t - i) := by
          have hexp : ∀ β ∈ S, binetCoeffC D β * β ^ t =
              ∑ i ∈ Finset.Icc 1 D, β ^ (D - 1 + t - i) / (derivative (charPolyC D)).eval β := by
            intro β hβ
            have hpow_eq : β ^ (D - 1) * β ^ t = β ^ (t - 1) * β ^ D := by
              rw [← pow_add, ← pow_add]
              congr 1; omega
            rw [binetCoeffC_def, div_mul_eq_mul_div, hpow_eq, hroot_pow β hβ, Finset.mul_sum,
              Finset.sum_div]
            refine Finset.sum_nbij' (fun j ↦ D - j) (fun i ↦ D - i) ?_ ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
            · intro j hj; rw [Finset.mem_range] at hj; omega
            · intro i hi; rw [Finset.mem_Icc] at hi; omega
            · intro j hj
              rw [Finset.mem_range] at hj
              rw [← pow_add]
              congr 2; omega
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          have hsplit : Finset.Icc 1 D = Finset.Icc 1 t ∪ Finset.Icc (t + 1) D := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) D) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
          rw [hsplit, Finset.sum_union hdisj]
          have hzero : ∑ i ∈ Finset.Icc (t + 1) D,
              ∑ β ∈ S, β ^ (D - 1 + t - i) / (derivative (charPolyC D)).eval β = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [sum_pow_div_derivative hD (by omega), ite_eq_right_iff]
            intro h; omega
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [binetCoeffC_def, div_mul_eq_mul_div, ← pow_add]
          congr 2; omega
        rw [hstep]
        have hih_sum : ∑ i ∈ Finset.Icc 1 t, ∑ β ∈ S, binetCoeffC D β * β ^ (t - i) =
            ∑ i ∈ Finset.Icc 1 t, (Combinatorics.generalizedFib D (t - i) : ℂ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact (ih (t - i) (by omega)).symm
        rw [hih_sum]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        rw [Combinatorics.generalizedFib_succ, Nat.min_eq_right (by omega : m + 1 ≤ D),
          Nat.cast_sum]
      · have hstep : ∑ β ∈ S, binetCoeffC D β * β ^ t =
            ∑ i ∈ Finset.Icc 1 D, ∑ β ∈ S, binetCoeffC D β * β ^ (t - i) := by
          have hexp : ∀ β ∈ S, binetCoeffC D β * β ^ t =
              ∑ i ∈ Finset.Icc 1 D, binetCoeffC D β * β ^ (t - i) := by
            intro β hβ
            have htD_eq : t = (t - D) + D := by omega
            have hpow_eq : β ^ t = β ^ (t - D) * β ^ D := by conv_lhs => rw [htD_eq, pow_add]
            rw [hpow_eq, hroot_pow β hβ, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_nbij' (fun j ↦ D - j) (fun i ↦ D - i) ?_ ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
            · intro j hj; rw [Finset.mem_range] at hj; omega
            · intro i hi; rw [Finset.mem_Icc] at hi; omega
            · intro j hj
              rw [Finset.mem_range] at hj
              congr 1
              rw [← pow_add]
              congr 1; omega
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        rw [hstep]
        have hih_sum : ∑ i ∈ Finset.Icc 1 D, ∑ β ∈ S, binetCoeffC D β * β ^ (t - i) =
            ∑ i ∈ Finset.Icc 1 D, (Combinatorics.generalizedFib D (t - i) : ℂ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          exact (ih (t - i) (by omega)).symm
        rw [hih_sum]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        rw [generalizedFib_recurrence_of_le (by omega : D ≤ m + 1), Nat.cast_sum]

/-- Rational closed form `binetCoeffC D β = (β - 1) / (2 + (D + 1) * (β - 2))` for every root `β`
of `charPolyC D` (`2 ≤ D`). -/
theorem binetCoeffC_eq_rat {D : ℕ} (hD : 2 ≤ D) {β : ℂ}
    (hβ : (charPolyC D).eval β = 0) :
    binetCoeffC D β = (β - 1) / (2 + (D + 1 : ℂ) * (β - 2)) := by
  have hβ_ne_zero : β ≠ 0 := by
    rintro rfl
    simp only [charPolyC_eval, zero_pow (by omega : D ≠ 0), zero_sub] at hβ
    have hsum : ∑ i ∈ Finset.range D, (0 : ℂ) ^ i = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; exact zero_pow hi0
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    rw [hsum] at hβ
    norm_num at hβ
  have hβ_ne_one : β ≠ 1 := by
    rintro rfl
    simp only [charPolyC_eval, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hβ
    have hD1 : (D : ℂ) = 1 := (sub_eq_zero.mp hβ).symm
    have : D = 1 := by exact_mod_cast hD1
    omega
  have hrel := congrArg derivative (mul_charPolyC_eq D)
  have h2C : (2 : ℂ[X]) = C 2 := map_ofNat C 2
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    h2C] at hrel
  have hev := congrArg (eval β) hrel
  simp only [eval_add, eval_mul, hβ, zero_add] at hev
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
    derivative_one, zero_mul, zero_add, add_zero, eval_sub, eval_mul, eval_C, eval_pow,
    eval_X, eval_one] at hev
  have hcast : ((D + 1 : ℕ) : ℂ) = (D : ℂ) + 1 := Nat.cast_succ D
  rw [Nat.add_sub_cancel, hcast] at hev
  have hD1 : (D - 1) + 1 = D := by omega
  have hderiv_eq : (β - 1) * (derivative (charPolyC D)).eval β =
      β ^ (D - 1) * (2 + (D + 1 : ℂ) * (β - 2)) := by
    apply mul_left_cancel₀ hβ_ne_zero
    calc β * ((β - 1) * (derivative (charPolyC D)).eval β)
        = ((D : ℂ) + 1) * (β ^ D * β) - 2 * (D : ℂ) * (β ^ (D - 1) * β) := by
          rw [hev]; ring
      _ = ((D : ℂ) + 1) * β ^ (D + 1) - 2 * (D : ℂ) * β ^ D := by
          rw [← pow_succ, ← pow_succ, hD1]
      _ = (β ^ (D - 1) * β) * (2 + (D + 1 : ℂ) * (β - 2)) := by
          rw [← pow_succ, hD1, pow_succ]; ring
      _ = β * (β ^ (D - 1) * (2 + (D + 1 : ℂ) * (β - 2))) := by ring
  have hderiv_ne := charPolyC_derivative_ne_zero hD hβ
  have hdenom_ne : 2 + (D + 1 : ℂ) * (β - 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hderiv_eq
    exact mul_ne_zero (sub_ne_zero.mpr hβ_ne_one) hderiv_ne hderiv_eq
  rw [binetCoeffC_def, div_eq_div_iff hderiv_ne hdenom_ne]
  linear_combination -hderiv_eq

end Papers.arxiv_2402_10437
