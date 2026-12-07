module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2411_00979.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sampling Distributions, Norm Hierarchies, and Combined Variance Reduction (`arXiv:2411.00979`)

Formalizes Sections 3.2–3.3 of compiled `arXiv:2411.00979v2` under standard Lean axioms:
finite-dimensional `ℓ_r` quasi-norm functionals (`lpQuasiNormVec`, `lhalfNormVec`, `l2NormVec`) and
the sharp `ℓ_∞`–`ℓ_2`–`ℓ_1`–`ℓ_{1/2}` norm comparison hierarchies, uniform sampling (`unifProb`),
floored square-root importance sampling (`impWeightQ`, `impProbQ`, `impProbP`) achieving
`O(‖λ‖_{1/2})` bounds on `Lpq`, and simultaneous finite-sum variance reduction with block-coordinate
decomposition (`vrBlockComp`).

## Main declarations

- `lpQuasiNormVec`, `lhalfNormVec`, `l2NormVec`: `ℓ_r`, `ℓ_{1/2}`, and `ℓ_2` vector functionals.
- `linftyNormVec_le_l2NormVec`, `l2NormVec_le_sqrt_mul_linftyNormVec`,
  `linftyNormVec_le_lhalfNormVec`, `lhalfNormVec_le_pow_three_halves_mul_l2NormVec`,
  `pow_three_halves_mul_l2NormVec_le_sq_mul_linftyNormVec`: norm hierarchy and tightness.
- `unifProb`, `Lpq_unifProb`, `isLpqBound_and_Lpq_le_unifProb_of_isCompLipschitz`: uniform laws.
- `impWeightQ`, `impProbQ`, `impProbP`, `sum_impWeightQ_le`, `one_div_two_mul_le_impProbQ`,
  `impProbQ_single_pos`, `isLpqBound_and_Lpq_le_impProbP_impProbQ_of_isCompLipschitz`,
  `isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz`: importance sampling and `Lpq` bounds.
- `vrBlockComp`, `vrBlockLipVec`, `isFiniteSumDecomp_vrBlockComp`, `isCompLipschitz_vrBlockComp`,
  `isLpqBound_and_Lpq_le_vrBlockComp_impProbQ`: combined `n * ℓ` VR and block decomposition.

## Source correspondence

Read against `main.tex` (lines 581–647, `arXiv:2411.00979v2`):
- `main.tex:585–591`, `\eqref{eq:it-complexity-unif}`: `unifProb`, `Lpq_unifProb`,
  `isLpqBound_and_Lpq_le_unifProb_of_isCompLipschitz`, `linftyNormVec_le_l2NormVec`,
  `l2NormVec_le_sqrt_mul_linftyNormVec`, `exists_eq_linftyNormVec_l2NormVec_left`,
  `exists_eq_l2NormVec_sqrt_mul_linftyNormVec_right`.
- `main.tex:597–629`, `\eqref{eq:norm-const-q}`, `\eqref{eq:it-complexity-nonuniform}`:
  `impWeightQ`, `impProbQ`, `impProbP`, `sum_impWeightQ_le`, `one_div_two_mul_le_impProbQ`,
  `impProbQ_single_pos`, `exists_pos_impProbQ_gt_one_half`,
  `isLpqBound_and_Lpq_le_impProbP_impProbQ_of_isCompLipschitz`,
  `isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz`, `linftyNormVec_le_lhalfNormVec`,
  `lhalfNormVec_le_pow_three_halves_mul_l2NormVec`, `exists_lhalfNormVec_tradeoff_witnesses`.
- `main.tex:632–647`, `\eqref{eq:vr-block}`: `vrBlockComp`, `vrBlockLipVec`,
  `isFiniteSumDecomp_vrBlockComp`, `isCompLipschitz_vrBlockComp`,
  `isLpqBound_and_Lpq_le_vrBlockComp_impProbQ`.

## Formalization notes

Minor prose shorthands in Section 3.2 (`arXiv:2411.00979v2`): `main.tex:585` writes
`L_{p,q} = m^{3/2} ‖λ‖_2` under `\eqref{eq:block-Lip-assmpt}` for `L_{p,q} ≤ m^{3/2} ‖λ‖_2`;
`main.tex:611` states `q_j` can be "as high as `1/2`", whereas for finite `m ≥ 2` a single
dominant component achieves `m / (2 m - 1) > 1/2` (`→ 1/2` as `m → ∞`); `main.tex:620` writes
`p_j, q_j ≥ √L_j` as shorthand for `C_p p_j ≥ √L_j`, `C_q q_j ≥ √L_j`.
-/

public section

open ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2411_00979

/-! ### 1. Quasi-norm functionals and finite-dimensional norm comparison hierarchies -/

section QuasiNormHierarchy

/-- Finite-dimensional `ℓ_r` quasi-norm functional `(∑ j, |v j| ^ r) ^ (1 / r)` on `Fin m → ℝ`. -/
noncomputable def lpQuasiNormVec {m : ℕ} (r : ℝ) (v : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, |v j| ^ r) ^ (1 / r)
@[grind =] theorem lpQuasiNormVec_apply {m : ℕ} (r : ℝ) (v : Fin m → ℝ) :
    lpQuasiNormVec r v = (∑ j : Fin m, |v j| ^ r) ^ (1 / r) := by rfl
theorem lpQuasiNormVec_nonneg {m : ℕ} (r : ℝ) (v : Fin m → ℝ) : 0 ≤ lpQuasiNormVec r v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
@[grind =] theorem lpQuasiNormVec_zero {m : ℕ} {r : ℝ} (hr : 0 < r) :
    lpQuasiNormVec r (0 : Fin m → ℝ) = 0 := by
  simp [lpQuasiNormVec_apply, Real.zero_rpow hr.ne', Real.zero_rpow (inv_ne_zero hr.ne')]
/-- Raising `lpQuasiNormVec r v` to the `r`-th power recovers `∑ j, |v j| ^ r` when `r ≠ 0`. -/
theorem lpQuasiNormVec_rpow {m : ℕ} {r : ℝ} (hr : r ≠ 0) (v : Fin m → ℝ) :
    lpQuasiNormVec r v ^ r = ∑ j : Fin m, |v j| ^ r := by
  rw [lpQuasiNormVec_apply, one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hr
/-- For `r = 1`, `lpQuasiNormVec 1` coincides with `GameTheory.l1NormVec`. -/
theorem lpQuasiNormVec_one_eq_l1NormVec {m : ℕ} (v : Fin m → ℝ) :
    lpQuasiNormVec 1 v = GameTheory.l1NormVec v := by
  simp [lpQuasiNormVec_apply, GameTheory.l1NormVec_apply]

/-- Specialized `ℓ_{1/2}` quasi-norm functional `‖v‖_{1/2} = (∑ j, √|v j|) ^ 2`. -/
noncomputable def lhalfNormVec {m : ℕ} (v : Fin m → ℝ) : ℝ := (∑ j : Fin m, Real.sqrt |v j|) ^ 2
@[grind =] theorem lhalfNormVec_apply {m : ℕ} (v : Fin m → ℝ) :
    lhalfNormVec v = (∑ j : Fin m, Real.sqrt |v j|) ^ 2 := by rfl
theorem lhalfNormVec_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ lhalfNormVec v := sq_nonneg _
/-- On componentwise nonnegative vectors `v`, `lhalfNormVec v = (∑ j, √(v j)) ^ 2`. -/
theorem lhalfNormVec_of_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j) :
    lhalfNormVec v = (∑ j : Fin m, Real.sqrt (v j)) ^ 2 := by
  rw [lhalfNormVec_apply]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hv j)])
/-- Square root of `lhalfNormVec v` equals `∑ j, √|v j|`. -/
theorem sqrt_lhalfNormVec {m : ℕ} (v : Fin m → ℝ) :
    Real.sqrt (lhalfNormVec v) = ∑ j : Fin m, Real.sqrt |v j| :=
  Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
/-- `lpQuasiNormVec (1 / 2)` agrees identically with `lhalfNormVec`. -/
theorem lpQuasiNormVec_one_half_eq_lhalfNormVec {m : ℕ} (v : Fin m → ℝ) :
    lpQuasiNormVec (1 / 2) v = lhalfNormVec v := by
  rw [lpQuasiNormVec_apply, lhalfNormVec_apply, show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) by norm_num,
    Real.rpow_two]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ (Real.sqrt_eq_rpow |v j|).symm)

/-- Euclidean `ℓ_2` norm functional `√(∑ j, v j ^ 2)` on `Fin m → ℝ`. -/
noncomputable def l2NormVec {m : ℕ} (v : Fin m → ℝ) : ℝ := Real.sqrt (∑ j : Fin m, v j ^ 2)
@[grind =] theorem l2NormVec_apply {m : ℕ} (v : Fin m → ℝ) :
    l2NormVec v = Real.sqrt (∑ j : Fin m, v j ^ 2) := by rfl
theorem l2NormVec_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2NormVec v := Real.sqrt_nonneg _
/-- Squaring `l2NormVec v` recovers `∑ j, v j ^ 2`. -/
theorem sq_l2NormVec {m : ℕ} (v : Fin m → ℝ) : l2NormVec v ^ 2 = ∑ j : Fin m, v j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `lpQuasiNormVec 2` agrees identically with `l2NormVec`. -/
theorem lpQuasiNormVec_two_eq_l2NormVec {m : ℕ} (v : Fin m → ℝ) :
    lpQuasiNormVec 2 v = l2NormVec v := by
  rw [lpQuasiNormVec_apply, l2NormVec_apply, ← Real.sqrt_eq_rpow]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two, sq_abs])

/-- `linftyNormVec v` is nonnegative for every `v : Fin m → ℝ`. -/
theorem linftyNormVec_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ linftyNormVec v := by
  rw [linftyNormVec_def]; split_ifs with hne
  · obtain ⟨j, hj⟩ := hne; exact (abs_nonneg (v j)).trans (Finset.le_sup' (fun i ↦ |v i|) hj)
  · exact le_rfl

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc
    ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, f i * f i := by simp only [sq]
    _ ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j := Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num
  · calc
      x * Real.sqrt x = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ ((3 : ℝ) / 2) := by norm_num

private lemma sqrt_cube_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ 3) = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hx 3) (Real.rpow_nonneg hx _),
    ← mul_sqrt_eq_rpow_three_halves hx, mul_pow, Real.sq_sqrt hx]; ring

private lemma sum_ite_eq {m : ℕ} (hm : 1 ≤ m) (j₀ : Fin m) (a b : ℝ) :
    (∑ j : Fin m, if j = j₀ then a else b) = a + ((m : ℝ) - 1) * b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]

private lemma linftyNormVec_ite_one {m : ℕ} [NeZero m] (j₀ : Fin m) :
    linftyNormVec (fun j ↦ if j = j₀ then (1 : ℝ) else 0) = 1 :=
  le_antisymm (linftyNormVec_le_iff.mpr fun _ ↦ by split_ifs <;> norm_num)
    (by simpa using le_linftyNormVec (fun j ↦ if j = j₀ then (1 : ℝ) else 0) j₀)

private lemma linftyNormVec_const_one {m : ℕ} [NeZero m] :
    linftyNormVec (fun _ : Fin m ↦ (1 : ℝ)) = 1 :=
  le_antisymm (linftyNormVec_le_iff.mpr fun _ ↦ by simp)
    (by simpa using le_linftyNormVec (fun _ : Fin m ↦ (1 : ℝ)) ⟨0, NeZero.pos m⟩)

/-- Lower comparison `‖v‖_∞ ≤ ‖v‖_2` for finite real vectors. -/
theorem linftyNormVec_le_l2NormVec {m : ℕ} (v : Fin m → ℝ) : linftyNormVec v ≤ l2NormVec v := by
  rw [linftyNormVec_def, l2NormVec_apply]; split_ifs with hne
  · refine Finset.sup'_le hne _ fun j _ ↦ ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j))
  · exact Real.sqrt_nonneg _

/-- Upper comparison `‖v‖_2 ≤ √m ‖v‖_∞` for finite real vectors. -/
theorem l2NormVec_le_sqrt_mul_linftyNormVec {m : ℕ} (v : Fin m → ℝ) :
    l2NormVec v ≤ Real.sqrt (m : ℝ) * linftyNormVec v := by
  rw [l2NormVec_apply, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (linftyNormVec_nonneg v), ?_⟩
  calc
    ∑ j : Fin m, v j ^ 2 = ∑ j : Fin m, |v j| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm
    _ ≤ ∑ _ : Fin m, linftyNormVec v ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (le_linftyNormVec v j) 2
    _ = (Real.sqrt (m : ℝ) * linftyNormVec v) ^ 2 := by
      simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Left tightness of `‖v‖_∞ ≤ ‖v‖_2 ≤ √m ‖v‖_∞` (`m ≥ 2`, 1-sparse vector). -/
theorem exists_eq_linftyNormVec_l2NormVec_left {m : ℕ} (hm : 2 ≤ m) :
    ∃ v : Fin m → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧
      linftyNormVec v = l2NormVec v ∧ l2NormVec v < Real.sqrt (m : ℝ) * linftyNormVec v := by
  have hm_pos : 0 < m := by omega
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let v : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hl2 : l2NormVec v = 1 := by
    have hsq : (∑ j : Fin m, v j ^ 2) = ∑ j : Fin m, if j = j₀ then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [v]; split_ifs <;> norm_num
    rw [l2NormVec_apply, hsq, sum_ite_eq (by omega) j₀ 1 0, mul_zero, add_zero, Real.sqrt_one]
  refine ⟨v, fun _ ↦ by dsimp only [v]; split_ifs <;> norm_num,
    fun h ↦ by simpa [v] using congr_fun h j₀, by rw [linftyNormVec_ite_one j₀, hl2], ?_⟩
  rw [linftyNormVec_ite_one j₀, hl2, mul_one]
  simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hm : (1 : ℝ) < (m : ℝ))

/-- Right tightness of `‖v‖_∞ ≤ ‖v‖_2 ≤ √m ‖v‖_∞` (`m ≥ 2`, uniform vector). -/
theorem exists_eq_l2NormVec_sqrt_mul_linftyNormVec_right {m : ℕ} (hm : 2 ≤ m) :
    ∃ v : Fin m → ℝ, (∀ j, 0 < v j) ∧
      linftyNormVec v < l2NormVec v ∧ l2NormVec v = Real.sqrt (m : ℝ) * linftyNormVec v := by
  have _ : NeZero m := ⟨by omega⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, by simp [linftyNormVec_const_one, l2NormVec_apply]⟩
  simpa [linftyNormVec_const_one, l2NormVec_apply] using
    Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hm : (1 : ℝ) < (m : ℝ))

/-- Comparison `‖v‖_2 ≤ ‖v‖_1` for finite real vectors. -/
theorem l2NormVec_le_l1NormVec {m : ℕ} (v : Fin m → ℝ) :
    l2NormVec v ≤ GameTheory.l1NormVec v := by
  rw [l2NormVec_apply, GameTheory.l1NormVec_apply, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ (sq_abs (v j)).symm]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _

/-- Comparison `‖v‖_1 ≤ ‖v‖_{1/2}` for finite real vectors. -/
theorem l1NormVec_le_lhalfNormVec {m : ℕ} (v : Fin m → ℝ) :
    GameTheory.l1NormVec v ≤ lhalfNormVec v := by
  rw [GameTheory.l1NormVec_apply, lhalfNormVec_apply,
    Finset.sum_congr rfl fun j _ ↦ (Real.sq_sqrt (abs_nonneg (v j))).symm]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ Real.sqrt_nonneg _

/-- Comparison `‖v‖_2 ≤ ‖v‖_{1/2}` via `‖v‖_2 ≤ ‖v‖_1 ≤ ‖v‖_{1/2}`. -/
theorem l2NormVec_le_lhalfNormVec {m : ℕ} (v : Fin m → ℝ) : l2NormVec v ≤ lhalfNormVec v :=
  (l2NormVec_le_l1NormVec v).trans (l1NormVec_le_lhalfNormVec v)

/-- Comparison `‖v‖_∞ ≤ ‖v‖_{1/2}` for finite real vectors. -/
theorem linftyNormVec_le_lhalfNormVec {m : ℕ} (v : Fin m → ℝ) :
    linftyNormVec v ≤ lhalfNormVec v :=
  (linftyNormVec_le_l2NormVec v).trans (l2NormVec_le_lhalfNormVec v)

/-- Cauchy–Schwarz upper bound `‖v‖_1 ≤ √m ‖v‖_2` for finite real vectors. -/
theorem l1NormVec_le_sqrt_mul_l2NormVec {m : ℕ} (v : Fin m → ℝ) :
    GameTheory.l1NormVec v ≤ Real.sqrt (m : ℝ) * l2NormVec v := by
  rw [← sq_le_sq₀ (GameTheory.l1NormVec_nonneg v)
      (mul_nonneg (Real.sqrt_nonneg _) (l2NormVec_nonneg v)),
    GameTheory.l1NormVec_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), sq_l2NormVec]
  simpa [sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ |v j|)

/-- Cauchy–Schwarz upper bound `‖v‖_{1/2} ≤ m ‖v‖_1` for finite real vectors. -/
theorem lhalfNormVec_le_mul_l1NormVec {m : ℕ} (v : Fin m → ℝ) :
    lhalfNormVec v ≤ (m : ℝ) * GameTheory.l1NormVec v := by
  rw [lhalfNormVec_apply, GameTheory.l1NormVec_apply]
  have hsq : ∑ j : Fin m, Real.sqrt |v j| ^ 2 = ∑ j : Fin m, |v j| :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg (v j))
  simpa [hsq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ Real.sqrt |v j|)

/-- Double Cauchy–Schwarz upper bound `‖v‖_{1/2} ≤ m^{3/2} ‖v‖_2`. -/
theorem lhalfNormVec_le_pow_three_halves_mul_l2NormVec {m : ℕ} (v : Fin m → ℝ) :
    lhalfNormVec v ≤ (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec v := by
  calc
    lhalfNormVec v ≤ (m : ℝ) * GameTheory.l1NormVec v := lhalfNormVec_le_mul_l1NormVec v
    _ ≤ (m : ℝ) * (Real.sqrt (m : ℝ) * l2NormVec v) :=
      mul_le_mul_of_nonneg_left (l1NormVec_le_sqrt_mul_l2NormVec v) (Nat.cast_nonneg m)
    _ = (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec v := by
      rw [← mul_assoc, mul_sqrt_eq_rpow_three_halves (Nat.cast_nonneg m)]

/-- Upper comparison `m^{3/2} ‖v‖_2 ≤ m^2 ‖v‖_∞` for finite real vectors. -/
theorem pow_three_halves_mul_l2NormVec_le_sq_mul_linftyNormVec {m : ℕ} (v : Fin m → ℝ) :
    (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec v ≤ (m : ℝ) ^ 2 * linftyNormVec v := by
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  calc
    (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec v ≤
        (m : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (m : ℝ) * linftyNormVec v) :=
      mul_le_mul_of_nonneg_left (l2NormVec_le_sqrt_mul_linftyNormVec v) (Real.rpow_nonneg hm_nn _)
    _ = ((m : ℝ) * Real.sqrt (m : ℝ) ^ 2) * linftyNormVec v := by
      rw [← mul_sqrt_eq_rpow_three_halves hm_nn]; ring
    _ = (m : ℝ) ^ 2 * linftyNormVec v := by rw [Real.sq_sqrt hm_nn, sq]

/-- Variance-reduction trade-off witnesses (`m ≥ 2`): 1-sparse `v` satisfies
`‖v‖_∞ = ‖v‖_{1/2} < √m ‖v‖_1`, while uniform `u` satisfies
`√m ‖u‖_1 < ‖u‖_{1/2} = m^{3/2} ‖u‖_2 = m^2 ‖u‖_∞`. -/
theorem exists_lhalfNormVec_tradeoff_witnesses {m : ℕ} (hm : 2 ≤ m) :
    (∃ v : Fin m → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧
      linftyNormVec v = lhalfNormVec v ∧
      lhalfNormVec v < Real.sqrt (m : ℝ) * GameTheory.l1NormVec v) ∧
    (∃ u : Fin m → ℝ, (∀ j, 0 < u j) ∧
      Real.sqrt (m : ℝ) * GameTheory.l1NormVec u < lhalfNormVec u ∧
      lhalfNormVec u = (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec u ∧
      (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec u = (m : ℝ) ^ 2 * linftyNormVec u) := by
  have hm_pos : 0 < m := by omega
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hgt : 1 < Real.sqrt (m : ℝ) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hm : (1 : ℝ) < (m : ℝ))
  constructor
  · let j₀ : Fin m := ⟨0, hm_pos⟩
    let v : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else 0
    have hl1 : GameTheory.l1NormVec v = 1 := by
      rw [GameTheory.l1NormVec_apply, Finset.sum_congr rfl fun j _ ↦
        (by dsimp only [v]; split_ifs <;> norm_num : |v j| = if j = j₀ then (1 : ℝ) else 0),
        sum_ite_eq (by omega) j₀ 1 0, mul_zero, add_zero]
    have hlhalf : lhalfNormVec v = 1 := by
      rw [lhalfNormVec_apply, Finset.sum_congr rfl fun j _ ↦
        (by dsimp only [v]; split_ifs <;> simp : Real.sqrt |v j| = if j = j₀ then (1 : ℝ) else 0),
        sum_ite_eq (by omega) j₀ 1 0, mul_zero, add_zero, one_pow]
    refine ⟨v, fun _ ↦ by dsimp only [v]; split_ifs <;> norm_num,
      fun h ↦ by simpa [v] using congr_fun h j₀, by rw [linftyNormVec_ite_one j₀, hlhalf], ?_⟩
    rw [hlhalf, hl1, mul_one]; exact hgt
  · have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm32 : (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (m : ℝ) = (m : ℝ) ^ 2 := by
      rw [← mul_sqrt_eq_rpow_three_halves hm_nn, mul_assoc, ← sq (Real.sqrt (m : ℝ)),
        Real.sq_sqrt hm_nn, sq]
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_,
      by simp [lhalfNormVec_apply, l2NormVec_apply, hm32],
      by simp [linftyNormVec_const_one, l2NormVec_apply, hm32]⟩
    simp only [GameTheory.l1NormVec_apply, lhalfNormVec_apply, abs_one, Real.sqrt_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq]
    exact mul_lt_mul_of_pos_right (by nlinarith [Real.mul_self_sqrt hm_nn])
      (Nat.cast_pos.mpr hm_pos)

end QuasiNormHierarchy

/-! ### 2. Uniform sampling distribution and `Lpq` characterization -/

section UniformSampling

/-- Uniform probability distribution `p_j = m⁻¹` on `Fin m`. -/
noncomputable def unifProb (m : ℕ) : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
@[grind =] theorem unifProb_apply (m : ℕ) (j : Fin m) : unifProb m j = (m : ℝ)⁻¹ := by rfl
theorem unifProb_nonneg (m : ℕ) (j : Fin m) : 0 ≤ unifProb m j :=
  inv_nonneg.mpr (Nat.cast_nonneg m)
/-- For nonzero `m`, every entry of `unifProb m` is strictly positive. -/
theorem unifProb_pos (m : ℕ) [NeZero m] (j : Fin m) : 0 < unifProb m j :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
@[grind =] theorem sum_unifProb (m : ℕ) [NeZero m] : ∑ j : Fin m, unifProb m j = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [unifProb_apply, mul_inv_cancel₀ hm]
/-- For nonzero `m`, `unifProb m` is a valid probability distribution on `Fin m`. -/
theorem isProbDist_unifProb (m : ℕ) [NeZero m] : IsProbDist (unifProb m) :=
  isProbDist_iff.mpr ⟨unifProb_nonneg m, sum_unifProb m⟩

/-- Monotonicity of `IsLpqBound` with respect to the Lipschitz upper-bound constant. -/
theorem IsLpqBound.mono {E : Type*} [Sub E] {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    {Fcomp : Fin m → E → E} {p q : Fin m → ℝ} {L₁ L₂ : ℝ}
    (h : IsLpqBound domG pNorm qNorm Fcomp p q L₁) (hle : L₁ ≤ L₂) :
    IsLpqBound domG pNorm qNorm Fcomp p q L₂ := by
  rw [isLpqBound_iff] at h ⊢
  exact ⟨h.1.trans hle, fun x hx y hy ↦ (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2) (sq_nonneg _))⟩

/-- Exact identity for `Lpq` under uniform sampling `p = q = unifProb m`. -/
theorem Lpq_unifProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (m : ℕ) {Fcomp : Fin m → E → E} :
    Lpq domG pNorm qNorm Fcomp (unifProb m) (unifProb m) =
      (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (sSup { r : ℝ |
        ∃ x ∈ domG, ∃ y ∈ domG, pNorm (x - y) ≠ 0 ∧
          r = (∑ j : Fin m, qNorm (Fcomp j x - Fcomp j y) ^ 2) / pNorm (x - y) ^ 2 }) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hzero : IsLpqBound domG pNorm qNorm Fcomp (unifProb 0) (unifProb 0) 0 :=
      isLpqBound_iff.mpr ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩
    rw [le_antisymm (bddAbove_lpqRatioSet_of_isLpqBound hzero).2 (Lpq_nonneg _ _ _ _ _ _)]
    norm_num
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hm3_pos : 0 < (m : ℝ) ^ 3 := pow_pos hm_pos 3
    let S : Set ℝ := { r : ℝ | ∃ x ∈ domG, ∃ y ∈ domG, pNorm (x - y) ≠ 0 ∧
      r = (∑ j : Fin m, qNorm (Fcomp j x - Fcomp j y) ^ 2) / pNorm (x - y) ^ 2 }
    change Lpq domG pNorm qNorm Fcomp (unifProb m) (unifProb m) =
      (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (sSup S)
    have hw : ∀ x y : E,
        ∑ j : Fin m, (unifProb m j * unifProb m j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 =
          (m : ℝ) ^ 3 * ∑ j : Fin m, qNorm (Fcomp j x - Fcomp j y) ^ 2 := fun x y ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [unifProb_apply, mul_inv_rev, inv_pow, ← pow_succ]
    have hS_bdd : ∀ {Lval : ℝ},
        IsLpqBound domG pNorm qNorm Fcomp (unifProb m) (unifProb m) Lval →
          ∀ r ∈ S, r ≤ Lval ^ 2 / (m : ℝ) ^ 3 := by
      rintro Lval hL r ⟨x, hx, y, hy, hne, rfl⟩
      have hineq := (isLpqBound_iff.mp hL).2 x hx y hy
      rw [hw x y] at hineq; rw [div_le_div_iff₀ (sq_pos_of_ne_zero hne) hm3_pos]; linarith
    by_cases hbddS : BddAbove S
    · have hsSup_nn : 0 ≤ sSup S := by
        by_cases hneS : S.Nonempty
        · obtain ⟨_, x, hx, y, hy, h0, rfl⟩ := hneS
          exact (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans
            (le_csSup hbddS ⟨x, hx, y, hy, h0, rfl⟩)
        · rw [Set.not_nonempty_iff_eq_empty.mp hneS, Real.sSup_empty]
      let B : ℝ := (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (sSup S)
      have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.sqrt_nonneg _)
      have hB_sq : B ^ 2 = (m : ℝ) ^ 3 * sSup S := by
        dsimp only [B]; rw [mul_pow, ← sqrt_cube_eq_rpow_three_halves hm_pos.le,
          Real.sq_sqrt hm3_pos.le, Real.sq_sqrt hsSup_nn]
      have hB_bound : IsLpqBound domG pNorm qNorm Fcomp (unifProb m) (unifProb m) B := by
        refine isLpqBound_iff.mpr ⟨hB_nn, fun x hx y hy ↦ ?_⟩
        rw [hw x y, hB_sq]
        by_cases h0 : pNorm (x - y) = 0
        · have hin : ⟪x - y, x - y⟫_ℝ ≤ 0 := by simpa [h0] using hd.inner_le (x - y) (x - y)
          obtain rfl : x = y :=
            sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hin real_inner_self_nonneg))
          simp [sub_self, hd.map_zero_right, hd.map_zero_left]
        · exact (mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (sq_pos_of_ne_zero h0)).mp (le_csSup hbddS ⟨x, hx, y, hy, h0, rfl⟩))
            hm3_pos.le).trans_eq (mul_assoc _ _ _).symm
      obtain ⟨hbddL, hL_le_B⟩ := bddAbove_lpqRatioSet_of_isLpqBound hB_bound
      refine le_antisymm hL_le_B ?_
      by_cases hneS : S.Nonempty
      · refine (sq_le_sq₀ hB_nn (Lpq_nonneg _ _ _ _ _ _)).mp ?_
        rw [hB_sq]; exact (le_div_iff₀' hm3_pos).mp
          (csSup_le hneS (hS_bdd (isLpqBound_Lpq_of_bddAbove hd (unifProb_nonneg m) hbddL)))
      · change B ≤ Lpq domG pNorm qNorm Fcomp (unifProb m) (unifProb m)
        simp [B, Set.not_nonempty_iff_eq_empty.mp hneS, Lpq_nonneg]
    · have hnot_bddL : ¬ BddAbove (lpqRatioSet domG pNorm qNorm Fcomp
          (unifProb m) (unifProb m)) := fun hbddL ↦
        hbddS ⟨_, hS_bdd (isLpqBound_Lpq_of_bddAbove hd (unifProb_nonneg m) hbddL)⟩
      rw [Lpq_def, Real.sSup_of_not_bddAbove hnot_bddL, Real.sSup_of_not_bddAbove hbddS,
        Real.sqrt_zero, mul_zero]

/-- Under `IsCompLipschitz`, uniform sampling satisfies `IsLpqBound` and `Lpq ≤ m^{3/2} ‖λ‖_2`. -/
theorem isLpqBound_and_Lpq_le_unifProb_of_isCompLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ} [NeZero m]
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {Fcomp : Fin m → E → E} {Lvec : Fin m → ℝ}
    (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    IsLpqBound domG pNorm qNorm Fcomp (unifProb m) (unifProb m)
        ((m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec Lvec) ∧
      Lpq domG pNorm qNorm Fcomp (unifProb m) (unifProb m) ≤
        (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec Lvec := by
  have hbase := isLpqBound_and_Lpq_le_of_isCompLipschitz hd (unifProb_pos m) (unifProb_pos m) hlip
  have hsum : ∑ j : Fin m, (unifProb m j * unifProb m j ^ 2)⁻¹ * Lvec j ^ 2 =
      (m : ℝ) ^ 3 * ∑ j : Fin m, Lvec j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [unifProb_apply, mul_inv_rev, inv_pow, ← pow_succ]
  have hval : Real.sqrt (∑ j : Fin m, (unifProb m j * unifProb m j ^ 2)⁻¹ * Lvec j ^ 2) =
      (m : ℝ) ^ ((3 : ℝ) / 2) * l2NormVec Lvec := by
    rw [hsum, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg m) 3),
      sqrt_cube_eq_rpow_three_halves (Nat.cast_nonneg m), l2NormVec_apply]
  rwa [hval] at hbase

end UniformSampling

/-! ### 3. Importance-based sampling distributions and `O(‖λ‖_{1/2})` `Lpq` bounds -/

section ImportanceSampling

/-- Unnormalized floored importance weight `max(√(L_j), m⁻¹ ∑_{j'} √(L_{j'}))` for `q`. -/
noncomputable def impWeightQ {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : ℝ :=
  max (Real.sqrt (Lvec j)) ((m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j'))
@[grind =] theorem impWeightQ_apply {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) :
    impWeightQ Lvec j =
      max (Real.sqrt (Lvec j)) ((m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j')) := by rfl

/-- Normalized floored importance-sampling distribution `impProbQ` on `Fin m`. -/
noncomputable def impProbQ {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : ℝ :=
  impWeightQ Lvec j / ∑ l : Fin m, impWeightQ Lvec l
@[grind =] theorem impProbQ_apply {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) :
    impProbQ Lvec j = impWeightQ Lvec j / ∑ l : Fin m, impWeightQ Lvec l := by rfl

/-- Pure square-root importance-sampling distribution `impProbP` on `Fin m`. -/
noncomputable def impProbP {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.sqrt (Lvec j) / ∑ j' : Fin m, Real.sqrt (Lvec j')
@[grind =] theorem impProbP_apply {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) :
    impProbP Lvec j = Real.sqrt (Lvec j) / ∑ j' : Fin m, Real.sqrt (Lvec j') := by rfl

/-- Each floored weight `impWeightQ Lvec j` dominates `√(Lvec j)`. -/
theorem sqrt_le_impWeightQ {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) :
    Real.sqrt (Lvec j) ≤ impWeightQ Lvec j := le_max_left _ _
/-- Each floored weight `impWeightQ Lvec j` dominates `m⁻¹ ∑_{j'} √(Lvec j')`. -/
theorem avg_sqrt_le_impWeightQ {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) :
    (m : ℝ)⁻¹ * (∑ j' : Fin m, Real.sqrt (Lvec j')) ≤ impWeightQ Lvec j := le_max_right _ _
/-- `impWeightQ Lvec j` is nonnegative for all `j : Fin m`. -/
theorem impWeightQ_nonneg {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : 0 ≤ impWeightQ Lvec j :=
  (Real.sqrt_nonneg _).trans (sqrt_le_impWeightQ Lvec j)

/-- Upper bound on the normalizing constant of `impProbQ`:
`∑ j, impWeightQ Lvec j ≤ 2 * ∑ j, √(Lvec j)`. -/
theorem sum_impWeightQ_le {m : ℕ} (Lvec : Fin m → ℝ) :
    ∑ j : Fin m, impWeightQ Lvec j ≤ 2 * ∑ j : Fin m, Real.sqrt (Lvec j) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have havg_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j') :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    calc
      ∑ j : Fin m, impWeightQ Lvec j ≤
          ∑ j : Fin m, (Real.sqrt (Lvec j) + (m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j')) :=
        Finset.sum_le_sum fun j _ ↦ max_le_add_of_nonneg (Real.sqrt_nonneg _) havg_nn
      _ = (∑ j : Fin m, Real.sqrt (Lvec j)) +
            (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j')) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = 2 * ∑ j : Fin m, Real.sqrt (Lvec j) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_mul, two_mul]

/-- If at least one entry of `Lvec` is strictly positive, `∑ j, √(Lvec j) > 0`. -/
theorem sum_sqrt_pos_of_exists_pos {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    0 < ∑ j : Fin m, Real.sqrt (Lvec j) := by
  obtain ⟨j₀, hj₀⟩ := hpos
  exact Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, Real.sqrt_pos.mpr hj₀⟩

/-- Whenever `∃ j, 0 < Lvec j`, every floored weight `impWeightQ Lvec j` is strictly positive. -/
theorem impWeightQ_pos {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) (j : Fin m) :
    0 < impWeightQ Lvec j :=
  (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr j.pos)) (sum_sqrt_pos_of_exists_pos hpos)).trans_le
    (avg_sqrt_le_impWeightQ Lvec j)

/-- Whenever `∃ j, 0 < Lvec j`, the normalizing constant `∑ j, impWeightQ Lvec j` is positive. -/
theorem sum_impWeightQ_pos {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    0 < ∑ j : Fin m, impWeightQ Lvec j :=
  (sum_sqrt_pos_of_exists_pos hpos).trans_le
    (Finset.sum_le_sum fun j _ ↦ sqrt_le_impWeightQ Lvec j)

/-- `impProbQ Lvec` has nonnegative entries. -/
theorem impProbQ_nonneg {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : 0 ≤ impProbQ Lvec j :=
  div_nonneg (impWeightQ_nonneg Lvec j) (Finset.sum_nonneg fun _ _ ↦ impWeightQ_nonneg Lvec _)
/-- Every entry of `impProbQ Lvec` is strictly positive whenever `∃ j, 0 < Lvec j`. -/
theorem impProbQ_pos {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) (j : Fin m) :
    0 < impProbQ Lvec j := div_pos (impWeightQ_pos hpos j) (sum_impWeightQ_pos hpos)
/-- Whenever `∃ j, 0 < Lvec j`, `∑ j, impProbQ Lvec j = 1`. -/
@[grind =] theorem sum_impProbQ_eq_one {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    ∑ j : Fin m, impProbQ Lvec j = 1 := by
  simp only [impProbQ_apply, ← Finset.sum_div]; exact div_self (sum_impWeightQ_pos hpos).ne'
/-- Whenever `∃ j, 0 < Lvec j`, `impProbQ Lvec` is a valid probability distribution on `Fin m`. -/
theorem isProbDist_impProbQ {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    IsProbDist (impProbQ Lvec) :=
  isProbDist_iff.mpr ⟨impProbQ_nonneg Lvec, sum_impProbQ_eq_one hpos⟩

/-- Uniform `(2 m)⁻¹` lower bound on `impProbQ Lvec j` for all `j : Fin m`. -/
theorem one_div_two_mul_le_impProbQ {m : ℕ} {Lvec : Fin m → ℝ}
    (hpos : ∃ j, 0 < Lvec j) (j : Fin m) : 1 / (2 * (m : ℝ)) ≤ impProbQ Lvec j := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr j.pos
  have hS_pos : 0 < ∑ j' : Fin m, Real.sqrt (Lvec j') := sum_sqrt_pos_of_exists_pos hpos
  have hCq_pos : 0 < ∑ l : Fin m, impWeightQ Lvec l := sum_impWeightQ_pos hpos
  calc
    1 / (2 * (m : ℝ)) = ((m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j')) /
        (2 * ∑ j' : Fin m, Real.sqrt (Lvec j')) := by field_simp [hm_pos.ne', hS_pos.ne']
    _ ≤ ((m : ℝ)⁻¹ * ∑ j' : Fin m, Real.sqrt (Lvec j')) / ∑ l : Fin m, impWeightQ Lvec l :=
      div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hm_pos.le) hS_pos.le)
        hCq_pos (sum_impWeightQ_le Lvec)
    _ ≤ impWeightQ Lvec j / ∑ l : Fin m, impWeightQ Lvec l :=
      div_le_div_of_nonneg_right (avg_sqrt_le_impWeightQ Lvec j) hCq_pos.le

/-- Exact non-uniformity formula on a 1-sparse Lipschitz vector (`m ≥ 2`): if `Lvec j₀ = c > 0`
and `Lvec j = 0` for `j ≠ j₀`, then `impProbQ Lvec j₀ = m / (2 m - 1) > 1 / 2`. -/
theorem impProbQ_single_pos {m : ℕ} (hm : 2 ≤ m) (j₀ : Fin m) {c : ℝ} (hc : 0 < c) :
    let Lvec : Fin m → ℝ := fun j ↦ if j = j₀ then c else 0
    impProbQ Lvec j₀ = (m : ℝ) / (2 * (m : ℝ) - 1) ∧ 1 / 2 < impProbQ Lvec j₀ := by
  intro Lvec
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsum_sqrt : ∑ j' : Fin m, Real.sqrt (Lvec j') = Real.sqrt c := by
    rw [Finset.sum_congr rfl fun j' _ ↦ (by dsimp only [Lvec]; split_ifs <;> simp :
      Real.sqrt (Lvec j') = if j' = j₀ then Real.sqrt c else 0),
      sum_ite_eq (by omega) j₀ _ 0, mul_zero, add_zero]
  have hw_eq : ∀ j, impWeightQ Lvec j =
      if j = j₀ then Real.sqrt c else (m : ℝ)⁻¹ * Real.sqrt c := fun j ↦ by
    rw [impWeightQ_apply, hsum_sqrt]; dsimp only [Lvec]; split_ifs
    · exact max_eq_left
        ((div_le_self hs_pos.le (by linarith)).trans_eq' (inv_mul_eq_div _ _).symm)
    · rw [Real.sqrt_zero]; exact max_eq_right (by positivity)
  have heq : impProbQ Lvec j₀ = (m : ℝ) / (2 * (m : ℝ) - 1) := by
    rw [impProbQ_apply, hw_eq j₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_congr rfl fun l _ ↦ hw_eq l, sum_ite_eq (by omega) j₀]
    have h2m : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hs_pos.ne', hm_ne, h2m]; ring
  exact ⟨heq, by rw [heq, lt_div_iff₀ (by linarith)]; linarith⟩

/-- Strictly positive non-uniformity witness (`m ≥ 2`): even when `∀ j, 0 < Lvec j`,
`impProbQ Lvec` can assign probability strictly exceeding `1 / 2` to a dominant component. -/
theorem exists_pos_impProbQ_gt_one_half {m : ℕ} (hm : 2 ≤ m) :
    ∃ (Lvec : Fin m → ℝ) (j₀ : Fin m), (∀ j, 0 < Lvec j) ∧ 1 / 2 < impProbQ Lvec j₀ := by
  have hm_pos : 0 < m := by omega
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let Lvec : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else 1 / (m : ℝ) ^ 4
  have hL_pos : ∀ j, 0 < Lvec j := fun j ↦ by dsimp only [Lvec]; split_ifs <;> positivity
  have hsqrt_eq : ∀ j, Real.sqrt (Lvec j) = if j = j₀ then 1 else 1 / (m : ℝ) ^ 2 := fun j ↦ by
    dsimp only [Lvec]; split_ifs
    · exact Real.sqrt_one
    · rw [show (1 / (m : ℝ) ^ 4 : ℝ) = (1 / (m : ℝ) ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
  let S : ℝ := 1 + ((m : ℝ) - 1) * (1 / (m : ℝ) ^ 2)
  have hsum_sqrt : ∑ j' : Fin m, Real.sqrt (Lvec j') = S := by
    rw [Finset.sum_congr rfl fun j' _ ↦ hsqrt_eq j', sum_ite_eq (by omega) j₀]
  have hS : 1 ≤ S ∧ S < 2 := by
    dsimp only [S]
    have hnn : 0 ≤ ((m : ℝ) - 1) * (1 / (m : ℝ) ^ 2) := mul_nonneg (by linarith) (by positivity)
    have hlt : ((m : ℝ) - 1) * (1 / (m : ℝ) ^ 2) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  have hw_eq : ∀ j, impWeightQ Lvec j = if j = j₀ then 1 else (m : ℝ)⁻¹ * S := fun j ↦ by
    rw [impWeightQ_apply, hsum_sqrt, hsqrt_eq j]; split_ifs
    · exact max_eq_left ((inv_mul_eq_div _ _).trans_le
        ((div_le_one (by linarith)).mpr (hS.2.le.trans hm_cast)))
    · refine max_eq_right ?_
      calc
        1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le (by linarith) (by nlinarith)
        _ = (m : ℝ)⁻¹ * 1 := by rw [one_div, mul_one]
        _ ≤ (m : ℝ)⁻¹ * S := mul_le_mul_of_nonneg_left hS.1 (by positivity)
  have hsum_w : ∑ l : Fin m, impWeightQ Lvec l < 2 := by
    rw [Finset.sum_congr rfl fun l _ ↦ hw_eq l, sum_ite_eq (by omega) j₀]
    have halg : 1 + ((m : ℝ) - 1) * ((m : ℝ)⁻¹ * S) =
        2 - (2 * (m : ℝ) - 1) / (m : ℝ) ^ 3 := by dsimp only [S]; field_simp [hm_ne]; ring
    linarith [div_pos (by linarith : (0 : ℝ) < 2 * (m : ℝ) - 1)
      (by positivity : 0 < (m : ℝ) ^ 3)]
  refine ⟨Lvec, j₀, hL_pos, ?_⟩
  rw [impProbQ_apply, hw_eq j₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    lt_div_iff₀ (sum_impWeightQ_pos ⟨j₀, hL_pos j₀⟩)]
  linarith

/-- `impProbP Lvec` has nonnegative entries. -/
theorem impProbP_nonneg {m : ℕ} (Lvec : Fin m → ℝ) (j : Fin m) : 0 ≤ impProbP Lvec j :=
  div_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
/-- When every entry of `Lvec` is strictly positive, `impProbP Lvec` is strictly positive. -/
theorem impProbP_pos {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∀ j, 0 < Lvec j) (j : Fin m) :
    0 < impProbP Lvec j :=
  div_pos (Real.sqrt_pos.mpr (hpos j)) (sum_sqrt_pos_of_exists_pos ⟨j, hpos j⟩)
/-- Whenever `∃ j, 0 < Lvec j`, `∑ j, impProbP Lvec j = 1`. -/
@[grind =] theorem sum_impProbP_eq_one {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    ∑ j : Fin m, impProbP Lvec j = 1 := by
  simp only [impProbP_apply, ← Finset.sum_div]
  exact div_self (sum_sqrt_pos_of_exists_pos hpos).ne'
/-- Whenever `∃ j, 0 < Lvec j`, `impProbP Lvec` is a valid probability distribution on `Fin m`. -/
theorem isProbDist_impProbP {m : ℕ} {Lvec : Fin m → ℝ} (hpos : ∃ j, 0 < Lvec j) :
    IsProbDist (impProbP Lvec) :=
  isProbDist_iff.mpr ⟨impProbP_nonneg Lvec, sum_impProbP_eq_one hpos⟩

/-- General importance-sampling `C_p * C_q` bound: if `p` satisfies `∑ j, p j ≤ 1` with `0 ≤ p j`
and `C_p * p_j ≥ √(L_j)`, `C_q * q_j ≥ √(L_j)` (`0 ≤ C_p, C_q`), then under `IsCompLipschitz`,
`C_p * C_q` is a valid `IsLpqBound` and `Lpq ≤ C_p * C_q`. -/
theorem isLpqBound_and_Lpq_le_mul_of_sqrt_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {Fcomp : Fin m → E → E} {Lvec p q : Fin m → ℝ}
    {Cp Cq : ℝ} (hCp : 0 ≤ Cp) (hCq : 0 ≤ Cq)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin m, p j ≤ 1)
    (hp_lb : ∀ j, Real.sqrt (Lvec j) ≤ Cp * p j) (hq_lb : ∀ j, Real.sqrt (Lvec j) ≤ Cq * q j)
    (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    IsLpqBound domG pNorm qNorm Fcomp p q (Cp * Cq) ∧
      Lpq domG pNorm qNorm Fcomp p q ≤ Cp * Cq := by
  have hlip_iff := isCompLipschitz_iff.mp hlip
  have hbound : IsLpqBound domG pNorm qNorm Fcomp p q (Cp * Cq) := by
    refine isLpqBound_iff.mpr ⟨mul_nonneg hCp hCq, fun x hx y hy ↦ ?_⟩
    have hterm : ∀ j : Fin m,
        (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
          p j * (Cp * Cq) ^ 2 * pNorm (x - y) ^ 2 := fun j ↦ by
      obtain ⟨hLj_nn, hLj_lip⟩ := hlip_iff j
      rcases hLj_nn.eq_or_lt with hLj0 | hLj_pos
      · have hle := hLj_lip x hx y hy
        rw [← hLj0, zero_mul] at hle
        rw [le_antisymm hle (hd.nonneg_right _), zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (hp_nn j) (sq_nonneg _)) (sq_nonneg _)
      · have hs_pos : 0 < Real.sqrt (Lvec j) := Real.sqrt_pos.mpr hLj_pos
        have hp_pos : 0 < p j := by
          by_contra hle; push Not at hle
          linarith [mul_nonpos_of_nonneg_of_nonpos hCp hle, hp_lb j]
        have hq_pos : 0 < q j := by
          by_contra hle; push Not at hle
          linarith [mul_nonpos_of_nonneg_of_nonpos hCq hle, hq_lb j]
        have hLp : Lvec j ≤ Cp ^ 2 * p j ^ 2 := by
          simpa [Real.sq_sqrt hLj_pos.le, mul_pow] using pow_le_pow_left₀ hs_pos.le (hp_lb j) 2
        have hLq : Lvec j ≤ Cq ^ 2 * q j ^ 2 := by
          simpa [Real.sq_sqrt hLj_pos.le, mul_pow] using pow_le_pow_left₀ hs_pos.le (hq_lb j) 2
        have hcoef : (p j * q j ^ 2)⁻¹ * Lvec j ^ 2 ≤ p j * (Cp * Cq) ^ 2 := by
          rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hp_pos (sq_pos_of_pos hq_pos))]
          have hmul := mul_le_mul hLp hLq hLj_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          linarith [show (Cp ^ 2 * p j ^ 2) * (Cq ^ 2 * q j ^ 2) =
            p j * (Cp * Cq) ^ 2 * (p j * q j ^ 2) by ring, sq (Lvec j)]
        have hq_sq := pow_le_pow_left₀ (hd.nonneg_right _) (hLj_lip x hx y hy) 2
        have hw_nn : 0 ≤ (p j * q j ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg hp_pos.le (sq_nonneg _))
        calc
          (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
              ((p j * q j ^ 2)⁻¹ * Lvec j ^ 2) * pNorm (x - y) ^ 2 := by
            simpa [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_left hq_sq hw_nn
          _ ≤ (p j * (Cp * Cq) ^ 2) * pNorm (x - y) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    calc
      ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j x - Fcomp j y) ^ 2 ≤
          ∑ j : Fin m, p j * (Cp * Cq) ^ 2 * pNorm (x - y) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : Fin m, p j) * ((Cp * Cq) ^ 2 * pNorm (x - y) ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Cp * Cq) ^ 2 * pNorm (x - y) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hp_sum (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

/-- **Importance sampling (Choice i: `p = impProbP Lvec`, `q = impProbQ Lvec`)**: under
`IsCompLipschitz` and `∃ j, 0 < Lvec j`, `2 * lhalfNormVec Lvec` is a valid `IsLpqBound` and
`Lpq ≤ 2 * lhalfNormVec Lvec`. -/
theorem isLpqBound_and_Lpq_le_impProbP_impProbQ_of_isCompLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {Fcomp : Fin m → E → E} {Lvec : Fin m → ℝ}
    (hpos : ∃ j, 0 < Lvec j) (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    IsLpqBound domG pNorm qNorm Fcomp (impProbP Lvec) (impProbQ Lvec) (2 * lhalfNormVec Lvec) ∧
      Lpq domG pNorm qNorm Fcomp (impProbP Lvec) (impProbQ Lvec) ≤ 2 * lhalfNormVec Lvec := by
  let Cp : ℝ := ∑ j' : Fin m, Real.sqrt (Lvec j')
  let Cq : ℝ := ∑ l : Fin m, impWeightQ Lvec l
  have hCp : 0 < Cp := sum_sqrt_pos_of_exists_pos hpos
  have hCq : 0 < Cq := sum_impWeightQ_pos hpos
  have hp_lb : ∀ j, Real.sqrt (Lvec j) ≤ Cp * impProbP Lvec j := fun j ↦ by
    rw [impProbP_apply, mul_div_cancel₀ _ hCp.ne']
  have hq_lb : ∀ j, Real.sqrt (Lvec j) ≤ Cq * impProbQ Lvec j := fun j ↦ by
    rw [impProbQ_apply, mul_div_cancel₀ _ hCq.ne']; exact sqrt_le_impWeightQ Lvec j
  obtain ⟨hb, hLpq⟩ := isLpqBound_and_Lpq_le_mul_of_sqrt_le hd hCp.le hCq.le
    (impProbP_nonneg Lvec) (sum_impProbP_eq_one hpos).le hp_lb hq_lb hlip
  have hle : Cp * Cq ≤ 2 * lhalfNormVec Lvec := by
    rw [lhalfNormVec_of_nonneg fun j ↦ (isCompLipschitz_iff.mp hlip j).1]
    nlinarith [sum_impWeightQ_le Lvec]
  exact ⟨hb.mono hle, hLpq.trans hle⟩

/-- **Importance sampling (Choice ii: `p = q = impProbQ Lvec`)**: under `IsCompLipschitz` and
`∃ j, 0 < Lvec j`, `4 * lhalfNormVec Lvec` is a valid `IsLpqBound` and
`Lpq ≤ 4 * lhalfNormVec Lvec`, with strictly positive probabilities `impProbQ Lvec j ≥ (2 m)⁻¹`
for all `j : Fin m`. -/
theorem isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {domG : Set E} {pNorm qNorm : E → ℝ} {m : ℕ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {Fcomp : Fin m → E → E} {Lvec : Fin m → ℝ}
    (hpos : ∃ j, 0 < Lvec j) (hlip : IsCompLipschitz domG pNorm qNorm Fcomp Lvec) :
    IsLpqBound domG pNorm qNorm Fcomp (impProbQ Lvec) (impProbQ Lvec) (4 * lhalfNormVec Lvec) ∧
      Lpq domG pNorm qNorm Fcomp (impProbQ Lvec) (impProbQ Lvec) ≤ 4 * lhalfNormVec Lvec := by
  let Cq : ℝ := ∑ l : Fin m, impWeightQ Lvec l
  have hCq : 0 < Cq := sum_impWeightQ_pos hpos
  have hq_lb : ∀ j, Real.sqrt (Lvec j) ≤ Cq * impProbQ Lvec j := fun j ↦ by
    rw [impProbQ_apply, mul_div_cancel₀ _ hCq.ne']; exact sqrt_le_impWeightQ Lvec j
  obtain ⟨hb, hLpq⟩ := isLpqBound_and_Lpq_le_mul_of_sqrt_le hd hCq.le hCq.le
    (impProbQ_nonneg Lvec) (sum_impProbQ_eq_one hpos).le hq_lb hq_lb hlip
  have hle : Cq * Cq ≤ 4 * lhalfNormVec Lvec := by
    rw [lhalfNormVec_of_nonneg fun j ↦ (isCompLipschitz_iff.mp hlip j).1]
    nlinarith [sum_impWeightQ_le Lvec]
  exact ⟨hb.mono hle, hLpq.trans hle⟩

end ImportanceSampling

/-! ### 4. Combined variance reduction and block coordinate decomposition -/

section CombinedVRAndBlock

/-- Combined `(n * ℓ)`-component operator family `U^j F_i(x)` indexed by `Fin (n * ℓ)`. -/
noncomputable def vrBlockComp {d n ℓ : ℕ} (blocks : Fin ℓ → Finset (Fin d))
    (Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : Fin (n * ℓ)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  blockProj blocks (finProdFinEquiv.symm idx).2 (Fsum (finProdFinEquiv.symm idx).1 x)
@[grind =] theorem vrBlockComp_apply {d n ℓ : ℕ} (blocks : Fin ℓ → Finset (Fin d))
    (Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : Fin (n * ℓ)) (x : EuclideanSpace ℝ (Fin d)) : vrBlockComp blocks Fsum idx x =
      blockProj blocks (finProdFinEquiv.symm idx).2 (Fsum (finProdFinEquiv.symm idx).1 x) := by
  rfl
@[grind =] theorem vrBlockComp_finProdFinEquiv {d n ℓ : ℕ} (blocks : Fin ℓ → Finset (Fin d))
    (Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (j : Fin ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    vrBlockComp blocks Fsum (finProdFinEquiv (i, j)) x = blockProj blocks j (Fsum i x) := by
  simp [vrBlockComp_apply]

/-- Stacked `(n * ℓ)` Lipschitz parameter vector associated to `Lmat : Fin n → Fin ℓ → ℝ`. -/
def vrBlockLipVec {n ℓ : ℕ} (Lmat : Fin n → Fin ℓ → ℝ) (idx : Fin (n * ℓ)) : ℝ :=
  Lmat (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
@[grind =] theorem vrBlockLipVec_apply {n ℓ : ℕ} (Lmat : Fin n → Fin ℓ → ℝ)
    (idx : Fin (n * ℓ)) : vrBlockLipVec Lmat idx =
      Lmat (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl
@[grind =] theorem vrBlockLipVec_finProdFinEquiv {n ℓ : ℕ} (Lmat : Fin n → Fin ℓ → ℝ)
    (i : Fin n) (j : Fin ℓ) : vrBlockLipVec Lmat (finProdFinEquiv (i, j)) = Lmat i j := by
  simp [vrBlockLipVec_apply]

/-- Double-sum formula for `lhalfNormVec (vrBlockLipVec Lmat)`. -/
theorem lhalfNormVec_vrBlockLipVec {n ℓ : ℕ} (Lmat : Fin n → Fin ℓ → ℝ) :
    lhalfNormVec (vrBlockLipVec Lmat) = (∑ i : Fin n, ∑ j : Fin ℓ, Real.sqrt |Lmat i j|) ^ 2 := by
  rw [lhalfNormVec_apply, ← Equiv.sum_comp finProdFinEquiv
    (fun idx ↦ Real.sqrt |vrBlockLipVec Lmat idx|), Fintype.sum_prod_type]
  simp only [vrBlockLipVec_finProdFinEquiv]
/-- Double-sum formula for `l2NormVec (vrBlockLipVec Lmat)`. -/
theorem l2NormVec_vrBlockLipVec {n ℓ : ℕ} (Lmat : Fin n → Fin ℓ → ℝ) :
    l2NormVec (vrBlockLipVec Lmat) = Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, Lmat i j ^ 2) := by
  rw [l2NormVec_apply, ← Equiv.sum_comp finProdFinEquiv
    (fun idx ↦ vrBlockLipVec Lmat idx ^ 2), Fintype.sum_prod_type]
  simp only [vrBlockLipVec_finProdFinEquiv]

/-- Double finite-sum decomposition `F(x) = ∑_{i=1}^n ∑_{j=1}^ℓ U^j F_i(x)` flattened over
`Fin (n * ℓ)`. -/
theorem isFiniteSumDecomp_vrBlockComp {d n ℓ : ℕ} {blocks : Fin ℓ → Finset (Fin d)}
    (hb : IsBlockPartition blocks) {domG : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsum : IsFiniteSumDecomp domG F Fsum) :
    IsFiniteSumDecomp domG F (vrBlockComp blocks Fsum) := by
  rw [isFiniteSumDecomp_iff] at hsum ⊢
  intro x hx
  rw [← Equiv.sum_comp finProdFinEquiv (fun idx ↦ vrBlockComp blocks Fsum idx x),
    Fintype.sum_prod_type]
  simp only [vrBlockComp_finProdFinEquiv, sum_blockProj hb]
  exact hsum x hx

/-- Component Lipschitzness of `vrBlockComp blocks Fsum` with stacked parameter vector
`vrBlockLipVec Lmat`. -/
theorem isCompLipschitz_vrBlockComp {d n ℓ : ℕ} {blocks : Fin ℓ → Finset (Fin d)}
    {domG : Set (EuclideanSpace ℝ (Fin d))} {pNorm qNorm : EuclideanSpace ℝ (Fin d) → ℝ}
    {Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmat : Fin n → Fin ℓ → ℝ}
    (hlip : ∀ i : Fin n,
      IsCompLipschitz domG pNorm qNorm (fun j x ↦ blockProj blocks j (Fsum i x)) (Lmat i)) :
    IsCompLipschitz domG pNorm qNorm (vrBlockComp blocks Fsum) (vrBlockLipVec Lmat) := by
  rw [isCompLipschitz_iff]; intro idx
  let ij := finProdFinEquiv.symm idx
  simpa [vrBlockComp_apply, vrBlockLipVec_apply, ij] using isCompLipschitz_iff.mp (hlip ij.1) ij.2

/-- Combined variance-reduced and block-coordinate `Lpq` bound under `impProbQ`:
`Lpq ≤ 4 * lhalfNormVec (vrBlockLipVec Lmat)`. -/
theorem isLpqBound_and_Lpq_le_vrBlockComp_impProbQ {d n ℓ : ℕ}
    {blocks : Fin ℓ → Finset (Fin d)} {domG : Set (EuclideanSpace ℝ (Fin d))}
    {pNorm qNorm : EuclideanSpace ℝ (Fin d) → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {Fsum : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmat : Fin n → Fin ℓ → ℝ} (hpos : ∃ i j, 0 < Lmat i j)
    (hlip : ∀ i : Fin n,
      IsCompLipschitz domG pNorm qNorm (fun j x ↦ blockProj blocks j (Fsum i x)) (Lmat i)) :
    let stackedL := vrBlockLipVec Lmat
    IsLpqBound domG pNorm qNorm (vrBlockComp blocks Fsum)
        (impProbQ stackedL) (impProbQ stackedL) (4 * lhalfNormVec stackedL) ∧
      Lpq domG pNorm qNorm (vrBlockComp blocks Fsum)
        (impProbQ stackedL) (impProbQ stackedL) ≤ 4 * lhalfNormVec stackedL := by
  intro stackedL
  obtain ⟨i₀, j₀, hij₀⟩ := hpos
  exact isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz hd
    ⟨finProdFinEquiv (i₀, j₀), by simpa [stackedL, vrBlockLipVec_apply] using hij₀⟩
    (isCompLipschitz_vrBlockComp hlip)

/-- Non-degenerate combined variance-reduction and block-coordinate witness on `ℝ²` (`n = 2`
summands across `ℓ = 2` coordinate blocks). -/
theorem exists_vrBlockComp_impProbQ_witness :
    ∃ (blocks : Fin 2 → Finset (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Fsum : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Lmat : Fin 2 → Fin 2 → ℝ),
      IsBlockPartition blocks ∧
      IsFiniteSumDecomp Set.univ F (vrBlockComp blocks Fsum) ∧
      IsCompLipschitz Set.univ norm norm (vrBlockComp blocks Fsum) (vrBlockLipVec Lmat) ∧
      (∀ idx, 0 < impProbQ (vrBlockLipVec Lmat) idx) ∧
      Lpq Set.univ norm norm (vrBlockComp blocks Fsum)
        (impProbQ (vrBlockLipVec Lmat)) (impProbQ (vrBlockLipVec Lmat)) ≤
        4 * lhalfNormVec (vrBlockLipVec Lmat) := by
  obtain ⟨blocks, _, _, _, _, hb, _, _, _, _, _, _⟩ := exists_eq_component_vs_full_lip_left
  let Fsum : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ ((i.val : ℝ) + 1) • x
  let Lmat : Fin 2 → Fin 2 → ℝ := fun i _ ↦ (i.val : ℝ) + 1
  have hlip : ∀ i : Fin 2,
      IsCompLipschitz Set.univ norm norm (fun j x ↦ blockProj blocks j (Fsum i x)) (Lmat i) := by
    intro i; rw [isCompLipschitz_iff]; intro j
    have hi_nn : 0 ≤ (i.val : ℝ) + 1 := by positivity
    refine ⟨hi_nn, fun x _ y _ ↦ ?_⟩
    dsimp only [Fsum, Lmat]
    rw [← map_sub (blockProj blocks j), ← smul_sub, map_smul, norm_smul,
      Real.norm_of_nonneg hi_nn]
    exact mul_le_mul_of_nonneg_left (norm_blockProj_le blocks j (x - y)) hi_nn
  have hpos : ∃ i j : Fin 2, 0 < Lmat i j := ⟨0, 0, by simp [Lmat]⟩
  refine ⟨blocks, fun x ↦ ∑ i : Fin 2, Fsum i x, Fsum, Lmat, hb,
    isFiniteSumDecomp_vrBlockComp hb (isFiniteSumDecomp_iff.mpr fun _ _ ↦ rfl),
    isCompLipschitz_vrBlockComp hlip,
    impProbQ_pos ⟨finProdFinEquiv (0, 0), by simp [vrBlockLipVec_apply, Lmat]⟩,
    (isLpqBound_and_Lpq_le_vrBlockComp_impProbQ TauCeti.isDualNormPair_norm hpos hlip).2⟩

end CombinedVRAndBlock

end Papers.arxiv_2411_00979
