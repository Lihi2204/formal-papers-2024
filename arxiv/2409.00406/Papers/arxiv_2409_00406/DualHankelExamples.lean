module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.HankelFormulae
public import Papers.arxiv_2409_00406.LaurentProperty

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dual Hankel Determinant Formulae and Examples

Formalizes the second part of Section 5 ("Hankel determinant formulae") of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`), under standard
Lean axioms.

## Main declarations

* `hankelMoment_three`, `hankelMoment_four`, `hankelMoment_five`, `hankelDetSeq_three`,
  `hankelDetSeq_four`, `hankelDetSeq_five`: explicit closed-form and `2 × 2` / `3 × 3` matrix
  determinant formulas for the low-index moments `s_3, s_4, s_5` and Hankel determinants
  `Δ_3, Δ_4, Δ_5`.
* `example_cpxs5h_params`, `example_cpxs5h_moments`, `example_cpxs5h_hankelDetSeq`: Example 5.1,
  showing that `s_1 = 1, s_2 = 2, k_1 = 3, k_2 = -3` generates the classical Somos-5 sequence
  `hankelDetSeq 3 (-3) 1 2 n = baseSomos5Seq (n + 3)` for all `n ≥ -2`.
* `dual_hankelParam_alpha_fst_snd`, `dual_hankelParam_beta_fst_snd`,
  `dual_hankelDetSeq_invariantJ_fst_snd`, `dual_hankelDetSeq_somos5`: Proposition 5.3,
  establishing the dual Somos-5 recurrence and exact even/odd component formulas for `α`, `β`,
  and `J` over `DualNumber R`.
* `dualK1`, `dualK2`, `dualK1_fst_snd`, `dualK2_fst_snd`, `dualK1_fst_snd_div`,
  `dualK2_fst_snd_div`, `dualK1_unit_init`, `dualK2_unit_init`: explicit dual-number initial-data
  formulas for `k_1, k_2`.
* `shadowYvSeq`, `shadowYvHankelMoment`, `shadowYvHankelDet`, `shadowYvHankelMoment_values`,
  `shadowYvHankelDet_values`, `shadowYvHankelDet_eq_shadowYvSeq`,
  `shadowYvSeq_isLinearizedShadow`: Example 5.4 recovering the fifth shadow sequence `y^{(v)}_n`
  via dual Hankel determinants over `DualNumber ℤ`.
* `ovsienkoExampleSeq`, `ovsienkoHankelMoment`, `ovsienkoHankelDet`,
  `ovsienkoExampleSeq_invariantJ`, `ovsienkoHankelMoment_values`, `ovsienkoHankelDet_values`,
  `ovsienkoHankelDet_eq_ovsienkoExampleSeq`, `ovsienkoRescaledSeq`,
  `ovsienkoRescaledSeq_somos5`, `ovsienkoRescaledSeq_values`: Example 5.5 recovering the
  Ovsienko–Tabachnikov Form 1 dual sequence for `α = 1 + 2ε, β = 1` and its `B = 1 + ε` scaling.

## Source correspondence

* `S5shadows.tex` `\label{cpxs5h}`, and the two Section 5 dual Hankel examples
  (`S5shadows.tex:914–1074`).

## Formalization Notes

* In `S5shadows.tex:1050` (`arXiv:2409.00406v1`), evaluating `J^{(1)}` from the printed formula
  `\label{DualJDefinition}` (which contained an extraneous `\alpha^{(1)}` term in `D_n` at
  `S5shadows.tex:353`) produced the intermediate value `J^{(1)} = 6`; the mathematically exact
  value for `\alpha = 1 + 2\varepsilon, \beta = 1` and `X_0 = \dots = X_4 = 1` is `J^{(1)} = 4`
  (`ovsienkoExampleSeq_invariantJ`), which directly yields the paper's used coefficients
  `k_1^{(1)} = 4, k_2^{(1)} = -4` via `\label{konecoefficients}` and all subsequent moments and
  determinants in Example 5.5.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt

private lemma fst_two_dual {R : Type*} [CommRing R] : (2 : DualNumber R).fst = 2 := by
  rw [show (2 : DualNumber R) = 1 + 1 by norm_num]; simp; norm_num

private lemma snd_two_dual {R : Type*} [CommRing R] : (2 : DualNumber R).snd = 0 := by
  rw [show (2 : DualNumber R) = 1 + 1 by norm_num]; simp

/-! ### 1. Low-index moment/determinant formulas and Example 5.1 (`cpxs5h`) -/

section ClassicalExample

variable {R : Type*}

/-- Closed-form expression for the third moment `s_3 = k_1 s_2 + 2 s_1 s_2 + k_2 s_1^2`. -/
theorem hankelMoment_three [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    hankelMoment k₁ k₂ s₁ s₂ 3 = k₁ * s₂ + 2 * s₁ * s₂ + k₂ * s₁ ^ 2 := by
  rw [hankelMoment_ge_three k₁ k₂ s₁ s₂ (j := 3) (by omega)]
  simp only [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega]
  rw [show Finset.Icc 1 2 = {1, 2} by rfl, show Finset.Icc 1 1 = {1} by rfl]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, hankelMoment_one,
    hankelMoment_two]
  ring

/-- Closed-form expression for the fourth moment
`s_4 = k_1 s_3 + (2 s_1 s_3 + s_2^2) + 2 k_2 s_1 s_2`. -/
theorem hankelMoment_four [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    let s₃ := hankelMoment k₁ k₂ s₁ s₂ 3
    hankelMoment k₁ k₂ s₁ s₂ 4 = k₁ * s₃ + (2 * s₁ * s₃ + s₂ ^ 2) + 2 * k₂ * s₁ * s₂ := by
  intro s₃
  rw [hankelMoment_ge_three k₁ k₂ s₁ s₂ (j := 4) (by omega)]
  simp only [show 4 - 1 = 3 by omega, show 4 - 2 = 2 by omega]
  rw [show Finset.Icc 1 3 = {1, 2, 3} by rfl, show Finset.Icc 1 2 = {1, 2} by rfl]
  simp [hankelMoment_one, hankelMoment_two, s₃]
  ring

/-- Closed-form expression for the fifth moment
`s_5 = k_1 s_4 + (2 s_1 s_4 + 2 s_2 s_3) + k_2 (2 s_1 s_3 + s_2^2)`. -/
theorem hankelMoment_five [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    let s₃ := hankelMoment k₁ k₂ s₁ s₂ 3
    let s₄ := hankelMoment k₁ k₂ s₁ s₂ 4
    hankelMoment k₁ k₂ s₁ s₂ 5 =
      k₁ * s₄ + (2 * s₁ * s₄ + 2 * s₂ * s₃) + k₂ * (2 * s₁ * s₃ + s₂ ^ 2) := by
  intro s₃ s₄
  rw [hankelMoment_ge_three k₁ k₂ s₁ s₂ (j := 5) (by omega)]
  simp only [show 5 - 1 = 4 by omega, show 5 - 2 = 3 by omega]
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by rfl, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  simp [hankelMoment_one, hankelMoment_two, s₃, s₄]
  ring

/-- `2 × 2` Hankel determinant formula for
`Δ_3 = det (Matrix.of ![![s₁, s₂], ![s₂, s₃]]) = s₁ s₃ - s₂^2`. -/
theorem hankelDetSeq_three [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    let s₃ := hankelMoment k₁ k₂ s₁ s₂ 3
    hankelDetSeq k₁ k₂ s₁ s₂ 3 = Matrix.det (Matrix.of ![![s₁, s₂], ![s₂, s₃]]) ∧
      hankelDetSeq k₁ k₂ s₁ s₂ 3 = s₁ * s₃ - s₂ ^ 2 := by
  intro s₃
  have h3 : hankelDetSeq k₁ k₂ s₁ s₂ 3 =
      NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) 2 1 := by
    simpa using hankelDetSeq_two_mul_sub_one k₁ k₂ s₁ s₂ (k := 2) (by omega)
  have hmat : NumberWall.hankelMatrix (hankelMoment k₁ k₂ s₁ s₂) 2 1 =
      Matrix.of ![![s₁, s₂], ![s₂, s₃]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [NumberWall.hankelMatrix_apply, s₃]
  rw [h3, NumberWall.hankelDet_def, hmat]
  refine ⟨rfl, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `2 × 2` Hankel determinant formula for
`Δ_4 = det (Matrix.of ![![s₂, s₃], ![s₃, s₄]]) = s₂ s₄ - s₃^2`. -/
theorem hankelDetSeq_four [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    let s₃ := hankelMoment k₁ k₂ s₁ s₂ 3
    let s₄ := hankelMoment k₁ k₂ s₁ s₂ 4
    hankelDetSeq k₁ k₂ s₁ s₂ 4 = Matrix.det (Matrix.of ![![s₂, s₃], ![s₃, s₄]]) ∧
      hankelDetSeq k₁ k₂ s₁ s₂ 4 = s₂ * s₄ - s₃ ^ 2 := by
  intro s₃ s₄
  have h4 : hankelDetSeq k₁ k₂ s₁ s₂ 4 =
      NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) 2 2 := by
    simpa using hankelDetSeq_two_mul k₁ k₂ s₁ s₂ 2
  have hmat : NumberWall.hankelMatrix (hankelMoment k₁ k₂ s₁ s₂) 2 2 =
      Matrix.of ![![s₂, s₃], ![s₃, s₄]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [NumberWall.hankelMatrix_apply, s₃, s₄]
  rw [h4, NumberWall.hankelDet_def, hmat]
  refine ⟨rfl, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `3 × 3` Hankel determinant formula for
`Δ_5 = det (Matrix.of ![![s₁, s₂, s₃], ![s₂, s₃, s₄], ![s₃, s₄, s₅]])`. -/
theorem hankelDetSeq_five [CommRing R] (k₁ k₂ s₁ s₂ : R) :
    let s₃ := hankelMoment k₁ k₂ s₁ s₂ 3
    let s₄ := hankelMoment k₁ k₂ s₁ s₂ 4
    let s₅ := hankelMoment k₁ k₂ s₁ s₂ 5
    hankelDetSeq k₁ k₂ s₁ s₂ 5 =
        Matrix.det (Matrix.of ![![s₁, s₂, s₃], ![s₂, s₃, s₄], ![s₃, s₄, s₅]]) ∧
      hankelDetSeq k₁ k₂ s₁ s₂ 5 =
        s₁ * (s₃ * s₅ - s₄ ^ 2) - s₂ * (s₂ * s₅ - s₃ * s₄) + s₃ * (s₂ * s₄ - s₃ ^ 2) := by
  intro s₃ s₄ s₅
  have h5 : hankelDetSeq k₁ k₂ s₁ s₂ 5 =
      NumberWall.hankelDet (hankelMoment k₁ k₂ s₁ s₂) 3 1 := by
    simpa using hankelDetSeq_two_mul_sub_one k₁ k₂ s₁ s₂ (k := 3) (by omega)
  have hmat : NumberWall.hankelMatrix (hankelMoment k₁ k₂ s₁ s₂) 3 1 =
      Matrix.of ![![s₁, s₂, s₃], ![s₂, s₃, s₄], ![s₃, s₄, s₅]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [NumberWall.hankelMatrix_apply, s₃, s₄, s₅]
  rw [h5, NumberWall.hankelDet_def, hmat]
  refine ⟨rfl, ?_⟩
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma baseSomos5Seq_small_values :
    baseSomos5Seq 0 = 1 ∧ baseSomos5Seq 1 = 1 ∧ baseSomos5Seq 2 = 1 ∧
      baseSomos5Seq 3 = 1 ∧ baseSomos5Seq 4 = 1 ∧ baseSomos5Seq 5 = 2 ∧
      baseSomos5Seq 6 = 3 ∧ baseSomos5Seq 7 = 5 ∧ baseSomos5Seq 8 = 11 := by
  simp [baseSomos5Seq_def, baseSomos5Nat_five, baseSomos5Nat_six, baseSomos5Nat_seven,
    baseSomos5Nat_eight]

/-- For the classical Somos-5 sequence `baseSomos5Seq` (`α = β = x_0 = … = x_4 = 1`), one has
`J = 5`, `w_0 = 1`, `w_1 = 1`, `w_2 = 2`, and hence `s_1 = w_1 = 1`, `s_2 = w_1 w_2 = 2`,
`k_1 = J - 2 w_1 = 3`, `k_2 = w_1 + w_0 - J = -3`. -/
theorem example_cpxs5h_params :
    let x := baseSomos5Seq
    let w := somos5RatioW x
    let J := somos5InvariantJ 1 1 x 0
    J = 5 ∧ w 0 = 1 ∧ w 1 = 1 ∧ w 1 * w 2 = 2 ∧ J - 2 * w 1 = 3 ∧ w 1 + w 0 - J = -3 := by
  intro x w J
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, _, _, _⟩ := baseSomos5Seq_small_values
  have hJ : J = 5 := by
    dsimp only [J, x]
    rw [somos5InvariantJ_def, invariantJNum_def, fiveProd_def]
    simp only [zero_add, hx0, hx1, hx2, hx3, hx4]
    norm_num
  have hw0 : w 0 = 1 := by
    dsimp only [w, x]
    rw [somos5RatioW_def]
    simp only [zero_add, hx0, hx1, hx2, hx3]
    norm_num
  have hw1 : w 1 = 1 := by
    dsimp only [w, x]
    rw [somos5RatioW_def, show (1 : ℤ) + 3 = 4 by ring, show (1 : ℤ) + 1 = 2 by ring,
      show (1 : ℤ) + 2 = 3 by ring, hx1, hx2, hx3, hx4]
    norm_num
  have hw2 : w 2 = 2 := by
    dsimp only [w, x]
    rw [somos5RatioW_def, show (2 : ℤ) + 3 = 5 by ring, show (2 : ℤ) + 1 = 3 by ring,
      show (2 : ℤ) + 2 = 4 by ring, hx2, hx3, hx4, hx5]
    norm_num
  rw [hJ, hw0, hw1, hw2]
  norm_num

/-- The moment sequence `s := hankelMoment (3 : ℤ) (-3) 1 2` satisfies `s 1 = 1`, `s 2 = 2`, and
`s j = 3 * s (j - 1) + ∑_{i=1}^{j-1} s i * s (j - i) - 3 * ∑_{i=1}^{j-2} s i * s (j - i - 1)`
for all `j ≥ 3` (with initial moments `s 3 = 7`, `s 4 = 27`, `s 5 = 109`). -/
theorem example_cpxs5h_moments :
    let s := hankelMoment (3 : ℤ) (-3) 1 2
    s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7 ∧ s 4 = 27 ∧ s 5 = 109 ∧
      ∀ j : ℕ, 3 ≤ j →
        s j = 3 * s (j - 1) + (∑ i ∈ Finset.Icc 1 (j - 1), s i * s (j - i)) -
          3 * (∑ i ∈ Finset.Icc 1 (j - 2), s i * s (j - i - 1)) := by
  intro s
  have hs3 : s 3 = 7 := by
    dsimp only [s]; rw [hankelMoment_three]; norm_num
  have hs4 : s 4 = 27 := by
    dsimp only [s]; rw [hankelMoment_four, hankelMoment_three]; norm_num
  have hs5 : s 5 = 109 := by
    dsimp only [s]; rw [hankelMoment_five, hankelMoment_four, hankelMoment_three]; norm_num
  refine ⟨by simp [s], by simp [s], hs3, hs4, hs5, fun j hj ↦ ?_⟩
  dsimp only [s]
  rw [hankelMoment_ge_three (3 : ℤ) (-3) 1 2 hj]
  ring

private lemma hankelDetSeq_eq_of_isSomos5 [CommRing R] {k₁ k₂ s₁ s₂ α β : R} {X : ℤ → R}
    (hα : -k₂ * s₁ - s₂ = α)
    (hβ : k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂ = β)
    (hX : IsSomos5 α β X)
    (hnzd : ∀ m : ℕ, X ((m : ℤ) + 1) ∈ nonZeroDivisors R)
    (h1 : X 1 = 1) (h2 : X 2 = 1) (h3 : X 3 = 1) (h4 : X 4 = s₁) (h5 : X 5 = s₂)
    {n : ℤ} (hn : -2 ≤ n) :
    hankelDetSeq k₁ k₂ s₁ s₂ n = X (n + 3) := by
  have hstep : ∀ k : ℕ, hankelDetSeq k₁ k₂ s₁ s₂ ((k : ℤ) - 2) = X ((k : ℤ) + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < 5
      · interval_cases k
        · simp [h1]
        · simp [show (1 : ℤ) - 2 = -1 by ring, h2]
        · simp [show (2 : ℤ) + 1 = 3 by ring, h3]
        · simp [show (3 : ℤ) - 2 = 1 by ring, show (3 : ℤ) + 1 = 4 by ring, h4]
        · simp [show (4 : ℤ) - 2 = 2 by ring, show (4 : ℤ) + 1 = 5 by ring, h5]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 5 := ⟨k - 5, by omega⟩
        have e0 := ih m (by omega)
        have e1 := ih (m + 1) (by omega)
        have e2 := ih (m + 2) (by omega)
        have e3 := ih (m + 3) (by omega)
        have e4 := ih (m + 4) (by omega)
        push_cast at e0 e1 e2 e3 e4 ⊢
        rw [show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring,
          show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring] at e1
        rw [show (m : ℤ) + 2 - 2 = (m : ℤ) by ring,
          show (m : ℤ) + 2 + 1 = (m : ℤ) + 3 by ring] at e2
        rw [show (m : ℤ) + 3 - 2 = (m : ℤ) + 1 by ring,
          show (m : ℤ) + 3 + 1 = (m : ℤ) + 4 by ring] at e3
        rw [show (m : ℤ) + 4 - 2 = (m : ℤ) + 2 by ring,
          show (m : ℤ) + 4 + 1 = (m : ℤ) + 5 by ring] at e4
        rw [show (m : ℤ) + 5 - 2 = (m : ℤ) + 3 by ring,
          show (m : ℤ) + 5 + 1 = (m : ℤ) + 6 by ring]
        have hrecΔ := hankelDetSeq_somos5 k₁ k₂ s₁ s₂ (n := (m : ℤ)) (by omega)
        dsimp only at hrecΔ
        rw [hα, hβ, e0, e1, e2, e3, e4] at hrecΔ
        have hrecX := hX ((m : ℤ) + 1)
        rw [show (m : ℤ) + 1 + 5 = (m : ℤ) + 6 by ring,
          show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring,
          show (m : ℤ) + 1 + 4 = (m : ℤ) + 5 by ring,
          show (m : ℤ) + 1 + 2 = (m : ℤ) + 3 by ring,
          show (m : ℤ) + 1 + 3 = (m : ℤ) + 4 by ring] at hrecX
        apply sub_eq_zero.mp
        apply (mul_right_mem_nonZeroDivisors_eq_zero_iff (hnzd m)).mp
        linear_combination hrecΔ - hrecX
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) - 2 := ⟨(n + 2).toNat, by omega⟩
  rw [hk, show (k : ℤ) - 2 + 3 = (k : ℤ) + 1 by ring]
  exact hstep k

/-- For every `n : ℤ` with `-2 ≤ n`, `hankelDetSeq (3 : ℤ) (-3) 1 2 n = baseSomos5Seq (n + 3)`. -/
theorem example_cpxs5h_hankelDetSeq {n : ℤ} (hn : -2 ≤ n) :
    hankelDetSeq (3 : ℤ) (-3) 1 2 n = baseSomos5Seq (n + 3) := by
  obtain ⟨_, hx1, hx2, hx3, hx4, hx5, _, _, _⟩ := baseSomos5Seq_small_values
  exact hankelDetSeq_eq_of_isSomos5 (by norm_num) (by norm_num) isSomos5_baseSomos5Seq
    (fun _ ↦ mem_nonZeroDivisors_of_ne_zero (ne_of_gt (baseSomos5Seq_pos _)))
    hx1 hx2 hx3 hx4 hx5 hn

end ClassicalExample

/-! ### 2. Dual Hankel determinant recurrence and component identities -/

section DualProposition

variable {R : Type*}

/-- Even and odd components of `α = -k₂ * s₁ - s₂` in `DualNumber R`. -/
theorem dual_hankelParam_alpha_fst_snd [CommRing R] (k₂ s₁ s₂ : DualNumber R) :
    let α := -k₂ * s₁ - s₂
    α.fst = -k₂.fst * s₁.fst - s₂.fst ∧
      α.snd = -k₂.fst * s₁.snd - k₂.snd * s₁.fst - s₂.snd := by
  refine ⟨?_, ?_⟩
  · simp
  · simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, TrivSqZeroExt.fst_neg,
      TrivSqZeroExt.snd_neg]
    ring

/-- Even and odd components of `β = k₂ * s₂ + k₁ * s₂ + k₂ * s₁^2 + 2 * s₁ * s₂` in
`DualNumber R`. -/
theorem dual_hankelParam_beta_fst_snd [CommRing R] (k₁ k₂ s₁ s₂ : DualNumber R) :
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    β.fst = k₂.fst * s₂.fst + k₁.fst * s₂.fst + k₂.fst * s₁.fst ^ 2 + 2 * s₁.fst * s₂.fst ∧
      β.snd =
        k₂.fst * s₂.snd + k₂.snd * s₂.fst + k₁.snd * s₂.fst + k₁.fst * s₂.snd +
          k₂.snd * s₁.fst ^ 2 + 2 * k₂.fst * s₁.snd * s₁.fst +
          2 * s₁.snd * s₂.fst + 2 * s₁.fst * s₂.snd := by
  refine ⟨?_, ?_⟩
  · simp [sq, fst_two_dual]
  · simp only [sq, TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      fst_two_dual, snd_two_dual]
    ring

/-- Even and odd components of the dual first integral `J` along the Hankel determinant sequence
over `DualNumber R`. -/
theorem dual_hankelDetSeq_invariantJ_fst_snd [CommRing R] (k₁ k₂ s₁ s₂ : DualNumber R)
    (hs₁ : IsUnit s₁) (hs₂ : IsUnit s₂) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    (somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1).fst = k₁.fst + 2 * s₁.fst ∧
      (somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1).snd = k₁.snd + 2 * s₁.snd := by
  intro Δ α β
  have hJ := hankelDetSeq_somos5InvariantJ_one k₁ k₂ s₁ s₂ hs₁ hs₂
  dsimp only at hJ
  change somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1 = k₁ + 2 * s₁ at hJ
  rw [hJ]
  exact ⟨by simp [fst_two_dual], by simp [fst_two_dual, snd_two_dual]⟩

/-- Over `DualNumber R` for any commutative ring `R`, given `k₁, k₂ ∈ R[ε]` and units
`s₁, s₂ ∈ (R[ε])ˣ`, the Hankel determinant sequence `Δ := hankelDetSeq k₁ k₂ s₁ s₂` solves the
dual Somos-5 recurrence for `n ≥ 0` with explicit even/odd component formulas for `α`, `β`, and
the first integral `J`. -/
theorem dual_hankelDetSeq_somos5 [CommRing R] (k₁ k₂ s₁ s₂ : DualNumber R)
    (hs₁ : IsUnit s₁) (hs₂ : IsUnit s₂) :
    let Δ := hankelDetSeq k₁ k₂ s₁ s₂
    let α := -k₂ * s₁ - s₂
    let β := k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂
    (∀ n : ℤ, 0 ≤ n →
      Δ (n + 3) * Δ (n - 2) = α * Δ (n + 2) * Δ (n - 1) + β * Δ (n + 1) * Δ n) ∧
      α.fst = -k₂.fst * s₁.fst - s₂.fst ∧
      β.fst = k₂.fst * s₂.fst + k₁.fst * s₂.fst + k₂.fst * s₁.fst ^ 2 + 2 * s₁.fst * s₂.fst ∧
      α.snd = -k₂.fst * s₁.snd - k₂.snd * s₁.fst - s₂.snd ∧
      β.snd =
        k₂.fst * s₂.snd + k₂.snd * s₂.fst + k₁.snd * s₂.fst + k₁.fst * s₂.snd +
          k₂.snd * s₁.fst ^ 2 + 2 * k₂.fst * s₁.snd * s₁.fst +
          2 * s₁.snd * s₂.fst + 2 * s₁.fst * s₂.snd ∧
      (somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1).fst = k₁.fst + 2 * s₁.fst ∧
      (somos5InvariantJ α β (fun m ↦ Δ (m - 3)) 1).snd = k₁.snd + 2 * s₁.snd := by
  obtain ⟨ha0, ha1⟩ := dual_hankelParam_alpha_fst_snd k₂ s₁ s₂
  obtain ⟨hb0, hb1⟩ := dual_hankelParam_beta_fst_snd k₁ k₂ s₁ s₂
  obtain ⟨hJ0, hJ1⟩ := dual_hankelDetSeq_invariantJ_fst_snd k₁ k₂ s₁ s₂ hs₁ hs₂
  exact ⟨fun _ hn ↦ hankelDetSeq_somos5 k₁ k₂ s₁ s₂ hn, ha0, hb0, ha1, hb1, hJ0, hJ1⟩

end DualProposition

/-! ### 3. Explicit initial-data formulas for `k_1, k_2` -/

section DualParametersK1K2

variable {R : Type*}

/-- Dual moment-recursion parameter `k₁ = J - 2 * w₁` over `DualNumber R`. -/
noncomputable def dualK1 [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R) :
    DualNumber R :=
  J - 2 * somos5RatioW X 1

/-- Dual moment-recursion parameter `k₂ = w₁ + w₀ - J` over `DualNumber R`. -/
noncomputable def dualK2 [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R) :
    DualNumber R :=
  somos5RatioW X 1 + somos5RatioW X 0 - J

theorem dualK1_def [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R) :
    dualK1 J X = J - 2 * somos5RatioW X 1 := by
  rfl

theorem dualK2_def [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R) :
    dualK2 J X = somos5RatioW X 1 + somos5RatioW X 0 - J := by
  rfl

private lemma ringInverse_mul_eq [CommRing R] {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  apply (ha.mul hb).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (ha.mul hb)]
  symm
  calc a * b * (Ring.inverse a * Ring.inverse b)
      = (a * Ring.inverse a) * (b * Ring.inverse b) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hb, mul_one]

private lemma somos5RatioW_dualNumber_fst_snd [CommRing R] (X : ℤ → DualNumber R) (n : ℤ)
    (hu1 : IsUnit (X (n + 1)).fst) (hu2 : IsUnit (X (n + 2)).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (somos5RatioW X n).fst = x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) ∧
      (somos5RatioW X n).snd =
        y n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) +
          x n * y (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) -
          x n * y (n + 1) * x (n + 3) * Ring.inverse (x (n + 1) ^ 2 * x (n + 2)) -
          x n * y (n + 2) * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2) ^ 2) := by
  intro x y
  set D : DualNumber R := X (n + 1) * X (n + 2)
  have hDfst : D.fst = x (n + 1) * x (n + 2) := by simp [D, x]
  have hDsnd : D.snd = x (n + 1) * y (n + 2) + y (n + 1) * x (n + 2) := by
    simp [D, x, y]
  have huD : IsUnit D.fst := by rw [hDfst]; exact hu1.mul hu2
  have hD_eq : inl D.fst + inr D.snd = D := by ext <;> simp
  have hmul : D * dualUnitInv (Ring.inverse D.fst) D.snd = 1 := by
    have hm := mul_dualUnitInv (y := D.snd) (Ring.mul_inverse_cancel _ huD)
    rwa [hD_eq] at hm
  let u : (DualNumber R)ˣ :=
    ⟨D, dualUnitInv (Ring.inverse D.fst) D.snd, hmul, by rw [mul_comm]; exact hmul⟩
  have hinv : Ring.inverse D = dualUnitInv (Ring.inverse D.fst) D.snd := Ring.inverse_unit u
  rw [somos5RatioW_def]
  change (X n * X (n + 3) * Ring.inverse D).fst = _ ∧
    (X n * X (n + 3) * Ring.inverse D).snd = _
  rw [hinv, dualUnitInv_def]
  have hi12 : Ring.inverse (x (n + 1) * x (n + 2)) =
      Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2)) :=
    ringInverse_mul_eq hu1 hu2
  have hi1sq2 : Ring.inverse (x (n + 1) ^ 2 * x (n + 2)) =
      Ring.inverse (x (n + 1)) ^ 2 * Ring.inverse (x (n + 2)) := by
    rw [sq, ringInverse_mul_eq (hu1.mul hu1) hu2, ringInverse_mul_eq hu1 hu1, ← sq]
  have hi12sq : Ring.inverse (x (n + 1) * x (n + 2) ^ 2) =
      Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2)) ^ 2 := by
    rw [sq, ringInverse_mul_eq hu1 (hu2.mul hu2), ringInverse_mul_eq hu2 hu2, ← sq]
  refine ⟨?_, ?_⟩
  · simp [hDfst, x]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub, hDfst, hDsnd]
    change (x n * x (n + 3)) *
        -(Ring.inverse (x (n + 1) * x (n + 2)) ^ 2 *
          (x (n + 1) * y (n + 2) + y (n + 1) * x (n + 2))) +
        (x n * y (n + 3) + y n * x (n + 3)) * Ring.inverse (x (n + 1) * x (n + 2)) = _
    rw [hi12, hi1sq2, hi12sq]
    have hc1 : x (n + 1) * Ring.inverse (x (n + 1)) = 1 := Ring.mul_inverse_cancel _ hu1
    have hc2 : x (n + 2) * Ring.inverse (x (n + 2)) = 1 := Ring.mul_inverse_cancel _ hu2
    calc (x n * x (n + 3)) *
          -((Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2))) ^ 2 *
            (x (n + 1) * y (n + 2) + y (n + 1) * x (n + 2))) +
          (x n * y (n + 3) + y n * x (n + 3)) *
            (Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2)))
        = y n * x (n + 3) * (Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2))) +
            x n * y (n + 3) * (Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2))) -
            x n * y (n + 1) * x (n + 3) *
              (Ring.inverse (x (n + 1)) ^ 2 * Ring.inverse (x (n + 2))) *
              (x (n + 2) * Ring.inverse (x (n + 2))) -
            x n * y (n + 2) * x (n + 3) *
              (Ring.inverse (x (n + 1)) * Ring.inverse (x (n + 2)) ^ 2) *
              (x (n + 1) * Ring.inverse (x (n + 1))) := by ring
      _ = _ := by rw [hc1, hc2]; ring

/-- Explicit even/odd component formulas for `dualK1` over any commutative ring `R` when `x_2, x_3`
are units. -/
theorem dualK1_fst_snd [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R)
    (hx2 : IsUnit (X 2).fst) (hx3 : IsUnit (X 3).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (dualK1 J X).fst = J.fst - 2 * (x 1 * x 4 * Ring.inverse (x 2 * x 3)) ∧
      (dualK1 J X).snd =
        J.snd - 2 * (y 1 * x 4 * Ring.inverse (x 2 * x 3)) -
          2 * (x 1 * y 4 * Ring.inverse (x 2 * x 3)) +
          2 * (x 1 * y 2 * x 4 * Ring.inverse (x 2 ^ 2 * x 3)) +
          2 * (x 1 * y 3 * x 4 * Ring.inverse (x 2 * x 3 ^ 2)) := by
  intro x y
  obtain ⟨hw_fst, hw_snd⟩ := somos5RatioW_dualNumber_fst_snd X 1
    (by simpa using hx2) (by simpa using hx3)
  dsimp only at hw_fst hw_snd
  simp only [show (1 : ℤ) + 3 = 4 by ring, show (1 : ℤ) + 1 = 2 by ring,
    show (1 : ℤ) + 2 = 3 by ring] at hw_fst hw_snd
  rw [dualK1_def]
  refine ⟨?_, ?_⟩
  · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, fst_two_dual, hw_fst, x]
  · simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, fst_two_dual, snd_two_dual, hw_snd, x, y]
    ring

/-- Explicit even/odd component formulas for `dualK2` over any commutative ring `R` when
`x_1, x_2, x_3` are units. -/
theorem dualK2_fst_snd [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R)
    (hx1 : IsUnit (X 1).fst) (hx2 : IsUnit (X 2).fst) (hx3 : IsUnit (X 3).fst) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (dualK2 J X).fst =
        x 1 * x 4 * Ring.inverse (x 2 * x 3) + x 0 * x 3 * Ring.inverse (x 1 * x 2) - J.fst ∧
      (dualK2 J X).snd =
        y 1 * x 4 * Ring.inverse (x 2 * x 3) + x 1 * y 4 * Ring.inverse (x 2 * x 3) -
          x 1 * y 2 * x 4 * Ring.inverse (x 2 ^ 2 * x 3) -
          x 1 * y 3 * x 4 * Ring.inverse (x 2 * x 3 ^ 2) +
          y 0 * x 3 * Ring.inverse (x 1 * x 2) + x 0 * y 3 * Ring.inverse (x 1 * x 2) -
          x 0 * y 1 * x 3 * Ring.inverse (x 1 ^ 2 * x 2) -
          x 0 * y 2 * x 3 * Ring.inverse (x 1 * x 2 ^ 2) - J.snd := by
  intro x y
  obtain ⟨hw1_fst, hw1_snd⟩ := somos5RatioW_dualNumber_fst_snd X 1
    (by simpa using hx2) (by simpa using hx3)
  obtain ⟨hw0_fst, hw0_snd⟩ := somos5RatioW_dualNumber_fst_snd X 0
    (by simpa using hx1) (by simpa using hx2)
  dsimp only at hw1_fst hw1_snd hw0_fst hw0_snd
  simp only [show (1 : ℤ) + 3 = 4 by ring, show (1 : ℤ) + 1 = 2 by ring,
    show (1 : ℤ) + 2 = 3 by ring] at hw1_fst hw1_snd
  simp only [zero_add] at hw0_fst hw0_snd
  rw [dualK2_def]
  refine ⟨?_, ?_⟩
  · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, hw1_fst, hw0_fst, x]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, hw1_snd, hw0_snd, x, y]
    ring

/-- Field-division formulation of `dualK1_fst_snd` over any field `F` when `x_2, x_3 ≠ 0`. -/
theorem dualK1_fst_snd_div {F : Type*} [Field F] (J : DualNumber F) (X : ℤ → DualNumber F)
    (hx2 : (X 2).fst ≠ 0) (hx3 : (X 3).fst ≠ 0) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (dualK1 J X).fst = J.fst - 2 * ((x 1 * x 4) / (x 2 * x 3)) ∧
      (dualK1 J X).snd =
        J.snd - 2 * ((y 1 * x 4) / (x 2 * x 3)) - 2 * ((x 1 * y 4) / (x 2 * x 3)) +
          2 * ((x 1 * y 2 * x 4) / (x 2 ^ 2 * x 3)) +
          2 * ((x 1 * y 3 * x 4) / (x 2 * x 3 ^ 2)) := by
  obtain ⟨h0, h1⟩ := dualK1_fst_snd J X hx2.isUnit hx3.isUnit
  dsimp only at h0 h1
  simp only [Ring.inverse_eq_inv, ← div_eq_mul_inv] at h0 h1
  exact ⟨h0, h1⟩

/-- Field-division formulation of `dualK2_fst_snd` over any field `F` when `x_1, x_2, x_3 ≠ 0`. -/
theorem dualK2_fst_snd_div {F : Type*} [Field F] (J : DualNumber F) (X : ℤ → DualNumber F)
    (hx1 : (X 1).fst ≠ 0) (hx2 : (X 2).fst ≠ 0) (hx3 : (X 3).fst ≠ 0) :
    let x := fun m ↦ (X m).fst
    let y := fun m ↦ (X m).snd
    (dualK2 J X).fst = (x 1 * x 4) / (x 2 * x 3) + (x 0 * x 3) / (x 1 * x 2) - J.fst ∧
      (dualK2 J X).snd =
        (y 1 * x 4) / (x 2 * x 3) + (x 1 * y 4) / (x 2 * x 3) -
          (x 1 * y 2 * x 4) / (x 2 ^ 2 * x 3) - (x 1 * y 3 * x 4) / (x 2 * x 3 ^ 2) +
          (y 0 * x 3) / (x 1 * x 2) + (x 0 * y 3) / (x 1 * x 2) -
          (x 0 * y 1 * x 3) / (x 1 ^ 2 * x 2) - (x 0 * y 2 * x 3) / (x 1 * x 2 ^ 2) - J.snd := by
  obtain ⟨h0, h1⟩ := dualK2_fst_snd J X hx1.isUnit hx2.isUnit hx3.isUnit
  dsimp only at h0 h1
  simp only [Ring.inverse_eq_inv, ← div_eq_mul_inv] at h0 h1
  exact ⟨h0, h1⟩

/-- Simplified formulas for `dualK1` when `x_1 = x_2 = x_3 = 1` and `y_1 = y_2 = y_3 = 0`. -/
theorem dualK1_unit_init [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R)
    (hx1 : (X 1).fst = 1) (hx2 : (X 2).fst = 1) (hx3 : (X 3).fst = 1)
    (hy1 : (X 1).snd = 0) (hy2 : (X 2).snd = 0) (hy3 : (X 3).snd = 0) :
    (dualK1 J X).fst = J.fst - 2 * (X 4).fst ∧
      (dualK1 J X).snd = J.snd - 2 * (X 4).snd := by
  obtain ⟨h0, h1⟩ := dualK1_fst_snd J X (hx2 ▸ isUnit_one) (hx3 ▸ isUnit_one)
  dsimp only at h0 h1
  rw [hx1, hx2, hx3, mul_one, Ring.inverse_one] at h0
  rw [hx1, hx2, hx3, hy1, hy2, hy3] at h1
  simp only [one_pow, mul_one, one_mul, zero_mul, mul_zero, Ring.inverse_one] at h1
  exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- Simplified formulas for `dualK2` when `x_1 = x_2 = x_3 = 1` and `y_1 = y_2 = y_3 = 0`. -/
theorem dualK2_unit_init [CommRing R] (J : DualNumber R) (X : ℤ → DualNumber R)
    (hx1 : (X 1).fst = 1) (hx2 : (X 2).fst = 1) (hx3 : (X 3).fst = 1)
    (hy1 : (X 1).snd = 0) (hy2 : (X 2).snd = 0) (hy3 : (X 3).snd = 0) :
    (dualK2 J X).fst = (X 4).fst + (X 0).fst - J.fst ∧
      (dualK2 J X).snd = (X 4).snd + (X 0).snd - J.snd := by
  obtain ⟨h0, h1⟩ := dualK2_fst_snd J X (hx1 ▸ isUnit_one) (hx2 ▸ isUnit_one) (hx3 ▸ isUnit_one)
  dsimp only at h0 h1
  rw [hx1, hx2, hx3, mul_one, Ring.inverse_one] at h0
  rw [hx1, hx2, hx3, hy1, hy2, hy3] at h1
  simp only [one_pow, mul_one, one_mul, zero_mul, mul_zero, Ring.inverse_one] at h1
  exact ⟨by linear_combination h0, by linear_combination h1⟩

end DualParametersK1K2

/-! ### 4. Recovering the shadow sequence `y^{(v)}_n` via dual Hankel determinants -/

section ShadowYvExample

/-- Global dual Somos-5 sequence `X_n = x_n + y^{(v)}_n ε` over `DualNumber ℤ` with `α = β = 1`
and initial values `(X_0, X_1, X_2, X_3, X_4) = (1, 1, 1, 1, 1 + ε)`. -/
noncomputable def shadowYvSeq : ℤ → DualNumber ℤ :=
  dualSomos5FromUnits 1 1 ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))]

theorem shadowYvSeq_def :
    shadowYvSeq = dualSomos5FromUnits 1 1
      ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] := by
  rfl

private lemma shadowYvSeq_init_values :
    shadowYvSeq 0 = 1 ∧ shadowYvSeq 1 = 1 ∧ shadowYvSeq 2 = 1 ∧ shadowYvSeq 3 = 1 ∧
      shadowYvSeq 4 = inl 1 + inr 1 := by
  have hi0 := dualSomos5FromUnits_init (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] 0
  have hi1 := dualSomos5FromUnits_init (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] 1
  have hi2 := dualSomos5FromUnits_init (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] 2
  have hi3 := dualSomos5FromUnits_init (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] 3
  have hi4 := dualSomos5FromUnits_init (1 : DualNumber ℤ) 1
    ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))] 4
  rw [← shadowYvSeq_def] at hi0 hi1 hi2 hi3 hi4
  refine ⟨by simpa using hi0, by simpa using hi1, by simpa using hi2, by simpa using hi3, ?_⟩
  rw [show (4 : ℤ) = ((4 : Fin 5) : ℤ) by rfl, hi4]
  simp only [Matrix.cons_val, DualNumber.coe_expEps]
  ext <;> rfl

/-- Dual moment sequence `s_j` with `k₁ = 3 - 3ε`, `k₂ = -3 + 2ε`, `s₁ = 1 + ε`, and
`s₂ = 2 + ε` over `DualNumber ℤ`. -/
def shadowYvHankelMoment : ℕ → DualNumber ℤ :=
  hankelMoment (inl 3 - inr 3) (inl (-3) + inr 2) (inl 1 + inr 1) (inl 2 + inr 1)

theorem shadowYvHankelMoment_def :
    shadowYvHankelMoment =
      hankelMoment (inl 3 - inr 3) (inl (-3) + inr 2) (inl 1 + inr 1) (inl 2 + inr 1) := by
  rfl

/-- Dual Hankel determinant sequence `Δ_n` generating `shadowYvSeq (n + 3)`. -/
def shadowYvHankelDet : ℤ → DualNumber ℤ :=
  hankelDetSeq (inl 3 - inr 3) (inl (-3) + inr 2) (inl 1 + inr 1) (inl 2 + inr 1)

theorem shadowYvHankelDet_def :
    shadowYvHankelDet =
      hankelDetSeq (inl 3 - inr 3) (inl (-3) + inr 2) (inl 1 + inr 1) (inl 2 + inr 1) := by
  rfl

/-- Compatibility of `(k₁, k₂, s₁, s₂) = (3 - 3ε, -3 + 2ε, 1 + ε, 2 + ε)` with `α = 1`, `β = 1`,
and `J = 5 - ε` for `shadowYvSeq`. -/
theorem shadowYvExample_params :
    let k₁ : DualNumber ℤ := inl 3 - inr 3
    let k₂ : DualNumber ℤ := inl (-3) + inr 2
    let s₁ : DualNumber ℤ := inl 1 + inr 1
    let s₂ : DualNumber ℤ := inl 2 + inr 1;
    -k₂ * s₁ - s₂ = 1 ∧
      k₂ * s₂ + k₁ * s₂ + k₂ * s₁ ^ 2 + 2 * s₁ * s₂ = 1 ∧
      dualK1 (inl 5 - inr 1) shadowYvSeq = k₁ ∧
      dualK2 (inl 5 - inr 1) shadowYvSeq = k₂ := by
  intro k₁ k₂ s₁ s₂
  obtain ⟨hinit0, hinit1, hinit2, hinit3, hinit4⟩ := shadowYvSeq_init_values
  obtain ⟨hk1_0, hk1_1⟩ := dualK1_unit_init (inl 5 - inr 1 : DualNumber ℤ) shadowYvSeq
    (by rw [hinit1]; rfl) (by rw [hinit2]; rfl) (by rw [hinit3]; rfl)
    (by rw [hinit1]; rfl) (by rw [hinit2]; rfl) (by rw [hinit3]; rfl)
  obtain ⟨hk2_0, hk2_1⟩ := dualK2_unit_init (inl 5 - inr 1 : DualNumber ℤ) shadowYvSeq
    (by rw [hinit1]; rfl) (by rw [hinit2]; rfl) (by rw [hinit3]; rfl)
    (by rw [hinit1]; rfl) (by rw [hinit2]; rfl) (by rw [hinit3]; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> rfl
  · ext <;> rfl
  · ext
    · rw [hk1_0, hinit4]; rfl
    · rw [hk1_1, hinit4]; rfl
  · ext
    · rw [hk2_0, hinit0, hinit4]; rfl
    · rw [hk2_1, hinit0, hinit4]; rfl

/-- Explicit values of the first five moments in `shadowYvHankelMoment`:
`s₁ = 1 + ε`, `s₂ = 2 + ε`, `s₃ = 7 - ε`, `s₄ = 27 - 18ε`, `s₅ = 109 - 119ε`. -/
theorem shadowYvHankelMoment_values :
    shadowYvHankelMoment 1 = inl 1 + inr 1 ∧
      shadowYvHankelMoment 2 = inl 2 + inr 1 ∧
      shadowYvHankelMoment 3 = inl 7 - inr 1 ∧
      shadowYvHankelMoment 4 = inl 27 - inr 18 ∧
      shadowYvHankelMoment 5 = inl 109 - inr 119 := by
  have hs1 : shadowYvHankelMoment 1 = inl 1 + inr 1 := by
    rw [shadowYvHankelMoment_def, hankelMoment_one]
  have hs2 : shadowYvHankelMoment 2 = inl 2 + inr 1 := by
    rw [shadowYvHankelMoment_def, hankelMoment_two]
  have hs3 : shadowYvHankelMoment 3 = inl 7 - inr 1 := by
    rw [shadowYvHankelMoment_def, hankelMoment_three]
    ext <;> rfl
  have hs4 : shadowYvHankelMoment 4 = inl 27 - inr 18 := by
    have h4 := hankelMoment_four (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
      (inl 1 + inr 1) (inl 2 + inr 1)
    dsimp only at h4
    rw [← shadowYvHankelMoment_def, hs3] at h4
    rw [h4]
    ext <;> rfl
  have hs5 : shadowYvHankelMoment 5 = inl 109 - inr 119 := by
    have h5 := hankelMoment_five (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
      (inl 1 + inr 1) (inl 2 + inr 1)
    dsimp only at h5
    rw [← shadowYvHankelMoment_def, hs3, hs4] at h5
    rw [h5]
    ext <;> rfl
  exact ⟨hs1, hs2, hs3, hs4, hs5⟩

/-- Explicit values of `shadowYvHankelDet 1, …, shadowYvHankelDet 7`, including the `2 × 2` and
`3 × 3` matrix-determinant representations for `Δ₃, Δ₄, Δ₅`. -/
theorem shadowYvHankelDet_values :
    shadowYvHankelDet 1 = inl 1 + inr 1 ∧
      shadowYvHankelDet 2 = inl 2 + inr 1 ∧
      shadowYvHankelDet 3 =
        Matrix.det (Matrix.of ![![inl 1 + inr 1, inl 2 + inr 1],
          ![inl 2 + inr 1, inl 7 - inr 1]]) ∧
      shadowYvHankelDet 3 = inl 3 + inr 2 ∧
      shadowYvHankelDet 4 =
        Matrix.det (Matrix.of ![![inl 2 + inr 1, inl 7 - inr 1],
          ![inl 7 - inr 1, inl 27 - inr 18]]) ∧
      shadowYvHankelDet 4 = inl 5 + inr 5 ∧
      shadowYvHankelDet 5 =
        Matrix.det (Matrix.of ![![inl 1 + inr 1, inl 2 + inr 1, inl 7 - inr 1],
          ![inl 2 + inr 1, inl 7 - inr 1, inl 27 - inr 18],
          ![inl 7 - inr 1, inl 27 - inr 18, inl 109 - inr 119]]) ∧
      shadowYvHankelDet 5 = inl 11 + inr 17 ∧
      shadowYvHankelDet 6 = inl 37 + inr 33 ∧
      shadowYvHankelDet 7 = inl 83 + inr 115 := by
  obtain ⟨_, _, hs3, hs4, hs5⟩ := shadowYvHankelMoment_values
  obtain ⟨h3m, h3v⟩ := hankelDetSeq_three (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
    (inl 1 + inr 1) (inl 2 + inr 1)
  obtain ⟨h4m, h4v⟩ := hankelDetSeq_four (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
    (inl 1 + inr 1) (inl 2 + inr 1)
  obtain ⟨h5m, h5v⟩ := hankelDetSeq_five (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
    (inl 1 + inr 1) (inl 2 + inr 1)
  rw [← shadowYvHankelDet_def, ← shadowYvHankelMoment_def] at h3m h3v h4m h4v h5m h5v
  rw [hs3] at h3m h3v h4m h4v h5m h5v
  rw [hs4] at h4m h4v h5m h5v
  rw [hs5] at h5m h5v
  have hd1 : shadowYvHankelDet 1 = inl 1 + inr 1 := by
    rw [shadowYvHankelDet_def, hankelDetSeq_one]
  have hd2 : shadowYvHankelDet 2 = inl 2 + inr 1 := by
    rw [shadowYvHankelDet_def, hankelDetSeq_two]
  have hd3 : shadowYvHankelDet 3 = inl 3 + inr 2 := by
    rw [h3v]; ext <;> rfl
  have hd4 : shadowYvHankelDet 4 = inl 5 + inr 5 := by
    rw [h4v]; ext <;> rfl
  have hd5 : shadowYvHankelDet 5 = inl 11 + inr 17 := by
    rw [h5v]; ext <;> rfl
  obtain ⟨ha, hb, _, _⟩ := shadowYvExample_params
  have hrec3 := hankelDetSeq_somos5 (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
    (inl 1 + inr 1) (inl 2 + inr 1) (n := 3) (by omega)
  dsimp only at hrec3
  rw [ha, hb, ← shadowYvHankelDet_def, show (3 : ℤ) + 3 = 6 by ring,
    show (3 : ℤ) - 2 = 1 by ring, show (3 : ℤ) + 2 = 5 by ring,
    show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) + 1 = 4 by ring,
    hd1, hd2, hd3, hd4, hd5] at hrec3
  have hd6 : shadowYvHankelDet 6 = inl 37 + inr 33 := by
    have hfst := congrArg TrivSqZeroExt.fst hrec3
    have hsnd := congrArg TrivSqZeroExt.snd hrec3
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, DualNumber.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one] at hfst hsnd
    ext
    · change (shadowYvHankelDet 6).fst = 37; omega
    · change (shadowYvHankelDet 6).snd = 33; omega
  have hrec4 := hankelDetSeq_somos5 (inl 3 - inr 3 : DualNumber ℤ) (inl (-3) + inr 2)
    (inl 1 + inr 1) (inl 2 + inr 1) (n := 4) (by omega)
  dsimp only at hrec4
  rw [ha, hb, ← shadowYvHankelDet_def, show (4 : ℤ) + 3 = 7 by ring,
    show (4 : ℤ) - 2 = 2 by ring, show (4 : ℤ) + 2 = 6 by ring,
    show (4 : ℤ) - 1 = 3 by ring, show (4 : ℤ) + 1 = 5 by ring,
    hd2, hd3, hd4, hd5, hd6] at hrec4
  have hd7 : shadowYvHankelDet 7 = inl 83 + inr 115 := by
    have hfst := congrArg TrivSqZeroExt.fst hrec4
    have hsnd := congrArg TrivSqZeroExt.snd hrec4
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, DualNumber.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one] at hfst hsnd
    ext
    · change (shadowYvHankelDet 7).fst = 83; omega
    · change (shadowYvHankelDet 7).snd = 115; omega
  exact ⟨hd1, hd2, h3m, hd3, h4m, hd4, h5m, hd5, hd6, hd7⟩

/-- Global properties of `shadowYvSeq`: its even part is `baseSomos5Seq`, and its odd part solves
`IsLinearizedShadow 1 1 baseSomos5Seq` with initial values `(0, 0, 0, 0, 1)` at `0..4`. -/
theorem shadowYvSeq_isLinearizedShadow :
    IsDualSomos5 1 1 shadowYvSeq ∧
      (fun n ↦ (shadowYvSeq n).fst) = baseSomos5Seq ∧
      IsLinearizedShadow 1 1 baseSomos5Seq (fun n ↦ (shadowYvSeq n).snd) ∧
      (shadowYvSeq 0).snd = 0 ∧ (shadowYvSeq 1).snd = 0 ∧ (shadowYvSeq 2).snd = 0 ∧
      (shadowYvSeq 3).snd = 0 ∧ (shadowYvSeq 4).snd = 1 := by
  have hdual : IsDualSomos5 1 1 shadowYvSeq := by
    rw [shadowYvSeq_def]
    exact isDualSomos5_dualSomos5FromUnits 1 1
      ![1, 1, 1, 1, DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))]
  have hsplit := isDualSomos5_iff.mp hdual
  simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one] at hsplit
  obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := shadowYvSeq_init_values
  have hfst : (fun n ↦ (shadowYvSeq n).fst) = baseSomos5Seq := by
    refine eq_baseSomos5Seq_of_isSomos5 hsplit.1 fun j ↦ ?_
    fin_cases j
    · change (shadowYvSeq 0).fst = 1; rw [hi0]; rfl
    · change (shadowYvSeq 1).fst = 1; rw [hi1]; rfl
    · change (shadowYvSeq 2).fst = 1; rw [hi2]; rfl
    · change (shadowYvSeq 3).fst = 1; rw [hi3]; rfl
    · change (shadowYvSeq 4).fst = 1; rw [hi4]; rfl
  have hshad : IsLinearizedShadow 1 1 baseSomos5Seq (fun n ↦ (shadowYvSeq n).snd) := by
    rw [isLinearizedShadow_def, ← hfst]
    exact hsplit.2
  exact ⟨hdual, hfst, hshad, by rw [hi0]; rfl, by rw [hi1]; rfl, by rw [hi2]; rfl,
    by rw [hi3]; rfl, by rw [hi4]; rfl⟩

/-- For all `n ≥ -2`, `shadowYvHankelDet n = shadowYvSeq (n + 3)`. -/
theorem shadowYvHankelDet_eq_shadowYvSeq {n : ℤ} (hn : -2 ≤ n) :
    shadowYvHankelDet n = shadowYvSeq (n + 3) := by
  obtain ⟨hdual, hfst, _, _, _, _, _, _⟩ := shadowYvSeq_isLinearizedShadow
  obtain ⟨ha, hb, _, _⟩ := shadowYvExample_params
  obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := shadowYvSeq_init_values
  have hi5 : shadowYvSeq 5 = inl 2 + inr 1 := by
    have hr0 := hdual 0
    simp only [zero_add, hi0, hi1, hi2, hi3, hi4, one_mul] at hr0
    rw [hr0]; ext <;> rfl
  rw [shadowYvHankelDet_def]
  exact hankelDetSeq_eq_of_isSomos5 ha hb (isDualSomos5_iff_isSomos5.mp hdual)
    (fun _ ↦ DualNumber.mem_nonZeroDivisors_iff.mpr
      (by rw [congrFun hfst]; exact ne_of_gt (baseSomos5Seq_pos _)))
    hi1 hi2 hi3 hi4 hi5 hn

end ShadowYvExample

/-! ### 5. Ovsienko–Tabachnikov Form 1 Hankel determinants and scaling symmetry `B = 1 + ε` -/

section OvsienkoExample

/-- Global dual Somos-5 sequence `X_n` over `DualNumber ℤ` with `α = 1 + 2ε`, `β = 1`, and
initial values `X_0 = … = X_4 = 1`. -/
noncomputable def ovsienkoExampleSeq : ℤ → DualNumber ℤ :=
  dualSomos5FromUnits (inl 1 + inr 2) 1 (fun _ ↦ 1)

theorem ovsienkoExampleSeq_def :
    ovsienkoExampleSeq = dualSomos5FromUnits (inl 1 + inr 2) 1 (fun _ ↦ 1) := by
  rfl

/-- Dual moment sequence `s_j` with `k₁ = 3 + 4ε`, `k₂ = -3 - 4ε`, `s₁ = 1`, and `s₂ = 2 + 2ε`
over `DualNumber ℤ`. -/
def ovsienkoHankelMoment : ℕ → DualNumber ℤ :=
  hankelMoment (inl 3 + inr 4) (inl (-3) - inr 4) 1 (inl 2 + inr 2)

theorem ovsienkoHankelMoment_def :
    ovsienkoHankelMoment =
      hankelMoment (inl 3 + inr 4) (inl (-3) - inr 4) 1 (inl 2 + inr 2) := by
  rfl

/-- Dual Hankel determinant sequence `Δ_n` generating `ovsienkoExampleSeq (n + 3)`. -/
def ovsienkoHankelDet : ℤ → DualNumber ℤ :=
  hankelDetSeq (inl 3 + inr 4) (inl (-3) - inr 4) 1 (inl 2 + inr 2)

theorem ovsienkoHankelDet_def :
    ovsienkoHankelDet =
      hankelDetSeq (inl 3 + inr 4) (inl (-3) - inr 4) 1 (inl 2 + inr 2) := by
  rfl

/-- Rescaled Ovsienko–Tabachnikov Form 1 sequence `X'_n = B^n X_n` with `A_- = A_+ = 1` and
`B = 1 + ε`. -/
noncomputable def ovsienkoRescaledSeq : ℤ → DualNumber ℤ :=
  scaleParityShift 1 1 (DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))) ovsienkoExampleSeq

theorem ovsienkoRescaledSeq_def :
    ovsienkoRescaledSeq =
      scaleParityShift 1 1 (DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ)))
        ovsienkoExampleSeq := by
  rfl

/-- Exact conserved quantity `J = 5 + 4ε` and moment-recursion parameters `k₁ = 3 + 4ε`,
`k₂ = -3 - 4ε` for `ovsienkoExampleSeq`. -/
theorem ovsienkoExampleSeq_invariantJ :
    let α : DualNumber ℤ := inl 1 + inr 2
    let J := somos5InvariantJ α 1 ovsienkoExampleSeq 0
    IsDualSomos5Ovsienko1 2 ovsienkoExampleSeq ∧
      (fun n ↦ (ovsienkoExampleSeq n).fst) = baseSomos5Seq ∧
      J = inl 5 + inr 4 ∧
      dualK1 J ovsienkoExampleSeq = inl 3 + inr 4 ∧
      dualK2 J ovsienkoExampleSeq = inl (-3) - inr 4 := by
  intro α J
  have hdual : IsDualSomos5Ovsienko1 2 ovsienkoExampleSeq := by
    rw [isDualSomos5Ovsienko1_def, ovsienkoExampleSeq_def]
    exact isDualSomos5_dualSomos5FromUnits (inl 1 + inr 2) 1 (fun _ ↦ 1)
  have hsplit := isDualSomos5Ovsienko1_iff.mp hdual
  have hinit : ∀ j : Fin 5, ovsienkoExampleSeq j = 1 := fun j ↦ by
    simp [ovsienkoExampleSeq_def]
  have hfst : (fun n ↦ (ovsienkoExampleSeq n).fst) = baseSomos5Seq :=
    eq_baseSomos5Seq_of_isSomos5 hsplit.1 fun j ↦ by rw [hinit j]; rfl
  have hi0 : ovsienkoExampleSeq 0 = 1 := hinit 0
  have hi1 : ovsienkoExampleSeq 1 = 1 := hinit 1
  have hi2 : ovsienkoExampleSeq 2 = 1 := hinit 2
  have hi3 : ovsienkoExampleSeq 3 = 1 := hinit 3
  have hi4 : ovsienkoExampleSeq 4 = 1 := hinit 4
  have hJ : J = inl 5 + inr 4 := by
    dsimp only [J]
    rw [somos5InvariantJ_def, invariantJNum_def, fiveProd_def]
    simp only [zero_add, hi0, hi1, hi2, hi3, hi4, one_pow, mul_one, Ring.inverse_one]
    ext <;> rfl
  obtain ⟨hk1_0, hk1_1⟩ := dualK1_unit_init J ovsienkoExampleSeq
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
  obtain ⟨hk2_0, hk2_1⟩ := dualK2_unit_init J ovsienkoExampleSeq
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
  refine ⟨hdual, hfst, hJ, ?_, ?_⟩
  · ext
    · rw [hk1_0, hJ, hi4]; rfl
    · rw [hk1_1, hJ, hi4]; rfl
  · ext
    · rw [hk2_0, hJ, hi0, hi4]; rfl
    · rw [hk2_1, hJ, hi0, hi4]; rfl

/-- Explicit values of the first five moments in `ovsienkoHankelMoment`:
`s₁ = 1`, `s₂ = 2 + 2ε`, `s₃ = 7 + 14ε`, `s₄ = 27 + 78ε`, `s₅ = 109 + 402ε`. -/
theorem ovsienkoHankelMoment_values :
    ovsienkoHankelMoment 1 = 1 ∧
      ovsienkoHankelMoment 2 = inl 2 + inr 2 ∧
      ovsienkoHankelMoment 3 = inl 7 + inr 14 ∧
      ovsienkoHankelMoment 4 = inl 27 + inr 78 ∧
      ovsienkoHankelMoment 5 = inl 109 + inr 402 := by
  have hs1 : ovsienkoHankelMoment 1 = 1 := by
    rw [ovsienkoHankelMoment_def, hankelMoment_one]
  have hs2 : ovsienkoHankelMoment 2 = inl 2 + inr 2 := by
    rw [ovsienkoHankelMoment_def, hankelMoment_two]
  have hs3 : ovsienkoHankelMoment 3 = inl 7 + inr 14 := by
    rw [ovsienkoHankelMoment_def, hankelMoment_three]
    ext <;> rfl
  have hs4 : ovsienkoHankelMoment 4 = inl 27 + inr 78 := by
    have h4 := hankelMoment_four (inl 3 + inr 4 : DualNumber ℤ) (inl (-3) - inr 4)
      1 (inl 2 + inr 2)
    dsimp only at h4
    rw [← ovsienkoHankelMoment_def, hs3] at h4
    rw [h4]
    ext <;> rfl
  have hs5 : ovsienkoHankelMoment 5 = inl 109 + inr 402 := by
    have h5 := hankelMoment_five (inl 3 + inr 4 : DualNumber ℤ) (inl (-3) - inr 4)
      1 (inl 2 + inr 2)
    dsimp only at h5
    rw [← ovsienkoHankelMoment_def, hs3, hs4] at h5
    rw [h5]
    ext <;> rfl
  exact ⟨hs1, hs2, hs3, hs4, hs5⟩

/-- Explicit values and `2 × 2` / `3 × 3` matrix-determinant representations of
`ovsienkoHankelDet 1, …, ovsienkoHankelDet 5`. -/
theorem ovsienkoHankelDet_values :
    ovsienkoHankelDet 1 = 1 ∧
      ovsienkoHankelDet 2 = inl 2 + inr 2 ∧
      ovsienkoHankelDet 3 =
        Matrix.det (Matrix.of ![![1, inl 2 + inr 2], ![inl 2 + inr 2, inl 7 + inr 14]]) ∧
      ovsienkoHankelDet 3 = inl 3 + inr 6 ∧
      ovsienkoHankelDet 4 =
        Matrix.det (Matrix.of ![![inl 2 + inr 2, inl 7 + inr 14],
          ![inl 7 + inr 14, inl 27 + inr 78]]) ∧
      ovsienkoHankelDet 4 = inl 5 + inr 14 ∧
      ovsienkoHankelDet 5 =
        Matrix.det (Matrix.of ![![1, inl 2 + inr 2, inl 7 + inr 14],
          ![inl 2 + inr 2, inl 7 + inr 14, inl 27 + inr 78],
          ![inl 7 + inr 14, inl 27 + inr 78, inl 109 + inr 402]]) ∧
      ovsienkoHankelDet 5 = inl 11 + inr 42 := by
  obtain ⟨_, _, hs3, hs4, hs5⟩ := ovsienkoHankelMoment_values
  obtain ⟨h3m, h3v⟩ := hankelDetSeq_three (inl 3 + inr 4 : DualNumber ℤ) (inl (-3) - inr 4)
    1 (inl 2 + inr 2)
  obtain ⟨h4m, h4v⟩ := hankelDetSeq_four (inl 3 + inr 4 : DualNumber ℤ) (inl (-3) - inr 4)
    1 (inl 2 + inr 2)
  obtain ⟨h5m, h5v⟩ := hankelDetSeq_five (inl 3 + inr 4 : DualNumber ℤ) (inl (-3) - inr 4)
    1 (inl 2 + inr 2)
  rw [← ovsienkoHankelDet_def, ← ovsienkoHankelMoment_def] at h3m h3v h4m h4v h5m h5v
  rw [hs3] at h3m h3v h4m h4v h5m h5v
  rw [hs4] at h4m h4v h5m h5v
  rw [hs5] at h5m h5v
  refine ⟨by rw [ovsienkoHankelDet_def, hankelDetSeq_one],
    by rw [ovsienkoHankelDet_def, hankelDetSeq_two], h3m, ?_, h4m, ?_, h5m, ?_⟩
  · rw [h3v]; ext <;> rfl
  · rw [h4v]; ext <;> rfl
  · rw [h5v]; ext <;> rfl

/-- For all `n ≥ -2`, `ovsienkoHankelDet n = ovsienkoExampleSeq (n + 3)`. -/
theorem ovsienkoHankelDet_eq_ovsienkoExampleSeq {n : ℤ} (hn : -2 ≤ n) :
    ovsienkoHankelDet n = ovsienkoExampleSeq (n + 3) := by
  obtain ⟨hdual, hfst, _, _, _⟩ := ovsienkoExampleSeq_invariantJ
  rw [isDualSomos5Ovsienko1_def, isDualSomos5_def] at hdual
  have hinit : ∀ j : Fin 5, ovsienkoExampleSeq j = 1 := fun j ↦ by
    simp [ovsienkoExampleSeq_def]
  have hi0 : ovsienkoExampleSeq 0 = 1 := hinit 0
  have hi1 : ovsienkoExampleSeq 1 = 1 := hinit 1
  have hi2 : ovsienkoExampleSeq 2 = 1 := hinit 2
  have hi3 : ovsienkoExampleSeq 3 = 1 := hinit 3
  have hi4 : ovsienkoExampleSeq 4 = 1 := hinit 4
  have hi5 : ovsienkoExampleSeq 5 = inl 2 + inr 2 := by
    have hr0 := hdual 0
    simp only [zero_add, hi0, hi1, hi2, hi3, hi4, one_mul, mul_one] at hr0
    rw [hr0]; ext <;> rfl
  rw [ovsienkoHankelDet_def]
  exact hankelDetSeq_eq_of_isSomos5 (by ext <;> rfl) (by ext <;> rfl) hdual
    (fun _ ↦ DualNumber.mem_nonZeroDivisors_iff.mpr
      (by rw [congrFun hfst]; exact ne_of_gt (baseSomos5Seq_pos _)))
    hi1 hi2 hi3 hi4 hi5 hn

/-- Rescaling `ovsienkoExampleSeq` by `A_- = A_+ = 1` and `B = 1 + ε` preserves
`IsDualSomos5Ovsienko1 2` and satisfies `(X'_n).fst = baseSomos5Seq n` and
`(X'_n).snd = (X_n).snd + n * baseSomos5Seq n` for all `n : ℤ`. -/
theorem ovsienkoRescaledSeq_somos5 :
    IsDualSomos5Ovsienko1 2 ovsienkoRescaledSeq ∧
      ∀ n : ℤ,
        (ovsienkoRescaledSeq n).fst = baseSomos5Seq n ∧
          (ovsienkoRescaledSeq n).snd = (ovsienkoExampleSeq n).snd + n * baseSomos5Seq n := by
  obtain ⟨hdual, hfst, _, _, _⟩ := ovsienkoExampleSeq_invariantJ
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [isDualSomos5Ovsienko1_def, isDualSomos5_def, ovsienkoRescaledSeq_def]
    exact isSomos5_scaleParityShift 1 1 (DualNumber.expEps ℤ (Multiplicative.ofAdd (1 : ℤ))) hdual
  · rw [ovsienkoRescaledSeq_def, scaleParityShift_def, ite_self, Units.val_one, one_mul,
      unitExpEps_zpow 1 n]
    have hxn : (ovsienkoExampleSeq n).fst = baseSomos5Seq n := congrFun hfst n
    refine ⟨?_, ?_⟩
    · simp [hxn]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, Int.cast_id, mul_one, hxn]
      ring

/-- Verification of the rescaled odd component sequence `0, 1, 2, 3, 4, 12, 24, 49, 130` for
`n = 0..8`. -/
theorem ovsienkoRescaledSeq_values :
    ![(ovsienkoRescaledSeq 0).snd, (ovsienkoRescaledSeq 1).snd, (ovsienkoRescaledSeq 2).snd,
      (ovsienkoRescaledSeq 3).snd, (ovsienkoRescaledSeq 4).snd, (ovsienkoRescaledSeq 5).snd,
      (ovsienkoRescaledSeq 6).snd, (ovsienkoRescaledSeq 7).snd, (ovsienkoRescaledSeq 8).snd] =
      ![0, 1, 2, 3, 4, 12, 24, 49, 130] := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩ := baseSomos5Seq_small_values
  obtain ⟨_, hd2, _, hd3, _, hd4, _, hd5⟩ := ovsienkoHankelDet_values
  have hinit : ∀ j : Fin 5, ovsienkoExampleSeq j = 1 := fun j ↦ by
    simp [ovsienkoExampleSeq_def]
  have h0 : ovsienkoExampleSeq 0 = 1 := hinit 0
  have h1 : ovsienkoExampleSeq 1 = 1 := hinit 1
  have h2 : ovsienkoExampleSeq 2 = 1 := hinit 2
  have h3 : ovsienkoExampleSeq 3 = 1 := hinit 3
  have h4 : ovsienkoExampleSeq 4 = 1 := hinit 4
  have hi0 : (ovsienkoExampleSeq 0).snd = 0 := by rw [h0]; rfl
  have hi1 : (ovsienkoExampleSeq 1).snd = 0 := by rw [h1]; rfl
  have hi2 : (ovsienkoExampleSeq 2).snd = 0 := by rw [h2]; rfl
  have hi3 : (ovsienkoExampleSeq 3).snd = 0 := by rw [h3]; rfl
  have hi4 : (ovsienkoExampleSeq 4).snd = 0 := by rw [h4]; rfl
  have hi5 : (ovsienkoExampleSeq 5).snd = 2 := by
    have h := ovsienkoHankelDet_eq_ovsienkoExampleSeq (n := 2) (by omega)
    rw [show (2 : ℤ) + 3 = 5 by ring, hd2] at h; rw [← h]; rfl
  have hi6 : (ovsienkoExampleSeq 6).snd = 6 := by
    have h := ovsienkoHankelDet_eq_ovsienkoExampleSeq (n := 3) (by omega)
    rw [show (3 : ℤ) + 3 = 6 by ring, hd3] at h; rw [← h]; rfl
  have hi7 : (ovsienkoExampleSeq 7).snd = 14 := by
    have h := ovsienkoHankelDet_eq_ovsienkoExampleSeq (n := 4) (by omega)
    rw [show (4 : ℤ) + 3 = 7 by ring, hd4] at h; rw [← h]; rfl
  have hi8 : (ovsienkoExampleSeq 8).snd = 42 := by
    have h := ovsienkoHankelDet_eq_ovsienkoExampleSeq (n := 5) (by omega)
    rw [show (5 : ℤ) + 3 = 8 by ring, hd5] at h; rw [← h]; rfl
  have hs := ovsienkoRescaledSeq_somos5.2
  ext i
  fin_cases i <;>
    simp [(hs _).2, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8,
      hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]

end OvsienkoExample

end Papers.arxiv_2409_00406

end
