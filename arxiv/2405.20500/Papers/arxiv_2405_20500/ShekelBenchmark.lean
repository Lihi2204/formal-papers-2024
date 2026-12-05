module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyan Zhai, Qianli Hu, and Jiangning Chen,
"Hybrid Reinforcement Learning Framework for Mixed-Variable Problems", arXiv:2405.20500 (v1),
https://arxiv.org/abs/2405.20500. Original paper copyright (c) 2024 Haoyan Zhai, Qianli Hu, and
Jiangning Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Shekel Mixed-Variable Benchmark Function (`arXiv:2405.20500`)

Lean 4 formalization under standard Lean axioms of the four-dimensional Shekel synthetic
benchmark and its mixed-variable global optimization landscape from Section 4.2.1, Item 1
(*Shekel Function*, $f_1$) of Haoyan Zhai, Qianli Hu, and Jiangning Chen, *Hybrid Reinforcement
Learning Framework for Mixed-Variable Problems* (`arXiv:2405.20500v1`,
<https://arxiv.org/abs/2405.20500>).

We formalize both the literal 4-term formula printed in Section 4.2.1, Item 1 (`shekelFour`)
and the standard 10-term Shekel function (`shekelTen`, curried in mixed-variable form as
`shekelTenMixed`) built from the 10-entry parameter vector `shekelC` and `4 × 10` location matrix
`shekelA`, together with the mixed discrete-continuous search domain
`shekelSearchRegion = {0, …, 10} × {0, …, 10} × [0, 10] × [0, 10]`. Every reciprocal denominator
`shekelDenom i x` is guarded globally on `ℝ⁴` by `0 < shekelC i ≤ shekelDenom i x`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_20500.Optimization`:

- **Parameters and denominator guards**:
  - `shekelC`, `shekelC_def`, `shekelC_pos`, `shekelC_nonneg`.
  - `shekelA`, `shekelA_def`, `shekelA_two_eq_zero`, `shekelA_three_eq_one`.
  - `shekelDenom`, `shekelDenom_def`, `shekelC_le_shekelDenom`, `shekelDenom_pos`,
    `shekelDenom_ne_zero`, `continuous_shekelDenom`.
- **Printed 4-term and repaired 10-term Shekel objectives and search region**:
  - `shekelFour`, `shekelFour_def`, `shekelFour_pos`, `continuous_shekelFour`.
  - `shekelTen`, `shekelTen_def`, `shekelTen_pos`, `shekelFour_lt_shekelTen`,
    `continuous_shekelTen`.
  - `shekelTenMixed`, `shekelTenMixed_def`, `shekelTenMixed_apply`, `continuous_shekelTenMixed`.
  - `shekelSearchRegion`, `shekelSearchRegion_def`, `mem_shekelSearchRegion_iff`,
    `const_four_mem_shekelSearchRegion`.
- **Outer summation limit analysis (`4` vs `10`)**:
  - `shekelFour_const_four`, `shekelTen_const_four`, `abs_shekelTen_const_four_sub_reported_lt`.
  - `shekelFour_lt_of_all`, `abs_shekelFour_sub_reported_gt`.
- **Discrete lattice maximizer, off-center perturbations, and repaired global optimum**:
  - `shekelTen_lt_six_of_discrete_ne`, `shekelTenMixed_lt_six_of_ne`,
    `shekelTen_lt_const_four_of_int_ne`, `isMaxOn_shekelTen_int_const_four`.
  - `shekelTen_const_four_lt_perturbed`, `not_isMaxOn_shekelTen_shekelSearchRegion_const_four`,
    `shekelFour_const_four_lt_perturbed`, `not_isMaxOn_shekelFour_shekelSearchRegion_const_four`.
  - `isCompact_shekelSearchRegion`, `exists_isMaxOn_shekelTen_shekelSearchRegion`,
    `eq_four_of_isMaxOn_shekelTen_shekelSearchRegion`, `shekelTen_lt_of_mem_shekelSearchRegion`.

## Source correspondence

Anchored to `arXiv:2405.20500v1`, Section 4.2.1, Item 1 (*Shekel Function*, $f_1$; see
`README.md#formalization-notes` for details on the outer summation limit and continuous
perturbation):

- Parameter vector `C` and matrix `A`: `shekelC`, `shekelA`, `shekelDenom`.
- Printed 4-term formula and 10-term Shekel objective: `shekelFour`, `shekelTen`,
  `shekelTenMixed`.
- Mixed-variable search region `{0, …, 10} × {0, …, 10} × [0, 10] × [0, 10]` and global optimum
  analysis: `shekelSearchRegion`, `shekelTen_const_four`,
  `abs_shekelTen_const_four_sub_reported_lt`, `shekelTen_lt_const_four_of_int_ne`,
  `exists_isMaxOn_shekelTen_shekelSearchRegion`,
  `eq_four_of_isMaxOn_shekelTen_shekelSearchRegion`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_20500.Optimization

/-! ### 1. Shekel Parameters, Positivity Guards, and Objectives -/

/-- The 10-component positive offset vector
`C = (1/10) · (1, 2, 2, 4, 4, 6, 3, 7, 5, 5)` of the four-dimensional Shekel benchmark. -/
def shekelC : Fin 10 → ℝ :=
  ![1 / 10, 2 / 10, 2 / 10, 4 / 10, 4 / 10, 6 / 10, 3 / 10, 7 / 10, 5 / 10, 5 / 10]

/-- Definitional unfolding of `shekelC`. -/
theorem shekelC_def :
    shekelC =
      ![1 / 10, 2 / 10, 2 / 10, 4 / 10, 4 / 10, 6 / 10, 3 / 10, 7 / 10, 5 / 10, 5 / 10] := by
  rfl

/-- Every offset entry `shekelC i` is strictly positive. -/
theorem shekelC_pos (i : Fin 10) : 0 < shekelC i := by
  fin_cases i <;> norm_num [shekelC]

/-- Every offset entry `shekelC i` is nonnegative. -/
theorem shekelC_nonneg (i : Fin 10) : 0 ≤ shekelC i :=
  (shekelC_pos i).le

/-- The `4 × 10` location matrix `A = (a_{ji})` of the four-dimensional Shekel benchmark, with
even rows `(4, 1, 8, 6, 3, 2, 5, 8, 6, 7)` and odd rows `(4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5)`. -/
def shekelA : Fin 4 → Fin 10 → ℝ :=
  ![![4, 1, 8, 6, 3, 2, 5, 8, 6, 7],
    ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5],
    ![4, 1, 8, 6, 3, 2, 5, 8, 6, 7],
    ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5]]

/-- Definitional unfolding of `shekelA`. -/
theorem shekelA_def :
    shekelA =
      ![![4, 1, 8, 6, 3, 2, 5, 8, 6, 7],
        ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5],
        ![4, 1, 8, 6, 3, 2, 5, 8, 6, 7],
        ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5]] := by
  rfl

@[simp, grind =]
theorem shekelA_zero : shekelA 0 = ![4, 1, 8, 6, 3, 2, 5, 8, 6, 7] := by rfl

@[simp, grind =]
theorem shekelA_one : shekelA 1 = ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5] := by rfl

@[simp, grind =]
theorem shekelA_two : shekelA 2 = ![4, 1, 8, 6, 3, 2, 5, 8, 6, 7] := by rfl

@[simp, grind =]
theorem shekelA_three : shekelA 3 = ![4, 1, 8, 6, 7, 9, 3, 1, 2, 18 / 5] := by rfl

/-- Row `2` of `shekelA` coincides entrywise with row `0`. -/
theorem shekelA_two_eq_zero (i : Fin 10) : shekelA 2 i = shekelA 0 i := by rfl

/-- Row `3` of `shekelA` coincides entrywise with row `1`. -/
theorem shekelA_three_eq_one (i : Fin 10) : shekelA 3 i = shekelA 1 i := by rfl

/-- The `i`-th Shekel denominator `c_i + ∑_{j=0}^3 (x_j - a_{ji})^2` at `x : Fin 4 → ℝ`. -/
def shekelDenom (i : Fin 10) (x : Fin 4 → ℝ) : ℝ :=
  shekelC i + ∑ j : Fin 4, (x j - shekelA j i) ^ 2

/-- Definitional unfolding of `shekelDenom`. -/
theorem shekelDenom_def (i : Fin 10) (x : Fin 4 → ℝ) :
    shekelDenom i x = shekelC i + ∑ j : Fin 4, (x j - shekelA j i) ^ 2 := by
  rfl

/-- Every Shekel denominator is bounded below by its offset weight `shekelC i`. -/
theorem shekelC_le_shekelDenom (i : Fin 10) (x : Fin 4 → ℝ) :
    shekelC i ≤ shekelDenom i x := by
  rw [shekelDenom_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (x j - shekelA j i)]

/-- Every Shekel denominator is strictly positive at every point of `ℝ⁴`, ensuring that no term
in `shekelFour` or `shekelTen` ever triggers division or inversion at zero. -/
theorem shekelDenom_pos (i : Fin 10) (x : Fin 4 → ℝ) : 0 < shekelDenom i x :=
  (shekelC_pos i).trans_le (shekelC_le_shekelDenom i x)

/-- Every Shekel denominator is nonzero at every point of `ℝ⁴`. -/
theorem shekelDenom_ne_zero (i : Fin 10) (x : Fin 4 → ℝ) : shekelDenom i x ≠ 0 :=
  (shekelDenom_pos i x).ne'

/-- Each Shekel denominator `shekelDenom i` is continuous on `Fin 4 → ℝ`. -/
theorem continuous_shekelDenom (i : Fin 10) : Continuous (shekelDenom i) := by
  have hterm (j : Fin 4) : Continuous fun x : Fin 4 → ℝ ↦ (x j - shekelA j i) ^ 2 :=
    ((continuous_apply j).sub continuous_const).pow 2
  have heq : shekelDenom i = fun x ↦
      shekelC i + ((x 0 - shekelA 0 i) ^ 2 + (x 1 - shekelA 1 i) ^ 2 +
        (x 2 - shekelA 2 i) ^ 2 + (x 3 - shekelA 3 i) ^ 2) := by
    ext x
    rw [shekelDenom_def, Fin.sum_univ_four]
  rw [heq]
  exact continuous_const.add ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3))

/-- Swapping the first pair `(x 0, x 1)` with the second pair `(x 2, x 3)` preserves every
Shekel denominator. -/
theorem shekelDenom_swap (i : Fin 10) (x : Fin 4 → ℝ) :
    shekelDenom i ![x 2, x 3, x 0, x 1] = shekelDenom i x := by
  rw [shekelDenom_def, shekelDenom_def, Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [shekelA_two_eq_zero, shekelA_three_eq_one]
  ring

/-- The literal 4-term sum `∑_{i=0}^3 (c_i + ∑_{j=0}^3 (x_j - a_{ji})^2)⁻¹` printed in
Section 4.2.1, Item 1 (Shekel function $f_1$). -/
def shekelFour (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (shekelDenom (Fin.castLE (by decide) i) x)⁻¹

/-- Definitional unfolding of `shekelFour`. -/
theorem shekelFour_def (x : Fin 4 → ℝ) :
    shekelFour x = ∑ i : Fin 4, (shekelDenom (Fin.castLE (by decide) i) x)⁻¹ := by
  rfl

/-- The 10-term four-dimensional Shekel benchmark function
`∑_{i=0}^9 (c_i + ∑_{j=0}^3 (x_j - a_{ji})^2)⁻¹`. -/
def shekelTen (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 10, (shekelDenom i x)⁻¹

/-- Definitional unfolding of `shekelTen`. -/
theorem shekelTen_def (x : Fin 4 → ℝ) :
    shekelTen x = ∑ i : Fin 10, (shekelDenom i x)⁻¹ := by
  rfl

/-- Curried mixed-variable form `(a, z) ↦ shekelTen ![a.1, a.2, z 0, z 1]` separating the two
integer decision variables `a : ℤ × ℤ` from the two continuous variables `z : Fin 2 → ℝ`. -/
def shekelTenMixed (a : ℤ × ℤ) (z : Fin 2 → ℝ) : ℝ :=
  shekelTen ![a.1, a.2, z 0, z 1]

/-- Definitional unfolding of `shekelTenMixed`. -/
theorem shekelTenMixed_def (a : ℤ × ℤ) (z : Fin 2 → ℝ) :
    shekelTenMixed a z = shekelTen ![a.1, a.2, z 0, z 1] := by
  rfl

@[simp, grind =]
theorem shekelTenMixed_apply (k₀ k₁ : ℤ) (z : Fin 2 → ℝ) :
    shekelTenMixed (k₀, k₁) z = shekelTen ![k₀, k₁, z 0, z 1] := by
  rfl

/-- The mixed discrete-continuous search domain
`{0, 1, …, 10} × {0, 1, …, 10} × [0, 10] × [0, 10] ⊆ ℝ⁴`. -/
def shekelSearchRegion : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | (∃ k₀ : ℤ, k₀ ∈ Set.Icc 0 10 ∧ x 0 = k₀) ∧
    (∃ k₁ : ℤ, k₁ ∈ Set.Icc 0 10 ∧ x 1 = k₁) ∧
    x 2 ∈ Set.Icc 0 10 ∧ x 3 ∈ Set.Icc 0 10}

/-- Definitional unfolding of `shekelSearchRegion`. -/
theorem shekelSearchRegion_def :
    shekelSearchRegion =
      {x : Fin 4 → ℝ | (∃ k₀ : ℤ, k₀ ∈ Set.Icc 0 10 ∧ x 0 = k₀) ∧
        (∃ k₁ : ℤ, k₁ ∈ Set.Icc 0 10 ∧ x 1 = k₁) ∧
        x 2 ∈ Set.Icc 0 10 ∧ x 3 ∈ Set.Icc 0 10} := by
  rfl

@[simp, grind =]
theorem mem_shekelSearchRegion_iff {x : Fin 4 → ℝ} :
    x ∈ shekelSearchRegion ↔
      (∃ k₀ : ℤ, k₀ ∈ Set.Icc 0 10 ∧ x 0 = k₀) ∧
      (∃ k₁ : ℤ, k₁ ∈ Set.Icc 0 10 ∧ x 1 = k₁) ∧
      x 2 ∈ Set.Icc 0 10 ∧ x 3 ∈ Set.Icc 0 10 := by
  rfl

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  ring

private lemma sum_fin_nine (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + 0)))))))) = _
  ring

/-- Exact decomposition of `shekelTen` into `shekelFour` plus the six remaining positive modal
terms `i = 4, …, 9`. -/
theorem shekelTen_eq_shekelFour_add (x : Fin 4 → ℝ) :
    shekelTen x = shekelFour x +
      ((shekelDenom 4 x)⁻¹ + (shekelDenom 5 x)⁻¹ + (shekelDenom 6 x)⁻¹ +
        (shekelDenom 7 x)⁻¹ + (shekelDenom 8 x)⁻¹ + (shekelDenom 9 x)⁻¹) := by
  rw [shekelTen_def, sum_fin_ten, shekelFour_def, Fin.sum_univ_four]
  have h0 : (Fin.castLE (by decide) (0 : Fin 4) : Fin 10) = 0 := rfl
  have h1 : (Fin.castLE (by decide) (1 : Fin 4) : Fin 10) = 1 := rfl
  have h2 : (Fin.castLE (by decide) (2 : Fin 4) : Fin 10) = 2 := rfl
  have h3 : (Fin.castLE (by decide) (3 : Fin 4) : Fin 10) = 3 := rfl
  rw [h0, h1, h2, h3]
  ring

/-- `shekelFour` is strictly positive everywhere on `ℝ⁴`. -/
theorem shekelFour_pos (x : Fin 4 → ℝ) : 0 < shekelFour x := by
  rw [shekelFour_def]
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (shekelDenom_pos _ x)) Finset.univ_nonempty

/-- `shekelTen` is strictly positive everywhere on `ℝ⁴`. -/
theorem shekelTen_pos (x : Fin 4 → ℝ) : 0 < shekelTen x := by
  rw [shekelTen_def]
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (shekelDenom_pos i x)) Finset.univ_nonempty

/-- `shekelTen` strictly dominates `shekelFour` at every point `x : Fin 4 → ℝ`. -/
theorem shekelFour_lt_shekelTen (x : Fin 4 → ℝ) : shekelFour x < shekelTen x := by
  rw [shekelTen_eq_shekelFour_add]
  have h4 : 0 < (shekelDenom 4 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 4 x)
  have h5 : 0 < (shekelDenom 5 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 5 x)
  have h6 : 0 < (shekelDenom 6 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 6 x)
  have h7 : 0 < (shekelDenom 7 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 7 x)
  have h8 : 0 < (shekelDenom 8 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 8 x)
  have h9 : 0 < (shekelDenom 9 x)⁻¹ := inv_pos.mpr (shekelDenom_pos 9 x)
  linarith

/-- `shekelFour` is continuous on `Fin 4 → ℝ`. -/
theorem continuous_shekelFour : Continuous shekelFour := by
  have hterm (i : Fin 10) : Continuous fun x ↦ (shekelDenom i x)⁻¹ :=
    (continuous_shekelDenom i).inv₀ (shekelDenom_ne_zero i)
  have heq : shekelFour = fun x ↦
      (shekelDenom 0 x)⁻¹ + (shekelDenom 1 x)⁻¹ +
        (shekelDenom 2 x)⁻¹ + (shekelDenom 3 x)⁻¹ := by
    ext x
    rw [shekelFour_def, Fin.sum_univ_four]
    rfl
  rw [heq]
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

/-- `shekelTen` is continuous on `Fin 4 → ℝ`. -/
theorem continuous_shekelTen : Continuous shekelTen := by
  have hterm (i : Fin 10) : Continuous fun x ↦ (shekelDenom i x)⁻¹ :=
    (continuous_shekelDenom i).inv₀ (shekelDenom_ne_zero i)
  have heq : shekelTen = fun x ↦
      (shekelDenom 0 x)⁻¹ + (shekelDenom 1 x)⁻¹ + (shekelDenom 2 x)⁻¹ +
        (shekelDenom 3 x)⁻¹ + (shekelDenom 4 x)⁻¹ + (shekelDenom 5 x)⁻¹ +
        (shekelDenom 6 x)⁻¹ + (shekelDenom 7 x)⁻¹ + (shekelDenom 8 x)⁻¹ +
        (shekelDenom 9 x)⁻¹ := by
    ext x
    exact (shekelTen_def x).trans (sum_fin_ten _)
  rw [heq]
  exact (((((((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add
    (hterm 4)).add (hterm 5)).add (hterm 6)).add (hterm 7)).add (hterm 8)).add (hterm 9)

/-- For every fixed integer pair `a : ℤ × ℤ`, `shekelTenMixed a` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_shekelTenMixed (a : ℤ × ℤ) : Continuous (shekelTenMixed a) := by
  unfold shekelTenMixed
  refine continuous_shekelTen.comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1

/-- Swapping `(x 0, x 1)` with `(x 2, x 3)` leaves `shekelTen` invariant. -/
theorem shekelTen_swap (x : Fin 4 → ℝ) : shekelTen ![x 2, x 3, x 0, x 1] = shekelTen x := by
  simp only [shekelTen_def, shekelDenom_swap]

/-- The benchmark point `(4, 4, 4, 4)` belongs to `shekelSearchRegion`. -/
theorem const_four_mem_shekelSearchRegion : (fun _ : Fin 4 ↦ (4 : ℝ)) ∈ shekelSearchRegion := by
  rw [mem_shekelSearchRegion_iff]
  refine ⟨⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    ⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-- The mixed-variable search region `shekelSearchRegion` is nonempty. -/
theorem shekelSearchRegion_nonempty : shekelSearchRegion.Nonempty :=
  ⟨fun _ ↦ 4, const_four_mem_shekelSearchRegion⟩

/-! ### 2. Outer Summation Limit Analysis (`4` vs `10`) -/

private lemma shekelFour_eval (x : Fin 4 → ℝ) :
    shekelFour x =
      (1 / 10 + ((x 0 - 4) ^ 2 + (x 1 - 4) ^ 2 + (x 2 - 4) ^ 2 + (x 3 - 4) ^ 2))⁻¹ +
      (2 / 10 + ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 - 1) ^ 2 + (x 3 - 1) ^ 2))⁻¹ +
      (2 / 10 + ((x 0 - 8) ^ 2 + (x 1 - 8) ^ 2 + (x 2 - 8) ^ 2 + (x 3 - 8) ^ 2))⁻¹ +
      (4 / 10 + ((x 0 - 6) ^ 2 + (x 1 - 6) ^ 2 + (x 2 - 6) ^ 2 + (x 3 - 6) ^ 2))⁻¹ := by
  rw [shekelFour_def, Fin.sum_univ_four]
  have h0 : (Fin.castLE (by decide) (0 : Fin 4) : Fin 10) = 0 := rfl
  have h1 : (Fin.castLE (by decide) (1 : Fin 4) : Fin 10) = 1 := rfl
  have h2 : (Fin.castLE (by decide) (2 : Fin 4) : Fin 10) = 2 := rfl
  have h3 : (Fin.castLE (by decide) (3 : Fin 4) : Fin 10) = 3 := rfl
  rw [h0, h1, h2, h3]
  simp only [shekelDenom_def, Fin.sum_univ_four]
  rfl

private lemma shekelTen_eval (x : Fin 4 → ℝ) :
    shekelTen x =
      (1 / 10 + ((x 0 - 4) ^ 2 + (x 1 - 4) ^ 2 + (x 2 - 4) ^ 2 + (x 3 - 4) ^ 2))⁻¹ +
      (2 / 10 + ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 + (x 2 - 1) ^ 2 + (x 3 - 1) ^ 2))⁻¹ +
      (2 / 10 + ((x 0 - 8) ^ 2 + (x 1 - 8) ^ 2 + (x 2 - 8) ^ 2 + (x 3 - 8) ^ 2))⁻¹ +
      (4 / 10 + ((x 0 - 6) ^ 2 + (x 1 - 6) ^ 2 + (x 2 - 6) ^ 2 + (x 3 - 6) ^ 2))⁻¹ +
      (4 / 10 + ((x 0 - 3) ^ 2 + (x 1 - 7) ^ 2 + (x 2 - 3) ^ 2 + (x 3 - 7) ^ 2))⁻¹ +
      (6 / 10 + ((x 0 - 2) ^ 2 + (x 1 - 9) ^ 2 + (x 2 - 2) ^ 2 + (x 3 - 9) ^ 2))⁻¹ +
      (3 / 10 + ((x 0 - 5) ^ 2 + (x 1 - 3) ^ 2 + (x 2 - 5) ^ 2 + (x 3 - 3) ^ 2))⁻¹ +
      (7 / 10 + ((x 0 - 8) ^ 2 + (x 1 - 1) ^ 2 + (x 2 - 8) ^ 2 + (x 3 - 1) ^ 2))⁻¹ +
      (5 / 10 + ((x 0 - 6) ^ 2 + (x 1 - 2) ^ 2 + (x 2 - 6) ^ 2 + (x 3 - 2) ^ 2))⁻¹ +
      (5 / 10 + ((x 0 - 7) ^ 2 + (x 1 - 18 / 5) ^ 2 + (x 2 - 7) ^ 2 + (x 3 - 18 / 5) ^ 2))⁻¹ := by
  rw [shekelTen_def, sum_fin_ten]
  simp only [shekelDenom_def, Fin.sum_univ_four]
  rfl

/-- Exact rational value of the printed 4-term sum `shekelFour` at `(4, 4, 4, 4)`:
`shekelFour (fun _ ↦ 4) = 48139145 / 4764282 ≈ 10.104176243`. -/
theorem shekelFour_const_four : shekelFour (fun _ ↦ 4) = 48139145 / 4764282 := by
  rw [shekelFour_eval]
  norm_num

/-- Exact rational value of the 10-term Shekel function `shekelTen` at `(4, 4, 4, 4)`:
`shekelTen (fun _ ↦ 4) = 9403920121799828303 / 892527229349198157`. -/
theorem shekelTen_const_four :
    shekelTen (fun _ ↦ 4) = 9403920121799828303 / 892527229349198157 := by
  rw [shekelTen_eval]
  norm_num

/-- The 10-term Shekel value at `(4, 4, 4, 4)` agrees with the decimal `10.536283726219603`
reported in Section 4.2.1 to within `10⁻¹⁵` (actual difference `≈ 5.97 × 10⁻¹⁶`). -/
theorem abs_shekelTen_const_four_sub_reported_lt :
    |shekelTen (fun _ ↦ 4) - 10536283726219603 / 1000000000000000| < 1 / 10 ^ 15 := by
  rw [shekelTen_const_four]
  norm_num

private lemma two_mul_sub_sq_le_sum_sq (x : Fin 4 → ℝ) (a b : ℝ) :
    2 * (a - b) ^ 2 ≤
      (∑ j : Fin 4, (x j - a) ^ 2) + ∑ j : Fin 4, (x j - b) ^ 2 := by
  have hpt (j : Fin 4) : (a - b) ^ 2 / 2 ≤ (x j - a) ^ 2 + (x j - b) ^ 2 := by
    have hsq : 0 ≤ (2 * x j - a - b) ^ 2 := sq_nonneg _
    nlinarith
  have h0 := hpt 0
  have h1 := hpt 1
  have h2 := hpt 2
  have h3 := hpt 3
  simp only [Fin.sum_univ_four]
  linarith

private lemma coord_bounds_of_dist_four_le_quarter {x : Fin 4 → ℝ}
    (hd : ∑ j : Fin 4, (x j - 4) ^ 2 ≤ 1 / 4) (j : Fin 4) :
    7 / 2 ≤ x j ∧ x j ≤ 9 / 2 := by
  have hj : (x j - 4) ^ 2 ≤ 1 / 4 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - 4)) (Finset.mem_univ j)).trans hd
  constructor <;> nlinarith

/-- Global upper-bound counterexample for the printed 4-term Shekel formula:
for every `x ∈ ℝ⁴` (without even restricting to `shekelSearchRegion`), `shekelFour x < 102 / 10`,
so `shekelFour` cannot approach the reported value `10.536283726219603`. -/
theorem shekelFour_lt_of_all (x : Fin 4 → ℝ) : shekelFour x < 102 / 10 := by
  let d0 : ℝ := ∑ j : Fin 4, (x j - 4) ^ 2
  let d1 : ℝ := ∑ j : Fin 4, (x j - 1) ^ 2
  let d2 : ℝ := ∑ j : Fin 4, (x j - 8) ^ 2
  let d3 : ℝ := ∑ j : Fin 4, (x j - 6) ^ 2
  have hd0_nn : 0 ≤ d0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd1_nn : 0 ≤ d1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd2_nn : 0 ≤ d2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd3_nn : 0 ≤ d3 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heval : shekelFour x =
      (1 / 10 + d0)⁻¹ + (2 / 10 + d1)⁻¹ + (2 / 10 + d2)⁻¹ + (4 / 10 + d3)⁻¹ := by
    rw [shekelFour_eval]
    simp only [d0, d1, d2, d3, Fin.sum_univ_four]
  rw [heval]
  by_cases hd0 : d0 ≤ 1 / 4
  · have hb (j : Fin 4) : 7 / 2 ≤ x j ∧ x j ≤ 9 / 2 :=
      coord_bounds_of_dist_four_le_quarter hd0 j
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    have hd1 : 25 ≤ d1 := by simp only [d1, Fin.sum_univ_four]; nlinarith
    have hd2 : 49 ≤ d2 := by simp only [d2, Fin.sum_univ_four]; nlinarith
    have hd3 : 9 ≤ d3 := by simp only [d3, Fin.sum_univ_four]; nlinarith
    have t0 : (1 / 10 + d0)⁻¹ ≤ (1 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have t1 : (2 / 10 + d1)⁻¹ ≤ (2 / 10 + 25 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have t2 : (2 / 10 + d2)⁻¹ ≤ (2 / 10 + 49 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have t3 : (4 / 10 + d3)⁻¹ ≤ (4 / 10 + 9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith [show (1 / 10 : ℝ)⁻¹ + (2 / 10 + 25)⁻¹ + (2 / 10 + 49)⁻¹ + (4 / 10 + 9)⁻¹ < 102 / 10
      by norm_num]
  · push Not at hd0
    have t0 : (1 / 10 + d0)⁻¹ < (1 / 10 + 1 / 4 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    by_cases hd1 : d1 ≤ 1
    · have h12 : 98 ≤ d1 + d2 := by linarith [two_mul_sub_sq_le_sum_sq x 1 8]
      have h13 : 50 ≤ d1 + d3 := by linarith [two_mul_sub_sq_le_sum_sq x 1 6]
      have t1 : (2 / 10 + d1)⁻¹ ≤ (2 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      have t2 : (2 / 10 + d2)⁻¹ ≤ (2 / 10 + 97 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      have t3 : (4 / 10 + d3)⁻¹ ≤ (4 / 10 + 49 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith [show (1 / 10 + 1 / 4 : ℝ)⁻¹ + (2 / 10)⁻¹ + (2 / 10 + 97)⁻¹ + (4 / 10 + 49)⁻¹ <
        102 / 10 by norm_num]
    · push Not at hd1
      have t1 : (2 / 10 + d1)⁻¹ < (2 / 10 + 1 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) (by linarith)
      by_cases hd2 : d2 ≤ 1
      · have h23 : 8 ≤ d2 + d3 := by linarith [two_mul_sub_sq_le_sum_sq x 8 6]
        have t2 : (2 / 10 + d2)⁻¹ ≤ (2 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        have t3 : (4 / 10 + d3)⁻¹ ≤ (4 / 10 + 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith [show (1 / 10 + 1 / 4 : ℝ)⁻¹ + (2 / 10 + 1)⁻¹ + (2 / 10)⁻¹ + (4 / 10 + 7)⁻¹ <
          102 / 10 by norm_num]
      · push Not at hd2
        have t2 : (2 / 10 + d2)⁻¹ < (2 / 10 + 1 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) (by linarith)
        have t3 : (4 / 10 + d3)⁻¹ ≤ (4 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith [show (1 / 10 + 1 / 4 : ℝ)⁻¹ + (2 / 10 + 1)⁻¹ + (2 / 10 + 1)⁻¹ + (4 / 10)⁻¹ <
          102 / 10 by norm_num]

/-- At every point `x ∈ ℝ⁴`, the printed 4-term sum `shekelFour x` misses the reported global
maximum `10.536283726219603` by strictly more than `33 / 100`. -/
theorem abs_shekelFour_sub_reported_gt (x : Fin 4 → ℝ) :
    33 / 100 < |shekelFour x - 10536283726219603 / 1000000000000000| := by
  have hlt := shekelFour_lt_of_all x
  have hsub : shekelFour x - 10536283726219603 / 1000000000000000 < -(33 / 100) := by linarith
  exact (by linarith : 33 / 100 < -(shekelFour x - 10536283726219603 / 1000000000000000)).trans_le
    (neg_le_abs _)

/-! ### 3. Discrete Lattice Optimality and Off-Diagonal Suboptimality -/

private def shekelOneDimBound (t : ℝ) : ℝ :=
  ∑ i : Fin 10, (shekelC i + (t - shekelA 0 i) ^ 2)⁻¹

private def shekelTwoDimBound (t₀ t₁ : ℝ) : ℝ :=
  ∑ i : Fin 10, (shekelC i + (t₀ - shekelA 0 i) ^ 2 + (t₁ - shekelA 1 i) ^ 2)⁻¹

private lemma shekelOneDimBound_eval (t : ℝ) :
    shekelOneDimBound t =
      (1 / 10 + (t - 4) ^ 2)⁻¹ + (2 / 10 + (t - 1) ^ 2)⁻¹ +
      (2 / 10 + (t - 8) ^ 2)⁻¹ + (4 / 10 + (t - 6) ^ 2)⁻¹ +
      (4 / 10 + (t - 3) ^ 2)⁻¹ + (6 / 10 + (t - 2) ^ 2)⁻¹ +
      (3 / 10 + (t - 5) ^ 2)⁻¹ + (7 / 10 + (t - 8) ^ 2)⁻¹ +
      (5 / 10 + (t - 6) ^ 2)⁻¹ + (5 / 10 + (t - 7) ^ 2)⁻¹ := by
  rw [shekelOneDimBound, sum_fin_ten]
  simp only [shekelC, shekelA_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma shekelTwoDimBound_eval (t₀ t₁ : ℝ) :
    shekelTwoDimBound t₀ t₁ =
      (1 / 10 + (t₀ - 4) ^ 2 + (t₁ - 4) ^ 2)⁻¹ +
      (2 / 10 + (t₀ - 1) ^ 2 + (t₁ - 1) ^ 2)⁻¹ +
      (2 / 10 + (t₀ - 8) ^ 2 + (t₁ - 8) ^ 2)⁻¹ +
      (4 / 10 + (t₀ - 6) ^ 2 + (t₁ - 6) ^ 2)⁻¹ +
      (4 / 10 + (t₀ - 3) ^ 2 + (t₁ - 7) ^ 2)⁻¹ +
      (6 / 10 + (t₀ - 2) ^ 2 + (t₁ - 9) ^ 2)⁻¹ +
      (3 / 10 + (t₀ - 5) ^ 2 + (t₁ - 3) ^ 2)⁻¹ +
      (7 / 10 + (t₀ - 8) ^ 2 + (t₁ - 1) ^ 2)⁻¹ +
      (5 / 10 + (t₀ - 6) ^ 2 + (t₁ - 2) ^ 2)⁻¹ +
      (5 / 10 + (t₀ - 7) ^ 2 + (t₁ - 18 / 5) ^ 2)⁻¹ := by
  rw [shekelTwoDimBound, sum_fin_ten]
  simp only [shekelC, shekelA_zero, shekelA_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

private lemma shekelTen_le_shekelTwoDimBound (t₀ t₁ x₂ x₃ : ℝ) :
    shekelTen ![t₀, t₁, x₂, x₃] ≤ shekelTwoDimBound t₀ t₁ := by
  rw [shekelTen_def, shekelTwoDimBound]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := shekelC_pos i
  have hpos : 0 < shekelC i + (t₀ - shekelA 0 i) ^ 2 + (t₁ - shekelA 1 i) ^ 2 := by positivity
  refine inv_anti₀ hpos ?_
  rw [shekelDenom_def, Fin.sum_univ_four]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [sq_nonneg (x₂ - shekelA 2 i), sq_nonneg (x₃ - shekelA 3 i)]

private lemma shekelTwoDimBound_le_shekelOneDimBound (t₀ t₁ : ℝ) :
    shekelTwoDimBound t₀ t₁ ≤ shekelOneDimBound t₀ := by
  rw [shekelTwoDimBound, shekelOneDimBound]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := shekelC_pos i
  have hpos : 0 < shekelC i + (t₀ - shekelA 0 i) ^ 2 := by positivity
  exact inv_anti₀ hpos (by linarith [sq_nonneg (t₁ - shekelA 1 i)])

private lemma shekelTwoDimBound_le_sub_add_of_sq_ge_one (i₀ : Fin 10) {t₀ t₁ : ℝ}
    (h1 : 1 ≤ (t₁ - shekelA 1 i₀) ^ 2) :
    shekelTwoDimBound t₀ t₁ ≤
      shekelOneDimBound t₀ - (shekelC i₀ + (t₀ - shekelA 0 i₀) ^ 2)⁻¹ +
        (shekelC i₀ + (t₀ - shekelA 0 i₀) ^ 2 + 1)⁻¹ := by
  rw [shekelTwoDimBound, shekelOneDimBound,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (shekelC i + (t₀ - shekelA 0 i) ^ 2)⁻¹)
      (Finset.mem_univ i₀)]
  have hc₀ := shekelC_pos i₀
  have hmain :
      (shekelC i₀ + (t₀ - shekelA 0 i₀) ^ 2 + (t₁ - shekelA 1 i₀) ^ 2)⁻¹ ≤
        (shekelC i₀ + (t₀ - shekelA 0 i₀) ^ 2 + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hrest :
      ∑ i ∈ Finset.univ.erase i₀,
          (shekelC i + (t₀ - shekelA 0 i) ^ 2 + (t₁ - shekelA 1 i) ^ 2)⁻¹ ≤
        ∑ i ∈ Finset.univ.erase i₀, (shekelC i + (t₀ - shekelA 0 i) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc := shekelC_pos i
    exact inv_anti₀ (by positivity) (by linarith [sq_nonneg (t₁ - shekelA 1 i)])
  linarith

private lemma shekelA_zero_bounds (i : Fin 10) : 1 ≤ shekelA 0 i ∧ shekelA 0 i ≤ 8 := by
  fin_cases i <;> norm_num [shekelA]

private lemma shekelOneDimBound_le_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    shekelOneDimBound t ≤ shekelOneDimBound 0 := by
  rw [shekelOneDimBound, shekelOneDimBound]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := shekelC_pos i
  have ha := (shekelA_zero_bounds i).1
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma shekelOneDimBound_le_nine_of_le {t : ℝ} (ht : 9 ≤ t) :
    shekelOneDimBound t ≤ shekelOneDimBound 9 := by
  rw [shekelOneDimBound, shekelOneDimBound]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := shekelC_pos i
  have ha := (shekelA_zero_bounds i).2
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma one_le_sq_sub_of_int_ne {k m : ℤ} (hne : k ≠ m) :
    (1 : ℝ) ≤ ((k : ℝ) - (m : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private lemma shekelTwoDimBound_lt_six_of_int_eq_ne (k₀ m : ℤ) (i₀ : Fin 10)
    (ha : shekelA 1 i₀ = m) {k₁ : ℤ} (hne : k₁ ≠ m)
    (hnum : shekelOneDimBound k₀ - (shekelC i₀ + ((k₀ : ℝ) - shekelA 0 i₀) ^ 2)⁻¹ +
      (shekelC i₀ + ((k₀ : ℝ) - shekelA 0 i₀) ^ 2 + 1)⁻¹ < 6) :
    shekelTwoDimBound k₀ k₁ < 6 := by
  have hsq : 1 ≤ ((k₁ : ℝ) - shekelA 1 i₀) ^ 2 := by
    rw [ha]
    exact one_le_sq_sub_of_int_ne hne
  exact (shekelTwoDimBound_le_sub_add_of_sq_ge_one i₀ hsq).trans_lt hnum

/-- For every integer pair `(k₀, k₁) ≠ (4, 4)` and arbitrary real coordinates `x₂, x₃ ∈ ℝ`,
`shekelTen ![k₀, k₁, x₂, x₃] < 6`. In particular, no off-`(4, 4)` discrete fiber can attain a
value within `4.5` of `shekelTen (fun _ ↦ 4)`. -/
theorem shekelTen_lt_six_of_discrete_ne {k₀ k₁ : ℤ} (hne : (k₀, k₁) ≠ (4, 4)) (x₂ x₃ : ℝ) :
    shekelTen ![k₀, k₁, x₂, x₃] < 6 := by
  refine (shekelTen_le_shekelTwoDimBound k₀ k₁ x₂ x₃).trans_lt ?_
  by_cases hk0_le : k₀ ≤ 0
  · have hcast : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk0_le
    exact (shekelTwoDimBound_le_shekelOneDimBound _ _).trans_lt <|
      (shekelOneDimBound_le_zero_of_nonpos hcast).trans_lt
        (by rw [shekelOneDimBound_eval]; norm_num)
  · by_cases hk0_ge : 9 ≤ k₀
    · have hcast : (9 : ℝ) ≤ k₀ := by exact_mod_cast hk0_ge
      exact (shekelTwoDimBound_le_shekelOneDimBound _ _).trans_lt <|
        (shekelOneDimBound_le_nine_of_le hcast).trans_lt
          (by rw [shekelOneDimBound_eval]; norm_num)
    · have hk0_cases :
          k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 4 ∨ k₀ = 5 ∨ k₀ = 6 ∨ k₀ = 7 ∨ k₀ = 8 := by omega
      rcases hk0_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases hk1 : k₁ = 1
        · subst hk1; rw [shekelTwoDimBound_eval]; norm_num
        · exact shekelTwoDimBound_lt_six_of_int_eq_ne 1 1 1 (by norm_num [shekelA]) hk1
            (by rw [shekelOneDimBound_eval]; norm_num [shekelC, shekelA])
      · exact (shekelTwoDimBound_le_shekelOneDimBound _ _).trans_lt
          (by rw [shekelOneDimBound_eval]; norm_num)
      · exact (shekelTwoDimBound_le_shekelOneDimBound _ _).trans_lt
          (by rw [shekelOneDimBound_eval]; norm_num)
      · have hk1 : k₁ ≠ 4 := fun h4 ↦ hne (Prod.ext rfl h4)
        exact shekelTwoDimBound_lt_six_of_int_eq_ne 4 4 0 (by norm_num [shekelA]) hk1
          (by rw [shekelOneDimBound_eval]; norm_num [shekelC, shekelA])
      · by_cases hk1 : k₁ = 3
        · subst hk1; rw [shekelTwoDimBound_eval]; norm_num
        · exact shekelTwoDimBound_lt_six_of_int_eq_ne 5 3 6 (by norm_num [shekelA]) hk1
            (by rw [shekelOneDimBound_eval]; norm_num [shekelC, shekelA])
      · by_cases hk1 : k₁ = 6
        · subst hk1; rw [shekelTwoDimBound_eval]; norm_num
        · exact shekelTwoDimBound_lt_six_of_int_eq_ne 6 6 3 (by norm_num [shekelA]) hk1
            (by rw [shekelOneDimBound_eval]; norm_num [shekelC, shekelA])
      · exact (shekelTwoDimBound_le_shekelOneDimBound _ _).trans_lt
          (by rw [shekelOneDimBound_eval]; norm_num)
      · by_cases hk1 : k₁ = 8
        · subst hk1; rw [shekelTwoDimBound_eval]; norm_num
        · exact shekelTwoDimBound_lt_six_of_int_eq_ne 8 8 2 (by norm_num [shekelA]) hk1
            (by rw [shekelOneDimBound_eval]; norm_num [shekelC, shekelA])

/-- Curried mixed-variable specialization of `shekelTen_lt_six_of_discrete_ne`: every discrete
action `a ≠ (4, 4)` satisfies `shekelTenMixed a z < 6` for all `z : Fin 2 → ℝ`. -/
theorem shekelTenMixed_lt_six_of_ne {a : ℤ × ℤ} (ha : a ≠ (4, 4)) (z : Fin 2 → ℝ) :
    shekelTenMixed a z < 6 := by
  rcases a with ⟨k₀, k₁⟩
  exact shekelTen_lt_six_of_discrete_ne ha (z 0) (z 1)

/-- Over the four-dimensional integer lattice `ℤ⁴`, `(4, 4, 4, 4)` is the strict unique global
maximizer of `shekelTen`: every `k : Fin 4 → ℤ` with `k ≠ fun _ ↦ 4` satisfies
`shekelTen (fun j ↦ (k j : ℝ)) < shekelTen (fun _ ↦ 4)`. -/
theorem shekelTen_lt_const_four_of_int_ne {k : Fin 4 → ℤ} (hne : k ≠ fun _ ↦ 4) :
    shekelTen (fun j ↦ (k j : ℝ)) < shekelTen (fun _ ↦ 4) := by
  have hgt : 6 < shekelTen (fun _ ↦ 4) := by
    rw [shekelTen_const_four]
    norm_num
  have hvec : (fun j : Fin 4 ↦ (k j : ℝ)) = ![(k 0 : ℝ), k 1, k 2, k 3] := by
    ext j
    fin_cases j <;> rfl
  rw [hvec]
  by_cases h01 : (k 0, k 1) = (4, 4)
  · have h23 : (k 2, k 3) ≠ (4, 4) := by
      intro h23
      apply hne
      ext j
      have hk0 : k 0 = 4 := congrArg Prod.fst h01
      have hk1 : k 1 = 4 := congrArg Prod.snd h01
      have hk2 : k 2 = 4 := congrArg Prod.fst h23
      have hk3 : k 3 = 4 := congrArg Prod.snd h23
      fin_cases j <;> assumption
    rw [← shekelTen_swap]
    exact (shekelTen_lt_six_of_discrete_ne h23 (k 0) (k 1)).trans hgt
  · exact (shekelTen_lt_six_of_discrete_ne h01 (k 2) (k 3)).trans hgt

/-- `(4, 4, 4, 4)` is a global maximizer of `shekelTen` over the embedded integer lattice
`ℤ⁴ ⊆ ℝ⁴`. -/
theorem isMaxOn_shekelTen_int_const_four :
    IsMaxOn shekelTen (Set.range fun (k : Fin 4 → ℤ) (j : Fin 4) ↦ (k j : ℝ)) (fun _ ↦ 4) := by
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = fun _ ↦ 4
  · subst hk
    exact le_rfl
  · exact (shekelTen_lt_const_four_of_int_ne hk).le

/-! ### 4. Off-Center Perturbations and Repaired Global Optimum on `shekelSearchRegion` -/

/-- Continuous off-center perturbation counterexample on `shekelSearchRegion`: the feasible
mixed-variable point `![4, 4, 40007 / 10000, 39995 / 10000]` strictly increases `shekelTen`
above `shekelTen (fun _ ↦ 4)`. -/
theorem shekelTen_const_four_lt_perturbed :
    ![4, 4, 40007 / 10000, 39995 / 10000] ∈ shekelSearchRegion ∧
      shekelTen (fun _ ↦ 4) < shekelTen ![4, 4, 40007 / 10000, 39995 / 10000] := by
  refine ⟨?_, ?_⟩
  · rw [mem_shekelSearchRegion_iff]
    refine ⟨⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      ⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [shekelTen_const_four, shekelTen_eval]
    norm_num

/-- Consequently, `(4, 4, 4, 4)` is not a global maximizer of `shekelTen` on
`shekelSearchRegion`. -/
theorem not_isMaxOn_shekelTen_shekelSearchRegion_const_four :
    ¬ IsMaxOn shekelTen shekelSearchRegion (fun _ ↦ 4) := by
  intro hmax
  obtain ⟨hmem, hlt⟩ := shekelTen_const_four_lt_perturbed
  exact not_le_of_gt hlt (hmax hmem)

/-- Continuous off-center perturbation for the printed 4-term sum `shekelFour`: the feasible
mixed-variable point `![4, 4, 400006 / 100000, 400006 / 100000]` strictly increases `shekelFour`
above `shekelFour (fun _ ↦ 4)`. -/
theorem shekelFour_const_four_lt_perturbed :
    ![4, 4, 400006 / 100000, 400006 / 100000] ∈ shekelSearchRegion ∧
      shekelFour (fun _ ↦ 4) < shekelFour ![4, 4, 400006 / 100000, 400006 / 100000] := by
  refine ⟨?_, ?_⟩
  · rw [mem_shekelSearchRegion_iff]
    refine ⟨⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      ⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [shekelFour_const_four, shekelFour_eval]
    norm_num

/-- Consequently, `(4, 4, 4, 4)` is not a global maximizer of `shekelFour` on
`shekelSearchRegion` either. -/
theorem not_isMaxOn_shekelFour_shekelSearchRegion_const_four :
    ¬ IsMaxOn shekelFour shekelSearchRegion (fun _ ↦ 4) := by
  intro hmax
  obtain ⟨hmem, hlt⟩ := shekelFour_const_four_lt_perturbed
  exact not_le_of_gt hlt (hmax hmem)

/-- The mixed-variable search region `shekelSearchRegion` is a compact subset of `Fin 4 → ℝ`. -/
theorem isCompact_shekelSearchRegion : IsCompact shekelSearchRegion := by
  let S : Fin 4 → Set ℝ :=
    ![(Int.cast : ℤ → ℝ) '' Set.Icc 0 10,
      (Int.cast : ℤ → ℝ) '' Set.Icc 0 10,
      Set.Icc 0 10,
      Set.Icc 0 10]
  have hIntCompact : IsCompact ((Int.cast : ℤ → ℝ) '' Set.Icc 0 10) :=
    ((Set.finite_Icc (0 : ℤ) 10).image _).isCompact
  have hS (j : Fin 4) : IsCompact (S j) := by
    fin_cases j
    · exact hIntCompact
    · exact hIntCompact
    · exact isCompact_Icc
    · exact isCompact_Icc
  have heq : shekelSearchRegion = Set.pi Set.univ S := by
    ext x
    rw [mem_shekelSearchRegion_iff]
    constructor
    · rintro ⟨⟨k₀, hk₀, hx0⟩, ⟨k₁, hk₁, hx1⟩, hx2, hx3⟩ j _
      fin_cases j
      · exact ⟨k₀, hk₀, hx0.symm⟩
      · exact ⟨k₁, hk₁, hx1.symm⟩
      · exact hx2
      · exact hx3
    · intro hx
      rcases hx 0 (Set.mem_univ _) with ⟨k₀, hk₀, hx0⟩
      rcases hx 1 (Set.mem_univ _) with ⟨k₁, hk₁, hx1⟩
      exact ⟨⟨k₀, hk₀, hx0.symm⟩, ⟨k₁, hk₁, hx1.symm⟩,
        hx 2 (Set.mem_univ _), hx 3 (Set.mem_univ _)⟩
  rw [heq]
  exact isCompact_univ_pi hS

/-- By continuity of `shekelTen` and compactness and nonemptiness of `shekelSearchRegion`,
`shekelTen` attains a global maximum on `shekelSearchRegion`. -/
theorem exists_isMaxOn_shekelTen_shekelSearchRegion :
    ∃ xStar ∈ shekelSearchRegion, IsMaxOn shekelTen shekelSearchRegion xStar :=
  isCompact_shekelSearchRegion.exists_isMaxOn shekelSearchRegion_nonempty
    continuous_shekelTen.continuousOn

/-- By continuity of `shekelFour` and compactness and nonemptiness of `shekelSearchRegion`,
`shekelFour` also attains a global maximum on `shekelSearchRegion`. -/
theorem exists_isMaxOn_shekelFour_shekelSearchRegion :
    ∃ xStar ∈ shekelSearchRegion, IsMaxOn shekelFour shekelSearchRegion xStar :=
  isCompact_shekelSearchRegion.exists_isMaxOn shekelSearchRegion_nonempty
    continuous_shekelFour.continuousOn

private def shekelTailEpsBound (ε : ℝ) : ℝ :=
  ∑ i : Fin 9,
    (shekelC i.succ + (4 - shekelA 0 i.succ) ^ 2 + (4 - shekelA 1 i.succ) ^ 2 +
      (|4 - shekelA 2 i.succ| - ε) ^ 2 + (|4 - shekelA 3 i.succ| - ε) ^ 2)⁻¹

private lemma shekelTailEpsBound_eval (ε : ℝ) :
    shekelTailEpsBound ε =
      (2 / 10 + 18 + (3 - ε) ^ 2 + (3 - ε) ^ 2)⁻¹ +
      (2 / 10 + 32 + (4 - ε) ^ 2 + (4 - ε) ^ 2)⁻¹ +
      (4 / 10 + 8 + (2 - ε) ^ 2 + (2 - ε) ^ 2)⁻¹ +
      (4 / 10 + 10 + (1 - ε) ^ 2 + (3 - ε) ^ 2)⁻¹ +
      (6 / 10 + 29 + (2 - ε) ^ 2 + (5 - ε) ^ 2)⁻¹ +
      (3 / 10 + 2 + (1 - ε) ^ 2 + (1 - ε) ^ 2)⁻¹ +
      (7 / 10 + 25 + (4 - ε) ^ 2 + (3 - ε) ^ 2)⁻¹ +
      (5 / 10 + 8 + (2 - ε) ^ 2 + (2 - ε) ^ 2)⁻¹ +
      (5 / 10 + 229 / 25 + (3 - ε) ^ 2 + (2 / 5 - ε) ^ 2)⁻¹ := by
  rw [shekelTailEpsBound, sum_fin_nine]
  norm_num [shekelC, shekelA]

private lemma two_fifths_le_abs_four_sub_shekelA_succ (i : Fin 9) :
    2 / 5 ≤ |4 - shekelA 2 i.succ| ∧ 2 / 5 ≤ |4 - shekelA 3 i.succ| := by
  fin_cases i <;> norm_num [shekelA]

private lemma sq_sub_ge_of_abs_sub_four_le {z a ε : ℝ} (hz : |z - 4| ≤ ε) (ha : ε ≤ |4 - a|) :
    (|4 - a| - ε) ^ 2 ≤ (z - a) ^ 2 := by
  have htri : |4 - a| ≤ |4 - z| + |z - a| := abs_sub_le 4 z a
  rw [abs_sub_comm 4 z] at htri
  have hnonneg : 0 ≤ |4 - a| - ε := sub_nonneg.mpr ha
  have hle : |4 - a| - ε ≤ |z - a| := by linarith
  calc
    (|4 - a| - ε) ^ 2 ≤ |z - a| ^ 2 := pow_le_pow_left₀ hnonneg hle 2
    _ = (z - a) ^ 2 := sq_abs (z - a)

private lemma abs_sub_four_le_of_sum_sq_le {z₂ z₃ ε : ℝ} (hε : 0 ≤ ε)
    (hd : (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ ε ^ 2) :
    |z₂ - 4| ≤ ε ∧ |z₃ - 4| ≤ ε := by
  have h2 : |z₂ - 4| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z₃ - 4)]
  have h3 : |z₃ - 4| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z₂ - 4)]
  exact ⟨by nlinarith [abs_nonneg (z₂ - 4)], by nlinarith [abs_nonneg (z₃ - 4)]⟩

private lemma shekelDenom_zero_four_four (z₂ z₃ : ℝ) :
    shekelDenom 0 ![4, 4, z₂, z₃] = 1 / 10 + ((z₂ - 4) ^ 2 + (z₃ - 4) ^ 2) := by
  rw [shekelDenom_def, Fin.sum_univ_four]
  norm_num [shekelC, shekelA]

private lemma shekelTen_four_four_le_of_sum_sq_ge {z₂ z₃ r : ℝ} (hr : 0 ≤ r)
    (hd : r ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2) :
    shekelTen ![4, 4, z₂, z₃] ≤
      (1 / 10 + r)⁻¹ + ∑ i : Fin 9,
        (shekelC i.succ + (4 - shekelA 0 i.succ) ^ 2 + (4 - shekelA 1 i.succ) ^ 2)⁻¹ := by
  rw [shekelTen_def, Fin.sum_univ_succ]
  have h0 : (shekelDenom 0 ![4, 4, z₂, z₃])⁻¹ ≤ (1 / 10 + r)⁻¹ := by
    rw [shekelDenom_zero_four_four]
    exact inv_anti₀ (by positivity) (by linarith)
  have htail :
      ∑ i : Fin 9, (shekelDenom i.succ ![4, 4, z₂, z₃])⁻¹ ≤
        ∑ i : Fin 9,
          (shekelC i.succ + (4 - shekelA 0 i.succ) ^ 2 + (4 - shekelA 1 i.succ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc := shekelC_pos i.succ
    refine inv_anti₀ (by positivity) ?_
    rw [shekelDenom_def, Fin.sum_univ_four]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [sq_nonneg (z₂ - shekelA 2 i.succ), sq_nonneg (z₃ - shekelA 3 i.succ)]
  linarith

private lemma shekelTen_four_four_le_eps_bound {z₂ z₃ r ε : ℝ}
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε) (hε : ε ≤ 2 / 5)
    (hr_le : r ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2)
    (hd_le : (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ ε ^ 2) :
    shekelTen ![4, 4, z₂, z₃] ≤ (1 / 10 + r)⁻¹ + shekelTailEpsBound ε := by
  obtain ⟨hz₂, hz₃⟩ := abs_sub_four_le_of_sum_sq_le hε0 hd_le
  rw [shekelTen_def, Fin.sum_univ_succ, shekelTailEpsBound]
  have h0 : (shekelDenom 0 ![4, 4, z₂, z₃])⁻¹ ≤ (1 / 10 + r)⁻¹ := by
    rw [shekelDenom_zero_four_four]
    exact inv_anti₀ (by positivity) (by linarith)
  have htail :
      ∑ i : Fin 9, (shekelDenom i.succ ![4, 4, z₂, z₃])⁻¹ ≤
        ∑ i : Fin 9,
          (shekelC i.succ + (4 - shekelA 0 i.succ) ^ 2 + (4 - shekelA 1 i.succ) ^ 2 +
            (|4 - shekelA 2 i.succ| - ε) ^ 2 + (|4 - shekelA 3 i.succ| - ε) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc := shekelC_pos i.succ
    obtain ⟨ha₂, ha₃⟩ := two_fifths_le_abs_four_sub_shekelA_succ i
    have hsq₂ := sq_sub_ge_of_abs_sub_four_le hz₂ (hε.trans ha₂)
    have hsq₃ := sq_sub_ge_of_abs_sub_four_le hz₃ (hε.trans ha₃)
    refine inv_anti₀ (by positivity) ?_
    rw [shekelDenom_def, Fin.sum_univ_four]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  linarith

private lemma four_four_localization {z₂ z₃ : ℝ} :
    (1 / 2500 ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 →
      shekelTen ![4, 4, z₂, z₃] < shekelTen (fun _ ↦ 4)) ∧
    ((z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ 1 / 2500 →
      shekelTen ![4, 4, z₂, z₃] < 10544 / 1000) := by
  constructor
  · intro hd2500
    by_cases hd16 : 1 / 16 ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2
    · refine (shekelTen_four_four_le_of_sum_sq_ge (by norm_num) hd16).trans_lt ?_
      rw [sum_fin_nine, shekelTen_const_four]
      norm_num [shekelC, shekelA]
    · push Not at hd16
      have hd16' : (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ (1 / 4) ^ 2 := by linarith
      by_cases hd400 : 1 / 400 ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2
      · refine (shekelTen_four_four_le_eps_bound (by norm_num) (by norm_num) (by norm_num)
          hd400 hd16').trans_lt ?_
        rw [shekelTailEpsBound_eval, shekelTen_const_four]
        norm_num
      · push Not at hd400
        have hd400' : (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ (1 / 20) ^ 2 := by linarith
        refine (shekelTen_four_four_le_eps_bound (by norm_num) (by norm_num) (by norm_num)
          hd2500 hd400').trans_lt ?_
        rw [shekelTailEpsBound_eval, shekelTen_const_four]
        norm_num
  · intro hd_le
    have hd_sq : (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 ≤ (1 / 50) ^ 2 := by linarith
    have hd_nonneg : 0 ≤ (z₂ - 4) ^ 2 + (z₃ - 4) ^ 2 := by positivity
    refine (shekelTen_four_four_le_eps_bound le_rfl (by norm_num) (by norm_num)
      hd_nonneg hd_sq).trans_lt ?_
    rw [shekelTailEpsBound_eval]
    norm_num

/-- Sharp localization of every mixed-variable global maximizer of `shekelTen` on
`shekelSearchRegion`: any `xStar ∈ shekelSearchRegion` with
`IsMaxOn shekelTen shekelSearchRegion xStar` uniquely selects the discrete action
`xStar 0 = 4 ∧ xStar 1 = 4`, lies strictly inside the radius-`1/50` continuous disk
`(xStar 2 - 4) ^ 2 + (xStar 3 - 4) ^ 2 < 1 / 2500`, and satisfies the tight value sandwich
`shekelTen (fun _ ↦ 4) < shekelTen xStar < 10544 / 1000`. -/
theorem eq_four_of_isMaxOn_shekelTen_shekelSearchRegion {xStar : Fin 4 → ℝ}
    (hx : xStar ∈ shekelSearchRegion) (hmax : IsMaxOn shekelTen shekelSearchRegion xStar) :
    (xStar 0 = 4 ∧ xStar 1 = 4) ∧
      (xStar 2 - 4) ^ 2 + (xStar 3 - 4) ^ 2 < 1 / 2500 ∧
      (shekelTen (fun _ ↦ 4) < shekelTen xStar ∧ shekelTen xStar < 10544 / 1000) := by
  obtain ⟨hpert_mem, hpert_gt⟩ := shekelTen_const_four_lt_perturbed
  have hgt_four : shekelTen (fun _ ↦ 4) < shekelTen xStar :=
    hpert_gt.trans_le (hmax hpert_mem)
  rw [mem_shekelSearchRegion_iff] at hx
  obtain ⟨⟨k₀, _, hk₀⟩, ⟨k₁, _, hk₁⟩, _, _⟩ := hx
  have hx_eq : xStar = ![(k₀ : ℝ), k₁, xStar 2, xStar 3] := by
    ext j; fin_cases j
    · exact hk₀
    · exact hk₁
    · rfl
    · rfl
  have hk_pair : (k₀, k₁) = (4, 4) := by
    by_contra hne
    have hlt6 : shekelTen xStar < 6 := hx_eq ▸ shekelTen_lt_six_of_discrete_ne hne _ _
    have h6_lt : 6 < shekelTen (fun _ ↦ 4) := by rw [shekelTen_const_four]; norm_num
    linarith
  rcases Prod.mk.inj hk_pair with ⟨rfl, rfl⟩
  have hx0 : xStar 0 = 4 := by rw [hk₀]; norm_num
  have hx1 : xStar 1 = 4 := by rw [hk₁]; norm_num
  have hx44 : xStar = ![4, 4, xStar 2, xStar 3] := by
    ext j; fin_cases j
    · exact hx0
    · exact hx1
    · rfl
    · rfl
  obtain ⟨houter, hinner⟩ := four_four_localization (z₂ := xStar 2) (z₃ := xStar 3)
  have hdisk : (xStar 2 - 4) ^ 2 + (xStar 3 - 4) ^ 2 < 1 / 2500 := by
    by_contra hge
    push Not at hge
    have hlt := houter hge
    rw [← hx44] at hlt
    linarith
  have hub : shekelTen xStar < 10544 / 1000 := hx44 ▸ hinner hdisk.le
  exact ⟨⟨hx0, hx1⟩, hdisk, ⟨hgt_four, hub⟩⟩

/-- Uniform global upper bound on `shekelSearchRegion`: at every feasible point
`x ∈ shekelSearchRegion`, `shekelTen x < 10544 / 1000`. -/
theorem shekelTen_lt_of_mem_shekelSearchRegion {x : Fin 4 → ℝ} (hx : x ∈ shekelSearchRegion) :
    shekelTen x < 10544 / 1000 := by
  obtain ⟨xStar, hxStar, hmax⟩ := exists_isMaxOn_shekelTen_shekelSearchRegion
  exact (hmax hx).trans_lt
    (eq_four_of_isMaxOn_shekelTen_shekelSearchRegion hxStar hmax).2.2.2

end Papers.arxiv_2405_20500.Optimization

end

end
