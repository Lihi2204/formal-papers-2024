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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthetic Mixed-Variable Benchmark Functions

This module formalizes the component test functions (Rastrigin, Sphere, and Ackley) and the two
closed-form mixed-variable benchmark objectives (`f_2` and `f_3`) from Section 4.2.1 (Items 2
and 3) of Haoyan Zhai, Qianli Hu, and Jiangning Chen, *"Hybrid Reinforcement Learning Framework
for Mixed-Variable Problems"* (`arXiv:2405.20500v1`), together with proofs under standard Lean
axioms of their global maxima and optimizer structure.

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_20500.Optimization`:

- **Component test functions**:
  - `rastrigin`, `rastrigin2`: the `n`-dimensional and two-dimensional Rastrigin functions, proved
    nonnegative (`rastrigin_nonneg`, `rastrigin2_nonneg`) with unique global minimum `0` at the
    origin (`rastrigin_eq_zero_iff`, `rastrigin2_eq_zero_iff`).
  - `sphere2`: the two-dimensional Sphere function `x^2 + y^2`, proved nonnegative
    (`sphere2_nonneg`) with unique global minimum `0` at `(0, 0)` (`sphere2_eq_zero_iff`).
  - `ackley2`: the two-dimensional Ackley function, proved nonnegative (`ackley2_nonneg`) with
    unique global minimum `0` at `(0, 0)` (`ackley2_eq_zero_iff`).
- **Composition benchmark `f_2`**:
  - `compositionBench`, `compositionSearchRegion`: the three-branch mixed-variable objective
    `f_2(u, x, y)` and its mixed discrete-continuous search domain
    `{0, 1, 2} × {-1, 0, 1, 2, 3} × [-5, 5]`.
  - `compositionBench_le_twenty`, `compositionBench_eq_twenty_iff`,
    `isGreatest_compositionBench_univ`, `isGreatest_compositionBench_searchRegion`: strict global
    maximum `f_2(2, 0, 0) = 20` both on `Set.univ` and on `compositionSearchRegion`.
- **Sine permutation benchmark `f_3`**:
  - `sinePermKernel`, `sinePermInnerDenom_pos`, `sinePermOuterDenom_pos`,
    `continuous_sinePermKernel`: the two-variable rational-trigonometric kernel `g(x, y)`, strict
    positivity of both denominators, and joint continuity on `ℝ × ℝ`.
  - `sinePermDomain`, `SinePermToken`, `token1`, `token4`, `token7`, `token10`, `token13`,
    `permU`, `permV`, `permW`: the 5-element discrete token domain `{1, 4, 7, 10, 13}`, the three
    5-cycle permutations of order `5`, and the sharp minimum shifted-token sum characterization
    (`three_le_perm_sum`, `perm_sum_eq_three_iff`, `six_le_perm_sum_of_ne`).
  - `sinePermContBox`, `sinePermBench`, `sinePermMaxVal`, `sinePermOptX`, `sinePermOptY`: the
    mixed-variable objective `f_3` on `[1/2, 8] × [1/10, 5]`, the closed-form global maximum
    `(5 + √26) / 2`, and an explicit feasible maximizer.
  - `sinePermMaxVal_sub_envelope`, `sinePermKernel_le_sinePermMaxVal`,
    `sinePermKernel_eq_sinePermMaxVal_iff`, `sinePermBench_opt`, `sinePermBench_le_sinePermMaxVal`,
    `isGreatest_sinePermBench`, `eq_opt_of_sinePermBench_eq_sinePermMaxVal`: exact algebraic
    envelope identity, sharp global maximum over the mixed domain, and uniqueness of the optimal
    discrete triple `(token7, token13, token10)` and first continuous coordinate `sinePermOptX`,
    together with a distinct second feasible `y`-maximizer `sinePermAltOptY` establishing sharpness
    of non-uniqueness in the second continuous coordinate.

## Source correspondence

* `arXiv:2405.20500v1`, Section 4.2.1, Item 2 (*Composition Function*, $f_2$): Rastrigin, Sphere,
  and Ackley test functions, piecewise mixed-variable objective `f_2`, search region
  `{0, 1, 2} × {-1, 0, 1, 2, 3} × [-5, 5]`, and global maximum `f_2(2, 0, 0) = 20`.
* `arXiv:2405.20500v1`, Section 4.2.1, Item 3 (*Sine Permutation Function*, $f_3$):
  rational-trigonometric kernel `g(x, y)`, token set `{1, 4, 7, 10, 13}`, 5-cycle permutations
  `Perm_u = (7, 1, 13, 10, 4)`, `Perm_v = (13, 1, 4, 7, 10)`, and `Perm_w = (7, 4, 10, 1, 13)`,
  and mixed-variable objective `f_3(u, v, w, x, y)` on `[0.5, 8] × [0.1, 5]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_20500.Optimization

/-! ### 1. Rastrigin, Sphere, and Ackley Component Functions -/

/-- The `n`-dimensional Rastrigin benchmark function
`10 n + ∑ i, (x_i^2 - 10 cos(2 π x_i))`, attaining its unique global minimum `0` at `0`. -/
def rastrigin {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  10 * (n : ℝ) + ∑ i : Fin n, (x i ^ 2 - 10 * Real.cos (2 * Real.pi * x i))

theorem rastrigin_def {n : ℕ} (x : Fin n → ℝ) :
    rastrigin x = 10 * (n : ℝ) + ∑ i : Fin n, (x i ^ 2 - 10 * Real.cos (2 * Real.pi * x i)) := by
  rfl

private lemma rastrigin_coord_nonneg (t : ℝ) :
    0 ≤ t ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * t)) := by
  linarith [Real.cos_le_one (2 * Real.pi * t), sq_nonneg t]

private lemma rastrigin_eq_sum_nonneg_coords {n : ℕ} (x : Fin n → ℝ) :
    rastrigin x = ∑ i : Fin n, (x i ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * x i))) := by
  rw [rastrigin_def]
  have hconst : (∑ _i : Fin n, (10 : ℝ)) = 10 * (n : ℝ) := by simp [mul_comm]
  rw [← hconst, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem rastrigin_zero {n : ℕ} : rastrigin (0 : Fin n → ℝ) = 0 := by
  rw [rastrigin_eq_sum_nonneg_coords]
  simp

/-- The `n`-dimensional Rastrigin function is nonnegative at every point of `ℝ^n`. -/
theorem rastrigin_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ rastrigin x := by
  rw [rastrigin_eq_sum_nonneg_coords]
  exact Finset.sum_nonneg fun i _ ↦ rastrigin_coord_nonneg (x i)

/-- The `n`-dimensional Rastrigin function vanishes if and only if its argument is `0`. -/
theorem rastrigin_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : rastrigin x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [rastrigin_eq_sum_nonneg_coords] at h
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ rastrigin_coord_nonneg (x i)).mp h
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hsq : x i ^ 2 ≤ 0 := by linarith [Real.cos_le_one (2 * Real.pi * x i)]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (x i)))
  · rintro rfl
    exact rastrigin_zero

/-- Continuity of the `n`-dimensional Rastrigin function on `Fin n → ℝ`. -/
theorem continuous_rastrigin {n : ℕ} : Continuous (rastrigin (n := n)) := by
  unfold rastrigin
  suffices hsum :
      ∀ s : Finset (Fin n),
        Continuous fun x : Fin n → ℝ ↦ ∑ i ∈ s, (x i ^ 2 - 10 * Real.cos (2 * Real.pi * x i)) from
    continuous_const.add (hsum Finset.univ)
  intro s
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (((continuous_apply i).pow 2).sub ?_).add ih
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply i)))

/-- The two-dimensional Rastrigin benchmark function specialized via `![x, y]`. -/
def rastrigin2 (x y : ℝ) : ℝ := rastrigin ![x, y]

theorem rastrigin2_def (x y : ℝ) : rastrigin2 x y = rastrigin ![x, y] := by rfl

/-- Explicit two-variable expansion of `rastrigin2`. -/
theorem rastrigin2_eq (x y : ℝ) :
    rastrigin2 x y =
      20 + (x ^ 2 - 10 * Real.cos (2 * Real.pi * x)) +
        (y ^ 2 - 10 * Real.cos (2 * Real.pi * y)) := by
  rw [rastrigin2_def, rastrigin_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

@[simp, grind =]
theorem rastrigin2_zero : rastrigin2 0 0 = 0 := by rw [rastrigin2_eq]; norm_num

/-- The two-dimensional Rastrigin function is nonnegative everywhere on `ℝ × ℝ`. -/
theorem rastrigin2_nonneg (x y : ℝ) : 0 ≤ rastrigin2 x y := by
  rw [rastrigin2_def]; exact rastrigin_nonneg ![x, y]

/-- The two-dimensional Rastrigin function vanishes if and only if `(x, y) = (0, 0)`. -/
theorem rastrigin2_eq_zero_iff (x y : ℝ) : rastrigin2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [rastrigin2_def, rastrigin_eq_zero_iff]
  constructor
  · intro h; simpa using And.intro (congrFun h 0) (congrFun h 1)
  · rintro ⟨rfl, rfl⟩; funext i; fin_cases i <;> rfl

/-- The two-dimensional Sphere benchmark function `x^2 + y^2`. -/
def sphere2 (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

theorem sphere2_def (x y : ℝ) : sphere2 x y = x ^ 2 + y ^ 2 := by rfl

@[simp, grind =]
theorem sphere2_zero : sphere2 0 0 = 0 := by simp [sphere2_def]

/-- The two-dimensional Sphere function is nonnegative everywhere on `ℝ × ℝ`. -/
theorem sphere2_nonneg (x y : ℝ) : 0 ≤ sphere2 x y := by rw [sphere2_def]; positivity

/-- The two-dimensional Sphere function vanishes if and only if `(x, y) = (0, 0)`. -/
theorem sphere2_eq_zero_iff (x y : ℝ) : sphere2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [sphere2_def]
  constructor
  · intro h
    have hx2 : x ^ 2 ≤ 0 := by linarith [sq_nonneg y]
    have hy2 : y ^ 2 ≤ 0 := by linarith [sq_nonneg x]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg x)),
      sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg y))⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- The two-dimensional Ackley benchmark function
`-20 exp(-0.2 √(0.5 (x^2 + y^2))) - exp(0.5 (cos(2 π x) + cos(2 π y))) + e + 20`. -/
def ackley2 (x y : ℝ) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) -
    Real.exp (0.5 * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
    Real.exp 1 + 20

theorem ackley2_def (x y : ℝ) :
    ackley2 x y =
      -20 * Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) -
        Real.exp (0.5 * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
        Real.exp 1 + 20 := by rfl

@[simp, grind =]
theorem ackley2_zero : ackley2 0 0 = 0 := by rw [ackley2_def]; norm_num

private lemma ackley2_radial_term_le_one (x y : ℝ) :
    Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [Real.sqrt_nonneg (0.5 * (x ^ 2 + y ^ 2))]

private lemma ackley2_cos_term_le_exp_one (x y : ℝ) :
    Real.exp (0.5 * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) ≤ Real.exp 1 := by
  rw [Real.exp_le_exp]
  linarith [Real.cos_le_one (2 * Real.pi * x), Real.cos_le_one (2 * Real.pi * y)]

/-- The two-dimensional Ackley function is nonnegative everywhere on `ℝ × ℝ`. -/
theorem ackley2_nonneg (x y : ℝ) : 0 ≤ ackley2 x y := by
  rw [ackley2_def]
  linarith [ackley2_radial_term_le_one x y, ackley2_cos_term_le_exp_one x y]

/-- The two-dimensional Ackley function vanishes if and only if `(x, y) = (0, 0)`. -/
theorem ackley2_eq_zero_iff (x y : ℝ) : ackley2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    rw [ackley2_def] at h
    have hexp_eq : Real.exp (-0.2 * Real.sqrt (0.5 * (x ^ 2 + y ^ 2))) = Real.exp 0 := by
      rw [Real.exp_zero]
      linarith [ackley2_radial_term_le_one x y, ackley2_cos_term_le_exp_one x y]
    have harg_zero := Real.exp_injective hexp_eq
    have hsqrt_zero : Real.sqrt (0.5 * (x ^ 2 + y ^ 2)) = 0 := by linarith
    have hrad_le : 0.5 * (x ^ 2 + y ^ 2) ≤ 0 := Real.sqrt_eq_zero'.mp hsqrt_zero
    have hsum_zero : sphere2 x y = 0 := by
      rw [sphere2_def]
      linarith [sq_nonneg x, sq_nonneg y]
    exact (sphere2_eq_zero_iff x y).mp hsum_zero
  · rintro ⟨rfl, rfl⟩
    exact ackley2_zero

/-! ### 2. Benchmark 2 — Mixed-Variable Composition Function `f_2` -/

/-- The mixed-variable composition benchmark function `f_2(u, x, y)` switching across negated
Rastrigin (`u = 0`), shifted negated Ackley (`u = 1`), and shifted negated Sphere (`u = 2`). -/
def compositionBench (u : Fin 3) (x y : ℝ) : ℝ :=
  match u with
  | 0 => -rastrigin2 x y
  | 1 => -ackley2 x y + 10
  | 2 => -sphere2 x y + 20

theorem compositionBench_def (u : Fin 3) (x y : ℝ) :
    compositionBench u x y =
      match u with
      | 0 => -rastrigin2 x y
      | 1 => -ackley2 x y + 10
      | 2 => -sphere2 x y + 20 := by
  rfl

@[simp, grind =]
theorem compositionBench_zero (x y : ℝ) : compositionBench 0 x y = -rastrigin2 x y := by rfl

@[simp, grind =]
theorem compositionBench_one (x y : ℝ) : compositionBench 1 x y = -ackley2 x y + 10 := by rfl

@[simp, grind =]
theorem compositionBench_two (x y : ℝ) : compositionBench 2 x y = -sphere2 x y + 20 := by rfl

/-- Branch upper bound for `u = 0`: `compositionBench 0 x y ≤ 0`. -/
theorem compositionBench_zero_le (x y : ℝ) : compositionBench 0 x y ≤ 0 := by
  rw [compositionBench_zero]; linarith [rastrigin2_nonneg x y]

/-- Branch upper bound for `u = 1`: `compositionBench 1 x y ≤ 10`. -/
theorem compositionBench_one_le (x y : ℝ) : compositionBench 1 x y ≤ 10 := by
  rw [compositionBench_one]; linarith [ackley2_nonneg x y]

/-- Branch upper bound for `u = 2`: `compositionBench 2 x y ≤ 20`. -/
theorem compositionBench_two_le (x y : ℝ) : compositionBench 2 x y ≤ 20 := by
  rw [compositionBench_two]; linarith [sphere2_nonneg x y]

/-- Optimal value `f_2(2, 0, 0) = 20` at the global maximizer `(2, 0, 0)`. -/
@[grind =]
theorem compositionBench_opt : compositionBench 2 0 0 = 20 := by
  simp

/-- Global upper bound `f_2(u, x, y) ≤ 20` over all `(u, x, y) ∈ Fin 3 × ℝ × ℝ`. -/
theorem compositionBench_le_twenty (u : Fin 3) (x y : ℝ) : compositionBench u x y ≤ 20 := by
  rcases u with ⟨_ | _ | _ | k, hk⟩
  · exact (compositionBench_zero_le x y).trans (by norm_num)
  · exact (compositionBench_one_le x y).trans (by norm_num)
  · exact compositionBench_two_le x y
  · omega

/-- The composition benchmark `f_2(u, x, y)` attains its global maximum `20` if and only if
`u = 2`, `x = 0`, and `y = 0`. -/
theorem compositionBench_eq_twenty_iff (u : Fin 3) (x y : ℝ) :
    compositionBench u x y = 20 ↔ u = 2 ∧ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    rcases u with ⟨_ | _ | _ | k, hk⟩
    · change compositionBench 0 x y = 20 at h
      linarith [compositionBench_zero_le x y]
    · change compositionBench 1 x y = 20 at h
      linarith [compositionBench_one_le x y]
    · change compositionBench 2 x y = 20 at h
      rw [compositionBench_two] at h
      have hs : sphere2 x y = 0 := by linarith
      exact ⟨rfl, (sphere2_eq_zero_iff x y).mp hs⟩
    · omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact compositionBench_opt

/-- The mixed-variable search domain `{0, 1, 2} × {-1, 0, 1, 2, 3} × [-5, 5]` for the composition
benchmark `f_2`, embedded into `Fin 3 × ℝ × ℝ`. -/
def compositionSearchRegion : Set (Fin 3 × ℝ × ℝ) :=
  {p | (∃ k : ℤ, k ∈ Set.Icc (-1) 3 ∧ p.2.1 = (k : ℝ)) ∧ p.2.2 ∈ Set.Icc (-5) 5}

theorem compositionSearchRegion_def :
    compositionSearchRegion =
      {p | (∃ k : ℤ, k ∈ Set.Icc (-1) 3 ∧ p.2.1 = (k : ℝ)) ∧ p.2.2 ∈ Set.Icc (-5) 5} := by
  rfl

@[simp, grind =]
theorem mem_compositionSearchRegion {p : Fin 3 × ℝ × ℝ} :
    p ∈ compositionSearchRegion ↔
      (∃ k : ℤ, k ∈ Set.Icc (-1) 3 ∧ p.2.1 = (k : ℝ)) ∧ p.2.2 ∈ Set.Icc (-5) 5 := by
  rfl

/-- The global maximizer `(2, 0, 0)` belongs to `compositionSearchRegion`. -/
theorem compositionOpt_mem_searchRegion :
    ((2 : Fin 3), (0 : ℝ), (0 : ℝ)) ∈ compositionSearchRegion := by
  rw [mem_compositionSearchRegion]
  exact ⟨⟨0, ⟨by decide, by decide⟩, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- `20` is the greatest value of `compositionBench` over `Set.univ`. -/
theorem isGreatest_compositionBench_univ :
    IsGreatest ((fun p : Fin 3 × ℝ × ℝ ↦ compositionBench p.1 p.2.1 p.2.2) '' Set.univ) 20 := by
  refine ⟨⟨(2, 0, 0), Set.mem_univ _, compositionBench_opt⟩, ?_⟩
  rintro _ ⟨⟨u, x, y⟩, -, rfl⟩
  exact compositionBench_le_twenty u x y

/-- `20` is the greatest value of `compositionBench` over `compositionSearchRegion`. -/
theorem isGreatest_compositionBench_searchRegion :
    IsGreatest
      ((fun p : Fin 3 × ℝ × ℝ ↦ compositionBench p.1 p.2.1 p.2.2) '' compositionSearchRegion)
      20 := by
  refine ⟨⟨(2, 0, 0), compositionOpt_mem_searchRegion, compositionBench_opt⟩, ?_⟩
  rintro _ ⟨⟨u, x, y⟩, _, rfl⟩
  exact compositionBench_le_twenty u x y

/-! ### 3. Benchmark 3 — Sine Permutation Kernel and Discrete 5-Cycles -/

/-- The two-variable rational-trigonometric kernel
`g(x, y) = x sin((-x + 7)^2 π / (2 (y - 4)^2 + 1)) / ((x - 5)^2 + 1)`
underlying the Sine Permutation benchmark `f_3`. -/
def sinePermKernel (x y : ℝ) : ℝ :=
  x * Real.sin ((-x + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) / ((x - 5) ^ 2 + 1)

theorem sinePermKernel_def (x y : ℝ) :
    sinePermKernel x y =
      x * Real.sin ((-x + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) / ((x - 5) ^ 2 + 1) := by
  rfl

/-- Strict positivity of the inner phase denominator `2 (y - 4)^2 + 1` for every `y : ℝ`. -/
theorem sinePermInnerDenom_pos (y : ℝ) : 0 < 2 * (y - 4) ^ 2 + 1 := by positivity

/-- Strict positivity of the outer rational denominator `(x - 5)^2 + 1` for every `x : ℝ`. -/
theorem sinePermOuterDenom_pos (x : ℝ) : 0 < (x - 5) ^ 2 + 1 := by positivity

/-- Joint continuity of `sinePermKernel` across the entire plane `ℝ × ℝ`. -/
theorem continuous_sinePermKernel : Continuous fun p : ℝ × ℝ ↦ sinePermKernel p.1 p.2 := by
  have hnum_arg : Continuous fun p : ℝ × ℝ ↦ (-p.1 + 7) ^ 2 * Real.pi :=
    ((continuous_fst.neg.add continuous_const).pow 2).mul continuous_const
  have hden_in : Continuous fun p : ℝ × ℝ ↦ 2 * (p.2 - 4) ^ 2 + 1 :=
    (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)).add continuous_const
  have hphase : Continuous fun p : ℝ × ℝ ↦ (-p.1 + 7) ^ 2 * Real.pi / (2 * (p.2 - 4) ^ 2 + 1) :=
    hnum_arg.div hden_in fun p ↦ (sinePermInnerDenom_pos p.2).ne'
  have hden_out : Continuous fun p : ℝ × ℝ ↦ (p.1 - 5) ^ 2 + 1 :=
    ((continuous_fst.sub continuous_const).pow 2).add continuous_const
  exact (continuous_fst.mul (Real.continuous_sin.comp hphase)).div hden_out fun p ↦
    (sinePermOuterDenom_pos p.1).ne'

/-- The 5-element integer token set `{1, 4, 7, 10, 13}` for the Sine Permutation benchmark. -/
def sinePermDomain : Finset ℤ := {1, 4, 7, 10, 13}

theorem sinePermDomain_def : sinePermDomain = {1, 4, 7, 10, 13} := by rfl

@[simp, grind =]
theorem mem_sinePermDomain {k : ℤ} :
    k ∈ sinePermDomain ↔ k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 ∨ k = 13 := by
  simp [sinePermDomain_def]

@[simp]
theorem card_sinePermDomain : sinePermDomain.card = 5 := by decide

/-- Subtype of discrete integer tokens `{1, 4, 7, 10, 13}` for the Sine Permutation benchmark. -/
abbrev SinePermToken := {k : ℤ // k ∈ sinePermDomain}

/-- Discrete token `1` in `SinePermToken`. -/
def token1 : SinePermToken := ⟨1, by decide⟩

/-- Discrete token `4` in `SinePermToken`. -/
def token4 : SinePermToken := ⟨4, by decide⟩

/-- Discrete token `7` in `SinePermToken`. -/
def token7 : SinePermToken := ⟨7, by decide⟩

/-- Discrete token `10` in `SinePermToken`. -/
def token10 : SinePermToken := ⟨10, by decide⟩

/-- Discrete token `13` in `SinePermToken`. -/
def token13 : SinePermToken := ⟨13, by decide⟩

@[simp, grind =] theorem val_token1 : (token1 : ℤ) = 1 := by rfl
@[simp, grind =] theorem val_token4 : (token4 : ℤ) = 4 := by rfl
@[simp, grind =] theorem val_token7 : (token7 : ℤ) = 7 := by rfl
@[simp, grind =] theorem val_token10 : (token10 : ℤ) = 10 := by rfl
@[simp, grind =] theorem val_token13 : (token13 : ℤ) = 13 := by rfl

/-- Exhaustive five-case classification of elements of `SinePermToken`. -/
theorem sinePermToken_cases (u : SinePermToken) :
    u = token1 ∨ u = token4 ∨ u = token7 ∨ u = token10 ∨ u = token13 := by
  rcases u with ⟨k, hk⟩
  rw [mem_sinePermDomain] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Every token in `SinePermToken` has integer value at least `1`. -/
theorem one_le_val_sinePermToken (u : SinePermToken) : 1 ≤ (u : ℤ) := by
  rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A token in `SinePermToken` has integer value `1` if and only if it equals `token1`. -/
theorem val_sinePermToken_eq_one_iff (u : SinePermToken) : (u : ℤ) = 1 ↔ u = token1 := by
  constructor
  · exact fun h ↦ Subtype.ext (h.trans val_token1.symm)
  · rintro rfl; rfl

/-- Every token in `SinePermToken` distinct from `token1` has integer value at least `4`. -/
theorem four_le_val_sinePermToken_of_ne {u : SinePermToken} (hu : u ≠ token1) : 4 ≤ (u : ℤ) := by
  rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hu
  all_goals decide

/-- The 5-cycle permutation `Perm_u = (7, 1, 13, 10, 4)` sending `7 ↦ 1 ↦ 13 ↦ 10 ↦ 4 ↦ 7`. -/
def permU : Equiv.Perm SinePermToken where
  toFun u :=
    if (u : ℤ) = 7 then token1 else if (u : ℤ) = 1 then token13
    else if (u : ℤ) = 13 then token10 else if (u : ℤ) = 10 then token4 else token7
  invFun u :=
    if (u : ℤ) = 1 then token7 else if (u : ℤ) = 13 then token1
    else if (u : ℤ) = 10 then token13 else if (u : ℤ) = 4 then token10 else token4
  left_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The 5-cycle permutation `Perm_v = (13, 1, 4, 7, 10)` sending `13 ↦ 1 ↦ 4 ↦ 7 ↦ 10 ↦ 13`. -/
def permV : Equiv.Perm SinePermToken where
  toFun u :=
    if (u : ℤ) = 13 then token1 else if (u : ℤ) = 1 then token4
    else if (u : ℤ) = 4 then token7 else if (u : ℤ) = 7 then token10 else token13
  invFun u :=
    if (u : ℤ) = 1 then token13 else if (u : ℤ) = 4 then token1
    else if (u : ℤ) = 7 then token4 else if (u : ℤ) = 10 then token7 else token10
  left_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The 5-cycle permutation `Perm_w = (7, 4, 10, 1, 13)` sending `7 ↦ 4 ↦ 10 ↦ 1 ↦ 13 ↦ 7`. -/
def permW : Equiv.Perm SinePermToken where
  toFun u :=
    if (u : ℤ) = 7 then token4 else if (u : ℤ) = 4 then token10
    else if (u : ℤ) = 10 then token1 else if (u : ℤ) = 1 then token13 else token7
  invFun u :=
    if (u : ℤ) = 4 then token7 else if (u : ℤ) = 10 then token4
    else if (u : ℤ) = 1 then token10 else if (u : ℤ) = 13 then token1 else token13
  left_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv u := by rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp, grind =] theorem permU_token7 : permU token7 = token1 := by rfl
@[simp, grind =] theorem permU_token1 : permU token1 = token13 := by rfl
@[simp, grind =] theorem permU_token13 : permU token13 = token10 := by rfl
@[simp, grind =] theorem permU_token10 : permU token10 = token4 := by rfl
@[simp, grind =] theorem permU_token4 : permU token4 = token7 := by rfl

@[simp, grind =] theorem permV_token13 : permV token13 = token1 := by rfl
@[simp, grind =] theorem permV_token1 : permV token1 = token4 := by rfl
@[simp, grind =] theorem permV_token4 : permV token4 = token7 := by rfl
@[simp, grind =] theorem permV_token7 : permV token7 = token10 := by rfl
@[simp, grind =] theorem permV_token10 : permV token10 = token13 := by rfl

@[simp, grind =] theorem permW_token7 : permW token7 = token4 := by rfl
@[simp, grind =] theorem permW_token4 : permW token4 = token10 := by rfl
@[simp, grind =] theorem permW_token10 : permW token10 = token1 := by rfl
@[simp, grind =] theorem permW_token1 : permW token1 = token13 := by rfl
@[simp, grind =] theorem permW_token13 : permW token13 = token7 := by rfl

/-- The 5-cycle `permU` has order dividing `5`: `permU ^ 5 = 1`. -/
theorem permU_pow_five : permU ^ 5 = 1 := by
  ext u; rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [pow_succ]

/-- The 5-cycle `permV` has order dividing `5`: `permV ^ 5 = 1`. -/
theorem permV_pow_five : permV ^ 5 = 1 := by
  ext u; rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [pow_succ]

/-- The 5-cycle `permW` has order dividing `5`: `permW ^ 5 = 1`. -/
theorem permW_pow_five : permW ^ 5 = 1 := by
  ext u; rcases sinePermToken_cases u with rfl | rfl | rfl | rfl | rfl <;> simp [pow_succ]

/-- `permU` is a nontrivial permutation (`permU ≠ 1`). -/
theorem permU_ne_one : permU ≠ 1 := by
  intro h
  have h1 : (permU token1 : ℤ) = ((1 : Equiv.Perm SinePermToken) token1 : ℤ) := by rw [h]
  simp at h1

/-- `permV` is a nontrivial permutation (`permV ≠ 1`). -/
theorem permV_ne_one : permV ≠ 1 := by
  intro h
  have h1 : (permV token1 : ℤ) = ((1 : Equiv.Perm SinePermToken) token1 : ℤ) := by rw [h]
  simp at h1

/-- `permW` is a nontrivial permutation (`permW ≠ 1`). -/
theorem permW_ne_one : permW ≠ 1 := by
  intro h
  have h1 : (permW token1 : ℤ) = ((1 : Equiv.Perm SinePermToken) token1 : ℤ) := by rw [h]
  simp at h1

private lemma permU_eq_token1_iff (u : SinePermToken) : permU u = token1 ↔ u = token7 := by
  rw [← permU_token7]; exact permU.injective.eq_iff

private lemma permV_eq_token1_iff (v : SinePermToken) : permV v = token1 ↔ v = token13 := by
  rw [← permV_token13]; exact permV.injective.eq_iff

private lemma permW_eq_token1_iff (w : SinePermToken) : permW w = token1 ↔ w = token10 := by
  rw [← permW_token10]; exact permW.injective.eq_iff

/-- The permuted integer sum `(permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ)` is at least `3`
for every discrete action triple `(u, v, w)`. -/
theorem three_le_perm_sum (u v w : SinePermToken) :
    3 ≤ (permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ) := by
  have hu := one_le_val_sinePermToken (permU u)
  have hv := one_le_val_sinePermToken (permV v)
  have hw := one_le_val_sinePermToken (permW w)
  omega

/-- The permuted integer sum equals its minimum value `3` if and only if
`(u, v, w) = (token7, token13, token10)`. -/
theorem perm_sum_eq_three_iff (u v w : SinePermToken) :
    (permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ) = 3 ↔
      u = token7 ∧ v = token13 ∧ w = token10 := by
  constructor
  · intro h
    have hu := one_le_val_sinePermToken (permU u)
    have hv := one_le_val_sinePermToken (permV v)
    have hw := one_le_val_sinePermToken (permW w)
    exact ⟨(permU_eq_token1_iff u).mp ((val_sinePermToken_eq_one_iff _).mp (by omega)),
      (permV_eq_token1_iff v).mp ((val_sinePermToken_eq_one_iff _).mp (by omega)),
      (permW_eq_token1_iff w).mp ((val_sinePermToken_eq_one_iff _).mp (by omega))⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Any non-optimal discrete triple `(u, v, w) ≠ (token7, token13, token10)` yields a permuted
integer sum of at least `6`. -/
theorem six_le_perm_sum_of_ne {u v w : SinePermToken}
    (h : ¬(u = token7 ∧ v = token13 ∧ w = token10)) :
    6 ≤ (permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ) := by
  have hu := one_le_val_sinePermToken (permU u)
  have hv := one_le_val_sinePermToken (permV v)
  have hw := one_le_val_sinePermToken (permW w)
  by_cases hu7 : u = token7
  · by_cases hv13 : v = token13
    · have hw10 : w ≠ token10 := fun hw10 ↦ h ⟨hu7, hv13, hw10⟩
      have hw4 := four_le_val_sinePermToken_of_ne (mt (permW_eq_token1_iff w).mp hw10)
      omega
    · have hv4 := four_le_val_sinePermToken_of_ne (mt (permV_eq_token1_iff v).mp hv13)
      omega
  · have hu4 := four_le_val_sinePermToken_of_ne (mt (permU_eq_token1_iff u).mp hu7)
    omega

/-! ### 4. Sine Permutation Objective `f_3` and Exact Closed-Form Global Maximum -/

/-- The continuous parameter box `[1/2, 8] × [1/10, 5]` for the Sine Permutation benchmark `f_3`. -/
def sinePermContBox : Set (ℝ × ℝ) := Set.Icc (1 / 2) 8 ×ˢ Set.Icc (1 / 10) 5

theorem sinePermContBox_def : sinePermContBox = Set.Icc (1 / 2) 8 ×ˢ Set.Icc (1 / 10) 5 := by rfl

@[simp, grind =]
theorem mem_sinePermContBox {p : ℝ × ℝ} :
    p ∈ sinePermContBox ↔ p.1 ∈ Set.Icc (1 / 2) 8 ∧ p.2 ∈ Set.Icc (1 / 10) 5 := by rfl

/-- The mixed-variable Sine Permutation objective
`f_3(u, v, w, x, y) = g(Perm_u(u) + Perm_v(v) + Perm_w(w) + x, y)`. -/
def sinePermBench (u v w : SinePermToken) (x y : ℝ) : ℝ :=
  sinePermKernel (((permU u : ℤ) : ℝ) + ((permV v : ℤ) : ℝ) + ((permW w : ℤ) : ℝ) + x) y

theorem sinePermBench_def (u v w : SinePermToken) (x y : ℝ) :
    sinePermBench u v w x y =
      sinePermKernel (((permU u : ℤ) : ℝ) + ((permV v : ℤ) : ℝ) + ((permW w : ℤ) : ℝ) + x) y := by
  rfl

/-- Closed-form global maximum value `(5 + √26) / 2` of the Sine Permutation benchmark `f_3`. -/
def sinePermMaxVal : ℝ := (5 + Real.sqrt 26) / 2

theorem sinePermMaxVal_def : sinePermMaxVal = (5 + Real.sqrt 26) / 2 := by rfl

/-- Unique optimal first continuous coordinate `x* = √26 - 3` for the Sine Permutation benchmark. -/
def sinePermOptX : ℝ := Real.sqrt 26 - 3

theorem sinePermOptX_def : sinePermOptX = Real.sqrt 26 - 3 := by rfl

/-- Canonical optimal second continuous coordinate `y* = 4 - √((7 - √26)^2 - 1/2)` corresponding
to the fundamental sine peak `π / 2` in `[1/10, 5]`. -/
def sinePermOptY : ℝ := 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2)

theorem sinePermOptY_def : sinePermOptY = 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2) := by rfl

private lemma five_lt_sqrt_twenty_six : (5 : ℝ) < Real.sqrt 26 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_twenty_six_lt_six : Real.sqrt 26 < 6 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_twenty_six_lt_fifty_one_tenths : Real.sqrt 26 < 51 / 10 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 10)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict positivity of `sinePermMaxVal`. -/
theorem sinePermMaxVal_pos : 0 < sinePermMaxVal := by
  rw [sinePermMaxVal_def]; positivity

/-- Exact algebraic sum-of-squares completion for the rational envelope `z / ((z - 5)^2 + 1)`
relative to `sinePermMaxVal = (5 + √26) / 2`:
`sinePermMaxVal - z / ((z - 5)^2 + 1) = (5 + √26) (z - √26)^2 / (2 ((z - 5)^2 + 1))`. -/
theorem sinePermMaxVal_sub_envelope (z : ℝ) :
    sinePermMaxVal - z / ((z - 5) ^ 2 + 1) =
      (5 + Real.sqrt 26) * (z - Real.sqrt 26) ^ 2 / (2 * ((z - 5) ^ 2 + 1)) := by
  rw [sinePermMaxVal_def]
  have hden : (z - 5) ^ 2 + 1 ≠ 0 := (sinePermOuterDenom_pos z).ne'
  have hsq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
  field_simp [hden]
  ring_nf
  linear_combination (-5 - Real.sqrt 26 + 2 * z) * hsq

private lemma envelope_le_sinePermMaxVal (z : ℝ) : z / ((z - 5) ^ 2 + 1) ≤ sinePermMaxVal := by
  have hdiff : 0 ≤ sinePermMaxVal - z / ((z - 5) ^ 2 + 1) := by
    rw [sinePermMaxVal_sub_envelope]
    have hden := sinePermOuterDenom_pos z
    positivity
  linarith

private lemma envelope_eq_sinePermMaxVal_iff (z : ℝ) :
    z / ((z - 5) ^ 2 + 1) = sinePermMaxVal ↔ z = Real.sqrt 26 := by
  constructor
  · intro h
    have hzero : sinePermMaxVal - z / ((z - 5) ^ 2 + 1) = 0 := by linarith
    rw [sinePermMaxVal_sub_envelope] at hzero
    have hden : 0 < 2 * ((z - 5) ^ 2 + 1) := by linarith [sinePermOuterDenom_pos z]
    have hnum := (div_eq_zero_iff.mp hzero).resolve_right hden.ne'
    have hc : 0 < 5 + Real.sqrt 26 := by positivity
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left hc.ne')]
  · rintro rfl
    have hzero : sinePermMaxVal - Real.sqrt 26 / ((Real.sqrt 26 - 5) ^ 2 + 1) = 0 := by
      rw [sinePermMaxVal_sub_envelope]; simp
    linarith

/-- For every nonnegative first argument `0 ≤ z` and arbitrary `y : ℝ`, the kernel
`sinePermKernel z y` is bounded above by `sinePermMaxVal = (5 + √26) / 2`. -/
theorem sinePermKernel_le_sinePermMaxVal {z : ℝ} (hz : 0 ≤ z) (y : ℝ) :
    sinePermKernel z y ≤ sinePermMaxVal := by
  rw [sinePermKernel_def]
  have hmul : z * Real.sin ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) ≤ z := by
    nlinarith [Real.sin_le_one ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1))]
  exact (div_le_div_of_nonneg_right hmul (sinePermOuterDenom_pos z).le).trans
    (envelope_le_sinePermMaxVal z)

/-- For `0 ≤ z`, the kernel `sinePermKernel z y` attains `sinePermMaxVal` if and only if
`z = √26` and `sin((-z + 7)^2 π / (2 (y - 4)^2 + 1)) = 1`. -/
theorem sinePermKernel_eq_sinePermMaxVal_iff {z : ℝ} (hz : 0 ≤ z) (y : ℝ) :
    sinePermKernel z y = sinePermMaxVal ↔
      z = Real.sqrt 26 ∧ Real.sin ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) = 1 := by
  constructor
  · intro h
    rw [sinePermKernel_def] at h
    have hmul : z * Real.sin ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) ≤ z := by
      nlinarith [Real.sin_le_one ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1))]
    have hden_pos := sinePermOuterDenom_pos z
    have hdiv := div_le_div_of_nonneg_right hmul hden_pos.le
    have henv_eq : z / ((z - 5) ^ 2 + 1) = sinePermMaxVal :=
      le_antisymm (envelope_le_sinePermMaxVal z) (h ▸ hdiv)
    have hz_eq : z = Real.sqrt 26 := (envelope_eq_sinePermMaxVal_iff z).mp henv_eq
    have hnum_eq : z * Real.sin ((-z + 7) ^ 2 * Real.pi / (2 * (y - 4) ^ 2 + 1)) = z := by
      have hsub := sub_eq_zero.mpr (h.trans henv_eq.symm)
      rw [← sub_div, div_eq_zero_iff] at hsub
      linarith [hsub.resolve_right hden_pos.ne']
    have hz_pos : 0 < z := by linarith [five_lt_sqrt_twenty_six, hz_eq]
    exact ⟨hz_eq, by nlinarith⟩
  · rintro ⟨rfl, hsin⟩
    rw [sinePermKernel_def, hsin, mul_one]
    exact (envelope_eq_sinePermMaxVal_iff (Real.sqrt 26)).mpr rfl

private lemma optY_radicand_bounds :
    1 / 2 < (7 - Real.sqrt 26) ^ 2 - 1 / 2 ∧ (7 - Real.sqrt 26) ^ 2 - 1 / 2 < 4 := by
  have h1 : 1 < 7 - Real.sqrt 26 := by linarith [sqrt_twenty_six_lt_six]
  have h2 : 7 - Real.sqrt 26 < 2 := by linarith [five_lt_sqrt_twenty_six]
  constructor <;> nlinarith

/-- The optimal continuous parameter pair `(sinePermOptX, sinePermOptY)` lies in
`sinePermContBox = [1/2, 8] × [1/10, 5]`. -/
theorem sinePermOpt_mem_contBox : (sinePermOptX, sinePermOptY) ∈ sinePermContBox := by
  rw [mem_sinePermContBox, sinePermOptX_def, sinePermOptY_def]
  have hlow := five_lt_sqrt_twenty_six
  have hhigh := sqrt_twenty_six_lt_six
  obtain ⟨hrad_pos, hrad_lt⟩ := optY_radicand_bounds
  have hsqrt_nonneg := Real.sqrt_nonneg ((7 - Real.sqrt 26) ^ 2 - 1 / 2)
  have hsqrt_lt_two : Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2) < 2 := by
    refine (Real.sqrt_lt_sqrt (by linarith) ?_).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact attainment of the global maximum `sinePermMaxVal = (5 + √26) / 2` at the discrete action
triple `(token7, token13, token10)` and continuous point `(sinePermOptX, sinePermOptY)`. -/
theorem sinePermBench_opt :
    sinePermBench token7 token13 token10 sinePermOptX sinePermOptY = sinePermMaxVal := by
  rw [sinePermBench_def]
  have hz_eq :
      ((permU token7 : ℤ) : ℝ) + ((permV token13 : ℤ) : ℝ) + ((permW token10 : ℤ) : ℝ) +
          sinePermOptX = Real.sqrt 26 := by
    simp [sinePermOptX_def]; ring
  rw [hz_eq, sinePermKernel_eq_sinePermMaxVal_iff (Real.sqrt_nonneg 26) sinePermOptY]
  refine ⟨rfl, ?_⟩
  obtain ⟨hrad_gt, _⟩ := optY_radicand_bounds
  have hsq_rad : (sinePermOptY - 4) ^ 2 = (7 - Real.sqrt 26) ^ 2 - 1 / 2 := by
    rw [sinePermOptY_def]
    have hsub : 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2) - 4 =
        -Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2) := by ring
    rw [hsub, neg_sq, Real.sq_sqrt (by linarith)]
  have hden : 2 * (sinePermOptY - 4) ^ 2 + 1 = 2 * (7 - Real.sqrt 26) ^ 2 := by linarith
  have h7_ne : 7 - Real.sqrt 26 ≠ 0 := by linarith [sqrt_twenty_six_lt_six]
  have hphase :
      (-Real.sqrt 26 + 7) ^ 2 * Real.pi / (2 * (sinePermOptY - 4) ^ 2 + 1) = Real.pi / 2 := by
    rw [hden]
    have hnum_eq : (-Real.sqrt 26 + 7) ^ 2 = (7 - Real.sqrt 26) ^ 2 := by ring
    rw [hnum_eq]
    field_simp [h7_ne]
  rw [hphase, Real.sin_pi_div_two]

private lemma shifted_arg_nonneg (u v w : SinePermToken) {x y : ℝ}
    (hxy : (x, y) ∈ sinePermContBox) :
    0 ≤ ((permU u : ℤ) : ℝ) + ((permV v : ℤ) : ℝ) + ((permW w : ℤ) : ℝ) + x := by
  have hsum : (3 : ℝ) ≤ (((permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast three_le_perm_sum u v w
  push_cast at hsum
  linarith [(mem_sinePermContBox.mp hxy).1.1]

/-- Global upper bound `sinePermBench u v w x y ≤ sinePermMaxVal` across all discrete token triples
`(u, v, w)` and continuous pairs `(x, y) ∈ sinePermContBox`. -/
theorem sinePermBench_le_sinePermMaxVal (u v w : SinePermToken) {x y : ℝ}
    (hxy : (x, y) ∈ sinePermContBox) :
    sinePermBench u v w x y ≤ sinePermMaxVal := by
  rw [sinePermBench_def]
  exact sinePermKernel_le_sinePermMaxVal (shifted_arg_nonneg u v w hxy) y

/-- `sinePermMaxVal = (5 + √26) / 2` is the greatest value of `sinePermBench` over the product of
`SinePermToken^3` and `sinePermContBox`. -/
theorem isGreatest_sinePermBench :
    IsGreatest
      {val | ∃ (u v w : SinePermToken) (xy : ℝ × ℝ),
        xy ∈ sinePermContBox ∧ val = sinePermBench u v w xy.1 xy.2}
      sinePermMaxVal := by
  refine ⟨⟨token7, token13, token10, (sinePermOptX, sinePermOptY),
    sinePermOpt_mem_contBox, sinePermBench_opt.symm⟩, ?_⟩
  rintro _ ⟨u, v, w, ⟨x, y⟩, hxy, rfl⟩
  exact sinePermBench_le_sinePermMaxVal u v w hxy

/-- Unique discrete action and first continuous coordinate theorem: any feasible point
`(u, v, w, x, y)` with `(x, y) ∈ sinePermContBox` attaining `sinePermMaxVal` necessarily has
`u = token7`, `v = token13`, `w = token10`, and `x = sinePermOptX`. -/
theorem eq_opt_of_sinePermBench_eq_sinePermMaxVal {u v w : SinePermToken} {x y : ℝ}
    (hxy : (x, y) ∈ sinePermContBox) (hval : sinePermBench u v w x y = sinePermMaxVal) :
    u = token7 ∧ v = token13 ∧ w = token10 ∧ x = sinePermOptX := by
  rw [sinePermBench_def] at hval
  obtain ⟨hz_eq, _⟩ :=
    (sinePermKernel_eq_sinePermMaxVal_iff (shifted_arg_nonneg u v w hxy) y).mp hval
  have hx_low := (mem_sinePermContBox.mp hxy).1.1
  have hhigh := sqrt_twenty_six_lt_six
  have htriple : u = token7 ∧ v = token13 ∧ w = token10 := by
    by_contra hne
    have h6 : (6 : ℝ) ≤ (((permU u : ℤ) + (permV v : ℤ) + (permW w : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast six_le_perm_sum_of_ne hne
    push_cast at h6
    linarith
  rcases htriple with ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [permU_token7, val_token1, Int.cast_one, permV_token13, permW_token10] at hz_eq
  rw [sinePermOptX_def]
  linarith

/-! ### 5. Sharpness of Non-Uniqueness in the Second Continuous Coordinate `y` -/

/-- Secondary optimal continuous coordinate `y** = 4 - √((7 - √26)^2 / 5 - 1/2)` corresponding to
the secondary sine peak `5 π / 2` inside `[1/10, 5]`. -/
def sinePermAltOptY : ℝ := 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2)

theorem sinePermAltOptY_def :
    sinePermAltOptY = 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2) := by rfl

private lemma altOptY_radicand_bounds :
    0 < (7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2 ∧ (7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2 < 1 := by
  have h19 : 19 / 10 < 7 - Real.sqrt 26 := by linarith [sqrt_twenty_six_lt_fifty_one_tenths]
  have h2 : 7 - Real.sqrt 26 < 2 := by linarith [five_lt_sqrt_twenty_six]
  constructor <;> nlinarith

/-- The secondary pair `(sinePermOptX, sinePermAltOptY)` also belongs to `sinePermContBox`. -/
theorem sinePermAltOpt_mem_contBox : (sinePermOptX, sinePermAltOptY) ∈ sinePermContBox := by
  rw [mem_sinePermContBox]
  refine ⟨(mem_sinePermContBox.mp sinePermOpt_mem_contBox).1, ?_⟩
  rw [sinePermAltOptY_def]
  obtain ⟨hrad_pos, hrad_lt⟩ := altOptY_radicand_bounds
  have hsqrt_nonneg := Real.sqrt_nonneg ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2)
  have hsqrt_lt_one : Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2) < 1 :=
    (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq Real.sqrt_one
  exact ⟨by linarith, by linarith⟩

/-- The secondary maximizer `sinePermAltOptY` is strictly distinct from `sinePermOptY`, witnessing
that global optimality on `sinePermContBox` does not uniquely determine `y`. -/
theorem sinePermAltOptY_ne_sinePermOptY : sinePermAltOptY ≠ sinePermOptY := by
  rw [sinePermAltOptY_def, sinePermOptY_def]
  obtain ⟨hrad1_gt, _⟩ := optY_radicand_bounds
  obtain ⟨hrad2_pos, hrad2_lt⟩ := altOptY_radicand_bounds
  have hlt :
      Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2) <
        Real.sqrt ((7 - Real.sqrt 26) ^ 2 - 1 / 2) :=
    Real.sqrt_lt_sqrt hrad2_pos.le (by linarith)
  linarith

/-- Exact attainment of `sinePermMaxVal` at `(token7, token13, token10, sinePermOptX,
sinePermAltOptY)` via the secondary sine peak `5 π / 2 = 2 π + π / 2`. -/
theorem sinePermBench_altOpt :
    sinePermBench token7 token13 token10 sinePermOptX sinePermAltOptY = sinePermMaxVal := by
  rw [sinePermBench_def]
  have hz_eq :
      ((permU token7 : ℤ) : ℝ) + ((permV token13 : ℤ) : ℝ) + ((permW token10 : ℤ) : ℝ) +
          sinePermOptX = Real.sqrt 26 := by
    simp [sinePermOptX_def]; ring
  rw [hz_eq, sinePermKernel_eq_sinePermMaxVal_iff (Real.sqrt_nonneg 26) sinePermAltOptY]
  refine ⟨rfl, ?_⟩
  obtain ⟨hrad_pos, _⟩ := altOptY_radicand_bounds
  have hsq_rad : (sinePermAltOptY - 4) ^ 2 = (7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2 := by
    rw [sinePermAltOptY_def]
    have hsub : 4 - Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2) - 4 =
        -Real.sqrt ((7 - Real.sqrt 26) ^ 2 / 5 - 1 / 2) := by ring
    rw [hsub, neg_sq, Real.sq_sqrt hrad_pos.le]
  have hden : 2 * (sinePermAltOptY - 4) ^ 2 + 1 = 2 * (7 - Real.sqrt 26) ^ 2 / 5 := by linarith
  have h7_ne : 7 - Real.sqrt 26 ≠ 0 := by linarith [sqrt_twenty_six_lt_six]
  have hphase :
      (-Real.sqrt 26 + 7) ^ 2 * Real.pi / (2 * (sinePermAltOptY - 4) ^ 2 + 1) =
        Real.pi / 2 + 2 * Real.pi := by
    rw [hden]
    have hnum_eq : (-Real.sqrt 26 + 7) ^ 2 = (7 - Real.sqrt 26) ^ 2 := by ring
    rw [hnum_eq]
    field_simp [h7_ne]
    ring
  rw [hphase, Real.sin_add_two_pi, Real.sin_pi_div_two]

end Papers.arxiv_2405_20500.Optimization

end

end
