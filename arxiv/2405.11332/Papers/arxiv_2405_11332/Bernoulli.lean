module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11332.Defs
public import Papers.arxiv_2405_11332.Preliminaries
public import Papers.arxiv_2405_11332.ChainRule
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Deformed $(s,t)$-Bernoulli Difference Equations

This module formalizes Section 4.4 of `arXiv:2405.11332` under standard Lean axioms:

* The infinite-product Bernoulli factor `bernoulliProd` and substitution `bernoulliSub`, together
  with their telescoping finite-product evaluations (`bernoulliProd_eq`, `bernoulliSub_eq`) and
  $n = 2$ specializations (`bernoulliProd_two`, `bernoulliSub_two`).
* The $(s,t)$-derivative of the Bernoulli substitution (`stDeriv_bernoulliSub`), quotient
  identities (`bernoulliSub_mul_fibConstConj_eq`, `bernoulliSub_mul_fibConst_eq`), and exact
  equivalences transforming both Bernoulli equations into first-order linear $(s,t)$-difference
  equations (`bernoulli1_iff_linear`, `bernoulli2_iff_linear`, and their pantograph
  instantiations), together with the $y(0) \ne 1$ discrepancy witness
  `bernoulli1_y0_ne_one_counterexample`.
* Reconstruction formulas recovering $y(x)$ from $z(x)$: the one-step recursion
  (`bernoulli_reconstruct_step`), the $n = 2$ reciprocal formula (`bernoulli_reconstruct_two`),
  and the infinite-product reconstructions covering all four convergence regimes
  (`bernoulli_reconstruct_of_tendsto`, `bernoulli_reconstruct_tprod`,
  `bernoulli_reconstruct_case2`, `bernoulli_reconstruct_at_infty`).
* Example 9: the reciprocal transformation (`example9_transform_pow`, `example9_transform`) and
  explicit closed-form solutions (`example9_linear_solution`, `example9_solution`,
  `example9_solution_two`).
* The $u$-deformed $(s,t)$-Bernoulli difference equations (`uBernoulliSub`,
  `stDeriv_uBernoulliSub`, `uBernoulli1_iff_linear`, `uBernoulli2_iff_linear`, and the scaling
  discrepancy witness `uBernoulli1_literal_counterexample`).
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open scoped BigOperators

/-! ### Private algebraic and telescoping-product helpers -/

private theorem fibRatio_mul_fibConst_bernoulli {s t : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) :
    LucasSequence.fibRatio s t * LucasSequence.fibConst s t = LucasSequence.fibConstConj s t := by
  rw [LucasSequence.fibRatio_def]
  exact div_mul_cancel₀ _ hφ

private theorem hasProd_conditional_nat_iff {f : ℕ → ℂ} {a : ℂ} :
    HasProd f a (SummationFilter.conditional ℕ) ↔
      Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, f j) atTop (𝓝 a) := by
  rw [HasProd, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

private theorem prod_range_div_shift (a : ℕ → ℂ) {k N : ℕ} (hkN : k ≤ N)
    (ha : ∀ j : ℕ, a (k + j) ≠ 0) :
    ∏ j ∈ Finset.range N, (a j / a (k + j)) =
      (∏ j ∈ Finset.range k, a j) / ∏ j ∈ Finset.range k, a (N + j) := by
  rw [Finset.prod_div_distrib]
  have h1 : ∏ j ∈ Finset.range N, a j =
      (∏ j ∈ Finset.range k, a j) * ∏ j ∈ Finset.range (N - k), a (k + j) := by
    have hsplit := Finset.prod_range_add a k (N - k)
    rwa [Nat.add_sub_of_le hkN] at hsplit
  have h2 : ∏ j ∈ Finset.range N, a (k + j) =
      (∏ j ∈ Finset.range (N - k), a (k + j)) * ∏ j ∈ Finset.range k, a (N + j) := by
    have hsplit := Finset.prod_range_add (fun j ↦ a (k + j)) (N - k) k
    rw [Nat.sub_add_cancel hkN] at hsplit
    rw [hsplit]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  have hmid : (∏ j ∈ Finset.range (N - k), a (k + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha j
  rw [h1, h2, mul_comm (∏ j ∈ Finset.range (N - k), a (k + j)),
    mul_div_mul_right _ _ hmid]

private theorem prod_range_shift_div (a : ℕ → ℂ) {k N : ℕ} (hkN : k ≤ N)
    (ha : ∀ j : ℕ, a j ≠ 0) :
    ∏ j ∈ Finset.range N, (a (k + j) / a j) =
      (∏ j ∈ Finset.range k, a (N + j)) / ∏ j ∈ Finset.range k, a j := by
  have hinv := prod_range_div_shift a hkN (fun j ↦ ha (k + j))
  have hflip : ∏ j ∈ Finset.range N, (a (k + j) / a j) =
      (∏ j ∈ Finset.range N, (a j / a (k + j)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (inv_div _ _).symm
  rw [hflip, hinv, inv_div]

private theorem tendsto_prod_range_shift {q c : ℂ} (hq : ‖q‖ < 1) {y : ℂ → ℂ}
    (hy0 : ContinuousAt y 0) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range k, y (q ^ (N + j) * c)) atTop (𝓝 (y 0 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun N : ℕ ↦ y (q ^ (N + k) * c)) atTop (𝓝 (y 0)) := by
      have harg : Tendsto (fun N : ℕ ↦ q ^ (N + k) * c) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ q ^ N * (q ^ k * c)) atTop (𝓝 (0 * (q ^ k * c))) :=
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const (q ^ k * c)
        rw [zero_mul] at h1
        refine h1.congr fun N ↦ ?_
        rw [pow_add, mul_assoc]
      exact hy0.tendsto.comp harg
    have hmul := ih.mul hstep
    rw [← pow_succ] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [Finset.prod_range_succ]

private theorem tprod_div_shift_eq {q c : ℂ} (hq : ‖q‖ < 1) {y : ℂ → ℂ}
    (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (k : ℕ)
    (horb : ∀ j : ℕ, y (q ^ (k + j) * c) ≠ 0) :
    ∏'[SummationFilter.conditional ℕ] j : ℕ, (y (q ^ j * c) / y (q ^ (k + j) * c)) =
      (∏ j ∈ Finset.range k, y (q ^ j * c)) / y 0 ^ k := by
  apply HasProd.tprod_eq
  rw [hasProd_conditional_nat_iff]
  have hlim : Tendsto
      (fun N : ℕ ↦ (∏ j ∈ Finset.range k, y (q ^ j * c)) /
        ∏ j ∈ Finset.range k, y (q ^ (N + j) * c))
      atTop (𝓝 ((∏ j ∈ Finset.range k, y (q ^ j * c)) / y 0 ^ k)) :=
    tendsto_const_nhds.div (tendsto_prod_range_shift hq hy0 k) (pow_ne_zero k hyz)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (prod_range_div_shift (fun j ↦ y (q ^ j * c)) hN horb).symm

private theorem tprod_shift_div_eq {q c : ℂ} (hq : ‖q‖ < 1) {y : ℂ → ℂ}
    (hy0 : ContinuousAt y 0) (k : ℕ)
    (horb : ∀ j : ℕ, y (q ^ j * c) ≠ 0) :
    ∏'[SummationFilter.conditional ℕ] j : ℕ, (y (q ^ (k + j) * c) / y (q ^ j * c)) =
      y 0 ^ k / ∏ j ∈ Finset.range k, y (q ^ j * c) := by
  apply HasProd.tprod_eq
  rw [hasProd_conditional_nat_iff]
  have hlim : Tendsto
      (fun N : ℕ ↦ (∏ j ∈ Finset.range k, y (q ^ (N + j) * c)) /
        ∏ j ∈ Finset.range k, y (q ^ j * c))
      atTop (𝓝 (y 0 ^ k / ∏ j ∈ Finset.range k, y (q ^ j * c))) :=
    (tendsto_prod_range_shift hq hy0 k).div_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (prod_range_shift_div (fun j ↦ y (q ^ j * c)) hN horb).symm

private theorem fibConst_three_neg_two : LucasSequence.fibConst 3 (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := 3) (t := -2) (by norm_num)
  norm_num at h
  simpa using h

private theorem fibConstConj_three_neg_two : LucasSequence.fibConstConj 3 (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := 3) (t := -2) (by norm_num)
  norm_num at h
  simpa using h

private theorem fibRatio_three_neg_two : LucasSequence.fibRatio 3 (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_three_neg_two, fibConstConj_three_neg_two]

/-! ### Infinite-product Bernoulli factor and substitution -/

/-- The infinite-product Bernoulli nonlinearity factor
$\prod_{j=0}^\infty \frac{y(q^j \varphi_{s,t}^{n-1} x)}{y(q^{n+j} \varphi_{s,t}^{n-1} x)}$
appearing on the right-hand side of the deformed $(s,t)$-Bernoulli equations (Section 4.4). -/
noncomputable def bernoulliProd (s t : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∏'[SummationFilter.conditional ℕ] j : ℕ,
    y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) /
      y (LucasSequence.fibRatio s t ^ (n + j) * LucasSequence.fibConst s t ^ (n - 1) * x)

/-- The infinite-product Bernoulli substitution
$z(x) = \prod_{j=0}^\infty \frac{y(q^{n-1+j} \varphi_{s,t}^{n-2} x)}{y(q^j \varphi_{s,t}^{n-2} x)}$
(Section 4.4). -/
noncomputable def bernoulliSub (s t : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∏'[SummationFilter.conditional ℕ] j : ℕ,
    y (LucasSequence.fibRatio s t ^ (n - 1 + j) * LucasSequence.fibConst s t ^ (n - 2) * x) /
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) * x)

theorem bernoulliProd_def (s t : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    bernoulliProd s t n y x =
      ∏'[SummationFilter.conditional ℕ] j : ℕ,
        y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) /
          y (LucasSequence.fibRatio s t ^ (n + j) * LucasSequence.fibConst s t ^ (n - 1) * x) := by
  rfl

theorem bernoulliSub_def (s t : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    bernoulliSub s t n y x =
      ∏'[SummationFilter.conditional ℕ] j : ℕ,
        y (LucasSequence.fibRatio s t ^ (n - 1 + j) * LucasSequence.fibConst s t ^ (n - 2) * x) /
          y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) * x) := by
  rfl

/-- Telescoping evaluation of the Bernoulli infinite product:
$\prod_{j=0}^\infty \frac{y(q^j \varphi_{s,t}^{n-1} x)}{y(q^{n+j} \varphi_{s,t}^{n-1} x)} =
\left(\prod_{j=0}^{n-1} y(q^j \varphi_{s,t}^{n-1} x)\right) / y(0)^n$. -/
theorem bernoulliProd_eq {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ (n + j) * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    bernoulliProd s t n y x =
      (∏ j ∈ Finset.range n,
        y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x)) /
        y 0 ^ n := by
  rw [bernoulliProd_def]
  have h := tprod_div_shift_eq (c := LucasSequence.fibConst s t ^ (n - 1) * x) hq hy0 hyz n
    (fun j ↦ by simpa [mul_assoc] using horb j)
  simpa [mul_assoc] using h

/-- Telescoping evaluation of the Bernoulli substitution:
$z(x) = y(0)^{n-1} / \prod_{j=0}^{n-2} y(q^j \varphi_{s,t}^{n-2} x)$. -/
theorem bernoulliSub_eq {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) * x) ≠ 0) :
    bernoulliSub s t n y x =
      y 0 ^ (n - 1) /
        ∏ j ∈ Finset.range (n - 1),
          y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) * x) := by
  rw [bernoulliSub_def]
  have h := tprod_shift_div_eq (c := LucasSequence.fibConst s t ^ (n - 2) * x) hq hy0 (n - 1)
    (fun j ↦ by simpa [mul_assoc] using horb j)
  simpa [mul_assoc] using h

/-- Nonvanishing of `bernoulliProd` along a nonvanishing geometric orbit. -/
theorem bernoulliProd_ne_zero {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    bernoulliProd s t n y x ≠ 0 := by
  rw [bernoulliProd_eq hq n hy0 hyz x (fun j ↦ horb (n + j))]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb j) (pow_ne_zero n hyz)

/-- Nonvanishing of `bernoulliSub` along a nonvanishing geometric orbit. -/
theorem bernoulliSub_ne_zero {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) * x) ≠ 0) :
    bernoulliSub s t n y x ≠ 0 := by
  rw [bernoulliSub_eq hq n hy0 x horb]
  exact div_ne_zero (pow_ne_zero _ hyz) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb j)

/-- Specialization of `bernoulliProd` at $n = 2$:
$P(x) = y(\varphi_{s,t} x) y(\varphi'_{s,t} x) / y(0)^2$. -/
theorem bernoulliProd_two {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ (2 + j) * LucasSequence.fibConst s t * x) ≠ 0) :
    bernoulliProd s t 2 y x =
      y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x) / y 0 ^ 2 := by
  rw [bernoulliProd_eq hq 2 hy0 hyz x (by simpa using horb)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one,
    Nat.reduceSub]
  rw [fibRatio_mul_fibConst_bernoulli hφ]

/-- Specialization of `bernoulliSub` at $n = 2$: $z(x) = y(0) / y(x)$. -/
theorem bernoulliSub_two {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (x : ℂ)
    (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    bernoulliSub s t 2 y x = y 0 / y x := by
  rw [bernoulliSub_eq hq 2 hy0 x (by simpa using horb)]
  simp

/-- Specialization of `bernoulliSub` at $n = 2$ when $y(0) = 1$: $z(x) = 1 / y(x)$. -/
theorem bernoulliSub_two_of_zero_eq_one {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1) (x : ℂ)
    (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    bernoulliSub s t 2 y x = 1 / y x := by
  rw [bernoulliSub_two hq hy0 x horb, hy1]

/-! ### Derivative of $z(x)$ and transformation of the Bernoulli equations -/

private theorem bernoulliSub_at_fibConst_eq {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    bernoulliSub s t n y (LucasSequence.fibConst s t * x) =
      y 0 ^ (n - 1) /
        ∏ j ∈ Finset.range (n - 1),
          y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) := by
  have hpow : LucasSequence.fibConst s t ^ (n - 2) * LucasSequence.fibConst s t =
      LucasSequence.fibConst s t ^ (n - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have harg : ∀ j : ℕ,
      LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
          (LucasSequence.fibConst s t * x) =
        LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x := by
    intro j
    calc LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
            (LucasSequence.fibConst s t * x)
        = LucasSequence.fibRatio s t ^ j *
            (LucasSequence.fibConst s t ^ (n - 2) * LucasSequence.fibConst s t) * x := by ring
      _ = LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x := by
            rw [hpow]
  rw [bernoulliSub_eq hq n hy0 _ (fun j ↦ by rw [harg j]; exact horb j)]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [harg j]

private theorem bernoulliSub_at_fibConstConj_eq {s t : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    bernoulliSub s t n y (LucasSequence.fibConstConj s t * x) =
      y 0 ^ (n - 1) /
        ∏ j ∈ Finset.range (n - 1),
          y (LucasSequence.fibRatio s t ^ (j + 1) * LucasSequence.fibConst s t ^ (n - 1) * x) := by
  have hpow : LucasSequence.fibConst s t ^ (n - 2) * LucasSequence.fibConst s t =
      LucasSequence.fibConst s t ^ (n - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have harg : ∀ j : ℕ,
      LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
          (LucasSequence.fibConstConj s t * x) =
        LucasSequence.fibRatio s t ^ (j + 1) * LucasSequence.fibConst s t ^ (n - 1) * x := by
    intro j
    rw [← fibRatio_mul_fibConst_bernoulli hφ, pow_succ]
    calc LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
            (LucasSequence.fibRatio s t * LucasSequence.fibConst s t * x)
        = (LucasSequence.fibRatio s t ^ j * LucasSequence.fibRatio s t) *
            (LucasSequence.fibConst s t ^ (n - 2) * LucasSequence.fibConst s t) * x := by ring
      _ = LucasSequence.fibRatio s t ^ j * LucasSequence.fibRatio s t *
            LucasSequence.fibConst s t ^ (n - 1) * x := by rw [hpow]
  rw [bernoulliSub_eq hq n hy0 _ (fun j ↦ by rw [harg j]; exact horb (j + 1))]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [harg j]

/-- Quotient identity $y(\varphi_{s,t}^{n-1} x) / P(x) = y(0) z(\varphi'_{s,t} x)$. -/
theorem bernoulliSub_mul_fibConstConj_eq {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    y (LucasSequence.fibConst s t ^ (n - 1) * x) / bernoulliProd s t n y x =
      y 0 * bernoulliSub s t n y (LucasSequence.fibConstConj s t * x) := by
  rw [bernoulliProd_eq hq n hy0 hyz x (fun j ↦ horb (n + j)),
    bernoulliSub_at_fibConstConj_eq hφ hq hn hy0 x horb]
  have hsplit : ∏ j ∈ Finset.range n,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) =
      y (LucasSequence.fibConst s t ^ (n - 1) * x) *
        ∏ j ∈ Finset.range (n - 1),
          y (LucasSequence.fibRatio s t ^ (j + 1) * LucasSequence.fibConst s t ^ (n - 1) * x) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, Finset.prod_range_succ']
    simp [mul_comm]
  have hpow : y 0 ^ n = y 0 * y 0 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ, mul_comm]
  have hy_first : y (LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0 := by
    simpa using horb 0
  have hprod_ne : (∏ j ∈ Finset.range (n - 1),
      y (LucasSequence.fibRatio s t ^ (j + 1) * LucasSequence.fibConst s t ^ (n - 1) * x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb (j + 1)
  rw [hsplit, hpow]
  field_simp [hy_first, hprod_ne, hyz]

/-- Quotient identity $y(\varphi'_{s,t}{}^{n-1} x) / P(x) = y(0) z(\varphi_{s,t} x)$. -/
theorem bernoulliSub_mul_fibConst_eq {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    y (LucasSequence.fibConstConj s t ^ (n - 1) * x) / bernoulliProd s t n y x =
      y 0 * bernoulliSub s t n y (LucasSequence.fibConst s t * x) := by
  rw [bernoulliProd_eq hq n hy0 hyz x (fun j ↦ horb (n + j)),
    bernoulliSub_at_fibConst_eq hq hn hy0 x horb]
  have hlast : LucasSequence.fibRatio s t ^ (n - 1) * LucasSequence.fibConst s t ^ (n - 1) =
      LucasSequence.fibConstConj s t ^ (n - 1) := by
    rw [← mul_pow, fibRatio_mul_fibConst_bernoulli hφ]
  set P := ∏ j ∈ Finset.range (n - 1),
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x)
  have hsplit : ∏ j ∈ Finset.range n,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) =
      P * y (LucasSequence.fibConstConj s t ^ (n - 1) * x) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hn1]
    rw [Finset.prod_range_succ, hlast]
  have hpow : y 0 ^ n = y 0 * y 0 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ, mul_comm]
  have hy_last : y (LucasSequence.fibConstConj s t ^ (n - 1) * x) ≠ 0 := by
    rw [← hlast]; exact horb (n - 1)
  have hprod_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb j
  rw [hsplit, hpow]
  field_simp [hy_last, hprod_ne, hyz]

/-- $(s,t)$-derivative of the Bernoulli substitution $z(x)$ (Section 4.4):
$\mathbf{D}_{s,t} z(x) = -(\{n-1\}_{s,t} / y(0)) \,
D_{\varphi^{n-1}, \varphi'^{n-1}} y(x) / P(x)$. -/
theorem stDeriv_bernoulliSub {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    stDeriv s t (bernoulliSub s t n y) x =
      -(stNum s t (n - 1) / y 0) *
        pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
          (LucasSequence.fibConstConj s t ^ (n - 1)) y x /
        bernoulliProd s t n y x := by
  have h1 := bernoulliSub_mul_fibConst_eq hφ hq hn hy0 hyz x horb
  have h2 := bernoulliSub_mul_fibConstConj_eq hφ hq hn hy0 hyz x horb
  have hzφ : bernoulliSub s t n y (LucasSequence.fibConst s t * x) =
      y (LucasSequence.fibConstConj s t ^ (n - 1) * x) / (y 0 * bernoulliProd s t n y x) := by
    rw [mul_comm (y 0), ← div_div, h1, mul_div_cancel_left₀ _ hyz]
  have hzφ' : bernoulliSub s t n y (LucasSequence.fibConstConj s t * x) =
      y (LucasSequence.fibConst s t ^ (n - 1) * x) / (y 0 * bernoulliProd s t n y x) := by
    rw [mul_comm (y 0), ← div_div, h2, mul_div_cancel_left₀ _ hyz]
  have hP : bernoulliProd s t n y x ≠ 0 := bernoulliProd_ne_zero hq n hy0 hyz x horb
  have hsub : LucasSequence.fibConst s t - LucasSequence.fibConstConj s t ≠ 0 :=
    LucasSequence.fibConst_sub_fibConstConj_ne_zero hdisc
  have hnum_ne : stNum s t (n - 1) ≠ 0 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1]
    exact stNum_succ_ne_zero hφ hdisc hq (n - 2)
  have hsub_pow : LucasSequence.fibConst s t ^ (n - 1) -
      LucasSequence.fibConstConj s t ^ (n - 1) ≠ 0 := by
    intro heq
    rw [stNum_eq_binet hdisc (n - 1), heq, zero_div] at hnum_ne
    exact hnum_ne rfl
  rw [stDeriv_of_ne_zero hφ _ hx, hzφ, hzφ', pqDeriv_of_ne_zero hx, stNum_eq_binet hdisc (n - 1)]
  field_simp [hsub, hsub_pow, hx, hyz, hP]
  ring

/-- Exact derivative formula $\mathbf{D}_{s,t} z(x) =
-\{n-1\}_{s,t} D_{\varphi^{n-1}, \varphi'^{n-1}} y(x) / P(x)$ when $y(0) = 1$. -/
theorem stDeriv_bernoulliSub_of_zero_eq_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    stDeriv s t (bernoulliSub s t n y) x =
      -stNum s t (n - 1) *
        pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
          (LucasSequence.fibConstConj s t ^ (n - 1)) y x /
        bernoulliProd s t n y x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  rw [stDeriv_bernoulliSub hφ hdisc hq hn hy0 hyz hx horb, hy1, div_one]

/-- Exact transformation of the first $(s,t)$-Bernoulli equation into a linear first-order
$(s,t)$-difference equation for $z(x) = \mathrm{bernoulliSub}_{s,t,n}(y)(x)$ with arbitrary
coefficient function $K(x)$ (Section 4.4). -/
theorem bernoulli1_iff_linear {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (K β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
        K x * y (LucasSequence.fibConst s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConstConj s t * x)) =
      β x := by
  have hP : bernoulliProd s t n y x ≠ 0 := bernoulliProd_ne_zero hq n hy0 hyz x horb
  have hnum_ne : stNum s t (n - 1) ≠ 0 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1]
    exact stNum_succ_ne_zero hφ hdisc hq (n - 2)
  have hderiv := stDeriv_bernoulliSub hφ hdisc hq hn hy0 hyz hx horb
  have hquot := bernoulliSub_mul_fibConstConj_eq hφ hq hn hy0 hyz x horb
  have hdiv : (pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
      K x * y (LucasSequence.fibConst s t ^ (n - 1) * x)) / bernoulliProd s t n y x =
      y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConstConj s t * x)) := by
    rw [add_div, mul_div_assoc, hquot, hderiv]
    field_simp [hnum_ne, hyz, hP]
  rw [← hdiv, div_eq_iff hP]

/-- Exact transformation of the first $(s,t)$-Bernoulli equation when $y(0) = 1$. -/
theorem bernoulli1_iff_linear_of_zero_eq_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1) (K β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
        K x * y (LucasSequence.fibConst s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    -(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConstConj s t * x) =
      β x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  simpa [hy1] using bernoulli1_iff_linear hφ hdisc hq hn hy0 hyz K β hx horb

/-- Instantiation of `bernoulli1_iff_linear` to the $(s,t)$-pantograph integrating-factor
coefficient of Section 4.4. -/
theorem bernoulli1_pantograph_iff_linear {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    (η a b u : ℂ) (A α β : ℂ → ℂ) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
      (α x *
        (a * stPantographCompAt s t η a b u A x +
          b * stPantographCompAt s t η a b u (fun r ↦ u * A r) x) /
        stPantographCompAt s t η a b u A (LucasSequence.fibConst s t * x)) *
        y (LucasSequence.fibConst s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
      (α x *
        (a * stPantographCompAt s t η a b u A x +
          b * stPantographCompAt s t η a b u (fun r ↦ u * A r) x) /
        stPantographCompAt s t η a b u A (LucasSequence.fibConst s t * x)) *
        bernoulliSub s t n y (LucasSequence.fibConstConj s t * x)) =
      β x :=
  bernoulli1_iff_linear hφ hdisc hq hn hy0 hyz
    (fun r ↦ α r *
      (a * stPantographCompAt s t η a b u A r +
        b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r) /
      stPantographCompAt s t η a b u A (LucasSequence.fibConst s t * r))
    β hx horb

/-- Exact transformation of the second $(s,t)$-Bernoulli equation (with $\varphi'_{s,t}{}^{n-1} x$)
into a linear first-order $(s,t)$-difference equation for $z(x)$ (Section 4.4). -/
theorem bernoulli2_iff_linear {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (K β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
        K x * y (LucasSequence.fibConstConj s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConst s t * x)) =
      β x := by
  have hP : bernoulliProd s t n y x ≠ 0 := bernoulliProd_ne_zero hq n hy0 hyz x horb
  have hnum_ne : stNum s t (n - 1) ≠ 0 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1]
    exact stNum_succ_ne_zero hφ hdisc hq (n - 2)
  have hderiv := stDeriv_bernoulliSub hφ hdisc hq hn hy0 hyz hx horb
  have hquot := bernoulliSub_mul_fibConst_eq hφ hq hn hy0 hyz x horb
  have hdiv : (pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
      K x * y (LucasSequence.fibConstConj s t ^ (n - 1) * x)) / bernoulliProd s t n y x =
      y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConst s t * x)) := by
    rw [add_div, mul_div_assoc, hquot, hderiv]
    field_simp [hnum_ne, hyz, hP]
  rw [← hdiv, div_eq_iff hP]

/-- Exact transformation of the second $(s,t)$-Bernoulli equation when $y(0) = 1$. -/
theorem bernoulli2_iff_linear_of_zero_eq_one {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1) (K β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
        K x * y (LucasSequence.fibConstConj s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    -(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
        K x * bernoulliSub s t n y (LucasSequence.fibConst s t * x) =
      β x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  simpa [hy1] using bernoulli2_iff_linear hφ hdisc hq hn hy0 hyz K β hx horb

/-- Instantiation of `bernoulli2_iff_linear` to the $(s,t)$-pantograph integrating-factor
coefficient of Section 4.4. -/
theorem bernoulli2_pantograph_iff_linear {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    (η a b u : ℂ) (A α β : ℂ → ℂ) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * x) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) y x +
      (α x *
        (a * stPantographCompAt s t η a b u A x +
          b * stPantographCompAt s t η a b u (fun r ↦ u * A r) x) /
        stPantographCompAt s t η a b u A (LucasSequence.fibConstConj s t * x)) *
        y (LucasSequence.fibConstConj s t ^ (n - 1) * x) =
      β x * bernoulliProd s t n y x ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (bernoulliSub s t n y) x +
      (α x *
        (a * stPantographCompAt s t η a b u A x +
          b * stPantographCompAt s t η a b u (fun r ↦ u * A r) x) /
        stPantographCompAt s t η a b u A (LucasSequence.fibConstConj s t * x)) *
        bernoulliSub s t n y (LucasSequence.fibConst s t * x)) =
      β x :=
  bernoulli2_iff_linear hφ hdisc hq hn hy0 hyz
    (fun r ↦ α r *
      (a * stPantographCompAt s t η a b u A r +
        b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r) /
      stPantographCompAt s t η a b u A (LucasSequence.fibConstConj s t * r))
    β hx horb

/-- Counterexample showing that when $y(0) \ne 1$, the unweighted transformed equation omits the
factor $y(0)$: for $s = 3$, $t = -2$ ($\varphi = 2$, $\varphi' = 1$, $q = 1/2$), $n = 2$,
$y \equiv 2$, $K \equiv 1$, $\beta \equiv 2$, and $x = 1$, the Bernoulli equation holds while the
unweighted linear equation evaluates to $1 \ne 2$. -/
theorem bernoulli1_y0_ne_one_counterexample :
    let y : ℂ → ℂ := fun _ ↦ 2
    let K : ℂ → ℂ := fun _ ↦ 1
    let β : ℂ → ℂ := fun _ ↦ 2
    (pqDeriv (LucasSequence.fibConst 3 (-2) ^ 1) (LucasSequence.fibConstConj 3 (-2) ^ 1) y 1 +
      K 1 * y (LucasSequence.fibConst 3 (-2) ^ 1 * 1) =
        β 1 * bernoulliProd 3 (-2) 2 y 1) ∧
    (-(1 / stNum 3 (-2) 1) * stDeriv 3 (-2) (bernoulliSub 3 (-2) 2 y) 1 +
      K 1 * bernoulliSub 3 (-2) 2 y (LucasSequence.fibConstConj 3 (-2) * 1) ≠ β 1) := by
  have hφ : LucasSequence.fibConst 3 (-2) ≠ 0 := by rw [fibConst_three_neg_two]; norm_num
  have hq : ‖LucasSequence.fibRatio 3 (-2)‖ < 1 := by
    rw [fibRatio_three_neg_two]; norm_num
  have hP : bernoulliProd 3 (-2) 2 (fun _ ↦ 2) 1 = 1 := by
    rw [bernoulliProd_two hφ hq continuousAt_const (by norm_num) 1 (fun _ ↦ by norm_num)]
    norm_num
  have hz : bernoulliSub 3 (-2) 2 (fun _ ↦ 2) = fun _ ↦ 1 := by
    ext r
    rw [bernoulliSub_two hq continuousAt_const r (fun _ ↦ by norm_num)]
    norm_num
  constructor
  · rw [hP, pqDeriv_of_ne_zero (one_ne_zero)]
    norm_num
  · rw [hz, stDeriv_const, stNum_one]
    norm_num

/-! ### Reconstruction of $y(x)$ from $z(x)$ -/

/-- One-step reconstruction formula (Section 4.4):
$y(x) = y(q^{n-1} x) \frac{z(q x / \varphi_{s,t}^{n-2})}{z(x / \varphi_{s,t}^{n-2})}$.
The factor $y(0)^{n-1}$ cancels identically, so this holds for all $y(0) \ne 0$. -/
theorem bernoulli_reconstruct_step {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (n : ℕ)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    y x = y (LucasSequence.fibRatio s t ^ (n - 1) * x) *
      (bernoulliSub s t n y
          (LucasSequence.fibRatio s t * x / LucasSequence.fibConst s t ^ (n - 2)) /
        bernoulliSub s t n y (x / LucasSequence.fibConst s t ^ (n - 2))) := by
  have hφn : LucasSequence.fibConst s t ^ (n - 2) ≠ 0 := pow_ne_zero _ hφ
  have harg1 : ∀ j : ℕ,
      LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
          (x / LucasSequence.fibConst s t ^ (n - 2)) =
        LucasSequence.fibRatio s t ^ j * x := by
    intro j; field_simp [hφn]
  have harg2 : ∀ j : ℕ,
      LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 2) *
          (LucasSequence.fibRatio s t * x / LucasSequence.fibConst s t ^ (n - 2)) =
        LucasSequence.fibRatio s t ^ (j + 1) * x := by
    intro j
    rw [pow_succ]
    field_simp [hφn]
  have hz1 : bernoulliSub s t n y (x / LucasSequence.fibConst s t ^ (n - 2)) =
      y 0 ^ (n - 1) / ∏ j ∈ Finset.range (n - 1), y (LucasSequence.fibRatio s t ^ j * x) := by
    rw [bernoulliSub_eq hq n hy0 _ (fun j ↦ by rw [harg1 j]; exact horb j)]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [harg1 j]
  have hz2 : bernoulliSub s t n y
        (LucasSequence.fibRatio s t * x / LucasSequence.fibConst s t ^ (n - 2)) =
      y 0 ^ (n - 1) /
        ∏ j ∈ Finset.range (n - 1), y (LucasSequence.fibRatio s t ^ (j + 1) * x) := by
    rw [bernoulliSub_eq hq n hy0 _ (fun j ↦ by rw [harg2 j]; exact horb (j + 1))]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [harg2 j]
  set P1 := ∏ j ∈ Finset.range (n - 1), y (LucasSequence.fibRatio s t ^ j * x)
  set P2 := ∏ j ∈ Finset.range (n - 1), y (LucasSequence.fibRatio s t ^ (j + 1) * x)
  have hrel : P1 * y (LucasSequence.fibRatio s t ^ (n - 1) * x) = y x * P2 := by
    have hL := Finset.prod_range_succ (fun j ↦ y (LucasSequence.fibRatio s t ^ j * x)) (n - 1)
    have hR := Finset.prod_range_succ' (fun j ↦ y (LucasSequence.fibRatio s t ^ j * x)) (n - 1)
    dsimp only [P1, P2]
    rw [← hL, hR]
    simp [mul_comm]
  have hy0_pow : y 0 ^ (n - 1) ≠ 0 := pow_ne_zero _ hyz
  have hprod1 : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb j
  have hprod2 : P2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ horb (j + 1)
  rw [hz1, hz2]
  field_simp [hy0_pow, hprod1, hprod2]
  linear_combination -hrel

/-- Exact reconstruction for $n = 2$: $y(x) = y(0) / z(x)$. -/
theorem bernoulli_reconstruct_two {s t : ℂ} (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    y x = y 0 / bernoulliSub s t 2 y x := by
  rw [bernoulliSub_two hq hy0 x horb, div_div_cancel₀ hyz]

/-- Exact reconstruction for $n = 2$ when $y(0) = 1$: $y(x) = 1 / z(x)$. -/
theorem bernoulli_reconstruct_two_of_zero_eq_one {s t : ℂ}
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1)
    (x : ℂ) (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    y x = 1 / bernoulliSub s t 2 y x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  rw [bernoulli_reconstruct_two hq hy0 hyz x horb, hy1]

/-- General telescoping reconstruction from any one-step relation and orbit limit
$y(q^{N m} x) \to L \ne 0$:
$y(x) = L \prod_{i=0}^\infty z(q^{i m + 1} x / \varphi^{m - 1}) / z(q^{i m} x / \varphi^{m - 1})$.
Covers all infinite-product convergence regimes (Cases 1, 2, and 4 of Section 4.4). -/
theorem bernoulli_reconstruct_of_tendsto {q φ x L : ℂ} (m : ℤ) {y z : ℂ → ℂ}
    (hL : L ≠ 0)
    (hy : ∀ i : ℕ, y (q ^ ((i : ℤ) * m) * x) ≠ 0)
    (hstep : ∀ i : ℕ,
      y (q ^ ((i : ℤ) * m) * x) =
        y (q ^ (((i + 1 : ℕ) : ℤ) * m) * x) *
          (z (q ^ ((i : ℤ) * m + 1) * x / φ ^ (m - 1)) /
            z (q ^ ((i : ℤ) * m) * x / φ ^ (m - 1))))
    (htend : Tendsto (fun N : ℕ ↦ y (q ^ ((N : ℤ) * m) * x)) atTop (𝓝 L)) :
    y x = L * ∏'[SummationFilter.conditional ℕ] i : ℕ,
      (z (q ^ ((i : ℤ) * m + 1) * x / φ ^ (m - 1)) /
        z (q ^ ((i : ℤ) * m) * x / φ ^ (m - 1))) := by
  have hpart : ∀ N : ℕ,
      ∏ i ∈ Finset.range N,
        (z (q ^ ((i : ℤ) * m + 1) * x / φ ^ (m - 1)) /
          z (q ^ ((i : ℤ) * m) * x / φ ^ (m - 1))) =
      y x / y (q ^ ((N : ℤ) * m) * x) := by
    intro N
    induction N with
    | zero =>
      have hyx : y x ≠ 0 := by simpa using hy 0
      simp [div_self hyx]
    | succ N ih =>
      rw [Finset.prod_range_succ, ih]
      have hratio : z (q ^ ((N : ℤ) * m + 1) * x / φ ^ (m - 1)) /
            z (q ^ ((N : ℤ) * m) * x / φ ^ (m - 1)) =
          y (q ^ ((N : ℤ) * m) * x) / y (q ^ (((N + 1 : ℕ) : ℤ) * m) * x) :=
        eq_div_of_mul_eq (hy (N + 1)) (by rw [mul_comm]; exact (hstep N).symm)
      rw [hratio, div_mul_div_cancel₀ (hy N)]
  have hhas : HasProd
      (fun i : ℕ ↦ z (q ^ ((i : ℤ) * m + 1) * x / φ ^ (m - 1)) /
        z (q ^ ((i : ℤ) * m) * x / φ ^ (m - 1)))
      (y x / L) (SummationFilter.conditional ℕ) := by
    rw [hasProd_conditional_nat_iff]
    refine (tendsto_const_nhds.div htend hL).congr fun N ↦ (hpart N).symm
  rw [hhas.tprod_eq, mul_div_cancel₀ _ hL]

/-- Infinite-product reconstruction for $|q| < 1$ and $n \ge 2$ (Case 1 of Section 4.4):
$y(x) = y(0) \prod_{i=0}^\infty z(q^{i(n-1)+1} x / \varphi^{n-2}) /
z(q^{i(n-1)} x / \varphi^{n-2})$. -/
theorem bernoulli_reconstruct_tprod {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {n : ℕ} (hn : 2 ≤ n)
    {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0) (x : ℂ)
    (horb : ∀ j : ℕ, y (LucasSequence.fibRatio s t ^ j * x) ≠ 0) :
    y x = y 0 * ∏'[SummationFilter.conditional ℕ] i : ℕ,
      (bernoulliSub s t n y
          (LucasSequence.fibRatio s t ^ (i * (n - 1) + 1) * x /
            LucasSequence.fibConst s t ^ (n - 2)) /
        bernoulliSub s t n y
          (LucasSequence.fibRatio s t ^ (i * (n - 1)) * x /
            LucasSequence.fibConst s t ^ (n - 2))) := by
  have hm_pos : 0 < n - 1 := by omega
  have hqm : ‖LucasSequence.fibRatio s t ^ (n - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hm_pos.ne'
  have htend : Tendsto
      (fun N : ℕ ↦ y (LucasSequence.fibRatio s t ^ ((N : ℤ) * ((n - 1 : ℕ) : ℤ)) * x))
      atTop (𝓝 (y 0)) := by
    have harg : Tendsto
        (fun N : ℕ ↦ (LucasSequence.fibRatio s t ^ (n - 1)) ^ N * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqm).mul_const x
    refine (hy0.tendsto.comp harg).congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm ((n - 1 : ℕ) : ℤ)]
  have hstep : ∀ i : ℕ,
      y (LucasSequence.fibRatio s t ^ ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) * x) =
        y (LucasSequence.fibRatio s t ^ (((i + 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ)) * x) *
          (bernoulliSub s t n y
              (LucasSequence.fibRatio s t ^ ((i : ℤ) * ((n - 1 : ℕ) : ℤ) + 1) * x /
                LucasSequence.fibConst s t ^ (((n - 1 : ℕ) : ℤ) - 1)) /
            bernoulliSub s t n y
              (LucasSequence.fibRatio s t ^ ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) * x /
                LucasSequence.fibConst s t ^ (((n - 1 : ℕ) : ℤ) - 1))) := by
    intro i
    have hbase := bernoulli_reconstruct_step hφ hq n hy0 hyz
      (LucasSequence.fibRatio s t ^ (i * (n - 1)) * x)
      (fun j ↦ by
        have hrew : LucasSequence.fibRatio s t ^ j *
              (LucasSequence.fibRatio s t ^ (i * (n - 1)) * x) =
            LucasSequence.fibRatio s t ^ (j + i * (n - 1)) * x := by
          rw [pow_add, mul_assoc]
        rw [hrew]; exact horb _)
    have hexp1 : ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) = ((i * (n - 1) : ℕ) : ℤ) := by push_cast; rfl
    have hexp2 : (((i + 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ)) =
        (((n - 1) + i * (n - 1) : ℕ) : ℤ) := by
      push_cast; ring
    have hexp3 : ((i : ℤ) * ((n - 1 : ℕ) : ℤ) + 1) = ((i * (n - 1) + 1 : ℕ) : ℤ) := by
      push_cast; rfl
    have hφexp : (((n - 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) := by omega
    rw [hexp3, hexp1, hexp2, hφexp, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    have hm1 : LucasSequence.fibRatio s t ^ (n - 1) *
          (LucasSequence.fibRatio s t ^ (i * (n - 1)) * x) =
        LucasSequence.fibRatio s t ^ ((n - 1) + i * (n - 1)) * x := by
      rw [pow_add, mul_assoc]
    have hm2 : LucasSequence.fibRatio s t * (LucasSequence.fibRatio s t ^ (i * (n - 1)) * x) =
        LucasSequence.fibRatio s t ^ (i * (n - 1) + 1) * x := by
      rw [pow_succ]; ring
    simpa [hm1, hm2] using hbase
  have hhy : ∀ i : ℕ,
      y (LucasSequence.fibRatio s t ^ ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) * x) ≠ 0 := by
    intro i
    have hexp : ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) = ((i * (n - 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hexp, zpow_natCast]
    exact horb _
  have hgen := bernoulli_reconstruct_of_tendsto (φ := LucasSequence.fibConst s t)
    ((n - 1 : ℕ) : ℤ) hyz hhy hstep htend
  refine hgen.trans ?_
  congr 1
  refine tprod_congr fun i ↦ ?_
  have hexp1 : ((i : ℤ) * ((n - 1 : ℕ) : ℤ)) = ((i * (n - 1) : ℕ) : ℤ) := by push_cast; rfl
  have hexp3 : ((i : ℤ) * ((n - 1 : ℕ) : ℤ) + 1) = ((i * (n - 1) + 1 : ℕ) : ℤ) := by
    push_cast; rfl
  have hφexp : (((n - 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) := by omega
  rw [hexp3, hexp1, hφexp, zpow_natCast, zpow_natCast, zpow_natCast]

/-- Infinite-product reconstruction for $|q| > 1$ and $n < 1$ (Case 2 of Section 4.4):
$y(x) = y(0) \prod_{i=0}^\infty z(q^{i(n-1)+1} x / \varphi^{n-2}) /
z(q^{i(n-1)} x / \varphi^{n-2})$. -/
theorem bernoulli_reconstruct_case2 {q φ x : ℂ} (hq : 1 < ‖q‖) {n : ℤ} (hn : n < 1)
    {y z : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    (hy : ∀ i : ℕ, y (q ^ ((i : ℤ) * (n - 1)) * x) ≠ 0)
    (hstep : ∀ i : ℕ,
      y (q ^ ((i : ℤ) * (n - 1)) * x) =
        y (q ^ (((i + 1 : ℕ) : ℤ) * (n - 1)) * x) *
          (z (q ^ ((i : ℤ) * (n - 1) + 1) * x / φ ^ (n - 2)) /
            z (q ^ ((i : ℤ) * (n - 1)) * x / φ ^ (n - 2)))) :
    y x = y 0 * ∏'[SummationFilter.conditional ℕ] i : ℕ,
      (z (q ^ ((i : ℤ) * (n - 1) + 1) * x / φ ^ (n - 2)) /
        z (q ^ ((i : ℤ) * (n - 1)) * x / φ ^ (n - 2))) := by
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hq; linarith
  have hqm : ‖q ^ (n - 1)‖ < 1 := by
    rw [norm_zpow]
    have hpos : 0 < (1 - n).toNat := by omega
    have hneg : n - 1 = -((1 - n).toNat : ℤ) := by omega
    rw [hneg, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq hpos.ne')
  have htend : Tendsto (fun N : ℕ ↦ y (q ^ ((N : ℤ) * (n - 1)) * x)) atTop (𝓝 (y 0)) := by
    have harg : Tendsto (fun N : ℕ ↦ (q ^ (n - 1)) ^ N * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqm).mul_const x
    refine (hy0.tendsto.comp harg).congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm (n - 1)]
  have hsub : (n - 1) - 1 = n - 2 := by ring
  simpa [hsub] using bernoulli_reconstruct_of_tendsto (φ := φ) (n - 1) hyz hy
    (by simpa [hsub] using hstep) htend

/-- Infinite-product reconstruction in the $|q^{n-1}| > 1$ regime (Case 4 of Section 4.4) when
$y(r) \to L \ne 0$ as $r \to \infty$:
$y(x) = L \prod_{i=0}^\infty z(q^{i(n-1)+1} x / \varphi^{n-2}) /
z(q^{i(n-1)} x / \varphi^{n-2})$. -/
theorem bernoulli_reconstruct_at_infty {q φ x L : ℂ} {n : ℤ} (hqn : 1 < ‖q ^ (n - 1)‖)
    (hx : x ≠ 0) {y z : ℂ → ℂ} (hL : L ≠ 0) (hyinf : Tendsto y (cocompact ℂ) (𝓝 L))
    (hy : ∀ i : ℕ, y (q ^ ((i : ℤ) * (n - 1)) * x) ≠ 0)
    (hstep : ∀ i : ℕ,
      y (q ^ ((i : ℤ) * (n - 1)) * x) =
        y (q ^ (((i + 1 : ℕ) : ℤ) * (n - 1)) * x) *
          (z (q ^ ((i : ℤ) * (n - 1) + 1) * x / φ ^ (n - 2)) /
            z (q ^ ((i : ℤ) * (n - 1)) * x / φ ^ (n - 2)))) :
    y x = L * ∏'[SummationFilter.conditional ℕ] i : ℕ,
      (z (q ^ ((i : ℤ) * (n - 1) + 1) * x / φ ^ (n - 2)) /
        z (q ^ ((i : ℤ) * (n - 1)) * x / φ ^ (n - 2))) := by
  have hdist : Tendsto (fun N : ℕ ↦ dist (q ^ ((N : ℤ) * (n - 1)) * x) 0) atTop atTop := by
    have hpow : Tendsto (fun N : ℕ ↦ ‖q ^ (n - 1)‖ ^ N * ‖x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hqn).atTop_mul_const (norm_pos_iff.mpr hx)
    refine hpow.congr fun N ↦ ?_
    rw [dist_zero_right, norm_mul, ← norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm (n - 1)]
  have htend : Tendsto (fun N : ℕ ↦ y (q ^ ((N : ℤ) * (n - 1)) * x)) atTop (𝓝 L) :=
    hyinf.comp (tendsto_cocompact_of_tendsto_dist_comp_atTop 0 hdist)
  have hsub : (n - 1) - 1 = n - 2 := by ring
  simpa [hsub] using bernoulli_reconstruct_of_tendsto (φ := φ) (n - 1) hL hy
    (by simpa [hsub] using hstep) htend

/-! ### Example 9 -/

/-- Reciprocal transformation for Example 9 (general exponent $m \in \mathbb{N}$):
for $z(r) = y(r)^{-1}$,
$\mathbf{D}_{s,t} y(x) + y(\varphi_{s,t} x) = x^m y(\varphi_{s,t} x) y(\varphi'_{s,t} x) \iff
\mathbf{D}_{s,t} z(x) - z(\varphi'_{s,t} x) = -x^m$. -/
theorem example9_transform_pow {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (y : ℂ → ℂ) (m : ℕ) {x : ℂ} (hx : x ≠ 0)
    (h1 : y (LucasSequence.fibConst s t * x) ≠ 0)
    (h2 : y (LucasSequence.fibConstConj s t * x) ≠ 0) :
    stDeriv s t y x + y (LucasSequence.fibConst s t * x) =
      x ^ m * y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x) ↔
    stDeriv s t (fun r ↦ (y r)⁻¹) x - (y (LucasSequence.fibConstConj s t * x))⁻¹ = -x ^ m := by
  have hinv : stDeriv s t (fun r ↦ (y r)⁻¹) x =
      -stDeriv s t y x /
        (y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x)) := by
    have hqinv := QCalculus.qDeriv_inv (LucasSequence.fibRatio s t) y (mul_ne_zero hφ hx) h1
      (by rwa [← mul_assoc, fibRatio_mul_fibConst_bernoulli hφ])
    rw [stDeriv_def, hqinv, stDeriv_def, ← mul_assoc, fibRatio_mul_fibConst_bernoulli hφ]
  set a := y (LucasSequence.fibConst s t * x)
  set b := y (LucasSequence.fibConstConj s t * x)
  have hprod : a * b ≠ 0 := mul_ne_zero h1 h2
  rw [hinv]
  constructor
  · intro h
    have hrew : -stDeriv s t y x / (a * b) - b⁻¹ = -(stDeriv s t y x + a) / (a * b) := by
      field_simp [h1, h2]
      ring
    rw [hrew, h]
    field_simp [h1, h2]
  · intro h
    have hrew : -(stDeriv s t y x + a) / (a * b) = -x ^ m := by
      calc -(stDeriv s t y x + a) / (a * b)
          = -stDeriv s t y x / (a * b) - b⁻¹ := by
              field_simp [h1, h2]
              ring
        _ = -x ^ m := h
    have hmul := (div_eq_iff hprod).mp hrew
    linear_combination -hmul

/-- Reciprocal transformation for Example 9 at $m = 2$:
$\mathbf{D}_{s,t} y(x) + y(\varphi_{s,t} x) = x^2 y(\varphi_{s,t} x) y(\varphi'_{s,t} x) \iff
\mathbf{D}_{s,t} z(x) - z(\varphi'_{s,t} x) = -x^2$. -/
theorem example9_transform {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (y : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (h1 : y (LucasSequence.fibConst s t * x) ≠ 0)
    (h2 : y (LucasSequence.fibConstConj s t * x) ≠ 0) :
    stDeriv s t y x + y (LucasSequence.fibConst s t * x) =
      x ^ 2 * y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x) ↔
    stDeriv s t (fun r ↦ (y r)⁻¹) x - (y (LucasSequence.fibConstConj s t * x))⁻¹ = -x ^ 2 :=
  example9_transform_pow hφ y 2 hx h1 h2

/-- Closed-form transformed solution $z(x)$ of Example 9 for any $m \in \mathbb{N}$:
$z(x) = G(x)\,\mathrm{Exp}'_{s,t}(x) +
\sum_{k=0}^m \varphi'_{s,t}{}^{-m(k+1) + \binom{k+1}{2}} \frac{\{m\}_{s,t}!}{\{m-k\}_{s,t}!}
x^{m-k}$. -/
noncomputable def example9SolZ (s t : ℂ) (G : ℂ → ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  G x * stExpPhiConj s t x +
    ∑ k ∈ Finset.range (m + 1),
      LucasSequence.fibConstConj s t ^
          (-((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) *
        (stFact s t m / stFact s t (m - k)) * x ^ (m - k)

theorem example9SolZ_def (s t : ℂ) (G : ℂ → ℂ) (m : ℕ) (x : ℂ) :
    example9SolZ s t G m x =
      G x * stExpPhiConj s t x +
        ∑ k ∈ Finset.range (m + 1),
          LucasSequence.fibConstConj s t ^
              (-((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) *
            (stFact s t m / stFact s t (m - k)) * x ^ (m - k) := by
  rfl

/-- Verification that `example9SolZ s t G m` solves the transformed linear equation
$\mathbf{D}_{s,t} z(x) - z(\varphi'_{s,t} x) = -x^m$ for all $m \in \mathbb{N}$ (Example 9). -/
theorem example9_linear_solution {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {G : ℂ → ℂ} (hG : IsQPeriodic s t G)
    (m : ℕ) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (example9SolZ s t G m) x -
        example9SolZ s t G m (LucasSequence.fibConstConj s t * x) =
      -x ^ m := by
  set φ' := LucasSequence.fibConstConj s t
  let c : ℕ → ℂ := fun k ↦
    φ' ^ (-((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) *
      (stFact s t m / stFact s t (m - k))
  have hfun : example9SolZ s t G m =
      fun r ↦ G r * stExpPhiConj s t r + ∑ k ∈ Finset.range (m + 1), c k * r ^ (m - k) := by
    ext r; rfl
  have hhom : stDeriv s t (fun r ↦ G r * stExpPhiConj s t r) x =
      G (φ' * x) * stExpPhiConj s t (φ' * x) := by
    rw [stDeriv_mul hφ G (fun r ↦ stExpPhiConj s t r) hx,
      stDeriv_eq_zero_of_isQPeriodic hφ hG hx, zero_mul, add_zero,
      stDeriv_stExpPhiConj hφ hdisc hq x, (isQPeriodic_def s t G).mp hG x]
  have hpoly_d : stDeriv s t (fun r ↦ ∑ k ∈ Finset.range (m + 1), c k * r ^ (m - k)) x =
      ∑ k ∈ Finset.range m, c k * stNum s t (m - k) * x ^ (m - 1 - k) := by
    rw [stDeriv_fun_sum (Finset.range (m + 1)) hφ _ hx, Finset.sum_range_succ]
    have hlast : stDeriv s t (fun r ↦ c m * r ^ (m - m)) x = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m - k) x]
    have hexp : m - k - 1 = m - 1 - k := by omega
    rw [hexp]
    ring
  have hpoly_shift : ∑ k ∈ Finset.range (m + 1), c k * (φ' * x) ^ (m - k) =
      x ^ m + ∑ k ∈ Finset.range m, c k * stNum s t (m - k) * x ^ (m - 1 - k) := by
    rw [Finset.sum_range_succ']
    have h0 : c 0 * (φ' * x) ^ (m - 0) = x ^ m := by
      simp only [c, Nat.sub_zero, Nat.zero_add]
      have hfact : stFact s t m ≠ 0 := stFact_ne_zero hφ hdisc hq m
      rw [div_self hfact, mul_one, mul_pow, ← zpow_natCast φ' m]
      have hexp : (-((m : ℤ) * ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) + (m : ℤ) = 0 := by
        push_cast; ring
      calc φ' ^ (-((m : ℤ) * ((1 : ℕ) : ℤ)) + (((1 : ℕ).choose 2 : ℕ) : ℤ)) *
              (φ' ^ (m : ℤ) * x ^ m)
          = (φ' ^ (-((m : ℤ) * ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) * φ' ^ (m : ℤ)) * x ^ m := by
              have hch : (1 : ℕ).choose 2 = 0 := by decide
              rw [hch]; ring
        _ = φ' ^ ((-((m : ℤ) * ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)) + (m : ℤ)) * x ^ m := by
              rw [← zpow_add₀ hφ']
        _ = x ^ m := by rw [hexp, zpow_zero, one_mul]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : m - (k + 1) = m - 1 - k := by omega
    have hmk : m - k = (m - 1 - k) + 1 := by omega
    rw [hsub, mul_pow]
    have hcoeff : c (k + 1) * φ' ^ (m - 1 - k) = c k * stNum s t (m - k) := by
      simp only [c]
      rw [hsub, ← zpow_natCast φ' (m - 1 - k)]
      have hch : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
        rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]
      have hexp :
          (-((m : ℤ) * ((k + 1 + 1 : ℕ) : ℤ)) + (((k + 1 + 1).choose 2 : ℕ) : ℤ)) +
            ((m - 1 - k : ℕ) : ℤ) =
          -((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ) := by
        rw [hch]
        have hle1 : 1 ≤ m := by omega
        have hle2 : k ≤ m - 1 := by omega
        zify [hle1, hle2]
        ring
      have hfact_eq : stFact s t (m - k) = stFact s t (m - 1 - k) * stNum s t (m - k) := by
        conv_lhs => rw [hmk, stFact_succ]
        rw [← hmk]
      have hfact_ne : stFact s t (m - 1 - k) ≠ 0 := stFact_ne_zero hφ hdisc hq _
      have hnum_ne : stNum s t (m - k) ≠ 0 := by
        rw [hmk]; exact stNum_succ_ne_zero hφ hdisc hq _
      calc φ' ^ (-((m : ℤ) * ((k + 1 + 1 : ℕ) : ℤ)) + (((k + 1 + 1).choose 2 : ℕ) : ℤ)) *
              (stFact s t m / stFact s t (m - 1 - k)) * φ' ^ ((m - 1 - k : ℕ) : ℤ)
          = (φ' ^ (-((m : ℤ) * ((k + 1 + 1 : ℕ) : ℤ)) + (((k + 1 + 1).choose 2 : ℕ) : ℤ)) *
              φ' ^ ((m - 1 - k : ℕ) : ℤ)) * (stFact s t m / stFact s t (m - 1 - k)) := by ring
        _ = φ' ^ (-((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) *
              (stFact s t m / stFact s t (m - 1 - k)) := by rw [← zpow_add₀ hφ', hexp]
        _ = φ' ^ (-((m : ℤ) * ((k + 1 : ℕ) : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) *
              (stFact s t m / stFact s t (m - k)) * stNum s t (m - k) := by
              rw [hfact_eq]
              field_simp [hfact_ne, hnum_ne]
    calc c (k + 1) * (φ' ^ (m - 1 - k) * x ^ (m - 1 - k))
        = (c (k + 1) * φ' ^ (m - 1 - k)) * x ^ (m - 1 - k) := by ring
      _ = c k * stNum s t (m - k) * x ^ (m - 1 - k) := by rw [hcoeff]
  rw [hfun, stDeriv_add hφ _ _ hx, hhom, hpoly_d]
  dsimp only
  rw [hpoly_shift]
  ring

/-- Explicit solution $y(x) = z(x)^{-1}$ of the Bernoulli equation in Example 9 for any
$m \in \mathbb{N}$. -/
theorem example9_solution {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {G : ℂ → ℂ} (hG : IsQPeriodic s t G)
    (m : ℕ) {x : ℂ} (hx : x ≠ 0)
    (hz1 : example9SolZ s t G m (LucasSequence.fibConst s t * x) ≠ 0)
    (hz2 : example9SolZ s t G m (LucasSequence.fibConstConj s t * x) ≠ 0) :
    let y : ℂ → ℂ := fun r ↦ (example9SolZ s t G m r)⁻¹
    stDeriv s t y x + y (LucasSequence.fibConst s t * x) =
      x ^ m * y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x) := by
  intro y
  have h1 : y (LucasSequence.fibConst s t * x) ≠ 0 := inv_ne_zero hz1
  have h2 : y (LucasSequence.fibConstConj s t * x) ≠ 0 := inv_ne_zero hz2
  rw [example9_transform_pow hφ y m hx h1 h2]
  have hinv : (fun r ↦ (y r)⁻¹) = example9SolZ s t G m := by
    ext r; exact inv_inv _
  rw [hinv, show (y (LucasSequence.fibConstConj s t * x))⁻¹ =
    example9SolZ s t G m (LucasSequence.fibConstConj s t * x) from inv_inv _]
  exact example9_linear_solution hφ hφ' hdisc hq hG m hx

/-- Specialization of `example9_solution` to $m = 2$, written with `pqDeriv` exactly as in
Example 9. -/
theorem example9_solution_two {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hφ' : LucasSequence.fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {G : ℂ → ℂ} (hG : IsQPeriodic s t G)
    {x : ℂ} (hx : x ≠ 0)
    (hz1 : example9SolZ s t G 2 (LucasSequence.fibConst s t * x) ≠ 0)
    (hz2 : example9SolZ s t G 2 (LucasSequence.fibConstConj s t * x) ≠ 0) :
    let y : ℂ → ℂ := fun r ↦ (example9SolZ s t G 2 r)⁻¹
    pqDeriv (LucasSequence.fibConst s t) (LucasSequence.fibConstConj s t) y x +
        y (LucasSequence.fibConst s t * x) =
      x ^ 2 * y (LucasSequence.fibConst s t * x) * y (LucasSequence.fibConstConj s t * x) := by
  intro y
  rw [← stDeriv_eq_pqDeriv hφ]
  exact example9_solution hφ hφ' hdisc hq hG 2 hx hz1 hz2

/-! ### $u$-deformed $(s,t)$-Bernoulli difference equations -/

/-- The $u$-deformed Bernoulli substitution $z_u(x) = z(u x)$ (Section 4.4). -/
noncomputable def uBernoulliSub (s t u : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) : ℂ :=
  bernoulliSub s t n y (u * x)

theorem uBernoulliSub_def (s t u : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    uBernoulliSub s t u n y x = bernoulliSub s t n y (u * x) := by rfl

@[simp] theorem uBernoulliSub_apply (s t u : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    uBernoulliSub s t u n y x = bernoulliSub s t n y (u * x) := by rfl

/-- Evaluation of `uBernoulliSub` at $\varphi'_{s,t} x$:
$z_u(\varphi'_{s,t} x) = z(\varphi'_{s,t} u x)$. -/
theorem uBernoulliSub_mul_fibConstConj (s t u : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    uBernoulliSub s t u n y (LucasSequence.fibConstConj s t * x) =
      bernoulliSub s t n y (LucasSequence.fibConstConj s t * u * x) := by
  rw [uBernoulliSub_def]
  congr 1
  ring

/-- Evaluation of `uBernoulliSub` at $\varphi_{s,t} x$:
$z_u(\varphi_{s,t} x) = z(\varphi_{s,t} u x)$. -/
theorem uBernoulliSub_mul_fibConst (s t u : ℂ) (n : ℕ) (y : ℂ → ℂ) (x : ℂ) :
    uBernoulliSub s t u n y (LucasSequence.fibConst s t * x) =
      bernoulliSub s t n y (LucasSequence.fibConst s t * u * x) := by
  rw [uBernoulliSub_def]
  congr 1
  ring

/-- Scaling law for `pqDeriv` with `scaleOp`:
$(D_{p,q} (T_u y))(x) = u \, (D_{p,q} y)(u x)$ for $u \ne 0$ and $x \ne 0$. -/
theorem pqDeriv_scaleOp {p q u : ℂ} (hu : u ≠ 0) (y : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    pqDeriv p q (scaleOp u y) x = u * pqDeriv p q y (u * x) := by
  rw [pqDeriv_of_ne_zero hx, pqDeriv_of_ne_zero (mul_ne_zero hu hx), scaleOp_apply, scaleOp_apply]
  have h1 : u * (p * x) = p * (u * x) := by ring
  have h2 : u * (q * x) = q * (u * x) := by ring
  rw [h1, h2]
  field_simp [hu]

/-- $(s,t)$-derivative of `uBernoulliSub` (Section 4.4):
$\mathbf{D}_{s,t} z_u(x) = -(\{n-1\}_{s,t} / y(0)) \,
D_{\varphi^{n-1}, \varphi'^{n-1}}(T_u y)(x) / P(u x)$. -/
theorem stDeriv_uBernoulliSub {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : u ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * (u * x)) ≠ 0) :
    stDeriv s t (uBernoulliSub s t u n y) x =
      -(stNum s t (n - 1) / y 0) *
        pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
          (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x /
        bernoulliProd s t n y (u * x) := by
  have hfun : uBernoulliSub s t u n y = fun r ↦ bernoulliSub s t n y (u * r) :=
    funext fun r ↦ uBernoulliSub_def s t u n y r
  rw [hfun, stDeriv_comp_mul_left hφ u _ hx,
    stDeriv_bernoulliSub hφ hdisc hq hn hy0 hyz (mul_ne_zero hu hx) horb,
    pqDeriv_scaleOp hu y hx]
  ring

/-- Exact transformation of the first $u$-deformed $(s,t)$-Bernoulli equation (Section 4.4)
with the scaling operator $T_u$ on the $(p,q)$-derivative term. -/
theorem uBernoulli1_iff_linear {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : u ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    (α : ℂ) (β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * (u * x)) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConst s t ^ (n - 1) * (u * x)) =
      β x * bernoulliProd s t n y (u * x) ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
      α * uBernoulliSub s t u n y (LucasSequence.fibConstConj s t * x)) =
      β x := by
  have hP : bernoulliProd s t n y (u * x) ≠ 0 :=
    bernoulliProd_ne_zero hq n hy0 hyz (u * x) horb
  have hnum_ne : stNum s t (n - 1) ≠ 0 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1]
    exact stNum_succ_ne_zero hφ hdisc hq (n - 2)
  have hderiv := stDeriv_uBernoulliSub hφ hdisc hq hu hn hy0 hyz hx horb
  have hquot : y (LucasSequence.fibConst s t ^ (n - 1) * (u * x)) /
        bernoulliProd s t n y (u * x) =
      y 0 * uBernoulliSub s t u n y (LucasSequence.fibConstConj s t * x) := by
    rw [bernoulliSub_mul_fibConstConj_eq hφ hq hn hy0 hyz (u * x) horb,
      uBernoulliSub_mul_fibConstConj]
    congr 2; ring
  have hdiv : (pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConst s t ^ (n - 1) * (u * x))) /
        bernoulliProd s t n y (u * x) =
      y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
        α * uBernoulliSub s t u n y (LucasSequence.fibConstConj s t * x)) := by
    rw [add_div, mul_div_assoc, hquot, hderiv]
    field_simp [hnum_ne, hyz, hP]
  rw [← hdiv, div_eq_iff hP]

/-- Exact transformation of the first $u$-deformed $(s,t)$-Bernoulli equation when $y(0) = 1$. -/
theorem uBernoulli1_iff_linear_of_zero_eq_one {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : u ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1)
    (α : ℂ) (β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * (u * x)) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConst s t ^ (n - 1) * (u * x)) =
      β x * bernoulliProd s t n y (u * x) ↔
    -(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
      α * uBernoulliSub s t u n y (LucasSequence.fibConstConj s t * x) =
      β x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  simpa [hy1] using uBernoulli1_iff_linear hφ hdisc hq hu hn hy0 hyz α β hx horb

/-- Exact transformation of the second $u$-deformed $(s,t)$-Bernoulli equation (Section 4.4)
with $\varphi'_{s,t}{}^{n-1} u x$ and the scaling operator $T_u$ on the $(p,q)$-derivative. -/
theorem uBernoulli2_iff_linear {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : u ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hyz : y 0 ≠ 0)
    (α : ℂ) (β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * (u * x)) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConstConj s t ^ (n - 1) * (u * x)) =
      β x * bernoulliProd s t n y (u * x) ↔
    y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
      α * uBernoulliSub s t u n y (LucasSequence.fibConst s t * x)) =
      β x := by
  have hP : bernoulliProd s t n y (u * x) ≠ 0 :=
    bernoulliProd_ne_zero hq n hy0 hyz (u * x) horb
  have hnum_ne : stNum s t (n - 1) ≠ 0 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1]
    exact stNum_succ_ne_zero hφ hdisc hq (n - 2)
  have hderiv := stDeriv_uBernoulliSub hφ hdisc hq hu hn hy0 hyz hx horb
  have hquot : y (LucasSequence.fibConstConj s t ^ (n - 1) * (u * x)) /
        bernoulliProd s t n y (u * x) =
      y 0 * uBernoulliSub s t u n y (LucasSequence.fibConst s t * x) := by
    rw [bernoulliSub_mul_fibConst_eq hφ hq hn hy0 hyz (u * x) horb,
      uBernoulliSub_mul_fibConst]
    congr 2; ring
  have hdiv : (pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConstConj s t ^ (n - 1) * (u * x))) /
        bernoulliProd s t n y (u * x) =
      y 0 * (-(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
        α * uBernoulliSub s t u n y (LucasSequence.fibConst s t * x)) := by
    rw [add_div, mul_div_assoc, hquot, hderiv]
    field_simp [hnum_ne, hyz, hP]
  rw [← hdiv, div_eq_iff hP]

/-- Exact transformation of the second $u$-deformed $(s,t)$-Bernoulli equation when $y(0) = 1$. -/
theorem uBernoulli2_iff_linear_of_zero_eq_one {s t u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu : u ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {y : ℂ → ℂ} (hy0 : ContinuousAt y 0) (hy1 : y 0 = 1)
    (α : ℂ) (β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (horb : ∀ j : ℕ,
      y (LucasSequence.fibRatio s t ^ j * LucasSequence.fibConst s t ^ (n - 1) * (u * x)) ≠ 0) :
    pqDeriv (LucasSequence.fibConst s t ^ (n - 1))
        (LucasSequence.fibConstConj s t ^ (n - 1)) (scaleOp u y) x +
      α * y (LucasSequence.fibConstConj s t ^ (n - 1) * (u * x)) =
      β x * bernoulliProd s t n y (u * x) ↔
    -(1 / stNum s t (n - 1)) * stDeriv s t (uBernoulliSub s t u n y) x +
      α * uBernoulliSub s t u n y (LucasSequence.fibConst s t * x) =
      β x := by
  have hyz : y 0 ≠ 0 := by rw [hy1]; exact one_ne_zero
  simpa [hy1] using uBernoulli2_iff_linear hφ hdisc hq hu hn hy0 hyz α β hx horb

/-- Counterexample showing that for $u \ne 1$, omitting the scaling operator $T_u$ on the
$(p,q)$-derivative term breaks the equivalence with the transformed linear equation for
`uBernoulliSub`: at $s = 3$, $t = -2$, $n = 2$, $u = 2$, $y(r) = 1 + r$ ($y(0) = 1$), $\alpha = 0$,
$\beta \equiv 1 / 15$, and $x = 1$, the unscaled equation holds while the transformed equation
evaluates to $2 / 15 \ne 1 / 15$. -/
theorem uBernoulli1_literal_counterexample :
    let y : ℂ → ℂ := fun r ↦ 1 + r
    let β : ℂ → ℂ := fun _ ↦ 1 / 15
    (pqDeriv (LucasSequence.fibConst 3 (-2) ^ 1) (LucasSequence.fibConstConj 3 (-2) ^ 1) y 1 +
        0 * y (LucasSequence.fibConst 3 (-2) ^ 1 * (2 * 1)) =
      β 1 * bernoulliProd 3 (-2) 2 y (2 * 1)) ∧
    (-(1 / stNum 3 (-2) 1) * stDeriv 3 (-2) (uBernoulliSub 3 (-2) 2 2 y) 1 +
        0 * uBernoulliSub 3 (-2) 2 2 y (LucasSequence.fibConstConj 3 (-2) * 1) ≠ β 1) := by
  have hφ : LucasSequence.fibConst 3 (-2) ≠ 0 := by rw [fibConst_three_neg_two]; norm_num
  have hq : ‖LucasSequence.fibRatio 3 (-2)‖ < 1 := by
    rw [fibRatio_three_neg_two]; norm_num
  have hy_cont : ContinuousAt (fun r : ℂ ↦ 1 + r) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hpos_orb : ∀ (c : ℂ) (j : ℕ), 0 ≤ c.re → c.im = 0 →
      (1 : ℂ) + LucasSequence.fibRatio 3 (-2) ^ j * c ≠ 0 := by
    intro c j hcre hcim heq
    have hre := congrArg Complex.re heq
    rw [fibRatio_three_neg_two] at hre
    have hpow_re : (((1 / 2 : ℂ) ^ j * c).re) = (1 / 2 : ℝ) ^ j * c.re := by
      have hcast : ((1 / 2 : ℂ) ^ j) = (((1 / 2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hpow_re] at hre
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ j * c.re := mul_nonneg (by positivity) hcre
    linarith
  have hP : bernoulliProd 3 (-2) 2 (fun r ↦ 1 + r) (2 * 1) = 15 := by
    rw [bernoulliProd_two hφ hq hy_cont (by norm_num) (2 * 1)
      (fun j ↦ by
        have hrew : LucasSequence.fibRatio 3 (-2) ^ (2 + j) *
              LucasSequence.fibConst 3 (-2) * (2 * 1) =
            LucasSequence.fibRatio 3 (-2) ^ (2 + j) *
              (LucasSequence.fibConst 3 (-2) * (2 * 1)) := by ring
        rw [hrew]
        exact hpos_orb _ _ (by rw [fibConst_three_neg_two]; norm_num)
          (by rw [fibConst_three_neg_two]; norm_num))]
    rw [fibConst_three_neg_two, fibConstConj_three_neg_two]
    norm_num
  have hzφ : uBernoulliSub 3 (-2) 2 2 (fun r ↦ 1 + r)
      (LucasSequence.fibConst 3 (-2) * 1) = 1 / 5 := by
    rw [uBernoulliSub_def, bernoulliSub_two hq hy_cont _
      (fun j ↦ hpos_orb _ _ (by rw [fibConst_three_neg_two]; norm_num)
        (by rw [fibConst_three_neg_two]; norm_num)),
      fibConst_three_neg_two]
    norm_num
  have hzφ' : uBernoulliSub 3 (-2) 2 2 (fun r ↦ 1 + r)
      (LucasSequence.fibConstConj 3 (-2) * 1) = 1 / 3 := by
    rw [uBernoulliSub_def, bernoulliSub_two hq hy_cont _
      (fun j ↦ hpos_orb _ _ (by rw [fibConstConj_three_neg_two]; norm_num)
        (by rw [fibConstConj_three_neg_two]; norm_num)),
      fibConstConj_three_neg_two]
    norm_num
  constructor
  · rw [hP, pqDeriv_of_ne_zero one_ne_zero, fibConst_three_neg_two, fibConstConj_three_neg_two]
    norm_num
  · rw [stDeriv_of_ne_zero hφ _ one_ne_zero, hzφ, hzφ', fibConst_three_neg_two,
      fibConstConj_three_neg_two, stNum_one]
    norm_num

/-- Counterexample showing that for $\alpha \ne 0$ and $u \ne 1$, the double-scaled term
$\alpha z(\varphi'_{s,t} u x)$ written in the transformed $u$-deformed Bernoulli equation
(`main.tex:1086`) disagrees with `uBernoulli1_iff_linear_of_zero_eq_one`, even with $y(0) = 1$ and
$T_u$ applied to $D_{\varphi^{n-1}, \varphi'^{n-1}}$: at $s = 3$, $t = -2$, $n = 2$, $u = 2$,
$y(r) = 1 + r$, $\alpha = 1$, $\beta \equiv 7 / 15$, and $x = 1$, the $T_u$-scaled Bernoulli
equation holds while the double-scaled equation evaluates to $1 / 3 \ne 7 / 15$. -/
theorem uBernoulli1_double_u_counterexample :
    let y : ℂ → ℂ := fun r ↦ 1 + r
    let β : ℂ → ℂ := fun _ ↦ 7 / 15
    (pqDeriv (LucasSequence.fibConst 3 (-2) ^ 1) (LucasSequence.fibConstConj 3 (-2) ^ 1)
          (scaleOp 2 y) 1 +
        1 * y (LucasSequence.fibConst 3 (-2) ^ 1 * (2 * 1)) =
      β 1 * bernoulliProd 3 (-2) 2 y (2 * 1)) ∧
    (-(1 / stNum 3 (-2) 1) * stDeriv 3 (-2) (uBernoulliSub 3 (-2) 2 2 y) 1 +
        1 * uBernoulliSub 3 (-2) 2 2 y (LucasSequence.fibConstConj 3 (-2) * (2 * 1)) ≠ β 1) := by
  have hφ : LucasSequence.fibConst 3 (-2) ≠ 0 := by rw [fibConst_three_neg_two]; norm_num
  have hq : ‖LucasSequence.fibRatio 3 (-2)‖ < 1 := by
    rw [fibRatio_three_neg_two]; norm_num
  have hy_cont : ContinuousAt (fun r : ℂ ↦ 1 + r) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hpos_orb : ∀ (c : ℂ) (j : ℕ), 0 ≤ c.re → c.im = 0 →
      (1 : ℂ) + LucasSequence.fibRatio 3 (-2) ^ j * c ≠ 0 := by
    intro c j hcre hcim heq
    have hre := congrArg Complex.re heq
    rw [fibRatio_three_neg_two] at hre
    have hpow_re : (((1 / 2 : ℂ) ^ j * c).re) = (1 / 2 : ℝ) ^ j * c.re := by
      have hcast : ((1 / 2 : ℂ) ^ j) = (((1 / 2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hpow_re] at hre
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ j * c.re := mul_nonneg (by positivity) hcre
    linarith
  have hP : bernoulliProd 3 (-2) 2 (fun r ↦ 1 + r) (2 * 1) = 15 := by
    rw [bernoulliProd_two hφ hq hy_cont (by norm_num) (2 * 1)
      (fun j ↦ by
        have hrew : LucasSequence.fibRatio 3 (-2) ^ (2 + j) *
              LucasSequence.fibConst 3 (-2) * (2 * 1) =
            LucasSequence.fibRatio 3 (-2) ^ (2 + j) *
              (LucasSequence.fibConst 3 (-2) * (2 * 1)) := by ring
        rw [hrew]
        exact hpos_orb _ _ (by rw [fibConst_three_neg_two]; norm_num)
          (by rw [fibConst_three_neg_two]; norm_num))]
    rw [fibConst_three_neg_two, fibConstConj_three_neg_two]
    norm_num
  have hzφ : uBernoulliSub 3 (-2) 2 2 (fun r ↦ 1 + r)
      (LucasSequence.fibConst 3 (-2) * 1) = 1 / 5 := by
    rw [uBernoulliSub_def, bernoulliSub_two hq hy_cont _
      (fun j ↦ hpos_orb _ _ (by rw [fibConst_three_neg_two]; norm_num)
        (by rw [fibConst_three_neg_two]; norm_num)),
      fibConst_three_neg_two]
    norm_num
  have hzφ' : uBernoulliSub 3 (-2) 2 2 (fun r ↦ 1 + r)
      (LucasSequence.fibConstConj 3 (-2) * 1) = 1 / 3 := by
    rw [uBernoulliSub_def, bernoulliSub_two hq hy_cont _
      (fun j ↦ hpos_orb _ _ (by rw [fibConstConj_three_neg_two]; norm_num)
        (by rw [fibConstConj_three_neg_two]; norm_num)),
      fibConstConj_three_neg_two]
    norm_num
  have hzφ'u : uBernoulliSub 3 (-2) 2 2 (fun r ↦ 1 + r)
      (LucasSequence.fibConstConj 3 (-2) * (2 * 1)) = 1 / 5 := by
    rw [uBernoulliSub_def, bernoulliSub_two hq hy_cont _
      (fun j ↦ hpos_orb _ _ (by rw [fibConstConj_three_neg_two]; norm_num)
        (by rw [fibConstConj_three_neg_two]; norm_num)),
      fibConstConj_three_neg_two]
    norm_num
  constructor
  · rw [hP, pqDeriv_of_ne_zero one_ne_zero, scaleOp_def, scaleOp_def,
      fibConst_three_neg_two, fibConstConj_three_neg_two]
    norm_num
  · rw [stDeriv_of_ne_zero hφ _ one_ne_zero, hzφ, hzφ', hzφ'u, fibConst_three_neg_two,
      fibConstConj_three_neg_two, stNum_one]
    norm_num

end

end Papers.arxiv_2405_11332
