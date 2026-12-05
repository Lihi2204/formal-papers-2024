module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Instances.Matrix

/-!
# Exponential-Polynomial Asymptotics and Preconditioned Collocation Solver

This module provides a rigorous real-analytic engine for exact Gaussian RBF-HFD collocation
systems `A(t) *ᵥ w(t) = b(t)` as the dimensionless parameter `t = ε² h²` tends to `0`.

## Main declarations

* `Papers.arxiv_2412_10036.ExpTerm`: a single term `(c, p, a)` representing
  `(c : ℝ) * t ^ p * Real.exp ((a : ℝ) * t)` with exact integer data `c a : ℤ` and `p : ℕ`.
* `Papers.arxiv_2412_10036.ExpPoly`: a finite list of `ExpTerm`s representing their sum.
* `Papers.arxiv_2412_10036.ExpPoly.eval`: exact real evaluation of an `ExpPoly` at `t : ℝ`.
* `Papers.arxiv_2412_10036.ExpPoly.scaledTaylorCoeff`: exact integer `k!`-scaled Taylor
  coefficient `∑ (c, p, a), if p ≤ k then c * a^(k - p) * (k! / (k - p)!) else 0`.
* `Papers.arxiv_2412_10036.ExpPoly.isBigO_pow_of_scaledTaylorCoeff`: if
  `∀ k < N, e.scaledTaylorCoeff k = 0`, then `e.eval =O[𝓝 0] (fun t ↦ t ^ N)`.
* `Papers.arxiv_2412_10036.ExpPoly.tendsto_div_pow_of_scaledTaylorCoeff`: if
  `∀ k < d, e.scaledTaylorCoeff k = 0`, then
  `Tendsto (fun t ↦ e.eval t / t ^ d) (𝓝[≠] 0) (𝓝 ((e.scaledTaylorCoeff d : ℝ) / d!))`.
* `Papers.arxiv_2412_10036.IntPoly`: dense integer polynomial `List ℤ` with exact
  evaluation and multiplication against `ExpPoly`.
* `Papers.arxiv_2412_10036.checkPrecond`,
  `Papers.arxiv_2412_10036.checkResidual`: computable exact integer certificate checkers
  for a preconditioned system `Q(t) * A(t) = diag(scale_i * t^{d_i}) * (I + O(t))`.
* `Papers.arxiv_2412_10036.eventually_isUnit_det_of_checkPrecond`: proves that `A(t)` is
  invertible on a punctured neighborhood of `t = 0`.
* `Papers.arxiv_2412_10036.isBigO_solution_sub_of_checkResidual` and
  `Papers.arxiv_2412_10036.tendsto_solution_of_checkResidual`: prove exact `O(t^K)`
  asymptotic weight expansions and flat-limit convergence `t → 0` for the unique solution of
  `A(t) *ᵥ w(t) = b(t)`.

## Source correspondence

Supports Sections 2–5 of
`main.tex` (`arXiv:2412.10036v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. Exact Exponential-Polynomials and Taylor Certificates -/

/-- A single exponential-polynomial term `(c, p, a)` with integer coefficient `c`, power `p : ℕ`,
and integer exponent rate `a`, representing `t ↦ (c : ℝ) * t ^ p * Real.exp ((a : ℝ) * t)`. -/
@[ext] structure ExpTerm where
  /-- Integer coefficient. -/
  coeff : ℤ
  /-- Power of `t`. -/
  deg : ℕ
  /-- Integer rate in `Real.exp ((rate : ℝ) * t)`. -/
  rate : ℤ
  deriving DecidableEq, Repr

/-- Real evaluation of an `ExpTerm` at `t : ℝ`. -/
noncomputable def ExpTerm.eval (e : ExpTerm) (t : ℝ) : ℝ :=
  (e.coeff : ℝ) * t ^ e.deg * Real.exp ((e.rate : ℝ) * t)

@[simp] theorem ExpTerm.eval_def (e : ExpTerm) (t : ℝ) :
    e.eval t = (e.coeff : ℝ) * t ^ e.deg * Real.exp ((e.rate : ℝ) * t) := rfl

/-- The `k!`-scaled `k`-th Taylor coefficient of `e` at `t = 0`:
`e.coeff * e.rate^(k - e.deg) * (k! / (k - e.deg)!)` if `e.deg ≤ k`, else `0`. -/
def ExpTerm.scaledTaylorCoeff (e : ExpTerm) (k : ℕ) : ℤ :=
  if e.deg ≤ k then
    e.coeff * e.rate ^ (k - e.deg) * ((Nat.factorial k / Nat.factorial (k - e.deg) : ℕ) : ℤ)
  else 0

theorem ExpTerm.scaledTaylorCoeff_def (e : ExpTerm) (k : ℕ) :
    e.scaledTaylorCoeff k =
      if e.deg ≤ k then
        e.coeff * e.rate ^ (k - e.deg) * ((Nat.factorial k / Nat.factorial (k - e.deg) : ℕ) : ℤ)
      else 0 := rfl

/-- Exact real Taylor coefficient of `e` at degree `k`, equal to
`(e.scaledTaylorCoeff k : ℝ) / (k.factorial : ℝ)`. -/
noncomputable def ExpTerm.taylorCoeff (e : ExpTerm) (k : ℕ) : ℝ :=
  (e.scaledTaylorCoeff k : ℝ) / (Nat.factorial k : ℝ)

theorem ExpTerm.taylorCoeff_def (e : ExpTerm) (k : ℕ) :
    e.taylorCoeff k = (e.scaledTaylorCoeff k : ℝ) / (Nat.factorial k : ℝ) := rfl

private theorem real_exp_mul_sub_taylor_isBigO (a : ℝ) (N : ℕ) :
    (fun t : ℝ ↦ Real.exp (a * t) -
      ∑ k ∈ Finset.range N, a ^ k / (Nat.factorial k : ℝ) * t ^ k) =O[𝓝 0]
      fun t : ℝ ↦ t ^ N := by
  have hcont : ContDiff ℝ N (fun t : ℝ ↦ Real.exp (a * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hiter : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ Real.exp (a * t)) 0 = a ^ k := by
    intro k
    have hfun : ∀ m : ℕ, iteratedDeriv m (fun t : ℝ ↦ Real.exp (a * t)) =
        fun t ↦ a ^ m * Real.exp (a * t) := by
      intro m
      induction m with
      | zero => ext t; simp
      | succ m ih =>
        rw [iteratedDeriv_succ, ih]
        ext t
        have hd : HasDerivAt (fun x : ℝ ↦ a ^ m * Real.exp (a * x))
            (a ^ m * (Real.exp (a * t) * a)) t := by
          have h1 : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
            simpa using (hasDerivAt_id t).const_mul a
          exact ((Real.hasDerivAt_exp (a * t)).comp t h1).const_mul (a ^ m)
        rw [hd.deriv]
        ring
    rw [hfun k]
    simp
  have hlittle := taylor_isLittleO_univ (f := fun t : ℝ ↦ Real.exp (a * t)) (x₀ := (0 : ℝ))
    (n := N) hcont
  have hsub :
      (fun t : ℝ ↦ Real.exp (a * t) -
        ∑ k ∈ Finset.range (N + 1), a ^ k / (Nat.factorial k : ℝ) * t ^ k) =O[𝓝 0]
        fun t : ℝ ↦ t ^ N := by
    refine hlittle.isBigO.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ by simp)
    dsimp only
    rw [taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_univ, hiter k]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hlast : (fun t : ℝ ↦ a ^ N / (Nat.factorial N : ℝ) * t ^ N) =O[𝓝 0]
      fun t : ℝ ↦ t ^ N :=
    (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ N) (𝓝 0)).const_mul_left _
  refine (hsub.add hlast).congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ]
  ring

private theorem expTerm_sub_taylor_isBigO (e : ExpTerm) (N : ℕ) :
    (fun t : ℝ ↦ e.eval t - ∑ k ∈ Finset.range N, e.taylorCoeff k * t ^ k) =O[𝓝 0]
      fun t : ℝ ↦ t ^ N := by
  by_cases hN : e.deg ≤ N
  · have hM := real_exp_mul_sub_taylor_isBigO (e.rate : ℝ) (N - e.deg)
    have hmul :
        (fun t : ℝ ↦ ((e.coeff : ℝ) * t ^ e.deg) *
          (Real.exp ((e.rate : ℝ) * t) -
            ∑ j ∈ Finset.range (N - e.deg),
              (e.rate : ℝ) ^ j / (Nat.factorial j : ℝ) * t ^ j)) =O[𝓝 0]
          fun t : ℝ ↦ ((e.coeff : ℝ) * t ^ e.deg) * t ^ (N - e.deg) :=
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ (e.coeff : ℝ) * t ^ e.deg) (𝓝 0)).mul hM
    have hrhs : (fun t : ℝ ↦ ((e.coeff : ℝ) * t ^ e.deg) * t ^ (N - e.deg)) =O[𝓝 0]
        fun t : ℝ ↦ t ^ N := by
      refine Asymptotics.IsBigO.of_bound |(e.coeff : ℝ)| (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hN, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul]
    refine (hmul.trans hrhs).congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [ExpTerm.eval_def, mul_sub, Finset.mul_sum]
    congr 1
    have hsplit : Finset.range N = Finset.range e.deg ∪ Finset.Ico e.deg N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hzero : ∑ k ∈ Finset.range e.deg, e.taylorCoeff k * t ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : ¬ e.deg ≤ k := by simp only [Finset.mem_range] at hk; omega
      simp [ExpTerm.taylorCoeff, ExpTerm.scaledTaylorCoeff, hlt]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun j _ ↦ j + e.deg) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨k - e.deg, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro j _
      have hle : e.deg ≤ j + e.deg := Nat.le_add_left _ _
      have hsub : j + e.deg - e.deg = j := Nat.add_sub_cancel j e.deg
      have hdvd : Nat.factorial j ∣ Nat.factorial (j + e.deg) :=
        Nat.factorial_dvd_factorial (Nat.le_add_right j e.deg)
      have hdiv : ((Nat.factorial (j + e.deg) / Nat.factorial j : ℕ) : ℝ) =
          (Nat.factorial (j + e.deg) : ℝ) / (Nat.factorial j : ℝ) := by
        rw [Nat.cast_div hdvd (by positivity)]
      simp only [ExpTerm.taylorCoeff, ExpTerm.scaledTaylorCoeff, hle, ↓reduceIte, hsub,
        Int.cast_mul, Int.cast_pow, Int.cast_natCast, hdiv]
      have hfac1 : (Nat.factorial (j + e.deg) : ℝ) ≠ 0 := by positivity
      have hfac2 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      rw [pow_add]
      field_simp
  · push Not at hN
    have hsub0 : ∀ t : ℝ, e.eval t - ∑ k ∈ Finset.range N, e.taylorCoeff k * t ^ k = e.eval t := by
      intro t
      have hz : ∑ k ∈ Finset.range N, e.taylorCoeff k * t ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : ¬ e.deg ≤ k := by simp only [Finset.mem_range] at hk; omega
        simp [ExpTerm.taylorCoeff, ExpTerm.scaledTaylorCoeff, hlt]
      rw [hz, sub_zero]
    have hexp_bdd : (fun t : ℝ ↦ (e.coeff : ℝ) * Real.exp ((e.rate : ℝ) * t)) =O[𝓝 0]
        fun _ : ℝ ↦ (1 : ℝ) := by
      have hc : Continuous (fun t : ℝ ↦ (e.coeff : ℝ) * Real.exp ((e.rate : ℝ) * t)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact hc.continuousAt.isBigO_one ℝ
    have hpow : (fun t : ℝ ↦ t ^ e.deg) =O[𝓝 0] fun t : ℝ ↦ t ^ N := by
      have hdiff : (fun t : ℝ ↦ t ^ (e.deg - N)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
        (continuous_pow (e.deg - N)).continuousAt.isBigO_one ℝ
      have hm := hdiff.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ N) (𝓝 0))
      refine hm.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
        (Filter.Eventually.of_forall fun t ↦ one_mul _)
      dsimp only
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hN)]
    have hprod := hexp_bdd.mul hpow
    refine hprod.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
    dsimp only
    rw [hsub0 t, ExpTerm.eval_def]
    ring

/-- A finite sum of exponential-polynomial terms `∑ e ∈ L, e.eval t`. -/
abbrev ExpPoly := List ExpTerm

/-- Exact real evaluation of an `ExpPoly` at `t : ℝ`. -/
noncomputable def ExpPoly.eval (L : ExpPoly) (t : ℝ) : ℝ :=
  (L.map fun e ↦ e.eval t).sum

theorem ExpPoly.eval_def (L : ExpPoly) (t : ℝ) :
    L.eval t = (L.map fun e ↦ e.eval t).sum := rfl

@[simp] theorem ExpPoly.eval_nil (t : ℝ) : ExpPoly.eval [] t = 0 := rfl

@[simp] theorem ExpPoly.eval_cons (e : ExpTerm) (L : ExpPoly) (t : ℝ) :
    ExpPoly.eval (e :: L) t = e.eval t + L.eval t := rfl

@[simp] theorem ExpPoly.eval_append (L₁ L₂ : ExpPoly) (t : ℝ) :
    ExpPoly.eval (L₁ ++ L₂) t = L₁.eval t + L₂.eval t := by
  simp [ExpPoly.eval]

/-- The `k!`-scaled `k`-th Taylor coefficient of an `ExpPoly` at `t = 0`. -/
def ExpPoly.scaledTaylorCoeff (L : ExpPoly) (k : ℕ) : ℤ :=
  L.foldl (fun acc e ↦ acc + e.scaledTaylorCoeff k) 0

private theorem foldl_add_eq_sum {α : Type*} (L : List α) (f : α → ℤ) (init : ℤ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

theorem ExpPoly.scaledTaylorCoeff_eq_sum (L : ExpPoly) (k : ℕ) :
    L.scaledTaylorCoeff k = (L.map fun e ↦ e.scaledTaylorCoeff k).sum := by
  simpa [ExpPoly.scaledTaylorCoeff] using foldl_add_eq_sum L (fun e ↦ e.scaledTaylorCoeff k) 0

@[simp] theorem ExpPoly.scaledTaylorCoeff_nil (k : ℕ) :
    ExpPoly.scaledTaylorCoeff [] k = 0 := rfl

@[simp] theorem ExpPoly.scaledTaylorCoeff_cons (e : ExpTerm) (L : ExpPoly) (k : ℕ) :
    ExpPoly.scaledTaylorCoeff (e :: L) k = e.scaledTaylorCoeff k + L.scaledTaylorCoeff k := by
  simp [ExpPoly.scaledTaylorCoeff_eq_sum]

/-- Exact real `k`-th Taylor coefficient of `L : ExpPoly` at `t = 0`. -/
noncomputable def ExpPoly.taylorCoeff (L : ExpPoly) (k : ℕ) : ℝ :=
  (L.scaledTaylorCoeff k : ℝ) / (Nat.factorial k : ℝ)

theorem ExpPoly.taylorCoeff_def (L : ExpPoly) (k : ℕ) :
    L.taylorCoeff k = (L.scaledTaylorCoeff k : ℝ) / (Nat.factorial k : ℝ) := rfl

private theorem expPoly_sub_taylor_isBigO (L : ExpPoly) (N : ℕ) :
    (fun t : ℝ ↦ L.eval t - ∑ k ∈ Finset.range N, L.taylorCoeff k * t ^ k) =O[𝓝 0]
      fun t : ℝ ↦ t ^ N := by
  induction L with
  | nil =>
    have h0 : ∀ t : ℝ, ExpPoly.eval [] t -
        ∑ k ∈ Finset.range N, ExpPoly.taylorCoeff [] k * t ^ k = 0 := by
      intro t
      simp [ExpPoly.taylorCoeff]
    refine (Asymptotics.isBigO_zero (fun t : ℝ ↦ t ^ N) (𝓝 0)).congr' ?_ EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun t ↦ (h0 t).symm
  | cons e xs ih =>
    have hsum := (expTerm_sub_taylor_isBigO e N).add ih
    refine hsum.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    simp only [ExpPoly.eval_cons, ExpPoly.taylorCoeff, ExpPoly.scaledTaylorCoeff_cons,
      Int.cast_add, add_div, add_mul, Finset.sum_add_distrib, ExpTerm.taylorCoeff]
    ring

/-- **Vanishing-Taylor big-O certificate**: if `L.scaledTaylorCoeff k = 0` for all `k < N`, then
`L.eval =O[𝓝 0] (fun t ↦ t ^ N)`. -/
theorem ExpPoly.isBigO_pow_of_scaledTaylorCoeff {L : ExpPoly} {N : ℕ}
    (h : ∀ k < N, L.scaledTaylorCoeff k = 0) :
    L.eval =O[𝓝 0] fun t : ℝ ↦ t ^ N := by
  refine (expPoly_sub_taylor_isBigO L N).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  have hz : ∑ k ∈ Finset.range N, L.taylorCoeff k * t ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [ExpPoly.taylorCoeff_def, h k (Finset.mem_range.mp hk)]
    simp
  rw [hz, sub_zero]

/-- **Leading-order limit certificate**: if `L.scaledTaylorCoeff k = 0` for all `k < d`, then
`L.eval t / t ^ d → (L.scaledTaylorCoeff d : ℝ) / (d.factorial : ℝ)` as `t → 0` (`t ≠ 0`). -/
theorem ExpPoly.tendsto_div_pow_of_scaledTaylorCoeff {L : ExpPoly} {d : ℕ}
    (h : ∀ k < d, L.scaledTaylorCoeff k = 0) :
    Tendsto (fun t : ℝ ↦ L.eval t / t ^ d) (𝓝[≠] 0) (𝓝 (L.taylorCoeff d)) := by
  have hbig := expPoly_sub_taylor_isBigO L (d + 1)
  have hsum : ∀ t : ℝ, ∑ k ∈ Finset.range (d + 1), L.taylorCoeff k * t ^ k =
      L.taylorCoeff d * t ^ d := by
    intro t
    rw [Finset.sum_range_succ]
    have hz : ∑ k ∈ Finset.range d, L.taylorCoeff k * t ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ExpPoly.taylorCoeff_def, h k (Finset.mem_range.mp hk)]
      simp
    rw [hz, zero_add]
  have hbig' : (fun t : ℝ ↦ L.eval t - L.taylorCoeff d * t ^ d) =O[𝓝[≠] 0]
      fun t : ℝ ↦ t ^ (d + 1) :=
    (hbig.congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [hsum t])
      EventuallyEq.rfl).mono nhdsWithin_le_nhds
  have hdiv : (fun t : ℝ ↦ L.eval t / t ^ d - L.taylorCoeff d) =O[𝓝[≠] 0]
      fun t : ℝ ↦ t := by
    have hinv := Asymptotics.isBigO_refl (fun t : ℝ ↦ (t ^ d)⁻¹) (𝓝[≠] 0)
    have hm := hbig'.mul hinv
    refine hm.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htd : t ^ d ≠ 0 := pow_ne_zero d ht
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htd : t ^ d ≠ 0 := pow_ne_zero d ht
      rw [pow_succ]
      field_simp
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub0 : Tendsto (fun t : ℝ ↦ L.eval t / t ^ d - L.taylorCoeff d) (𝓝[≠] 0) (𝓝 0) :=
    hdiv.trans_tendsto ht0
  simpa using hsub0.add_const (L.taylorCoeff d)

/-! ### 2. Integer Polynomials and Operations on `ExpPoly` -/

/-- A dense integer polynomial represented by its coefficient list `[c₀, c₁, ..., c_m]` for
`∑ k, c_k * t^k`. -/
abbrev IntPoly := List ℤ

/-- Real evaluation of an `IntPoly` at `t : ℝ`. -/
noncomputable def IntPoly.eval : IntPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * IntPoly.eval cs t

@[simp] theorem IntPoly.eval_nil (t : ℝ) : IntPoly.eval [] t = 0 := rfl

@[simp] theorem IntPoly.eval_cons (c : ℤ) (cs : IntPoly) (t : ℝ) :
    IntPoly.eval (c :: cs) t = (c : ℝ) + t * IntPoly.eval cs t := rfl

/-- Scale an `ExpPoly` by an integer `c`. -/
def ExpPoly.scale (c : ℤ) (L : ExpPoly) : ExpPoly :=
  if c = 0 then [] else L.map fun e ↦ ⟨c * e.coeff, e.deg, e.rate⟩

@[simp] theorem ExpPoly.eval_scale (c : ℤ) (L : ExpPoly) (t : ℝ) :
    (L.scale c).eval t = (c : ℝ) * L.eval t := by
  unfold ExpPoly.scale
  split_ifs with hc
  · subst hc; simp
  · induction L with
    | nil => simp
    | cons e xs ih =>
      simp only [List.map_cons, ExpPoly.eval_cons, ih, ExpTerm.eval_def, Int.cast_mul]
      ring

/-- Shift the degree of every term in an `ExpPoly` by `k : ℕ` (multiplication by `t ^ k`). -/
def ExpPoly.shift (k : ℕ) (L : ExpPoly) : ExpPoly :=
  L.map fun e ↦ ⟨e.coeff, e.deg + k, e.rate⟩

@[simp] theorem ExpPoly.eval_shift (k : ℕ) (L : ExpPoly) (t : ℝ) :
    (L.shift k).eval t = t ^ k * L.eval t := by
  unfold ExpPoly.shift
  induction L with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, ExpPoly.eval_cons, ih, ExpTerm.eval_def, pow_add]
    ring

/-- Auxiliary recursion for `ExpPoly.mulIntPoly` multiplying by shifted `t ^ k * p`. -/
def mulIntPolyGo (L : ExpPoly) : ℕ → IntPoly → ExpPoly
  | _, [] => []
  | k, c :: cs => (L.scale c).shift k ++ mulIntPolyGo L (k + 1) cs

/-- Multiply an `ExpPoly` by an `IntPoly` (exact list expansion). -/
def ExpPoly.mulIntPoly (p : IntPoly) (L : ExpPoly) : ExpPoly :=
  mulIntPolyGo L 0 p

private theorem mulIntPoly_go_eval (L : ExpPoly) (k : ℕ) (p : IntPoly) (t : ℝ) :
    (mulIntPolyGo L k p).eval t = t ^ k * IntPoly.eval p t * L.eval t := by
  induction p generalizing k with
  | nil => simp [mulIntPolyGo]
  | cons c cs ih =>
    simp only [mulIntPolyGo, ExpPoly.eval_append, ExpPoly.eval_shift, ExpPoly.eval_scale,
      ih, IntPoly.eval_cons, pow_succ]
    ring

@[simp] theorem ExpPoly.eval_mulIntPoly (p : IntPoly) (L : ExpPoly) (t : ℝ) :
    (L.mulIntPoly p).eval t = IntPoly.eval p t * L.eval t := by
  simpa [ExpPoly.mulIntPoly] using mulIntPoly_go_eval L 0 p t

/-- Negate an `ExpPoly`. -/
def ExpPoly.neg (L : ExpPoly) : ExpPoly :=
  L.scale (-1)

@[simp] theorem ExpPoly.eval_neg (L : ExpPoly) (t : ℝ) :
    L.neg.eval t = -L.eval t := by
  simp [ExpPoly.neg, ExpPoly.eval_scale]

/-- Subtract two `ExpPoly` expressions. -/
def ExpPoly.sub (L₁ L₂ : ExpPoly) : ExpPoly :=
  L₁ ++ L₂.neg

@[simp] theorem ExpPoly.eval_sub (L₁ L₂ : ExpPoly) (t : ℝ) :
    (L₁.sub L₂).eval t = L₁.eval t - L₂.eval t := by
  simp [ExpPoly.sub, ExpPoly.eval_neg, sub_eq_add_neg]

/-- Helper inserting a single `ExpTerm` into an `ExpPoly`, merging matching `(deg, rate)` pairs. -/
def insertTermAux (t : ExpTerm) : ExpPoly → ExpPoly
  | [] => [t]
  | e :: es =>
    if e.deg = t.deg ∧ e.rate = t.rate then
      let c' := e.coeff + t.coeff
      if c' = 0 then es else ⟨c', e.deg, e.rate⟩ :: es
    else e :: insertTermAux t es

/-- Helper inserting a nonzero `ExpTerm` into an accumulator `ExpPoly`. -/
def insertTerm (acc : ExpPoly) (t : ExpTerm) : ExpPoly :=
  if t.coeff = 0 then acc else insertTermAux t acc

/-- Compress an `ExpPoly` by merging terms with identical `(deg, rate)` pairs and dropping zero
coefficients. This keeps certificate sizes small while preserving `eval`. -/
def ExpPoly.compress (L : ExpPoly) : ExpPoly :=
  L.foldl insertTerm []

private theorem insertTermAux_eval (t : ExpTerm) (acc : ExpPoly) (x : ℝ) :
    ExpPoly.eval (insertTermAux t acc) x = acc.eval x + t.eval x := by
  induction acc with
  | nil => simp [insertTermAux]
  | cons e es ih =>
    unfold insertTermAux
    by_cases hmatch : e.deg = t.deg ∧ e.rate = t.rate
    · obtain ⟨hd, hr⟩ := hmatch
      simp only [hd, hr, and_self, ↓reduceIte]
      by_cases hzero : e.coeff + t.coeff = 0
      · simp only [hzero, ↓reduceIte, ExpPoly.eval_cons, ExpTerm.eval_def, hd, hr]
        have hcast : (e.coeff : ℝ) + (t.coeff : ℝ) = 0 := by exact_mod_cast hzero
        linear_combination -x ^ t.deg * Real.exp ((t.rate : ℝ) * x) * hcast
      · simp only [hzero, ↓reduceIte, ExpPoly.eval_cons, ExpTerm.eval_def, hd, hr, Int.cast_add]
        ring
    · simp only [hmatch, ↓reduceIte, ExpPoly.eval_cons, ih]
      ring

private theorem insertTerm_eval (acc : ExpPoly) (t : ExpTerm) (x : ℝ) :
    ExpPoly.eval (insertTerm acc t) x = acc.eval x + t.eval x := by
  unfold insertTerm
  split_ifs with ht
  · simp [ExpTerm.eval_def, ht]
  · exact insertTermAux_eval t acc x

theorem ExpPoly.eval_compress (L : ExpPoly) (x : ℝ) :
    L.compress.eval x = L.eval x := by
  unfold ExpPoly.compress
  have hgen : ∀ (acc M : ExpPoly),
      ExpPoly.eval (M.foldl insertTerm acc) x = acc.eval x + M.eval x := by
    intro acc M
    induction M generalizing acc with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldl_cons, ExpPoly.eval_cons, ih, insertTerm_eval]
      ring
  simpa using hgen [] L

/-! ### 3. Preconditioned Collocation Matrix Certificates and Asymptotic Uniqueness -/

/-- Exact entrywise real evaluation of a matrix of `ExpPoly`s at `t : ℝ`. -/
noncomputable def evalMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (A i j).eval t

@[simp] theorem evalMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (t : ℝ)
    (i j : Fin n) : evalMatrix A t i j = (A i j).eval t := rfl

/-- Exact entrywise real evaluation of a vector of `ExpPoly`s at `t : ℝ`. -/
noncomputable def evalVec {n : ℕ} (b : Fin n → ExpPoly) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ (b i).eval t

@[simp] theorem evalVec_apply {n : ℕ} (b : Fin n → ExpPoly) (t : ℝ) (i : Fin n) :
    evalVec b t i = (b i).eval t := rfl

/-- Exact product `(Q * A) i j` as a compressed `ExpPoly`, where `Q` has integer polynomial
entries. -/
def mulPolyMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) IntPoly)
    (A : Matrix (Fin n) (Fin n) ExpPoly) (i j : Fin n) : ExpPoly :=
  ExpPoly.compress ((List.finRange n).flatMap fun k ↦ (A k j).mulIntPoly (Q i k))

/-- Exact matrix-vector product `(Q * b) i` as a compressed `ExpPoly`. -/
def mulPolyVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) IntPoly)
    (b : Fin n → ExpPoly) (i : Fin n) : ExpPoly :=
  ExpPoly.compress ((List.finRange n).flatMap fun k ↦ (b k).mulIntPoly (Q i k))

/-- Exact residual vector `(A * p - D * b) i` as a compressed `ExpPoly`, where `p` has integer
polynomial entries representing `D * p_rat` with common positive integer denominator `D`. -/
def residualVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (b : Fin n → ExpPoly)
    (p : Fin n → IntPoly) (D : ℤ) (i : Fin n) : ExpPoly :=
  ExpPoly.compress
    (ExpPoly.sub ((List.finRange n).flatMap fun j ↦ (A i j).mulIntPoly (p j)) ((b i).scale D))

private theorem eval_flatMap_finRange {n : ℕ} (f : Fin n → ExpPoly) (t : ℝ) :
    ExpPoly.eval ((List.finRange n).flatMap f) t = ∑ k : Fin n, (f k).eval t := by
  have hgen : ∀ (l : List (Fin n)),
      ExpPoly.eval (l.flatMap f) t = (l.map fun k ↦ (f k).eval t).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [hgen, ← Fin.sum_univ_def]

theorem eval_mulPolyMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) IntPoly)
    (A : Matrix (Fin n) (Fin n) ExpPoly) (i j : Fin n) (t : ℝ) :
    (mulPolyMatrix Q A i j).eval t =
      ((Matrix.of fun r c ↦ IntPoly.eval (Q r c) t) * evalMatrix A t) i j := by
  unfold mulPolyMatrix
  rw [ExpPoly.eval_compress, eval_flatMap_finRange]
  simp only [Matrix.mul_apply, Matrix.of_apply, evalMatrix, ExpPoly.eval_mulIntPoly]

theorem eval_mulPolyVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) IntPoly)
    (b : Fin n → ExpPoly) (i : Fin n) (t : ℝ) :
    (mulPolyVec Q b i).eval t =
      ((Matrix.of fun r c ↦ IntPoly.eval (Q r c) t) *ᵥ evalVec b t) i := by
  unfold mulPolyVec
  rw [ExpPoly.eval_compress, eval_flatMap_finRange]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, evalVec, ExpPoly.eval_mulIntPoly]

theorem eval_residualVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (b : Fin n → ExpPoly)
    (p : Fin n → IntPoly) (D : ℤ) (i : Fin n) (t : ℝ) :
    (residualVec A b p D i).eval t =
      (evalMatrix A t *ᵥ (fun j ↦ IntPoly.eval (p j) t) - (D : ℝ) • evalVec b t) i := by
  unfold residualVec
  rw [ExpPoly.eval_compress, ExpPoly.eval_sub, eval_flatMap_finRange, ExpPoly.eval_scale]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, evalMatrix,
    Matrix.of_apply, evalVec, ExpPoly.eval_mulIntPoly]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Check that `e.scaledTaylorCoeff k = 0` for all `k < N`. -/
def checkVanishBelow (e : ExpPoly) (N : ℕ) : Bool :=
  (List.range N).all fun k ↦ e.scaledTaylorCoeff k == 0

theorem scaledTaylorCoeff_eq_zero_of_checkVanishBelow {e : ExpPoly} {N : ℕ}
    (h : checkVanishBelow e N = true) : ∀ k < N, e.scaledTaylorCoeff k = 0 := by
  intro k hk
  have hall := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp hall

/-- Computable exact certificate verifying that the integer polynomial preconditioner `Q`
transforms `A` so that `(Q * A) i j = O(t^{d i})` with leading `t^{d i}` coefficient equal to
`if i = j then (scale i : ℝ) / (d i)! else 0`, with `scale i ≠ 0`. -/
def checkPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (Q : Matrix (Fin n) (Fin n) IntPoly) (d : Fin n → ℕ) (scale : Fin n → ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    (scale i != 0) &&
    (List.finRange n).all fun j ↦
      let e := mulPolyMatrix Q A i j
      checkVanishBelow e (d i) &&
      (e.scaledTaylorCoeff (d i) == if i = j then scale i else 0)

/-- Computable exact certificate verifying that the preconditioned residual
`(Q * (A * p - D * b)) i` vanishes to order `d i + K` at `t = 0`, where `D ≠ 0` is the common
denominator of the rational polynomial vector `p / D`. -/
def checkResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (b : Fin n → ExpPoly)
    (Q : Matrix (Fin n) (Fin n) IntPoly) (d : Fin n → ℕ)
    (p : Fin n → IntPoly) (D : ℤ) (K : ℕ) : Bool :=
  (D != 0) &&
  (List.finRange n).all fun i ↦
    checkVanishBelow (mulPolyVec Q (residualVec A b p D) i) (d i + K)

/-! ### 4. Fast Memoized Certificate Checkers -/

/-- Exact table of `k!`-scaled Taylor coefficients `[c₀, ..., c_{M-1}]` for an `ExpPoly`. -/
def taylorTable (e : ExpPoly) (M : ℕ) : List ℤ :=
  (List.range M).map fun m ↦ e.scaledTaylorCoeff m

/-- Auxiliary recursion for `mulIntPolyTable` starting at degree offset `r`. -/
def mulIntPolyTableGo (tbl : List ℤ) (m : ℕ) : ℕ → IntPoly → ℤ
  | _, [] => 0
  | r, c :: cs =>
    (if r ≤ m then c * (Nat.descFactorial m r : ℤ) * tbl.getD (m - r) 0 else 0) +
      mulIntPolyTableGo tbl m (r + 1) cs

/-- Convolution of an `IntPoly` against a precomputed `taylorTable` at degree `m < tbl.length`. -/
def mulIntPolyTable (p : IntPoly) (tbl : List ℤ) (m : ℕ) : ℤ :=
  mulIntPolyTableGo tbl m 0 p

/-- Fast memoized equivalent of `checkPrecond`. -/
def checkPrecondFast {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (Q : Matrix (Fin n) (Fin n) IntPoly) (d : Fin n → ℕ) (scale : Fin n → ℤ) : Bool :=
  let M := (List.finRange n).foldl (fun acc i ↦ max acc (d i + 1)) 0
  let tblA : Fin n → Fin n → List ℤ := fun k j ↦ taylorTable (A k j) M
  (List.finRange n).all fun i ↦
    (scale i != 0) &&
    (List.finRange n).all fun j ↦
      let qa (m : ℕ) : ℤ :=
        (List.finRange n).foldl (fun acc k ↦ acc + mulIntPolyTable (Q i k) (tblA k j) m) 0
      ((List.range (d i)).all fun m ↦ qa m == 0) &&
      (qa (d i) == if i = j then scale i else 0)

/-- Fast memoized equivalent of `checkResidual`. -/
def checkResidualFast {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly) (b : Fin n → ExpPoly)
    (Q : Matrix (Fin n) (Fin n) IntPoly) (d : Fin n → ℕ)
    (p : Fin n → IntPoly) (D : ℤ) (K : ℕ) : Bool :=
  let M := (List.finRange n).foldl (fun acc i ↦ max acc (d i + K)) 0
  let tblA : Fin n → Fin n → List ℤ := fun k j ↦ taylorTable (A k j) M
  let tblRes : Fin n → List ℤ := fun k ↦
    (List.range M).map fun m ↦
      (List.finRange n).foldl (fun acc j ↦ acc + mulIntPolyTable (p j) (tblA k j) m) 0 -
        D * (b k).scaledTaylorCoeff m
  (D != 0) &&
  (List.finRange n).all fun i ↦
    (List.range (d i + K)).all fun m ↦
      ((List.finRange n).foldl (fun acc k ↦ acc + mulIntPolyTable (Q i k) (tblRes k) m) 0) == 0

private theorem scaledTaylorCoeff_append (L₁ L₂ : ExpPoly) (k : ℕ) :
    ExpPoly.scaledTaylorCoeff (L₁ ++ L₂) k =
      L₁.scaledTaylorCoeff k + L₂.scaledTaylorCoeff k := by
  simp only [ExpPoly.scaledTaylorCoeff_eq_sum, List.map_append, List.sum_append]

private theorem scaledTaylorCoeff_scale (c : ℤ) (L : ExpPoly) (k : ℕ) :
    ExpPoly.scaledTaylorCoeff (L.scale c) k = c * L.scaledTaylorCoeff k := by
  unfold ExpPoly.scale
  split_ifs with hc
  · subst hc; simp
  · induction L with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, ExpPoly.scaledTaylorCoeff_cons, ih]
      simp only [ExpTerm.scaledTaylorCoeff]
      split_ifs <;> ring

private theorem scaledTaylorCoeff_neg (L : ExpPoly) (k : ℕ) :
    ExpPoly.scaledTaylorCoeff L.neg k = -L.scaledTaylorCoeff k := by
  simp [ExpPoly.neg, scaledTaylorCoeff_scale]

private theorem scaledTaylorCoeff_sub (L₁ L₂ : ExpPoly) (k : ℕ) :
    ExpPoly.scaledTaylorCoeff (L₁.sub L₂) k =
      L₁.scaledTaylorCoeff k - L₂.scaledTaylorCoeff k := by
  simp [ExpPoly.sub, scaledTaylorCoeff_append, scaledTaylorCoeff_neg, sub_eq_add_neg]

private theorem scaledTaylorCoeff_shift (r : ℕ) (L : ExpPoly) (m : ℕ) :
    ExpPoly.scaledTaylorCoeff (L.shift r) m =
      if r ≤ m then (Nat.descFactorial m r : ℤ) * L.scaledTaylorCoeff (m - r) else 0 := by
  induction L with
  | nil => simp [ExpPoly.shift]
  | cons e es ih =>
    simp only [ExpPoly.shift, List.map_cons, ExpPoly.scaledTaylorCoeff_cons] at ih ⊢
    rw [ih]
    split_ifs with hrm
    · rw [mul_add]
      congr 1
      simp only [ExpTerm.scaledTaylorCoeff]
      have hsub_eq : m - (e.deg + r) = (m - r) - e.deg := by omega
      by_cases he : e.deg ≤ m - r
      · have hle : e.deg + r ≤ m := by omega
        simp only [hle, ↓reduceIte, he]
        rw [hsub_eq]
        have hdesc : Nat.descFactorial m r *
            (Nat.factorial (m - r) / Nat.factorial (m - r - e.deg)) =
            Nat.factorial m / Nat.factorial (m - r - e.deg) := by
          rw [Nat.descFactorial_eq_div hrm]
          have hd1 : Nat.factorial (m - r) ∣ Nat.factorial m :=
            Nat.factorial_dvd_factorial (by omega)
          have hd2 : Nat.factorial (m - r - e.deg) ∣ Nat.factorial (m - r) :=
            Nat.factorial_dvd_factorial (by omega)
          have hd3 : Nat.factorial (m - r - e.deg) ∣ Nat.factorial m := dvd_trans hd2 hd1
          have hnz1 : (Nat.factorial (m - r) : ℝ) ≠ 0 := by positivity
          have hnz2 : (Nat.factorial (m - r - e.deg) : ℝ) ≠ 0 := by positivity
          have hcast : ((Nat.factorial m / Nat.factorial (m - r) *
              (Nat.factorial (m - r) / Nat.factorial (m - r - e.deg)) : ℕ) : ℝ) =
              ((Nat.factorial m / Nat.factorial (m - r - e.deg) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_div hd1 hnz1, Nat.cast_div hd2 hnz2,
              Nat.cast_div hd3 hnz2]
            field_simp
          exact_mod_cast hcast
        have hdescZ : (Nat.descFactorial m r : ℤ) *
            ((Nat.factorial (m - r) / Nat.factorial (m - r - e.deg) : ℕ) : ℤ) =
            ((Nat.factorial m / Nat.factorial (m - r - e.deg) : ℕ) : ℤ) := by
          exact_mod_cast hdesc
        calc (e.coeff * e.rate ^ (m - r - e.deg) *
              ((Nat.factorial m / Nat.factorial (m - r - e.deg) : ℕ) : ℤ))
            = e.coeff * e.rate ^ (m - r - e.deg) *
                ((Nat.descFactorial m r : ℤ) *
                  ((Nat.factorial (m - r) / Nat.factorial (m - r - e.deg) : ℕ) : ℤ)) := by
              rw [hdescZ]
          _ = (Nat.descFactorial m r : ℤ) * (e.coeff * e.rate ^ (m - r - e.deg) *
                ((Nat.factorial (m - r) / Nat.factorial (m - r - e.deg) : ℕ) : ℤ)) := by ring
      · have hnot : ¬ e.deg + r ≤ m := by omega
        simp only [hnot, ↓reduceIte, he, mul_zero]
    · have hnot : ¬ e.deg + r ≤ m := by omega
      simp only [ExpTerm.scaledTaylorCoeff, hnot, ↓reduceIte, zero_add]

private theorem mulIntPolyTableGo_eq (L : ExpPoly) (tbl : List ℤ) (m : ℕ)
    (htbl : ∀ r ≤ m, tbl.getD r 0 = L.scaledTaylorCoeff r) (k : ℕ) (p : IntPoly) :
    mulIntPolyTableGo tbl m k p = ExpPoly.scaledTaylorCoeff (mulIntPolyGo L k p) m := by
  induction p generalizing k with
  | nil => simp [mulIntPolyTableGo, mulIntPolyGo]
  | cons c cs ih =>
    simp only [mulIntPolyTableGo, mulIntPolyGo, scaledTaylorCoeff_append,
      scaledTaylorCoeff_shift, scaledTaylorCoeff_scale, ih (k + 1)]
    congr 1
    split_ifs with hkm
    · rw [htbl (m - k) (by omega)]
      ring
    · rfl

private theorem mulIntPolyTable_eq (L : ExpPoly) (tbl : List ℤ) (m : ℕ) (p : IntPoly)
    (htbl : ∀ r ≤ m, tbl.getD r 0 = L.scaledTaylorCoeff r) :
    mulIntPolyTable p tbl m = ExpPoly.scaledTaylorCoeff (L.mulIntPoly p) m :=
  mulIntPolyTableGo_eq L tbl m htbl 0 p

private theorem scaledTaylorCoeff_compress (L : ExpPoly) (m : ℕ) :
    ExpPoly.scaledTaylorCoeff L.compress m = L.scaledTaylorCoeff m := by
  have haux : ∀ (t : ExpTerm) (acc : ExpPoly),
      ExpPoly.scaledTaylorCoeff (insertTermAux t acc) m =
        acc.scaledTaylorCoeff m + t.scaledTaylorCoeff m := by
    intro t acc
    induction acc with
    | nil => simp [insertTermAux]
    | cons e es ih =>
      unfold insertTermAux
      by_cases hmatch : e.deg = t.deg ∧ e.rate = t.rate
      · obtain ⟨hd, hr⟩ := hmatch
        simp only [hd, hr, and_self, ↓reduceIte]
        by_cases hzero : e.coeff + t.coeff = 0
        · simp only [hzero, ↓reduceIte, ExpPoly.scaledTaylorCoeff_cons]
          have hzero_term : e.scaledTaylorCoeff m + t.scaledTaylorCoeff m = 0 := by
            simp only [ExpTerm.scaledTaylorCoeff, hd, hr]
            split_ifs
            · have : e.coeff = -t.coeff := by omega
              rw [this]; ring
            · rfl
          linarith
        · simp only [hzero, ↓reduceIte, ExpPoly.scaledTaylorCoeff_cons]
          simp only [ExpTerm.scaledTaylorCoeff, hd, hr]
          split_ifs <;> ring
      · simp only [hmatch, ↓reduceIte, ExpPoly.scaledTaylorCoeff_cons, ih]
        ring
  have hins : ∀ (acc : ExpPoly) (t : ExpTerm),
      ExpPoly.scaledTaylorCoeff (insertTerm acc t) m =
        acc.scaledTaylorCoeff m + t.scaledTaylorCoeff m := by
    intro acc t
    unfold insertTerm
    split_ifs with ht
    · have hz : t.scaledTaylorCoeff m = 0 := by simp [ExpTerm.scaledTaylorCoeff, ht]
      rw [hz, add_zero]
    · exact haux t acc
  unfold ExpPoly.compress
  have hgen : ∀ (acc M : ExpPoly),
      ExpPoly.scaledTaylorCoeff (M.foldl insertTerm acc) m =
        acc.scaledTaylorCoeff m + M.scaledTaylorCoeff m := by
    intro acc M
    induction M generalizing acc with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldl_cons, ExpPoly.scaledTaylorCoeff_cons, ih, hins]
      ring
  simpa using hgen [] L

private theorem taylorTable_getD {e : ExpPoly} {M r : ℕ} (hr : r < M) :
    (taylorTable e M).getD r 0 = e.scaledTaylorCoeff r := by
  unfold taylorTable
  simp [List.getD_eq_getElem?_getD, hr]

private theorem foldl_le_max_add {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    f i ≤ (List.finRange n).foldl (fun acc j ↦ max acc (f j)) 0 := by
  have hgen : ∀ (l : List (Fin n)) (init : ℕ), i ∈ l →
      f i ≤ l.foldl (fun acc j ↦ max acc (f j)) init := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons a as ih =>
      intro init hi
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hi with rfl | hmem
      · have hle : ∀ (m : List (Fin n)) (x : ℕ),
            x ≤ m.foldl (fun acc j ↦ max acc (f j)) x := by
          intro m
          induction m with
          | nil => intro x; exact le_rfl
          | cons b bs ihb =>
            intro x
            exact le_trans (le_max_left x (f b)) (ihb _)
        exact le_trans (le_max_right init (f i)) (hle as _)
      · exact ih _ hmem
  exact hgen (List.finRange n) 0 (List.mem_finRange i)

private theorem mulPolyMatrix_scaledTaylorCoeff_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) IntPoly)
    (A : Matrix (Fin n) (Fin n) ExpPoly) (i j : Fin n) (M m : ℕ) (hm : m < M) :
    (mulPolyMatrix Q A i j).scaledTaylorCoeff m =
      (List.finRange n).foldl
        (fun acc k ↦ acc + mulIntPolyTable (Q i k) (taylorTable (A k j) M) m) 0 := by
  unfold mulPolyMatrix
  rw [scaledTaylorCoeff_compress]
  have hflat : ∀ (l : List (Fin n)) (init : ℤ),
      init + ExpPoly.scaledTaylorCoeff (l.flatMap fun k ↦ (A k j).mulIntPoly (Q i k)) m =
      l.foldl (fun acc k ↦ acc + mulIntPolyTable (Q i k) (taylorTable (A k j) M) m) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k ks ih =>
      intro init
      simp only [List.flatMap_cons, scaledTaylorCoeff_append, List.foldl_cons]
      rw [← add_assoc, ih]
      congr 1
      have heq := mulIntPolyTable_eq (A k j) (taylorTable (A k j) M) m (Q i k)
        fun r hr ↦ taylorTable_getD (lt_of_le_of_lt hr hm)
      rw [heq]
  simpa using hflat (List.finRange n) 0

theorem checkPrecond_of_fast {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (h : checkPrecondFast A Q d scale = true) :
    checkPrecond A Q d scale = true := by
  unfold checkPrecondFast at h
  dsimp only at h
  set M := (List.finRange n).foldl (fun acc i ↦ max acc (d i + 1)) 0
  unfold checkPrecond
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hi_fast := h i hi
  rw [Bool.and_eq_true, List.all_eq_true] at hi_fast
  rw [Bool.and_eq_true]
  refine ⟨hi_fast.1, List.all_eq_true.mpr fun j hj ↦ ?_⟩
  have hj_fast := hi_fast.2 j hj
  rw [Bool.and_eq_true, List.all_eq_true] at hj_fast
  have hdiM : d i < M := foldl_le_max_add (fun r ↦ d r + 1) i
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · unfold checkVanishBelow
    rw [List.all_eq_true]
    intro m hm
    have hm_lt : m < d i := List.mem_range.mp hm
    have hmeq := mulPolyMatrix_scaledTaylorCoeff_eq Q A i j M m (lt_trans hm_lt hdiM)
    simpa [hmeq] using hj_fast.1 m hm
  · have hdeq := mulPolyMatrix_scaledTaylorCoeff_eq Q A i j M (d i) hdiM
    simpa [hdeq] using hj_fast.2

theorem checkResidual_of_fast {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {b : Fin n → ExpPoly} {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ}
    {p : Fin n → IntPoly} {D : ℤ} {K : ℕ}
    (h : checkResidualFast A b Q d p D K = true) :
    checkResidual A b Q d p D K = true := by
  unfold checkResidualFast at h
  dsimp only at h
  set M := (List.finRange n).foldl (fun acc i ↦ max acc (d i + K)) 0
  let tblA : Fin n → Fin n → List ℤ := fun k j ↦ taylorTable (A k j) M
  let tblRes : Fin n → List ℤ := fun k ↦
    (List.range M).map fun m ↦
      (List.finRange n).foldl (fun acc j ↦ acc + mulIntPolyTable (p j) (tblA k j) m) 0 -
        D * (b k).scaledTaylorCoeff m
  have hres_tbl : ∀ (k : Fin n) (r : ℕ), r < M →
      (tblRes k).getD r 0 = (residualVec A b p D k).scaledTaylorCoeff r := by
    intro k r hr
    simp only [tblRes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
      Option.map_some, Option.getD_some]
    unfold residualVec
    rw [scaledTaylorCoeff_compress, scaledTaylorCoeff_sub, scaledTaylorCoeff_scale]
    congr 1
    have hflat : ∀ (l : List (Fin n)) (init : ℤ),
        init + ExpPoly.scaledTaylorCoeff (l.flatMap fun j ↦ (A k j).mulIntPoly (p j)) r =
        l.foldl (fun acc j ↦ acc + mulIntPolyTable (p j) (tblA k j) r) init := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons j js ih =>
        intro init
        simp only [List.flatMap_cons, scaledTaylorCoeff_append, List.foldl_cons]
        rw [← add_assoc, ih]
        congr 1
        have heq := mulIntPolyTable_eq (A k j) (tblA k j) r (p j)
          fun s hs ↦ taylorTable_getD (lt_of_le_of_lt hs hr)
        rw [heq]
    simpa using (hflat (List.finRange n) 0).symm
  rw [Bool.and_eq_true, List.all_eq_true] at h
  unfold checkResidual
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hi_fast := h.2 i hi
  rw [List.all_eq_true] at hi_fast
  unfold checkVanishBelow
  rw [List.all_eq_true]
  intro m hm
  have hm_lt : m < d i + K := List.mem_range.mp hm
  have hmM : m < M := lt_of_lt_of_le hm_lt (foldl_le_max_add (fun r ↦ d r + K) i)
  unfold mulPolyVec
  rw [scaledTaylorCoeff_compress]
  have hflat : ∀ (l : List (Fin n)) (init : ℤ),
      init + ExpPoly.scaledTaylorCoeff
          (l.flatMap fun k ↦ (residualVec A b p D k).mulIntPoly (Q i k)) m =
      l.foldl (fun acc k ↦ acc + mulIntPolyTable (Q i k) (tblRes k) m) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k ks ih =>
      intro init
      simp only [List.flatMap_cons, scaledTaylorCoeff_append, List.foldl_cons]
      rw [← add_assoc, ih]
      congr 1
      have heq := mulIntPolyTable_eq (residualVec A b p D k) (tblRes k) m (Q i k)
        fun s hs ↦ hres_tbl k s (lt_of_le_of_lt hs hmM)
      rw [heq]
  have hsum : ExpPoly.scaledTaylorCoeff
      (List.flatMap (fun k ↦ (residualVec A b p D k).mulIntPoly (Q i k)) (List.finRange n)) m =
      (List.finRange n).foldl (fun acc k ↦ acc + mulIntPolyTable (Q i k) (tblRes k) m) 0 := by
    simpa using hflat (List.finRange n) 0
  rw [hsum]
  exact hi_fast m hm

/-- Normalized preconditioned matrix
`M(t) i j := ((d i)! / scale i) * ((Q(t) * A(t)) i j) / t^(d i)`. -/
private noncomputable def precondMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (Q : Matrix (Fin n) (Fin n) IntPoly) (d : Fin n → ℕ) (scale : Fin n → ℤ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((Nat.factorial (d i) : ℝ) / (scale i : ℝ)) *
    ((mulPolyMatrix Q A i j).eval t / t ^ d i)

private theorem precondMat_entry_tendsto {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (hpre : checkPrecond A Q d scale = true) (i j : Fin n) :
    Tendsto (fun t ↦ precondMat A Q d scale t i j) (𝓝[≠] 0)
      (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
  have hi := List.all_eq_true.mp hpre i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hi
  have hsc_ne : (scale i : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by simpa using hi.1)
  have hj := List.all_eq_true.mp hi.2 j (List.mem_finRange j)
  rw [Bool.and_eq_true] at hj
  have hvan := scaledTaylorCoeff_eq_zero_of_checkVanishBelow hj.1
  have hlead : (mulPolyMatrix Q A i j).scaledTaylorCoeff (d i) =
      if i = j then scale i else 0 := beq_iff_eq.mp hj.2
  have htend := (ExpPoly.tendsto_div_pow_of_scaledTaylorCoeff hvan).const_mul
    ((Nat.factorial (d i) : ℝ) / (scale i : ℝ))
  have hval : ((Nat.factorial (d i) : ℝ) / (scale i : ℝ)) *
      (mulPolyMatrix Q A i j).taylorCoeff (d i) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [ExpPoly.taylorCoeff_def, hlead]
    have hfac : (Nat.factorial (d i) : ℝ) ≠ 0 := by positivity
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.one_apply_eq]
      field_simp
    · simp only [hij, ↓reduceIte, Int.cast_zero, zero_div, mul_zero]
      exact (Matrix.one_apply_ne hij).symm
  simpa only [precondMat, Matrix.of_apply, hval] using htend

private theorem precondMat_tendsto_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (hpre : checkPrecond A Q d scale = true) :
    Tendsto (precondMat A Q d scale) (𝓝[≠] 0) (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    precondMat_entry_tendsto hpre i j

private theorem continuous_matrix_det {n : ℕ} :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have hdet : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i := by
    ext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  fun_prop

private theorem continuous_matrix_adjugate {n : ℕ} :
    Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hadj : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) =
      fun M ↦ Matrix.det (M.updateRow j (Pi.single i 1)) := by
    ext M; exact Matrix.adjugate_apply M i j
  rw [hadj]
  refine continuous_matrix_det.comp ?_
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hr]
    exact (continuous_apply c).comp (continuous_apply r)

private theorem precondMat_inv_entry_tendsto {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (hpre : checkPrecond A Q d scale = true) (i j : Fin n) :
    Tendsto (fun t ↦ (precondMat A Q d scale t)⁻¹ i j) (𝓝[≠] 0)
      (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
  have hM := precondMat_tendsto_one hpre
  have hdet : Tendsto (fun t ↦ (precondMat A Q d scale t).det) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (continuous_matrix_det.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp hM
    rw [Matrix.det_one] at h1
    exact h1
  have hadj : Tendsto (fun t ↦ (precondMat A Q d scale t).adjugate i j) (𝓝[≠] 0)
      (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_matrix_adjugate)
    have h1 := (hcont.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp hM
    rw [Matrix.adjugate_one] at h1
    exact h1
  have hdiv : Tendsto (fun t ↦ (precondMat A Q d scale t).det⁻¹ *
      (precondMat A Q d scale t).adjugate i j) (𝓝[≠] 0)
      (𝓝 ((1 : ℝ)⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) i j)) :=
    (hdet.inv₀ one_ne_zero).mul hadj
  simpa only [inv_one, one_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv'] using hdiv

/-- **Eventual invertibility of the collocation matrix**: if `checkPrecond A Q d scale = true`,
then `evalMatrix A t` has nonzero determinant (is invertible) on a punctured neighborhood of
`t = 0`. -/
theorem eventually_isUnit_det_of_checkPrecond {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (hpre : checkPrecond A Q d scale = true) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnit (Matrix.det (evalMatrix A t)) := by
  have hM := precondMat_tendsto_one hpre
  have hdet : Tendsto (fun t ↦ (precondMat A Q d scale t).det) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (continuous_matrix_det.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp hM
    rw [Matrix.det_one] at h1
    exact h1
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (precondMat A Q d scale t).det ≠ 0 :=
    hdet.eventually_ne one_ne_zero
  filter_upwards [hpos, self_mem_nhdsWithin] with t hMt _ht
  have hfac : precondMat A Q d scale t =
      Matrix.diagonal (fun i ↦ ((Nat.factorial (d i) : ℝ) / (scale i : ℝ)) / t ^ d i) *
      ((Matrix.of fun r c ↦ IntPoly.eval (Q r c) t) * evalMatrix A t) := by
    ext i j
    simp only [precondMat, Matrix.of_apply, Matrix.diagonal_mul, eval_mulPolyMatrix]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul] at hMt
  have hQA_ne : (Matrix.of fun r c ↦ IntPoly.eval (Q r c) t).det * (evalMatrix A t).det ≠ 0 :=
    right_ne_zero_of_mul hMt
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hQA_ne)

/-- **Exact `O(t^K)` asymptotic expansion of the collocation solution**:
if `checkPrecond A Q d scale = true` and `checkResidual A b Q d p D K = true`, then for any
function `w : ℝ → Fin n → ℝ` that eventually satisfies the exact linear system
`evalMatrix A t *ᵥ w t = evalVec b t` on `𝓝[≠] 0`, each component satisfies
`w t i - IntPoly.eval (p i) t / D = O(t ^ K)` as `t → 0` (`t ≠ 0`). -/
theorem isBigO_solution_sub_of_checkResidual {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {b : Fin n → ExpPoly} {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ}
    {scale : Fin n → ℤ} {p : Fin n → IntPoly} {D : ℤ} {K : ℕ}
    (hpre : checkPrecond A Q d scale = true)
    (hres : checkResidual A b Q d p D K = true)
    {w : ℝ → Fin n → ℝ}
    (hsol : ∀ᶠ t in 𝓝[≠] (0 : ℝ), evalMatrix A t *ᵥ w t = evalVec b t) :
    ∀ i : Fin n, (fun t : ℝ ↦ w t i - IntPoly.eval (p i) t / (D : ℝ)) =O[𝓝[≠] 0]
      fun t : ℝ ↦ t ^ K := by
  rw [checkResidual, Bool.and_eq_true] at hres
  have hD_ne : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by simpa using hres.1)
  have hM_tend := precondMat_tendsto_one hpre
  have hdet_tend : Tendsto (fun t ↦ (precondMat A Q d scale t).det) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (continuous_matrix_det.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp hM_tend
    rw [Matrix.det_one] at h1
    exact h1
  have hinv_bdd : ∀ i j : Fin n, (fun t ↦ (precondMat A Q d scale t)⁻¹ i j) =O[𝓝[≠] 0]
      fun _ : ℝ ↦ (1 : ℝ) := fun i j ↦
    (precondMat_inv_entry_tendsto hpre i j).isBigO_one ℝ
  let r : ℝ → Fin n → ℝ := fun t j ↦
    ((Nat.factorial (d j) : ℝ) / (scale j : ℝ)) / (D : ℝ) *
      ((mulPolyVec Q (residualVec A b p D) j).eval t / t ^ d j)
  have hr_bigO : ∀ j : Fin n, (fun t ↦ r t j) =O[𝓝[≠] 0] fun t : ℝ ↦ t ^ K := by
    intro j
    have hj := List.all_eq_true.mp hres.2 j (List.mem_finRange j)
    have hvan := scaledTaylorCoeff_eq_zero_of_checkVanishBelow hj
    have hbig : (mulPolyVec Q (residualVec A b p D) j).eval =O[𝓝[≠] 0]
        fun t : ℝ ↦ t ^ (d j + K) :=
      (ExpPoly.isBigO_pow_of_scaledTaylorCoeff hvan).mono nhdsWithin_le_nhds
    have hdiv : (fun t : ℝ ↦ (mulPolyVec Q (residualVec A b p D) j).eval t / t ^ d j) =O[𝓝[≠] 0]
        fun t : ℝ ↦ t ^ K := by
      have hm := hbig.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ (t ^ d j)⁻¹) (𝓝[≠] 0))
      refine hm.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        rw [div_eq_mul_inv]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have htd : t ^ d j ≠ 0 := pow_ne_zero (d j) ht
        rw [pow_add]
        field_simp
    exact hdiv.const_mul_left _
  have hdet_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (precondMat A Q d scale t).det ≠ 0 :=
    hdet_tend.eventually_ne one_ne_zero
  have heq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i : Fin n,
      w t i - IntPoly.eval (p i) t / (D : ℝ) =
        -∑ j : Fin n, (precondMat A Q d scale t)⁻¹ i j * r t j := by
    filter_upwards [hsol, hdet_ne, self_mem_nhdsWithin] with t hAt hMt _ht
    let Qmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ IntPoly.eval (Q r c) t
    let Dmat : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun k ↦ ((Nat.factorial (d k) : ℝ) / (scale k : ℝ)) / t ^ d k)
    have hMr : precondMat A Q d scale t *ᵥ (fun j ↦ IntPoly.eval (p j) t / (D : ℝ) - w t j) =
        r t := by
      have hfac : precondMat A Q d scale t = Dmat * (Qmat * evalMatrix A t) := by
        ext a c
        simp only [precondMat, Dmat, Qmat, Matrix.of_apply, Matrix.diagonal_mul, eval_mulPolyMatrix]
        ring
      have hsub : evalMatrix A t *ᵥ (fun k ↦ IntPoly.eval (p k) t / (D : ℝ) - w t k) =
          (D : ℝ)⁻¹ • evalVec (residualVec A b p D) t := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, evalVec, eval_residualVec, Pi.sub_apply]
        have hlin : (evalMatrix A t *ᵥ (fun m ↦ IntPoly.eval (p m) t / (D : ℝ) - w t m)) k =
            (D : ℝ)⁻¹ * (evalMatrix A t *ᵥ (fun m ↦ IntPoly.eval (p m) t)) k -
            (evalMatrix A t *ᵥ w t) k := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hlin, hAt]
        simp only [evalVec]
        field_simp
      rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      ext j
      simp only [Dmat, Qmat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        ← eval_mulPolyVec]
      dsimp only [r]
      ring
    have hinv_eq : (fun j ↦ IntPoly.eval (p j) t / (D : ℝ) - w t j) =
        (precondMat A Q d scale t)⁻¹ *ᵥ r t := by
      have hmul := congrArg ((precondMat A Q d scale t)⁻¹ *ᵥ ·) hMr
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt),
        Matrix.one_mulVec] at hmul
      exact hmul
    intro i
    have hi := congrFun hinv_eq i
    simp only [Matrix.mulVec, dotProduct] at hi
    linarith
  intro i
  have hsum_bigO : (fun t ↦ -∑ j : Fin n, (precondMat A Q d scale t)⁻¹ i j * r t j) =O[𝓝[≠] 0]
      fun t : ℝ ↦ t ^ K := by
    refine Asymptotics.IsBigO.neg_left ?_
    refine (Asymptotics.IsBigO.sum fun j _ ↦ ?_).congr_left fun t ↦ Finset.sum_apply t _ _
    have hm := (hinv_bdd i j).mul (hr_bigO j)
    exact hm.congr_right fun t ↦ one_mul _
  refine hsum_bigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with t ht
  exact (ht i).symm

/-- **Flat-limit convergence of the collocation solution**: under `checkPrecond` and `checkResidual`
with `K ≥ 1`, the exact collocation solution `w(t)` converges as `t → 0` (`t ≠ 0`) to the flat-limit
rational vector `(p i).headD 0 / D`. -/
theorem tendsto_solution_of_checkResidual {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {b : Fin n → ExpPoly} {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ}
    {scale : Fin n → ℤ} {p : Fin n → IntPoly} {D : ℤ} {K : ℕ}
    (hpre : checkPrecond A Q d scale = true)
    (hres : checkResidual A b Q d p D K = true)
    (hK : 1 ≤ K)
    {w : ℝ → Fin n → ℝ}
    (hsol : ∀ᶠ t in 𝓝[≠] (0 : ℝ), evalMatrix A t *ᵥ w t = evalVec b t) :
    ∀ i : Fin n, Tendsto (fun t : ℝ ↦ w t i) (𝓝[≠] 0)
      (𝓝 (((p i).headD 0 : ℝ) / (D : ℝ))) := by
  intro i
  have hbig := isBigO_solution_sub_of_checkResidual hpre hres hsol i
  have hpow0 : Tendsto (fun t : ℝ ↦ t ^ K) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ K = 0 := zero_pow (by omega)
    have hcont : Continuous (fun t : ℝ ↦ t ^ K) := continuous_pow K
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdiff0 : Tendsto (fun t : ℝ ↦ w t i - IntPoly.eval (p i) t / (D : ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    hbig.trans_tendsto hpow0
  have hp_cont : Continuous (fun t : ℝ ↦ IntPoly.eval (p i) t / (D : ℝ)) := by
    have hpoly : ∀ q : IntPoly, Continuous (fun t : ℝ ↦ IntPoly.eval q t) := by
      intro q
      induction q with
      | nil => exact continuous_const
      | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)
    exact (hpoly (p i)).div_const (D : ℝ)
  have hp0 : IntPoly.eval (p i) 0 = ((p i).headD 0 : ℝ) := by
    cases p i <;> simp
  have hp_tend : Tendsto (fun t : ℝ ↦ IntPoly.eval (p i) t / (D : ℝ)) (𝓝[≠] 0)
      (𝓝 (((p i).headD 0 : ℝ) / (D : ℝ))) := by
    have h1 : Tendsto (fun t : ℝ ↦ IntPoly.eval (p i) t / (D : ℝ)) (𝓝[≠] 0)
        (𝓝 (IntPoly.eval (p i) 0 / (D : ℝ))) :=
      (hp_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hp0] using h1
  have hadd := hdiff0.add hp_tend
  simpa using hadd

/-- Canonical dimensionless collocation weight vector `w(t)` extending the exact matrix-inverse
solution `(evalMatrix A t)⁻¹ *ᵥ evalVec b t` for `t ≠ 0` continuously across the flat limit `t = 0`
by `(p i).headD 0 / D`. -/
noncomputable def collocationSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (b : Fin n → ExpPoly) (p : Fin n → IntPoly) (D : ℤ) (t : ℝ) : Fin n → ℝ :=
  if t = 0 then fun i ↦ ((p i).headD 0 : ℝ) / (D : ℝ)
  else (evalMatrix A t)⁻¹ *ᵥ evalVec b t

theorem collocationSol_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (b : Fin n → ExpPoly) (p : Fin n → IntPoly) (D : ℤ) (i : Fin n) :
    collocationSol A b p D 0 i = ((p i).headD 0 : ℝ) / (D : ℝ) := by
  simp [collocationSol]

theorem collocationSol_of_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ExpPoly)
    (b : Fin n → ExpPoly) (p : Fin n → IntPoly) (D : ℤ) {t : ℝ} (ht : t ≠ 0) :
    collocationSol A b p D t = (evalMatrix A t)⁻¹ *ᵥ evalVec b t := by
  simp [collocationSol, ht]

/-- Eventually on `𝓝[≠] 0`, `collocationSol` satisfies the exact collocation linear system
`evalMatrix A t *ᵥ w t = evalVec b t` and is the unique solution. -/
theorem eventually_collocationSol_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ} {scale : Fin n → ℤ}
    (b : Fin n → ExpPoly) (p : Fin n → IntPoly) (D : ℤ)
    (hpre : checkPrecondFast A Q d scale = true) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix A t *ᵥ collocationSol A b p D t = evalVec b t ∧
      ∀ v : Fin n → ℝ, evalMatrix A t *ᵥ v = evalVec b t → v = collocationSol A b p D t := by
  have hunit := eventually_isUnit_det_of_checkPrecond (checkPrecond_of_fast hpre)
  filter_upwards [hunit, self_mem_nhdsWithin] with t hdet ht
  have ht_ne : t ≠ 0 := ht
  rw [collocationSol_of_ne_zero A b p D ht_ne]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · have hm := congrArg ((evalMatrix A t)⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm

/-- **Full-neighborhood `O(t^K)` asymptotic expansion** of `collocationSol` across `𝓝 0`
(including `t = 0`), valid for `K ≥ 1`. -/
theorem isBigO_collocationSol_sub_nhds {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {b : Fin n → ExpPoly} {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ}
    {scale : Fin n → ℤ} {p : Fin n → IntPoly} {D : ℤ} {K : ℕ}
    (hpre : checkPrecondFast A Q d scale = true)
    (hres : checkResidualFast A b Q d p D K = true)
    (hK : 1 ≤ K) (i : Fin n) :
    (fun t : ℝ ↦ collocationSol A b p D t i - IntPoly.eval (p i) t / (D : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ K := by
  have hsol : ∀ᶠ t in 𝓝[≠] (0 : ℝ), evalMatrix A t *ᵥ collocationSol A b p D t = evalVec b t :=
    (eventually_collocationSol_spec b p D hpre).mono fun _ ht ↦ ht.1
  have hpunc := isBigO_solution_sub_of_checkResidual
    (checkPrecond_of_fast hpre) (checkResidual_of_fast hres) hsol i
  obtain ⟨c, hc⟩ := hpunc.bound
  rw [eventually_nhdsWithin_iff] at hc
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [hc] with t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hp0 : IntPoly.eval (p i) 0 = ((p i).headD 0 : ℝ) := by cases p i <;> simp
    simp [collocationSol, hp0, zero_pow (by omega : K ≠ 0)]
  · exact ht ht0

/-- **Flat-limit continuity** of `collocationSol` at `t = 0`: as `t → 0`, the exact Gaussian
RBF-HFD weights converge to the compact finite-difference weights `(p i).headD 0 / D`. -/
theorem continuousAt_collocationSol_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ExpPoly}
    {b : Fin n → ExpPoly} {Q : Matrix (Fin n) (Fin n) IntPoly} {d : Fin n → ℕ}
    {scale : Fin n → ℤ} {p : Fin n → IntPoly} {D : ℤ} {K : ℕ}
    (hpre : checkPrecondFast A Q d scale = true)
    (hres : checkResidualFast A b Q d p D K = true)
    (hK : 1 ≤ K) (i : Fin n) :
    ContinuousAt (fun t : ℝ ↦ collocationSol A b p D t i) 0 := by
  have hbig := isBigO_collocationSol_sub_nhds hpre hres hK i
  have hpow0 : Tendsto (fun t : ℝ ↦ t ^ K) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ K) := continuous_pow K
    simpa [zero_pow (by omega : K ≠ 0)] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hdiff0 : Tendsto (fun t : ℝ ↦ collocationSol A b p D t i -
      IntPoly.eval (p i) t / (D : ℝ)) (𝓝 0) (𝓝 0) :=
    hbig.trans_tendsto hpow0
  have hp_cont : Continuous (fun t : ℝ ↦ IntPoly.eval (p i) t / (D : ℝ)) := by
    have hpoly : ∀ q : IntPoly, Continuous (fun t : ℝ ↦ IntPoly.eval q t) := by
      intro q
      induction q with
      | nil => exact continuous_const
      | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)
    exact (hpoly (p i)).div_const (D : ℝ)
  have hp0 : IntPoly.eval (p i) 0 = ((p i).headD 0 : ℝ) := by cases p i <;> simp
  have hadd := hdiff0.add (hp_cont.continuousAt (x := (0 : ℝ))).tendsto
  rw [ContinuousAt]
  simpa [collocationSol_zero, hp0] using hadd

end Papers.arxiv_2412_10036
