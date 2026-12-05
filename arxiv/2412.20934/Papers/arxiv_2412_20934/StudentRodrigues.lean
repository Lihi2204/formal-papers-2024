module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Student-$t$ Rodrigues Eigenfunctions

This module develops the Student-$t$ Rodrigues eigenfunction family appearing in Row 5 of Table 1
of Saber Jafarizadeh, *Optimal Diffusion Processes*, `arXiv:2412.20934v1`:

* Unnormalized Rodrigues eigenfunctions `studentRodrigues n α x` and orthonormalized
  eigenfunctions `studentEigenfn n α x`.
* Global $C^\infty$ smoothness on `ℝ`, base evaluations (`n = 0, 1`), and Leibniz-rule derivation
  of the Student-$t$ second-order differential equation on `ℝ`.
* Polynomial agreement of exact degree `n` (for `n < α`) and constant `n`-th derivative formula.
* Exact weighted $L^2(\mathbb{R})$ norm via iterated integration by parts and Legendre's Gamma
  duplication formula, yielding unit weighted $L^2(\mathbb{R})$ norm for `studentEigenfn n α`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20934.studentRodrigues`,
  `Papers.arxiv_2412_20934.studentRodrigues_def`,
  `Papers.arxiv_2412_20934.contDiff_studentRodrigues`,
  `Papers.arxiv_2412_20934.studentRodrigues_ode`,
  `Papers.arxiv_2412_20934.exists_polynomial_studentRodrigues`,
  `Papers.arxiv_2412_20934.exists_polynomial_natDegree_eq_studentRodrigues`,
  `Papers.arxiv_2412_20934.iteratedDeriv_studentRodrigues`,
  `Papers.arxiv_2412_20934.integrable_studentRodrigues_sq_mul_weight`,
  `Papers.arxiv_2412_20934.integral_studentRodrigues_sq_mul_weight`.
* `Papers.arxiv_2412_20934.studentEigenfn`,
  `Papers.arxiv_2412_20934.studentEigenfn_def`,
  `Papers.arxiv_2412_20934.contDiff_studentEigenfn`,
  `Papers.arxiv_2412_20934.studentEigenfn_ode`,
  `Papers.arxiv_2412_20934.integrable_studentEigenfn_sq_mul_weight`,
  `Papers.arxiv_2412_20934.integral_studentEigenfn_sq_mul_weight`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1, Row 5 (Student
  Process): `studentRodrigues`, `studentRodrigues_ode`, `integral_studentRodrigues_sq_mul_weight`,
  `studentEigenfn`, `studentEigenfn_ode`, `integral_studentEigenfn_sq_mul_weight`.

## Formalization Notes

* In Table 1, Row 5 (Student Process), the normalizing prefactor of
  $\phi_n(x)$ omits the factor $1 / \sqrt{\Gamma(2\alpha + 1 - n)}$ inside the square root;
  `studentEigenfn` includes this factor so that $\int_{\mathbb{R}} \phi_n(x)^2 \pi(x)\,dx = 1$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2412_20934

/-! ### 1. Polynomial & Leibniz Helpers -/

section RodriguesHelpers

private lemma contDiff_poly_eval (Q : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ => Q.eval x) := by
  have h : (fun x : ℝ => Q.eval x) =
      fun x : ℝ => ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * x ^ i := by
    ext x; exact Q.eval_eq_sum_range x
  rw [h]; exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

private lemma contDiff_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) fun m _ => ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact hf.differentiable_iteratedDeriv (m + k) (by norm_cast; exact ENat.natCast_lt_top (m + k))

private lemma iteratedDeriv_eval_poly (Q : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => Q.eval y) x = ((derivative^[k]) Q).eval x := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun y : ℝ => Q.eval y) = fun y : ℝ => Q.derivative.eval y := by
      ext y; exact (Q.hasDerivAt y).deriv
    rw [hd, ih Q.derivative]

private lemma iteratedDeriv_poly_eval (P : ℝ[X]) {n : ℕ} (hdeg : P.natDegree ≤ n) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => P.eval y) x = (n ! : ℝ) * P.coeff n := by
  have hfn : (fun y : ℝ => P.eval y) = fun y : ℝ => ∑ j ∈ range (n + 1), P.coeff j * y ^ j := by
    ext y; exact P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) y
  rw [hfn, iteratedDeriv_fun_sum fun j _ => (contDiff_const.mul (contDiff_id.pow j)).contDiffAt]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rw [sum_eq_single n]
  · simp [Nat.descFactorial_self, mul_comm]
  · intro j hj hne
    have hlt : j < n := by have := Finset.mem_range.mp hj; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private lemma iteratedDeriv_eval_poly_eq_zero (Q : ℝ[X]) {k : ℕ} (hk : Q.natDegree < k) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => Q.eval y) x = 0 := by
  rw [iteratedDeriv_poly_eval Q hk.le x, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

private lemma iteratedDeriv_poly_eq_poly (P : ℝ[X]) (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree - k ∧
      ∀ x : ℝ, iteratedDeriv k (fun y : ℝ => P.eval y) x = Q.eval x := by
  refine ⟨(derivative^[k]) P, ?_, fun x => iteratedDeriv_eval_poly P k x⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le (p := _)).trans (by omega)

private lemma leibniz_quad_lin_ode (A B : ℝ[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 1)
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hdf : ContDiffAt ℝ ∞ (deriv f) x)
    (heq : ((fun y : ℝ => A.eval y) * deriv f) =ᶠ[𝓝 x] ((fun y : ℝ => B.eval y) * f))
    (n : ℕ) :
    A.eval x * deriv (deriv (iteratedDeriv n f)) x +
      (((n : ℝ) + 1) * A.derivative.eval x - B.eval x) * deriv (iteratedDeriv n f) x +
      (((n : ℝ) + 1) * ((n : ℝ) / 2 * A.derivative.derivative.eval x - B.derivative.eval x)) *
        iteratedDeriv n f x = 0 := by
  have hiter := heq.iteratedDeriv_eq (n + 1)
  rw [iteratedDeriv_mul ((contDiff_poly_eval A).contDiffAt.of_le le_top) (hdf.of_le (by simp)),
    iteratedDeriv_mul ((contDiff_poly_eval B).contDiffAt.of_le le_top)
      (hf.of_le (by simp))] at hiter
  have hrhs : ∑ i ∈ range (n + 2),
      ((n + 1).choose i : ℝ) * iteratedDeriv i (fun y : ℝ => B.eval y) x *
        iteratedDeriv (n + 1 - i) f x =
      B.eval x * iteratedDeriv (n + 1) f x +
        ((n : ℝ) + 1) * B.derivative.eval x * iteratedDeriv n f x := by
    rw [sum_range_succ', sum_range_succ']
    have hrem : ∑ i ∈ range n,
        ((n + 1).choose (i + 2) : ℝ) * iteratedDeriv (i + 2) (fun y : ℝ => B.eval y) x *
          iteratedDeriv (n + 1 - (i + 2)) f x = 0 :=
      sum_eq_zero fun i _ => by rw [iteratedDeriv_eval_poly_eq_zero B (by omega)]; simp
    rw [hrem, iteratedDeriv_zero, iteratedDeriv_eval_poly B 1 x]
    simp only [Function.iterate_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.choose_one_right, Nat.cast_add, Nat.add_sub_cancel, zero_add]
    ring
  have hlhs : ∑ i ∈ range (n + 2),
      ((n + 1).choose i : ℝ) * iteratedDeriv i (fun y : ℝ => A.eval y) x *
        iteratedDeriv (n + 1 - i) (deriv f) x =
      A.eval x * iteratedDeriv (n + 2) f x +
        ((n : ℝ) + 1) * A.derivative.eval x * iteratedDeriv (n + 1) f x +
        ((n : ℝ) + 1) * ((n : ℝ) / 2 * A.derivative.derivative.eval x) *
          iteratedDeriv n f x := by
    cases n with
    | zero =>
      rw [sum_range_succ, sum_range_one, iteratedDeriv_zero, iteratedDeriv_eval_poly A 1 x]
      simp [← iteratedDeriv_succ']
    | succ m =>
      rw [sum_range_succ', sum_range_succ', sum_range_succ']
      have hrem : ∑ i ∈ range m,
          ((m + 2).choose (i + 3) : ℝ) * iteratedDeriv (i + 3) (fun y : ℝ => A.eval y) x *
            iteratedDeriv (m + 2 - (i + 3)) (deriv f) x = 0 :=
        sum_eq_zero fun i _ => by rw [iteratedDeriv_eval_poly_eq_zero A (by omega)]; simp
      rw [hrem, iteratedDeriv_zero, iteratedDeriv_eval_poly A 1 x,
        iteratedDeriv_eval_poly A 2 x]
      have hch2 : ((m + 2).choose 2 : ℝ) = ((m : ℝ) + 2) * (((m : ℝ) + 1) / 2) := by
        have h := Nat.add_one_mul_choose_eq (m + 1) 1
        simp only [Nat.choose_one_right] at h
        have hcast : ((m + 2) * (m + 1) : ℝ) = ((m + 2).choose 2 : ℝ) * 2 := by exact_mod_cast h
        linarith
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_one_right, Nat.add_sub_cancel,
        zero_add, ← iteratedDeriv_succ', hch2]
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub2]; push_cast; ring
  rw [hlhs, hrhs] at hiter
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
  linear_combination hiter

end RodriguesHelpers

/-! ### 2. Student-$t$ Rodrigues Eigenfunctions `studentRodrigues` and `studentEigenfn` -/

section StudentEigenfunctions

/-- Unnormalized Student-$t$ Rodrigues eigenfunction
`R_n(x; α) = (1 + x^2)^{α + 1/2} (d^n / dx^n) (1 + x^2)^{n - α - 1/2}`. -/
def studentRodrigues (n : ℕ) (α x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (α + 1 / 2) *
    iteratedDeriv n (fun y : ℝ => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)) x

/-- Definitional unfolding of `studentRodrigues`. -/
theorem studentRodrigues_def (n : ℕ) (α x : ℝ) :
    studentRodrigues n α x =
      (1 + x ^ 2) ^ (α + 1 / 2) *
        iteratedDeriv n (fun y : ℝ => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)) x := (rfl)

private lemma contDiff_one_add_sq_rpow (s : ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ => (1 + y ^ 2) ^ s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (Real.contDiffAt_rpow_const_of_ne (by positivity : 1 + y ^ 2 ≠ 0)).comp y
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt

private lemma hasDerivAt_one_add_sq_rpow (s y : ℝ) :
    HasDerivAt (fun z : ℝ => (1 + z ^ 2) ^ s) (2 * s * y * (1 + y ^ 2) ^ (s - 1)) y := by
  have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  refine ((Real.hasDerivAt_rpow_const (p := s)
    (Or.inl (by positivity : 1 + y ^ 2 ≠ 0))).comp y h1).congr_deriv ?_
  ring

/-- Zeroth-degree Student-$t$ Rodrigues eigenfunction `R_0(x; α) = 1`. -/
@[simp]
theorem studentRodrigues_zero (α x : ℝ) : studentRodrigues 0 α x = 1 := by
  rw [studentRodrigues_def, iteratedDeriv_zero, ← Real.rpow_add (by positivity)]; norm_num

/-- First-degree Student-$t$ Rodrigues eigenfunction `R_1(x; α) = (1 - 2α) x`. -/
@[simp]
theorem studentRodrigues_one (α x : ℝ) : studentRodrigues 1 α x = (1 - 2 * α) * x := by
  rw [studentRodrigues_def, iteratedDeriv_one, (hasDerivAt_one_add_sq_rpow _ x).deriv]
  have hcomb : (1 + x ^ 2) ^ (α + 1 / 2) * (1 + x ^ 2) ^ (((1 : ℕ) : ℝ) - α - 1 / 2 - 1) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    have hexp : α + 1 / 2 + (((1 : ℕ) : ℝ) - α - 1 / 2 - 1) = 0 := by push_cast; ring
    rw [hexp, Real.rpow_zero]
  calc
    (1 + x ^ 2) ^ (α + 1 / 2) *
        (2 * (((1 : ℕ) : ℝ) - α - 1 / 2) * x * (1 + x ^ 2) ^ (((1 : ℕ) : ℝ) - α - 1 / 2 - 1))
      = ((1 + x ^ 2) ^ (α + 1 / 2) * (1 + x ^ 2) ^ (((1 : ℕ) : ℝ) - α - 1 / 2 - 1)) *
          (2 * (((1 : ℕ) : ℝ) - α - 1 / 2) * x) := by ring
    _ = (1 - 2 * α) * x := by rw [hcomb, one_mul]; push_cast; ring

private lemma one_add_sq_mul_deriv_rpow (s : ℝ) :
    ((fun y : ℝ => 1 + y ^ 2) * deriv (fun y : ℝ => (1 + y ^ 2) ^ s)) =
      fun y : ℝ => (2 * s * y) * (1 + y ^ 2) ^ s := by
  ext y
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  simp only [Pi.mul_apply, (hasDerivAt_one_add_sq_rpow s y).deriv]
  have hpow : (1 + y ^ 2) * (1 + y ^ 2) ^ (s - 1) = (1 + y ^ 2) ^ s := by
    conv_lhs => arg 1; rw [← Real.rpow_one (1 + y ^ 2)]
    rw [← Real.rpow_add hpos, add_sub_cancel]
  calc
    (1 + y ^ 2) * (2 * s * y * (1 + y ^ 2) ^ (s - 1))
      = 2 * s * y * ((1 + y ^ 2) * (1 + y ^ 2) ^ (s - 1)) := by ring
    _ = (2 * s * y) * (1 + y ^ 2) ^ s := by rw [hpow]

/-- **Student-$t$ differential equation on `ℝ`** for `studentRodrigues n α`:
`(1 + x^2) φ''(x) + (1 - 2 α) x φ'(x) + n (2 α - n) φ(x) = 0` for all `x : ℝ`. -/
theorem studentRodrigues_ode (n : ℕ) (α x : ℝ) :
    (1 + x ^ 2) * deriv (deriv (studentRodrigues n α)) x +
      (1 - 2 * α) * x * deriv (studentRodrigues n α) x +
      (n : ℝ) * (2 * α - (n : ℝ)) * studentRodrigues n α x = 0 := by
  let s : ℝ := (n : ℝ) - α - 1 / 2
  let W : ℝ → ℝ := fun y => (1 + y ^ 2) ^ (α + 1 / 2)
  let U : ℝ → ℝ := iteratedDeriv n (fun y => (1 + y ^ 2) ^ s)
  have hU_ode : (1 + x ^ 2) * deriv (deriv U) x + (2 * α + 3) * x * deriv U x +
      ((n : ℝ) + 1) * (2 * α + 1 - (n : ℝ)) * U x = 0 := by
    have hA : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have hB : (C (2 * s) * X : ℝ[X]).natDegree ≤ 1 :=
      natDegree_le_of_degree_le ((degree_mul_le _ _).trans
        ((add_le_add degree_C_le degree_X_le).trans (by norm_num)))
    have heq : ((fun y : ℝ => (1 + X ^ 2 : ℝ[X]).eval y) *
        deriv (fun y : ℝ => (1 + y ^ 2) ^ s)) =ᶠ[𝓝 x]
        ((fun y : ℝ => (C (2 * s) * X : ℝ[X]).eval y) * fun y : ℝ => (1 + y ^ 2) ^ s) := by
      refine Eventually.of_forall fun y => ?_
      have h := congrFun (one_add_sq_mul_deriv_rpow s) y
      simpa [eval_add, eval_mul, eval_C, eval_X, eval_pow] using h
    have hdu_cd : ContDiffAt ℝ ∞ (deriv (fun y : ℝ => (1 + y ^ 2) ^ s)) x := by
      rw [← iteratedDeriv_one]
      exact (contDiff_iteratedDeriv_of_contDiff
        ((contDiff_one_add_sq_rpow s).of_le le_top) 1).contDiffAt
    have hleib := leibniz_quad_lin_ode (1 + X ^ 2) (C (2 * s) * X) hA hB
      ((contDiff_one_add_sq_rpow s).of_le le_top).contDiffAt hdu_cd heq n
    have hdA1 : (1 + X ^ 2 : ℝ[X]).derivative = 2 * X := by simp; ring
    have hdA2 : (1 + X ^ 2 : ℝ[X]).derivative.derivative = 2 := by rw [hdA1]; simp
    have hdB1 : (C (2 * s) * X : ℝ[X]).derivative = C (2 * s) := by simp
    rw [hdA2, hdA1, hdB1] at hleib
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_ofNat] at hleib
    dsimp only [U, s] at hleib ⊢; linear_combination hleib
  have hW_cd : ContDiff ℝ ∞ W := (contDiff_one_add_sq_rpow (α + 1 / 2)).of_le le_top
  have hU_cd : ContDiff ℝ ∞ U :=
    contDiff_iteratedDeriv_of_contDiff ((contDiff_one_add_sq_rpow s).of_le le_top) n
  have hW_diff : Differentiable ℝ W := hW_cd.differentiable (by simp)
  have hU_diff : Differentiable ℝ U := hU_cd.differentiable (by simp)
  have hW1_cd : ContDiff ℝ ∞ (deriv W) := by
    rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv_of_contDiff hW_cd 1
  have hU1_cd : ContDiff ℝ ∞ (deriv U) := by
    rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv_of_contDiff hU_cd 1
  have hW_rel : ∀ y : ℝ, (1 + y ^ 2) * deriv W y = (2 * α + 1) * y * W y := fun y => by
    have h := congrFun (one_add_sq_mul_deriv_rpow (α + 1 / 2)) y
    simp only [Pi.mul_apply] at h; dsimp only [W]; linear_combination h
  have hW2_rel : (1 + x ^ 2) * deriv (deriv W) x =
      (2 * α + 1) * W x + (2 * α - 1) * x * deriv W x := by
    have hd_lhs : HasDerivAt (fun y : ℝ => (1 + y ^ 2) * deriv W y)
        ((2 * x) * deriv W x + (1 + x ^ 2) * deriv (deriv W) x) x := by
      have hp : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
      exact hp.mul ((hW1_cd.differentiable (by simp)) x).hasDerivAt
    have hd_rhs : HasDerivAt (fun y : ℝ => (2 * α + 1) * y * W y)
        ((2 * α + 1) * W x + (2 * α + 1) * x * deriv W x) x := by
      have hlin : HasDerivAt (fun y : ℝ => (2 * α + 1) * y) (2 * α + 1) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * α + 1)
      exact hlin.mul (hW_diff x).hasDerivAt
    have heq : (fun y : ℝ => (1 + y ^ 2) * deriv W y) = fun y : ℝ => (2 * α + 1) * y * W y :=
      funext hW_rel
    have huniq := hd_lhs.unique (heq ▸ hd_rhs)
    linear_combination huniq
  have hd1_fn : deriv (studentRodrigues n α) = fun y : ℝ => deriv W y * U y + W y * deriv U y := by
    ext y; exact ((hW_diff y).hasDerivAt.mul (hU_diff y).hasDerivAt).deriv
  have hd2_val : deriv (deriv (studentRodrigues n α)) x =
      deriv (deriv W) x * U x + 2 * deriv W x * deriv U x + W x * deriv (deriv U) x := by
    rw [hd1_fn]
    have h1 := ((hW1_cd.differentiable (by simp)) x).hasDerivAt.mul (hU_diff x).hasDerivAt
    have h2 := (hW_diff x).hasDerivAt.mul ((hU1_cd.differentiable (by simp)) x).hasDerivAt
    convert (h1.add h2).deriv using 1; ring
  have hfn : studentRodrigues n α = fun y : ℝ => W y * U y := rfl
  rw [hd2_val, congrFun hd1_fn x, hfn]; dsimp only
  linear_combination U x * hW2_rel + 2 * deriv U x * hW_rel x + W x * hU_ode

private lemma exists_poly_one_add_sq_rpow_iteratedDeriv (t : ℝ) (k : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧ P.coeff k = (descPochhammer ℝ k).eval (2 * t) ∧
      ∀ x : ℝ, iteratedDeriv k (fun y : ℝ => (1 + y ^ 2) ^ t) x =
        (1 + x ^ 2) ^ (t - (k : ℝ)) * P.eval x := by
  induction k with
  | zero => refine ⟨1, by simp, by simp, fun x => by simp⟩
  | succ k ih =>
    obtain ⟨P, hdeg, hcoeff, heval⟩ := ih
    let P' : ℝ[X] := C (2 * (t - (k : ℝ))) * X * P + (1 + X ^ 2) * P.derivative
    refine ⟨P', ?_, ?_, ?_⟩
    · refine natDegree_le_iff_degree_le.mpr (degree_add_le_of_degree_le ?_ ?_)
      · refine (degree_mul_le (C (2 * (t - (k : ℝ))) * X) P).trans ?_
        have hCX : (C (2 * (t - (k : ℝ))) * X : ℝ[X]).degree ≤ 1 :=
          (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by norm_num))
        exact (add_le_add hCX (natDegree_le_iff_degree_le.mp hdeg)).trans (by norm_cast; omega)
      · refine (degree_mul_le (1 + X ^ 2) P.derivative).trans ?_
        have h1X2 : (1 + X ^ 2 : ℝ[X]).degree ≤ 2 :=
          degree_add_le_of_degree_le (by simp) (by simp)
        cases k with
        | zero =>
          have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero hdeg
          rw [hP0]; simp
        | succ m =>
          have hPd : P.derivative.degree ≤ m :=
            natDegree_le_iff_degree_le.mp
              ((Polynomial.natDegree_derivative_le (p := P)).trans (by omega))
          exact (add_le_add h1X2 hPd).trans (by norm_cast; omega)
    · have h1 : (C (2 * (t - (k : ℝ))) * X * P).coeff (k + 1) =
          2 * (t - (k : ℝ)) * P.coeff k := by rw [mul_assoc, coeff_C_mul, coeff_X_mul]
      have h2 : ((1 + X ^ 2) * P.derivative).coeff (k + 1) = (k : ℝ) * P.coeff k := by
        rw [add_mul, one_mul, coeff_add, coeff_derivative,
          coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_add]
        cases k with
        | zero =>
          have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero hdeg
          rw [hP0, derivative_C, mul_zero, coeff_zero]; simp
        | succ m => rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul, coeff_derivative]; push_cast; ring
      dsimp only [P']
      rw [coeff_add, h1, h2, hcoeff, descPochhammer_succ_eval]; ring
    · intro x
      rw [iteratedDeriv_succ, funext heval]
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hd1 := hasDerivAt_one_add_sq_rpow (t - (k : ℝ)) x
      have hd2 : HasDerivAt (fun y : ℝ => P.eval y) (P.derivative.eval x) x := P.hasDerivAt x
      have hmul : HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ (t - (k : ℝ)) * P.eval y)
          ((2 * (t - (k : ℝ)) * x * (1 + x ^ 2) ^ (t - (k : ℝ) - 1)) * P.eval x +
            (1 + x ^ 2) ^ (t - (k : ℝ)) * P.derivative.eval x) x := hd1.mul hd2
      rw [hmul.deriv]
      have hpow : (1 + x ^ 2) ^ (t - (k : ℝ)) =
          (1 + x ^ 2) ^ (t - ((k + 1 : ℕ) : ℝ)) * (1 + x ^ 2) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (1 + x ^ 2)]
        rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
      have hpow1 : (1 + x ^ 2) ^ (t - (k : ℝ) - 1) =
          (1 + x ^ 2) ^ (t - ((k + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
      have hP' : P'.eval x =
          2 * (t - (k : ℝ)) * x * P.eval x + (1 + x ^ 2) * P.derivative.eval x := by
        dsimp only [P']
        rw [eval_add, eval_mul, eval_mul, eval_C, eval_X, eval_mul, eval_add, eval_one, eval_pow,
          eval_X]
      rw [hP', hpow1, hpow]; ring

/-- `studentRodrigues n α` agrees everywhere on `ℝ` with a polynomial of degree at most `n`
whose `n`-th coefficient is `(-1)^n (2α + 1 - 2n)_n`. -/
theorem exists_polynomial_studentRodrigues (n : ℕ) (α : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧
      P.coeff n = (-1) ^ n * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) ∧
      ∀ x : ℝ, studentRodrigues n α x = P.eval x := by
  obtain ⟨P, hdeg, hcoeff, heval⟩ :=
    exists_poly_one_add_sq_rpow_iteratedDeriv ((n : ℝ) - α - 1 / 2) n
  refine ⟨P, hdeg, ?_, fun x => ?_⟩
  · rw [hcoeff]
    have hneg := ascPochhammer_eval_neg_eq_descPochhammer ℝ (2 * ((n : ℝ) - α - 1 / 2)) n
    have harg : -(2 * ((n : ℝ) - α - 1 / 2)) = 2 * α + 1 - 2 * (n : ℝ) := by ring
    rw [harg] at hneg
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (descPochhammer ℝ n).eval (2 * ((n : ℝ) - α - 1 / 2))
        = ((-1) ^ n * (-1) ^ n) * (descPochhammer ℝ n).eval (2 * ((n : ℝ) - α - 1 / 2)) := by
          rw [hsign, one_mul]
      _ = (-1) ^ n * ((-1) ^ n * (descPochhammer ℝ n).eval (2 * ((n : ℝ) - α - 1 / 2))) :=
          mul_assoc _ _ _
      _ = (-1) ^ n * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) := by rw [← hneg]
  · rw [studentRodrigues_def, heval x, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have hexp : α + 1 / 2 + ((n : ℝ) - α - 1 / 2 - (n : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]

/-- `studentRodrigues n α` is real-analytic (and hence `C^∞`-smooth) on all of `ℝ`. -/
theorem contDiff_studentRodrigues (n : ℕ) (α : ℝ) :
    ContDiff ℝ ⊤ (studentRodrigues n α) := by
  obtain ⟨P, _, _, heval⟩ := exists_polynomial_studentRodrigues n α
  rw [funext heval]; exact contDiff_poly_eval P

/-- When `(n : ℝ) < α`, `studentRodrigues n α` agrees everywhere on `ℝ` with a polynomial of exact
degree `n`. -/
theorem exists_polynomial_natDegree_eq_studentRodrigues (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∃ P : ℝ[X], P.natDegree = n ∧
      P.coeff n = (-1) ^ n * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) ∧
      ∀ x : ℝ, studentRodrigues n α x = P.eval x := by
  obtain ⟨P, hdeg, hcoeff, heval⟩ := exists_polynomial_studentRodrigues n α
  refine ⟨P, le_antisymm hdeg (le_natDegree_of_ne_zero ?_), hcoeff, heval⟩
  rw [hcoeff]
  exact mul_ne_zero (pow_ne_zero n (by norm_num))
    (ascPochhammer_pos n _ (by linarith)).ne'

/-- The `n`-th derivative of `studentRodrigues n α` is constant on `ℝ` and equals
`(-1)^n n! (2α + 1 - 2n)_n`. -/
theorem iteratedDeriv_studentRodrigues (n : ℕ) (α x : ℝ) :
    iteratedDeriv n (studentRodrigues n α) x =
      (-1) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) := by
  obtain ⟨P, hdeg, hcoeff, heval⟩ := exists_polynomial_studentRodrigues n α
  rw [funext heval, iteratedDeriv_poly_eval P hdeg x, hcoeff]; ring

private lemma abs_poly_eval_le_const_mul_one_add_sq_rpow (P : ℝ[X]) {d : ℕ}
    (hdeg : P.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |P.eval x| ≤ C * (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
  refine ⟨∑ r ∈ range (d + 1), |P.coeff r|, sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have habs_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  calc
    |x| ^ r ≤ Real.sqrt (1 + x ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg x) habs_le r
    _ = (1 + x ^ 2) ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    _ ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by gcongr)

private lemma integrable_poly_mul_one_add_sq_rpow (P : ℝ[X]) {d : ℕ} (hdeg : P.natDegree ≤ d)
    {q : ℝ} (hq : (d : ℝ) / 2 + q < -1 / 2) :
    Integrable (fun x : ℝ => P.eval x * (1 + x ^ 2) ^ q) := by
  obtain ⟨C, _, hC⟩ := abs_poly_eval_le_const_mul_one_add_sq_rpow P hdeg
  have hs : 1 / 2 < -((d : ℝ) / 2 + q) := by linarith
  have hdom : Integrable (fun x : ℝ => C * (1 + x ^ 2) ^ (-(-((d : ℝ) / 2 + q)))) :=
    (TauCeti.integrable_one_add_sq_rpow hs).const_mul C
  refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((contDiff_poly_eval P).continuous.mul
      ((continuous_const.add (continuous_pow 2)).rpow_const fun y =>
        Or.inl (by positivity : 1 + y ^ 2 ≠ 0))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) q), neg_neg]
    calc
      |P.eval x| * (1 + x ^ 2) ^ q
        ≤ (C * (1 + x ^ 2) ^ ((d : ℝ) / 2)) * (1 + x ^ 2) ^ q :=
          mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by positivity) q)
      _ = C * (1 + x ^ 2) ^ ((d : ℝ) / 2 + q) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]

private lemma tendsto_one_add_sq_atTop : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
  tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)

private lemma tendsto_one_add_sq_atBot : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop := by
  have heq : (fun x : ℝ => 1 + x ^ 2) = fun x : ℝ => 1 + (-x) ^ 2 := by ext x; ring
  rw [heq]; exact tendsto_one_add_sq_atTop.comp tendsto_neg_atBot_atTop

private lemma tendsto_poly_mul_one_add_sq_rpow_zero (P : ℝ[X]) {d : ℕ} (hdeg : P.natDegree ≤ d)
    {q : ℝ} (hq : (d : ℝ) / 2 + q < 0) :
    Tendsto (fun x : ℝ => P.eval x * (1 + x ^ 2) ^ q) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => P.eval x * (1 + x ^ 2) ^ q) atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := abs_poly_eval_le_const_mul_one_add_sq_rpow P hdeg
  have h0 : Tendsto (fun y : ℝ => y ^ (-(-((d : ℝ) / 2 + q)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hlim_top : Tendsto (fun x : ℝ => C * (1 + x ^ 2) ^ ((d : ℝ) / 2 + q)) atTop (𝓝 0) := by
    simpa using (h0.comp tendsto_one_add_sq_atTop).const_mul C
  have hlim_bot : Tendsto (fun x : ℝ => C * (1 + x ^ 2) ^ ((d : ℝ) / 2 + q)) atBot (𝓝 0) := by
    simpa using (h0.comp tendsto_one_add_sq_atBot).const_mul C
  have hbound : ∀ x : ℝ, ‖P.eval x * (1 + x ^ 2) ^ q‖ ≤
      C * (1 + x ^ 2) ^ ((d : ℝ) / 2 + q) := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) q)]
    calc
      |P.eval x| * (1 + x ^ 2) ^ q
        ≤ (C * (1 + x ^ 2) ^ ((d : ℝ) / 2)) * (1 + x ^ 2) ^ q :=
          mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by positivity) q)
      _ = C * (1 + x ^ 2) ^ ((d : ℝ) / 2 + q) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
  exact ⟨squeeze_zero_norm hbound hlim_top, squeeze_zero_norm hbound hlim_bot⟩

private lemma integral_iteratedDeriv_poly_mul_studentBase (P : ℝ[X]) {n : ℕ}
    (hdeg : P.natDegree ≤ n) {α : ℝ} (hn : (n : ℝ) < α) (m : ℕ) (hmn : m ≤ n) :
    ∫ x : ℝ, iteratedDeriv (n - m) (fun y : ℝ => P.eval y) x *
        iteratedDeriv m (fun y : ℝ => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)) x =
      (-1) ^ m * ∫ x : ℝ, iteratedDeriv n (fun y : ℝ => P.eval y) x *
        (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2) := by
  let u : ℝ → ℝ := fun y => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (by omega)
    let k := n - (m + 1)
    have hnk : n - m = k + 1 := by omega
    obtain ⟨Qk, hQk_deg, hQk_eval⟩ := iteratedDeriv_poly_eq_poly P k
    obtain ⟨Qk1, hQk1_deg, hQk1_eval⟩ := iteratedDeriv_poly_eq_poly P (k + 1)
    obtain ⟨Rm, hRm_deg, _, hRm_eval⟩ :=
      exists_poly_one_add_sq_rpow_iteratedDeriv ((n : ℝ) - α - 1 / 2) m
    obtain ⟨Rm1, hRm1_deg, _, hRm1_eval⟩ :=
      exists_poly_one_add_sq_rpow_iteratedDeriv ((n : ℝ) - α - 1 / 2) (m + 1)
    have hQk_deg' : Qk.natDegree ≤ m + 1 := hQk_deg.trans (by omega)
    have hQk1_deg' : Qk1.natDegree ≤ m := hQk1_deg.trans (by omega)
    have huv'_int : Integrable (iteratedDeriv k (fun y : ℝ => P.eval y) *
        iteratedDeriv (m + 1) u) := by
      have heq : (iteratedDeriv k (fun y : ℝ => P.eval y) * iteratedDeriv (m + 1) u) =
          fun x : ℝ => (Qk * Rm1).eval x *
            (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - ((m + 1 : ℕ) : ℝ)) := by
        ext x
        have h1 := hQk_eval x
        have h2 : iteratedDeriv (m + 1) u x =
            (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - ((m + 1 : ℕ) : ℝ)) * Rm1.eval x := hRm1_eval x
        simp only [Pi.mul_apply, h1, h2, eval_mul]; ring
      rw [heq]
      refine integrable_poly_mul_one_add_sq_rpow (Qk * Rm1) (d := 2 * m + 2)
        ((natDegree_mul_le (p := Qk) (q := Rm1)).trans (by omega)) ?_
      push_cast; linarith
    have hu'v_int : Integrable (iteratedDeriv (k + 1) (fun y : ℝ => P.eval y) *
        iteratedDeriv m u) := by
      have heq : (iteratedDeriv (k + 1) (fun y : ℝ => P.eval y) * iteratedDeriv m u) =
          fun x : ℝ => (Qk1 * Rm).eval x * (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - (m : ℝ)) := by
        ext x
        have h1 := hQk1_eval x
        have h2 : iteratedDeriv m u x =
            (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - (m : ℝ)) * Rm.eval x := hRm_eval x
        simp only [Pi.mul_apply, h1, h2, eval_mul]; ring
      rw [heq]
      refine integrable_poly_mul_one_add_sq_rpow (Qk1 * Rm) (d := 2 * m)
        ((natDegree_mul_le (p := Qk1) (q := Rm)).trans (by omega)) ?_
      push_cast; linarith
    have huv_tend : Tendsto (iteratedDeriv k (fun y : ℝ => P.eval y) * iteratedDeriv m u)
          atBot (𝓝 0) ∧
        Tendsto (iteratedDeriv k (fun y : ℝ => P.eval y) * iteratedDeriv m u) atTop (𝓝 0) := by
      have heq : (iteratedDeriv k (fun y : ℝ => P.eval y) * iteratedDeriv m u) =
          fun x : ℝ => (Qk * Rm).eval x * (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - (m : ℝ)) := by
        ext x
        have h1 := hQk_eval x
        have h2 : iteratedDeriv m u x =
            (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2 - (m : ℝ)) * Rm.eval x := hRm_eval x
        simp only [Pi.mul_apply, h1, h2, eval_mul]; ring
      rw [heq]
      have hlt : ((2 * m + 1 : ℕ) : ℝ) / 2 + ((n : ℝ) - α - 1 / 2 - (m : ℝ)) < 0 := by
        push_cast; linarith
      exact (tendsto_poly_mul_one_add_sq_rpow_zero (Qk * Rm) (d := 2 * m + 1)
        ((natDegree_mul_le (p := Qk) (q := Rm)).trans (by omega)) hlt).symm
    have hU_cd : ContDiff ℝ ⊤ (iteratedDeriv k (fun y : ℝ => P.eval y)) := by
      rw [funext hQk_eval]; exact contDiff_poly_eval Qk
    have hV_cd : ContDiff ℝ ∞ (iteratedDeriv m u) :=
      contDiff_iteratedDeriv_of_contDiff ((contDiff_one_add_sq_rpow _).of_le le_top) m
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (fun x _ => ((hU_cd.differentiable (by simp)) x).hasDerivAt.congr_deriv
        (by rw [← iteratedDeriv_succ]))
      (fun x _ => ((hV_cd.differentiable (by simp)) x).hasDerivAt.congr_deriv
        (by rw [← iteratedDeriv_succ]))
      huv'_int hu'v_int huv_tend.1 huv_tend.2
    rw [hnk] at hih
    change ∫ x : ℝ, iteratedDeriv k (fun y : ℝ => P.eval y) x *
        iteratedDeriv (m + 1) u x = _
    rw [hibp, sub_zero, zero_sub, hih, pow_succ]; ring

/-- Integrability of `(studentRodrigues n α x) ^ 2` against the Student-$t$ probability density. -/
theorem integrable_studentRodrigues_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    Integrable (fun x : ℝ => (studentRodrigues n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) := by
  obtain ⟨P, hdeg, _, heval⟩ := exists_polynomial_studentRodrigues n α
  have heq : (fun x : ℝ => (studentRodrigues n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) =
      fun x : ℝ => (ProbabilityTheory.beta α (1 / 2))⁻¹ *
        ((P ^ 2).eval x * (1 + x ^ 2) ^ (-(α + 1 / 2))) := by
    ext x; simp [heval x, sq, div_eq_mul_inv]; ring
  rw [heq]
  have hdeg2 : (P ^ 2).natDegree ≤ 2 * n :=
    natDegree_pow_le.trans (by have := Nat.mul_le_mul_left 2 hdeg; omega)
  refine (integrable_poly_mul_one_add_sq_rpow (P ^ 2) hdeg2 ?_).const_mul _
  push_cast; linarith

/-- Exact weighted $L^2(\mathbb{R})$ norm of the Student-$t$ Rodrigues eigenfunction
`studentRodrigues n α` for `(n : ℝ) < α`. -/
theorem integral_studentRodrigues_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∫ x : ℝ, (studentRodrigues n α x) ^ 2 *
        ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2)) =
      (n ! : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2) /
        (2 ^ (2 * α - 2 * (n : ℝ)) * (α - (n : ℝ)) * Real.Gamma α *
          (Real.Gamma (α - (n : ℝ) + 1 / 2)) ^ 2) := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hn
  have hαn_pos : 0 < α - (n : ℝ) := sub_pos.mpr hn
  obtain ⟨P, hdeg, hcoeff, heval⟩ := exists_polynomial_studentRodrigues n α
  let u : ℝ → ℝ := fun y => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)
  have hrewrite : (fun x : ℝ => (studentRodrigues n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) =
      fun x : ℝ => (ProbabilityTheory.beta α (1 / 2))⁻¹ *
        (P.eval x * iteratedDeriv n u x) := by
    ext x
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : (1 + x ^ 2) ^ (α + 1 / 2) * (1 + x ^ 2) ^ (-(α + 1 / 2)) = 1 := by
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    rw [sq]; nth_rw 1 [heval x]; rw [studentRodrigues_def, div_eq_mul_inv]
    calc
      P.eval x * ((1 + x ^ 2) ^ (α + 1 / 2) * iteratedDeriv n u x) *
          ((1 + x ^ 2) ^ (-(α + 1 / 2)) * (ProbabilityTheory.beta α (1 / 2))⁻¹)
        = (ProbabilityTheory.beta α (1 / 2))⁻¹ *
            (P.eval x * (((1 + x ^ 2) ^ (α + 1 / 2) * (1 + x ^ 2) ^ (-(α + 1 / 2))) *
              iteratedDeriv n u x)) := by ring
      _ = (ProbabilityTheory.beta α (1 / 2))⁻¹ * (P.eval x * iteratedDeriv n u x) := by
          rw [h1, one_mul]
  rw [hrewrite, integral_const_mul]
  have hibp := integral_iteratedDeriv_poly_mul_studentBase P hdeg hn n le_rfl
  rw [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hconst_deriv : ∀ x : ℝ, iteratedDeriv n (fun y : ℝ => P.eval y) x =
      (-1) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) := by
    intro x; rw [iteratedDeriv_poly_eval P hdeg x, hcoeff]; ring
  simp_rw [hconst_deriv, integral_const_mul] at hibp
  have hbeta_int : ∫ x : ℝ, (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2) =
      ProbabilityTheory.beta (1 / 2) (α - (n : ℝ)) := by
    have heq : (fun x : ℝ => (1 + x ^ 2) ^ ((n : ℝ) - α - 1 / 2)) =
        fun x : ℝ => (1 + x ^ 2) ^ (-(α - (n : ℝ) + 1 / 2)) := by ext x; congr 1; ring
    rw [heq, TauCeti.integral_one_add_sq_rpow (by linarith)]; congr 1; ring
  have hpoch_gamma : (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) =
      Real.Gamma (2 * α + 1 - (n : ℝ)) / Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) := by
    have hx_ne : ∀ k : ℕ, 2 * α + 1 - 2 * (n : ℝ) ≠ -(k : ℝ) := fun k hk => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    rw [← Real.Gamma_add_nat_div_Gamma_eq (2 * α + 1 - 2 * (n : ℝ)) hx_ne]; congr 2; ring
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow2_ne : (2 : ℝ) ^ (2 * α - 2 * (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  have hdup : Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) =
      2 ^ (2 * α - 2 * (n : ℝ)) * (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ)) *
        Real.Gamma (α - (n : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
    have hd := Real.Gamma_mul_Gamma_add_half (α - (n : ℝ) + 1 / 2)
    rw [show α - (n : ℝ) + 1 / 2 + 1 / 2 = (α - (n : ℝ)) + 1 by ring,
      show 1 - 2 * (α - (n : ℝ) + 1 / 2) = -(2 * α - 2 * (n : ℝ)) by ring,
      show 2 * (α - (n : ℝ) + 1 / 2) = 2 * α + 1 - 2 * (n : ℝ) by ring,
      Real.Gamma_add_one hαn_pos.ne', Real.rpow_neg zero_le_two] at hd
    rw [eq_div_iff hsqrt_ne]
    calc
      Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) * Real.sqrt Real.pi
        = (Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) * (2 ^ (2 * α - 2 * (n : ℝ)))⁻¹ *
            Real.sqrt Real.pi) * 2 ^ (2 * α - 2 * (n : ℝ)) := by
          rw [mul_right_comm _ _ (Real.sqrt Real.pi), mul_assoc,
            inv_mul_cancel₀ hpow2_ne, mul_one]
      _ = (Real.Gamma (α - (n : ℝ) + 1 / 2) * ((α - (n : ℝ)) * Real.Gamma (α - (n : ℝ)))) *
            2 ^ (2 * α - 2 * (n : ℝ)) := by rw [← hd]
      _ = _ := by ring
  have hΓ_half : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hΓ_α : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  have hΓ_αn : Real.Gamma (α - (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαn_pos).ne'
  have hΓ_αn_half : Real.Gamma (α - (n : ℝ) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ_α_half : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hbeta_swap : ProbabilityTheory.beta (1 / 2) (α - (n : ℝ)) =
      Real.sqrt Real.pi * Real.Gamma (α - (n : ℝ)) / Real.Gamma (α - (n : ℝ) + 1 / 2) := by
    rw [ProbabilityTheory.beta, hΓ_half]; congr 2; ring
  have hbeta_main : (ProbabilityTheory.beta α (1 / 2))⁻¹ =
      Real.Gamma (α + 1 / 2) / (Real.Gamma α * Real.sqrt Real.pi) := by
    rw [ProbabilityTheory.beta, hΓ_half, inv_div]
  change (ProbabilityTheory.beta α (1 / 2))⁻¹ *
      ∫ x : ℝ, P.eval x * iteratedDeriv n (fun y : ℝ => (1 + y ^ 2) ^ ((n : ℝ) - α - 1 / 2)) x = _
  rw [hibp, hbeta_int, hpoch_gamma, hdup, hbeta_swap, hbeta_main]
  have hstrip : (-1 : ℝ) ^ n * ((-1) ^ n * (n ! : ℝ) *
      (Real.Gamma (2 * α + 1 - (n : ℝ)) /
        (2 ^ (2 * α - 2 * (n : ℝ)) * (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ)) *
          Real.Gamma (α - (n : ℝ) + 1 / 2) / Real.sqrt Real.pi)) *
      (Real.sqrt Real.pi * Real.Gamma (α - (n : ℝ)) / Real.Gamma (α - (n : ℝ) + 1 / 2))) =
    (n ! : ℝ) *
      (Real.Gamma (2 * α + 1 - (n : ℝ)) /
        (2 ^ (2 * α - 2 * (n : ℝ)) * (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ)) *
          Real.Gamma (α - (n : ℝ) + 1 / 2) / Real.sqrt Real.pi)) *
      (Real.sqrt Real.pi * Real.Gamma (α - (n : ℝ)) / Real.Gamma (α - (n : ℝ) + 1 / 2)) := by
    rw [← mul_assoc ((-1 : ℝ) ^ n), ← mul_assoc ((-1 : ℝ) ^ n), ← mul_assoc ((-1 : ℝ) ^ n),
      hsign, one_mul]
  rw [hstrip]
  field_simp [hΓ_α, hΓ_αn, hΓ_αn_half, hΓ_α_half, hsqrt_ne, hpow2_ne, hαn_pos.ne']

/-- Orthonormalized Student-$t$ eigenfunction `φ_n(x; α)` with the corrected normalization factor
including `1 / √(Γ(2α + 1 - n))`. -/
def studentEigenfn (n : ℕ) (α x : ℝ) : ℝ :=
  Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
    (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
      Real.Gamma (α + 1 / 2))) *
    (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2)) *
    studentRodrigues n α x

/-- Definitional unfolding of `studentEigenfn`. -/
theorem studentEigenfn_def (n : ℕ) (α x : ℝ) :
    studentEigenfn n α x =
      Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
        (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
          Real.Gamma (α + 1 / 2))) *
        (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2)) *
        studentRodrigues n α x := (rfl)

/-- `studentEigenfn n α` is real-analytic (and hence `C^∞`-smooth) on all of `ℝ`. -/
theorem contDiff_studentEigenfn (n : ℕ) (α : ℝ) :
    ContDiff ℝ ⊤ (studentEigenfn n α) :=
  contDiff_const.mul (contDiff_studentRodrigues n α)

/-- `studentEigenfn n α` satisfies the Student-$t$ differential equation on `ℝ`. -/
theorem studentEigenfn_ode (n : ℕ) (α x : ℝ) :
    (1 + x ^ 2) * deriv (deriv (studentEigenfn n α)) x +
      (1 - 2 * α) * x * deriv (studentEigenfn n α) x +
      (n : ℝ) * (2 * α - (n : ℝ)) * studentEigenfn n α x = 0 := by
  let c : ℝ := Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
      (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2))) *
    (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2))
  have hfn : studentEigenfn n α = fun y : ℝ => c * studentRodrigues n α y := rfl
  have hR_diff : Differentiable ℝ (studentRodrigues n α) :=
    (contDiff_studentRodrigues n α).differentiable (by simp)
  have hR1_diff : Differentiable ℝ (deriv (studentRodrigues n α)) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_iteratedDeriv_of_contDiff
      ((contDiff_studentRodrigues n α).of_le le_top) 1).differentiable (by simp)
  have hd1 : deriv (studentEigenfn n α) = fun y : ℝ => c * deriv (studentRodrigues n α) y := by
    ext y; rw [hfn, deriv_const_mul _ (hR_diff y)]
  have hd2 : deriv (deriv (studentEigenfn n α)) x =
      c * deriv (deriv (studentRodrigues n α)) x := by
    rw [hd1, deriv_const_mul _ (hR1_diff x)]
  rw [hd2, congrFun hd1 x, hfn]
  linear_combination c * studentRodrigues_ode n α x

/-- Integrability of `(studentEigenfn n α x) ^ 2` against the Student-$t$ probability density. -/
theorem integrable_studentEigenfn_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    Integrable (fun x : ℝ => (studentEigenfn n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) := by
  let c : ℝ := Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
      (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2))) *
    (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2))
  have heq : (fun x : ℝ => (studentEigenfn n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) =
      fun x : ℝ => c ^ 2 * ((studentRodrigues n α x) ^ 2 *
        ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) := by
    ext x; dsimp only [studentEigenfn, c]; ring
  rw [heq]
  exact (integrable_studentRodrigues_sq_mul_weight n hn).const_mul (c ^ 2)

/-- Weighted $L^2(\mathbb{R})$ unit-norm theorem for `studentEigenfn n α`:
`∫ x : ℝ, (studentEigenfn n α x) ^ 2 * ((1 + x ^ 2) ^ (-(α + 1 / 2)) / beta α (1 / 2)) = 1`. -/
theorem integral_studentEigenfn_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∫ x : ℝ, (studentEigenfn n α x) ^ 2 *
        ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2)) = 1 := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg n) hn
  have hαn_pos : 0 < α - (n : ℝ) := sub_pos.mpr hn
  let c : ℝ := Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
      (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2))) *
    (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2))
  have heq : (fun x : ℝ => (studentEigenfn n α x) ^ 2 *
      ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) =
      fun x : ℝ => c ^ 2 * ((studentRodrigues n α x) ^ 2 *
        ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2))) := by
    ext x; dsimp only [studentEigenfn, c]; ring
  have h1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h3 : 0 < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have h4 : 0 < Real.Gamma (2 * α + 1 - (n : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (α - (n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h7 : 0 < (2 : ℝ) ^ (2 * α - 2 * (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hpow2 : ((2 : ℝ) ^ (α - (n : ℝ))) ^ 2 = 2 ^ (2 * α - 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  have hc2 : c ^ 2 =
      ((α - (n : ℝ)) * Real.Gamma α * 2 ^ (2 * α - 2 * (n : ℝ)) *
        (Real.Gamma (α - (n : ℝ) + 1 / 2)) ^ 2) /
      (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2)) := by
    dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, hpow2]; ring
  rw [heq, integral_const_mul, integral_studentRodrigues_sq_mul_weight n hn, hc2]
  field_simp [hαn_pos.ne', h1.ne', h2.ne', h3.ne', h4.ne', h5.ne', h6.ne', h7.ne']
  exact div_self (Real.Gamma_pos_of_pos (by linarith)).ne'

end StudentEigenfunctions

end Papers.arxiv_2412_20934
