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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Inverse-Gamma Rodrigues Eigenfunctions

Formalization of the Inverse-Gamma (Reciprocal-Gamma) Rodrigues polynomial eigenfunctions from
Table 1, Row 6 of Saber Jafarizadeh, "Optimal Diffusion Processes" (`arXiv:2412.20934v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20934.invGammaRodrigues`,
  `Papers.arxiv_2412_20934.invGammaRodrigues_def`,
  `Papers.arxiv_2412_20934.exists_polynomial_invGammaRodrigues`,
  `Papers.arxiv_2412_20934.exists_polynomial_natDegree_eq_invGammaRodrigues`,
  `Papers.arxiv_2412_20934.contDiffOn_invGammaRodrigues`,
  `Papers.arxiv_2412_20934.iteratedDeriv_invGammaRodrigues`,
  `Papers.arxiv_2412_20934.invGammaRodrigues_ode`,
  `Papers.arxiv_2412_20934.integrableOn_invGammaRodrigues_sq_mul_weight`,
  `Papers.arxiv_2412_20934.integral_invGammaRodrigues_sq_mul_weight`: unnormalized Rodrigues
  polynomials, Reciprocal-Gamma ODE, and exact $L^2(\pi)$ norm.
* `Papers.arxiv_2412_20934.invGammaEigenfn`,
  `Papers.arxiv_2412_20934.invGammaEigenfn_def`,
  `Papers.arxiv_2412_20934.contDiffOn_invGammaEigenfn`,
  `Papers.arxiv_2412_20934.invGammaEigenfn_ode`,
  `Papers.arxiv_2412_20934.integrableOn_invGammaEigenfn_sq_mul_weight`,
  `Papers.arxiv_2412_20934.integral_invGammaEigenfn_sq_mul_weight`: unit-norm Inverse-Gamma
  eigenfunctions on $(0, \infty)$.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1, Row 6 (Reciprocal Gamma
  Process): `invGammaRodrigues`, `invGammaRodrigues_ode`,
  `integral_invGammaRodrigues_sq_mul_weight`, `invGammaEigenfn`, `invGammaEigenfn_ode`,
  `integral_invGammaEigenfn_sq_mul_weight`.

## Formalization Notes

* In Table 1, Row 6 (Reciprocal Gamma Process), the first-order
  derivative coefficient in the ODE and the drift $\mu(x)$ are printed as $1 - (2\alpha + 1) x$;
  direct differentiation of $x^{2\alpha + 1} e^{1/x} \frac{d^n}{dx^n}(x^{2n - 2\alpha - 1}
  e^{-1/x})$ and detailed balance for $\pi(x) \propto x^{-(2\alpha + 1)} e^{-1/x}$ with
  $\sigma^2(x)/2 = x^2$ yield $1 - (2\alpha - 1) x$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2412_20934

/-! ### Shared Polynomial & Leibniz Helpers for Rodrigues Families -/

section RodriguesHelpers

private lemma contDiff_poly_eval (Q : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ => Q.eval x) := by
  have h : (fun x : ℝ => Q.eval x) =
      fun x : ℝ => ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * x ^ i := by
    ext x; exact Q.eval_eq_sum_range x
  rw [h]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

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

private lemma leibniz_quad_lin_ode (A B : ℝ[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 1)
    {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ⊤ f x) (hdf : ContDiffAt ℝ ⊤ (deriv f) x)
    (heq : ((fun y : ℝ => A.eval y) * deriv f) =ᶠ[𝓝 x] ((fun y : ℝ => B.eval y) * f))
    (n : ℕ) :
    A.eval x * deriv (deriv (iteratedDeriv n f)) x +
      (((n : ℝ) + 1) * A.derivative.eval x - B.eval x) * deriv (iteratedDeriv n f) x +
      (((n : ℝ) + 1) * ((n : ℝ) / 2 * A.derivative.derivative.eval x - B.derivative.eval x)) *
        iteratedDeriv n f x = 0 := by
  have hiter := heq.iteratedDeriv_eq (n + 1)
  rw [iteratedDeriv_mul ((contDiff_poly_eval A).contDiffAt.of_le le_top) (hdf.of_le le_top),
    iteratedDeriv_mul ((contDiff_poly_eval B).contDiffAt.of_le le_top) (hf.of_le le_top)] at hiter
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
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply', Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_one_right, Nat.add_sub_cancel,
        zero_add, ← iteratedDeriv_succ', hch2]
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub2]; push_cast; ring
  rw [hlhs, hrhs] at hiter
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
  linear_combination hiter

end RodriguesHelpers

/-! ### Inverse-Gamma Rodrigues Eigenfunctions -/

section InvGammaEigenfunctions

/-- Unnormalized Inverse-Gamma Rodrigues eigenfunction
`R_n(x; α) = x^{2α + 1} e^{1/x} (d^n / dx^n) (x^{2n - 2α - 1} e^{-1/x})`. -/
def invGammaRodrigues (n : ℕ) (α x : ℝ) : ℝ :=
  x ^ (2 * α + 1) * Real.exp x⁻¹ *
    iteratedDeriv n (fun y : ℝ => y ^ (2 * (n : ℝ) - 2 * α - 1) * Real.exp (-y⁻¹)) x

/-- Definitional unfolding of `invGammaRodrigues`. -/
theorem invGammaRodrigues_def (n : ℕ) (α x : ℝ) :
    invGammaRodrigues n α x =
      x ^ (2 * α + 1) * Real.exp x⁻¹ *
        iteratedDeriv n (fun y : ℝ => y ^ (2 * (n : ℝ) - 2 * α - 1) * Real.exp (-y⁻¹)) x := (rfl)

private lemma contDiffAt_invGammaBase (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ⊤ (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x :=
  (Real.contDiffAt_rpow_const_of_ne hx.ne').mul
    (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_inv ℝ hx.ne').neg)

private lemma hasDerivAt_invGammaBase (s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ => z ^ s * Real.exp (-z⁻¹))
      ((s * y ^ (s - 1) + y ^ (s - 2)) * Real.exp (-y⁻¹)) y := by
  have hd_pow := Real.hasDerivAt_rpow_const (p := s) (Or.inl hy.ne')
  have hd_exp : HasDerivAt (fun z : ℝ => Real.exp (-z⁻¹)) ((y ^ 2)⁻¹ * Real.exp (-y⁻¹)) y := by
    have h1 := ((hasDerivAt_inv hy.ne').fun_neg).exp
    convert h1 using 1; ring
  have hcomb : y ^ s * (y ^ 2)⁻¹ = y ^ (s - 2) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy.le, ← Real.rpow_add hy, Nat.cast_ofNat,
      sub_eq_add_neg]
  convert hd_pow.mul hd_exp using 1
  rw [← hcomb]; ring

private lemma sq_mul_deriv_invGammaBase_eventuallyEq (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ((fun y : ℝ => y ^ 2) * deriv (fun y : ℝ => y ^ s * Real.exp (-y⁻¹))) =ᶠ[𝓝 x]
      ((fun y : ℝ => s * y + 1) * fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) := by
  refine eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => ?_
  have hy_pos : 0 < y := hy
  simp only [Pi.mul_apply, (hasDerivAt_invGammaBase s hy_pos).deriv]
  have hp1 : y ^ 2 * y ^ (s - 1) = y * y ^ s := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos]
    conv_rhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy_pos]; congr 1; push_cast; ring
  have hp2 : y ^ 2 * y ^ (s - 2) = y ^ s := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos]; congr 1; push_cast; ring
  calc
    y ^ 2 * ((s * y ^ (s - 1) + y ^ (s - 2)) * Real.exp (-y⁻¹))
      = (s * (y ^ 2 * y ^ (s - 1)) + y ^ 2 * y ^ (s - 2)) * Real.exp (-y⁻¹) := by ring
    _ = (s * y + 1) * (y ^ s * Real.exp (-y⁻¹)) := by rw [hp1, hp2]; ring

/-- For `0 < x`, the zeroth Inverse-Gamma Rodrigues eigenfunction equals `1`. -/
theorem invGammaRodrigues_zero (α : ℝ) {x : ℝ} (hx : 0 < x) :
    invGammaRodrigues 0 α x = 1 := by
  rw [invGammaRodrigues_def, iteratedDeriv_zero]
  have hp : x ^ (2 * α + 1) * x ^ (2 * ((0 : ℕ) : ℝ) - 2 * α - 1) = 1 := by
    rw [← Real.rpow_add hx]
    have h0 : 2 * α + 1 + (2 * ((0 : ℕ) : ℝ) - 2 * α - 1) = 0 := by push_cast; ring
    rw [h0, Real.rpow_zero]
  have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    x ^ (2 * α + 1) * Real.exp x⁻¹ * (x ^ (2 * ((0 : ℕ) : ℝ) - 2 * α - 1) * Real.exp (-x⁻¹))
      = (x ^ (2 * α + 1) * x ^ (2 * ((0 : ℕ) : ℝ) - 2 * α - 1)) *
          (Real.exp x⁻¹ * Real.exp (-x⁻¹)) := by ring
    _ = 1 := by rw [hp, he, mul_one]

/-- For `0 < x`, the first Inverse-Gamma Rodrigues eigenfunction equals `1 - (2α - 1) x`. -/
theorem invGammaRodrigues_one (α : ℝ) {x : ℝ} (hx : 0 < x) :
    invGammaRodrigues 1 α x = 1 - (2 * α - 1) * x := by
  rw [invGammaRodrigues_def, iteratedDeriv_one, (hasDerivAt_invGammaBase _ hx).deriv]
  have hp1 : x ^ (2 * α + 1) * x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 1) = x := by
    rw [← Real.rpow_add hx]
    have h1 : 2 * α + 1 + (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 1) = 1 := by push_cast; ring
    rw [h1, Real.rpow_one]
  have hp2 : x ^ (2 * α + 1) * x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 2) = 1 := by
    rw [← Real.rpow_add hx]
    have h0 : 2 * α + 1 + (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 2) = 0 := by push_cast; ring
    rw [h0, Real.rpow_zero]
  have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    x ^ (2 * α + 1) * Real.exp x⁻¹ *
        (((2 * ((1 : ℕ) : ℝ) - 2 * α - 1) * x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 1) +
          x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 2)) * Real.exp (-x⁻¹))
      = ((2 * ((1 : ℕ) : ℝ) - 2 * α - 1) *
            (x ^ (2 * α + 1) * x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 1)) +
          (x ^ (2 * α + 1) * x ^ (2 * ((1 : ℕ) : ℝ) - 2 * α - 1 - 2))) *
          (Real.exp x⁻¹ * Real.exp (-x⁻¹)) := by ring
    _ = 1 - (2 * α - 1) * x := by rw [hp1, hp2, he, mul_one]; norm_num; ring

private lemma exists_poly_rpow_mul_exp_neg_inv_iteratedDeriv (s : ℝ) (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ Q.coeff k = (descPochhammer ℝ k).eval s ∧
      ∀ x : ℝ, 0 < x →
        iteratedDeriv k (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x =
          x ^ (s - 2 * (k : ℝ)) * Real.exp (-x⁻¹) * Q.eval x := by
  induction k with
  | zero => refine ⟨1, by simp, by simp, fun x _ => by simp⟩
  | succ k ih =>
    obtain ⟨Q, hdeg, hcoeff, heval⟩ := ih
    let Q' : ℝ[X] := (C (s - 2 * (k : ℝ)) * X + 1) * Q + X ^ 2 * Q.derivative
    refine ⟨Q', ?_, ?_, ?_⟩
    · refine natDegree_le_iff_degree_le.mpr (degree_add_le_of_degree_le ?_ ?_)
      · refine (degree_mul_le _ _).trans ?_
        have hlin : (C (s - 2 * (k : ℝ)) * X + 1 : ℝ[X]).degree ≤ 1 :=
          degree_add_le_of_degree_le ((degree_mul_le _ _).trans
            ((add_le_add degree_C_le degree_X_le).trans (by norm_num))) (by simp)
        exact (add_le_add hlin (natDegree_le_iff_degree_le.mp hdeg)).trans (by norm_cast; omega)
      · refine (degree_mul_le _ _).trans ?_
        have hX2 : (X ^ 2 : ℝ[X]).degree ≤ 2 := by simp
        cases k with
        | zero =>
          have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hdeg
          rw [hQ0, derivative_C, degree_zero]; simp
        | succ m =>
          have hQd : Q.derivative.degree ≤ m :=
            natDegree_le_iff_degree_le.mp ((natDegree_derivative_le (p := Q)).trans (by omega))
          exact (add_le_add hX2 hQd).trans (by norm_cast; omega)
    · have h1 : ((C (s - 2 * (k : ℝ)) * X + 1) * Q).coeff (k + 1) =
          (s - 2 * (k : ℝ)) * Q.coeff k := by
        rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), add_zero]
      have h2 : (X ^ 2 * Q.derivative).coeff (k + 1) = (k : ℝ) * Q.coeff k := by
        cases k with
        | zero =>
          have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hdeg
          rw [hQ0, derivative_C, mul_zero, coeff_zero, Nat.cast_zero, zero_mul]
        | succ m =>
          rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul, coeff_derivative]; push_cast; ring
      dsimp only [Q']
      rw [coeff_add, h1, h2, hcoeff, descPochhammer_succ_eval]; ring
    · intro x hx
      have heq_nhds : iteratedDeriv k (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) =ᶠ[𝓝 x]
          fun y : ℝ => (y ^ (s - 2 * (k : ℝ)) * Real.exp (-y⁻¹)) * Q.eval y :=
        eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => heval y hy
      rw [iteratedDeriv_succ, heq_nhds.deriv_eq]
      have hd1 := hasDerivAt_invGammaBase (s - 2 * (k : ℝ)) hx
      have hd2 : HasDerivAt (fun y : ℝ => Q.eval y) (Q.derivative.eval x) x := Q.hasDerivAt x
      have hmul : HasDerivAt (fun y : ℝ => (y ^ (s - 2 * (k : ℝ)) * Real.exp (-y⁻¹)) * Q.eval y)
          (((s - 2 * (k : ℝ)) * x ^ (s - 2 * (k : ℝ) - 1) + x ^ (s - 2 * (k : ℝ) - 2)) *
              Real.exp (-x⁻¹) * Q.eval x +
            (x ^ (s - 2 * (k : ℝ)) * Real.exp (-x⁻¹)) * Q.derivative.eval x) x := hd1.mul hd2
      rw [hmul.deriv]
      have hp1 : x ^ (s - 2 * (k : ℝ) - 1) = x ^ (s - 2 * ((k + 1 : ℕ) : ℝ)) * x := by
        conv_rhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx]; congr 1; push_cast; ring
      have hp2 : x ^ (s - 2 * (k : ℝ) - 2) = x ^ (s - 2 * ((k + 1 : ℕ) : ℝ)) := by
        congr 1; push_cast; ring
      have hp0 : x ^ (s - 2 * (k : ℝ)) = x ^ (s - 2 * ((k + 1 : ℕ) : ℝ)) * x ^ 2 := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; push_cast; ring
      have hQ' : Q'.eval x =
          ((s - 2 * (k : ℝ)) * x + 1) * Q.eval x + x ^ 2 * Q.derivative.eval x := by
        dsimp only [Q']
        rw [eval_add, eval_mul, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_mul, eval_pow,
          eval_X]
      rw [hQ', hp1, hp2, hp0]; ring

private lemma contDiffAt_iteratedDeriv_invGammaBase (s : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ⊤ (iteratedDeriv k (fun y : ℝ => y ^ s * Real.exp (-y⁻¹))) x := by
  obtain ⟨Q, _, _, heval⟩ := exists_poly_rpow_mul_exp_neg_inv_iteratedDeriv s k
  refine ((contDiffAt_invGammaBase (s - 2 * (k : ℝ)) hx).mul
    (contDiff_poly_eval Q).contDiffAt).congr_of_eventuallyEq ?_
  exact eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => heval y hy

/-- `invGammaRodrigues n α` agrees on `0 < x` with a polynomial of degree at most `n` whose `n`-th
coefficient is `(-1)^n (2α + 1 - 2n)_n`. -/
theorem exists_polynomial_invGammaRodrigues (n : ℕ) (α : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧
      Q.coeff n = (-1) ^ n * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) ∧
      ∀ x : ℝ, 0 < x → invGammaRodrigues n α x = Q.eval x := by
  obtain ⟨Q, hdeg, hcoeff, heval⟩ :=
    exists_poly_rpow_mul_exp_neg_inv_iteratedDeriv (2 * (n : ℝ) - 2 * α - 1) n
  refine ⟨Q, hdeg, ?_, fun x hx => ?_⟩
  · rw [hcoeff]
    have hneg := ascPochhammer_eval_neg_eq_descPochhammer ℝ (2 * (n : ℝ) - 2 * α - 1) n
    have harg : -(2 * (n : ℝ) - 2 * α - 1) = 2 * α + 1 - 2 * (n : ℝ) := by ring
    rw [harg] at hneg
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hneg, ← mul_assoc, hsign, one_mul]
  · rw [invGammaRodrigues_def, heval x hx]
    have hp : x ^ (2 * α + 1) * x ^ (2 * (n : ℝ) - 2 * α - 1 - 2 * (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]
      have h0 : 2 * α + 1 + (2 * (n : ℝ) - 2 * α - 1 - 2 * (n : ℝ)) = 0 := by ring
      rw [h0, Real.rpow_zero]
    have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      x ^ (2 * α + 1) * Real.exp x⁻¹ *
          (x ^ (2 * (n : ℝ) - 2 * α - 1 - 2 * (n : ℝ)) * Real.exp (-x⁻¹) * Q.eval x)
        = (x ^ (2 * α + 1) * x ^ (2 * (n : ℝ) - 2 * α - 1 - 2 * (n : ℝ))) *
            (Real.exp x⁻¹ * Real.exp (-x⁻¹)) * Q.eval x := by ring
      _ = Q.eval x := by rw [hp, he, mul_one, one_mul]

/-- When `(n : ℝ) < α`, `invGammaRodrigues n α` agrees on `0 < x` with a polynomial of exact
degree `n`. -/
theorem exists_polynomial_natDegree_eq_invGammaRodrigues (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∃ Q : ℝ[X], Q.natDegree = n ∧
      Q.coeff n = (-1) ^ n * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) ∧
      ∀ x : ℝ, 0 < x → invGammaRodrigues n α x = Q.eval x := by
  obtain ⟨Q, hdeg, hcoeff, heval⟩ := exists_polynomial_invGammaRodrigues n α
  refine ⟨Q, le_antisymm hdeg (le_natDegree_of_ne_zero ?_), hcoeff, heval⟩
  rw [hcoeff]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (ascPochhammer_pos n _ (by linarith)).ne'

/-- `invGammaRodrigues n α` is `C^∞`-smooth on `Set.Ioi 0`. -/
theorem contDiffOn_invGammaRodrigues (n : ℕ) (α : ℝ) :
    ContDiffOn ℝ ⊤ (invGammaRodrigues n α) (Ioi 0) := by
  obtain ⟨Q, _, _, heval⟩ := exists_polynomial_invGammaRodrigues n α
  exact (contDiff_poly_eval Q).contDiffOn.congr fun x hx => heval x hx

/-- For `0 < x`, the `n`-th derivative of `invGammaRodrigues n α` equals
`(-1)^n n! (2α + 1 - 2n)_n`. -/
theorem iteratedDeriv_invGammaRodrigues (n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (invGammaRodrigues n α) x =
      (-1) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) := by
  obtain ⟨Q, hdeg, hcoeff, heval⟩ := exists_polynomial_invGammaRodrigues n α
  have heq : invGammaRodrigues n α =ᶠ[𝓝 x] fun y : ℝ => Q.eval y :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => heval y hy
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_poly_eval Q hdeg x, hcoeff]; ring

/-- Reciprocal-Gamma differential equation on `(0, ∞)` for `invGammaRodrigues n α`:
for `0 < x`, `x^2 φ''(x) + (1 - (2α - 1) x) φ'(x) + n (2α - n) φ(x) = 0`. -/
theorem invGammaRodrigues_ode (n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (invGammaRodrigues n α)) x +
      (1 - (2 * α - 1) * x) * deriv (invGammaRodrigues n α) x +
      (n : ℝ) * (2 * α - (n : ℝ)) * invGammaRodrigues n α x = 0 := by
  let s : ℝ := 2 * (n : ℝ) - 2 * α - 1
  let W : ℝ → ℝ := fun y => y ^ (2 * α + 1) * Real.exp y⁻¹
  let V : ℝ → ℝ := iteratedDeriv n (fun y => y ^ s * Real.exp (-y⁻¹))
  have hV_ode : x ^ 2 * deriv (deriv V) x + ((2 * α + 3) * x - 1) * deriv V x +
      ((n : ℝ) + 1) * (2 * α + 1 - (n : ℝ)) * V x = 0 := by
    have hA : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by simp
    have hB : (C s * X + 1 : ℝ[X]).natDegree ≤ 1 :=
      natDegree_le_of_degree_le (degree_add_le_of_degree_le
        ((degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by norm_num)))
        (by simp))
    have heq : ((fun y : ℝ => (X ^ 2 : ℝ[X]).eval y) *
        deriv (fun y : ℝ => y ^ s * Real.exp (-y⁻¹))) =ᶠ[𝓝 x]
        ((fun y : ℝ => (C s * X + 1 : ℝ[X]).eval y) * fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) := by
      refine (sq_mul_deriv_invGammaBase_eventuallyEq s hx).mono fun y hy => ?_
      simpa [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow] using hy
    have hdv_cd : ContDiffAt ℝ ⊤ (deriv (fun y : ℝ => y ^ s * Real.exp (-y⁻¹))) x := by
      rw [← iteratedDeriv_one]; exact contDiffAt_iteratedDeriv_invGammaBase s 1 hx
    have hleib := leibniz_quad_lin_ode (X ^ 2) (C s * X + 1) hA hB
      (contDiffAt_invGammaBase s hx) hdv_cd heq n
    have hdA1 : (X ^ 2 : ℝ[X]).derivative = 2 * X := by
      simp; ring
    have hdA2 : (X ^ 2 : ℝ[X]).derivative.derivative = 2 := by rw [hdA1]; simp
    have hdB1 : (C s * X + 1 : ℝ[X]).derivative = C s := by simp
    rw [hdA2, hdA1, hdB1] at hleib
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_ofNat] at hleib
    dsimp only [V, s] at hleib ⊢; linear_combination hleib
  have hW_cd : ∀ {y : ℝ}, 0 < y → ContDiffAt ℝ ⊤ W y := fun {y} hy =>
    (Real.contDiffAt_rpow_const_of_ne hy.ne').mul
      (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_inv ℝ hy.ne'))
  have hW_deriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt W (((2 * α + 1) * y ^ (2 * α) - y ^ (2 * α - 1)) * Real.exp y⁻¹) y := by
    intro y hy
    have hd_pow := Real.hasDerivAt_rpow_const (p := 2 * α + 1) (Or.inl hy.ne')
    have hd_exp : HasDerivAt (fun z : ℝ => Real.exp z⁻¹) (-(y ^ 2)⁻¹ * Real.exp y⁻¹) y := by
      have h1 := (hasDerivAt_inv hy.ne').exp
      convert h1 using 1; ring
    have hcomb : y ^ (2 * α + 1) * (y ^ 2)⁻¹ = y ^ (2 * α - 1) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
      congr 1; push_cast; ring
    convert hd_pow.mul hd_exp using 1
    rw [add_sub_cancel_right, ← hcomb]; ring
  have hW_rel : ∀ {y : ℝ}, 0 < y → y ^ 2 * deriv W y = ((2 * α + 1) * y - 1) * W y := by
    intro y hy
    rw [(hW_deriv hy).deriv]
    have hp1 : y ^ 2 * y ^ (2 * α) = y * y ^ (2 * α + 1) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
      conv_rhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy]; congr 1; push_cast; ring
    have hp2 : y ^ 2 * y ^ (2 * α - 1) = y ^ (2 * α + 1) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; congr 1; push_cast; ring
    dsimp only [W]
    calc
      y ^ 2 * (((2 * α + 1) * y ^ (2 * α) - y ^ (2 * α - 1)) * Real.exp y⁻¹)
        = ((2 * α + 1) * (y ^ 2 * y ^ (2 * α)) - y ^ 2 * y ^ (2 * α - 1)) * Real.exp y⁻¹ := by
          ring
      _ = ((2 * α + 1) * y - 1) * (y ^ (2 * α + 1) * Real.exp y⁻¹) := by rw [hp1, hp2]; ring
  have hW1_cd : ContDiffAt ℝ ⊤ (deriv W) x := by
    have heq : deriv W =ᶠ[𝓝 x]
        fun y : ℝ => ((2 * α + 1) * y ^ (2 * α) - y ^ (2 * α - 1)) * Real.exp y⁻¹ :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => (hW_deriv hy).deriv
    refine (((((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).sub
      (Real.contDiffAt_rpow_const_of_ne hx.ne'))).mul
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_inv ℝ hx.ne')))).congr_of_eventuallyEq
      heq
  have hW2_rel : x ^ 2 * deriv (deriv W) x =
      (2 * α + 1) * W x + ((2 * α - 1) * x - 1) * deriv W x := by
    have hd_lhs : HasDerivAt (fun y : ℝ => y ^ 2 * deriv W y)
        ((2 * x) * deriv W x + x ^ 2 * deriv (deriv W) x) x := by
      have h := (hasDerivAt_pow 2 x).mul (hW1_cd.differentiableAt (by simp)).hasDerivAt
      convert h using 1; norm_num
    have hd_rhs : HasDerivAt (fun y : ℝ => ((2 * α + 1) * y - 1) * W y)
        ((2 * α + 1) * W x + ((2 * α + 1) * x - 1) * deriv W x) x := by
      have hlin : HasDerivAt (fun y : ℝ => (2 * α + 1) * y - 1) (2 * α + 1) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * α + 1)).sub_const 1
      convert hlin.mul ((hW_cd hx).differentiableAt (by simp)).hasDerivAt using 1
    have heq : (fun y : ℝ => y ^ 2 * deriv W y) =ᶠ[𝓝 x]
        fun y : ℝ => ((2 * α + 1) * y - 1) * W y :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => hW_rel hy
    have huniq := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
    linear_combination huniq
  have hV_cd : ∀ {y : ℝ}, 0 < y → ContDiffAt ℝ ⊤ V y := fun {y} hy =>
    contDiffAt_iteratedDeriv_invGammaBase s n hy
  have hV1_cd : ContDiffAt ℝ ⊤ (deriv V) x := by
    change ContDiffAt ℝ ⊤ (deriv (iteratedDeriv n (fun y => y ^ s * Real.exp (-y⁻¹)))) x
    rw [← iteratedDeriv_succ]
    exact contDiffAt_iteratedDeriv_invGammaBase s (n + 1) hx
  have hd1_nhds : deriv (invGammaRodrigues n α) =ᶠ[𝓝 x]
      fun y : ℝ => deriv W y * V y + W y * deriv V y := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => ?_
    exact (((hW_cd hy).differentiableAt (by simp)).hasDerivAt.mul
      ((hV_cd hy).differentiableAt (by simp)).hasDerivAt).deriv
  have hd2_val : deriv (deriv (invGammaRodrigues n α)) x =
      deriv (deriv W) x * V x + 2 * deriv W x * deriv V x + W x * deriv (deriv V) x := by
    rw [hd1_nhds.deriv_eq]
    have h1 := (hW1_cd.differentiableAt (by simp)).hasDerivAt.mul
      ((hV_cd hx).differentiableAt (by simp)).hasDerivAt
    have h2 := ((hW_cd hx).differentiableAt (by simp)).hasDerivAt.mul
      (hV1_cd.differentiableAt (by simp)).hasDerivAt
    convert (h1.add h2).deriv using 1; ring
  have hd1_val : deriv (invGammaRodrigues n α) x = deriv W x * V x + W x * deriv V x :=
    hd1_nhds.eq_of_nhds
  have hfn : invGammaRodrigues n α x = W x * V x := rfl
  rw [hd2_val, hd1_val, hfn]
  linear_combination V x * hW2_rel + 2 * deriv V x * hW_rel hx + W x * hV_ode

/-! ### Weighted `L^2` Integrability, Integration by Parts, and Exact Norm -/

private lemma integrable_inverseGammaPDFReal_one {a : ℝ} (ha : 0 < a) :
    Integrable (TauCeti.Probability.inverseGammaPDFReal a 1) volume := by
  have : IsProbabilityMeasure (TauCeti.Probability.inverseGammaMeasure a 1) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha one_pos
  have hν : TauCeti.Probability.inverseGammaMeasure a 1 =
      volume.withDensity
        (fun x => ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal a 1 x)) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
    congr 1; funext x; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal a 1 x
  exact TauCeti.Probability.integrable_of_eq_withDensity hν
    (TauCeti.Probability.measurable_inverseGammaPDFReal a 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg a 1))

private lemma gamma_mul_inverseGammaPDFReal_eq {β x : ℝ} (hβ : β < -1) (hx : 0 < x) :
    Real.Gamma (-β - 1) * TauCeti.Probability.inverseGammaPDFReal (-β - 1) 1 x =
      x ^ β * Real.exp (-x⁻¹) := by
  have ha : 0 < -β - 1 := by linarith
  rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha one_pos hx]
  have hG : Real.Gamma (-β - 1) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hexp : -(-β - 1) - 1 = β := by ring
  rw [Real.one_rpow, hexp, neg_div, one_div]
  field_simp [hG]

private lemma integrableOn_rpow_mul_exp_neg_inv_Ioi {β : ℝ} (hβ : β < -1) :
    IntegrableOn (fun x : ℝ => x ^ β * Real.exp (-x⁻¹)) (Ioi 0) := by
  have ha : 0 < -β - 1 := by linarith
  have hρ := integrable_inverseGammaPDFReal_one ha
  exact (hρ.const_mul (Real.Gamma (-β - 1))).integrableOn.congr_fun
    (fun x hx => gamma_mul_inverseGammaPDFReal_eq hβ hx) measurableSet_Ioi

private lemma integral_rpow_mul_exp_neg_inv_Ioi {β : ℝ} (hβ : β < -1) :
    ∫ x in Ioi (0 : ℝ), x ^ β * Real.exp (-x⁻¹) = Real.Gamma (-β - 1) := by
  let a : ℝ := -β - 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have : IsProbabilityMeasure (TauCeti.Probability.inverseGammaMeasure a 1) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha one_pos
  have hν : TauCeti.Probability.inverseGammaMeasure a 1 =
      volume.withDensity
        (fun x => ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal a 1 x)) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
    congr 1; funext x; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal a 1 x
  have hρ := integrable_inverseGammaPDFReal_one ha
  have hint_one : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.inverseGammaPDFReal a 1 x = 1 := by
    have hmeas := TauCeti.Probability.measureReal_withDensity_ofReal
      (μ := volume) (s := Ioi (0 : ℝ))
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg a 1))
      measurableSet_Ioi hρ.aemeasurable.restrict
    rw [← hν] at hmeas
    rw [← hmeas, Measure.real]
    have hIoi : TauCeti.Probability.inverseGammaMeasure a 1 (Ioi (0 : ℝ)) = 1 := by
      rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
        TauCeti.Probability.inverseGammaMeasure_Iic_zero, measure_univ, tsub_zero]
    rw [hIoi, ENNReal.toReal_one]
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ β * Real.exp (-x⁻¹) =
      ∫ x in Ioi (0 : ℝ), Real.Gamma a * TauCeti.Probability.inverseGammaPDFReal a 1 x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx =>
      (gamma_mul_inverseGammaPDFReal_eq hβ hx).symm
  rw [hcongr, integral_const_mul, hint_one, mul_one]

private lemma poly_mul_rpow_exp_eq_sum (Q : ℝ[X]) {d : ℕ} (hdeg : Q.natDegree ≤ d)
    (q : ℝ) {x : ℝ} (hx : 0 < x) :
    Q.eval x * (x ^ q * Real.exp (-x⁻¹)) =
      ∑ m ∈ range (d + 1), Q.coeff m * (x ^ (q + (m : ℝ)) * Real.exp (-x⁻¹)) := by
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [← Real.rpow_natCast x m]
  have hp : x ^ q * x ^ (m : ℝ) = x ^ (q + (m : ℝ)) := (Real.rpow_add hx q (m : ℝ)).symm
  calc
    Q.coeff m * x ^ (m : ℝ) * (x ^ q * Real.exp (-x⁻¹))
      = Q.coeff m * ((x ^ q * x ^ (m : ℝ)) * Real.exp (-x⁻¹)) := by ring
    _ = Q.coeff m * (x ^ (q + (m : ℝ)) * Real.exp (-x⁻¹)) := by rw [hp]

private lemma integrableOn_poly_mul_rpow_exp_neg_inv_Ioi (Q : ℝ[X]) {d : ℕ}
    (hdeg : Q.natDegree ≤ d) {q : ℝ} (hq : q + (d : ℝ) < -1) :
    IntegrableOn (fun x : ℝ => Q.eval x * (x ^ q * Real.exp (-x⁻¹))) (Ioi 0) := by
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ d) →
      IntegrableOn (fun x : ℝ => ∑ m ∈ s,
        Q.coeff m * (x ^ (q + (m : ℝ)) * Real.exp (-x⁻¹))) (Ioi 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert a s ha ih =>
      intro hle
      have ha_le : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle a (Finset.mem_insert_self a s)
      have ha_int : IntegrableOn (fun x : ℝ =>
          Q.coeff a * (x ^ (q + (a : ℝ)) * Real.exp (-x⁻¹))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_inv_Ioi (by linarith)).const_mul (Q.coeff a)
      have hs_int := ih fun m hm => hle m (Finset.mem_insert_of_mem hm)
      simpa [Finset.sum_insert ha, Pi.add_def] using ha_int.add hs_int
  have hrange := hsum (range (d + 1)) fun m hm => Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact IntegrableOn.congr_fun hrange
    (fun x hx => (poly_mul_rpow_exp_eq_sum Q hdeg q hx).symm) measurableSet_Ioi

private lemma tendsto_rpow_mul_exp_neg_inv_nhdsGT_zero (r : ℝ) :
    Tendsto (fun x : ℝ => x ^ r * Real.exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x⁻¹) ^ (-r) * Real.exp (-1 * x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-r) 1 one_pos).comp tendsto_inv_nhdsGT_zero
  refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
  have hx_pos : 0 < x := hx
  rw [Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv, neg_one_mul]

private lemma tendsto_poly_mul_rpow_exp_neg_inv_nhdsGT_zero (P : ℝ[X]) (q : ℝ) :
    Tendsto (fun x : ℝ => P.eval x * (x ^ q * Real.exp (-x⁻¹))) (𝓝[>] 0) (𝓝 0) := by
  have hP : Tendsto (fun x : ℝ => P.eval x) (𝓝[>] 0) (𝓝 (P.eval 0)) :=
    (contDiff_poly_eval P).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hP.mul (tendsto_rpow_mul_exp_neg_inv_nhdsGT_zero q)

private lemma tendsto_rpow_mul_exp_neg_inv_atTop {r : ℝ} (hr : r < 0) :
    Tendsto (fun x : ℝ => x ^ r * Real.exp (-x⁻¹)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ r) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -r)
  have hexp : Tendsto (fun x : ℝ => Real.exp (-x⁻¹)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hcomp : Tendsto (fun x : ℝ => Real.exp (-x⁻¹)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hinv
    simpa [Real.exp_zero] using hcomp
  simpa using hpow.mul hexp

private lemma tendsto_poly_mul_rpow_exp_neg_inv_atTop (P : ℝ[X]) {d : ℕ}
    (hdeg : P.natDegree ≤ d) {q : ℝ} (hq : q + (d : ℝ) < 0) :
    Tendsto (fun x : ℝ => P.eval x * (x ^ q * Real.exp (-x⁻¹))) atTop (𝓝 0) := by
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ d) →
      Tendsto (fun x : ℝ => ∑ m ∈ s,
        P.coeff m * (x ^ (q + (m : ℝ)) * Real.exp (-x⁻¹))) atTop (𝓝 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert a s ha ih =>
      intro hle
      have ha_le : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle a (Finset.mem_insert_self a s)
      have ha_lim : Tendsto (fun x : ℝ =>
          P.coeff a * (x ^ (q + (a : ℝ)) * Real.exp (-x⁻¹))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_inv_atTop (by linarith)).const_mul (P.coeff a)
      have hs_lim := ih fun m hm => hle m (Finset.mem_insert_of_mem hm)
      simpa [Finset.sum_insert ha] using ha_lim.add hs_lim
  have hrange := hsum (range (d + 1)) fun m hm => Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine hrange.congr' (eventually_of_mem (Ioi_mem_atTop 0) fun x hx => ?_)
  exact (poly_mul_rpow_exp_eq_sum P hdeg q hx).symm

private lemma integral_poly_mul_iteratedDeriv_invGammaBase_Ioi {s : ℝ} (hs : s < -1) :
    ∀ (k : ℕ) (P : ℝ[X]), P.natDegree ≤ k →
      ∫ x in Ioi (0 : ℝ), P.eval x * iteratedDeriv k (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x =
        (-1) ^ k *
          ∫ x in Ioi (0 : ℝ), ((derivative^[k]) P).eval x * (x ^ s * Real.exp (-x⁻¹)) := by
  intro k
  induction k with
  | zero => intro P _; simp
  | succ k ih =>
    intro P hP
    let f : ℝ → ℝ := fun y => y ^ s * Real.exp (-y⁻¹)
    let u : ℝ → ℝ := fun x => P.eval x
    let u' : ℝ → ℝ := fun x => P.derivative.eval x
    let v : ℝ → ℝ := iteratedDeriv k f
    let v' : ℝ → ℝ := iteratedDeriv (k + 1) f
    obtain ⟨R, hRdeg, _, hReval⟩ := exists_poly_rpow_mul_exp_neg_inv_iteratedDeriv s k
    obtain ⟨R', hR'deg, _, hR'eval⟩ := exists_poly_rpow_mul_exp_neg_inv_iteratedDeriv s (k + 1)
    have hPd : P.derivative.natDegree ≤ k :=
      (natDegree_derivative_le (p := P)).trans (by omega)
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x _ => P.hasDerivAt x
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
      intro x hx
      have hcd : ContDiffAt ℝ ⊤ v x := contDiffAt_iteratedDeriv_invGammaBase s k hx
      have hd := (hcd.differentiableAt (by simp)).hasDerivAt
      rwa [show deriv v x = v' x by dsimp only [v, v']; rw [iteratedDeriv_succ]] at hd
    have huv' : IntegrableOn (u * v') (Ioi (0 : ℝ)) := by
      have hdeg : (P * R').natDegree ≤ 2 * (k + 1) :=
        natDegree_mul_le.trans (by omega)
      have hq : s - 2 * ((k + 1 : ℕ) : ℝ) + ((2 * (k + 1) : ℕ) : ℝ) < -1 := by
        push_cast; linarith
      refine (integrableOn_poly_mul_rpow_exp_neg_inv_Ioi (P * R') hdeg hq).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, u, v', f, hR'eval x hx, eval_mul]; ring
    have hu'v : IntegrableOn (u' * v) (Ioi (0 : ℝ)) := by
      have hdeg : (P.derivative * R).natDegree ≤ 2 * k :=
        natDegree_mul_le.trans (by omega)
      have hq : s - 2 * (k : ℝ) + ((2 * k : ℕ) : ℝ) < -1 := by
        push_cast; linarith
      refine (integrableOn_poly_mul_rpow_exp_neg_inv_Ioi (P.derivative * R) hdeg hq).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, u', v, f, hReval x hx, eval_mul]; ring
    have h_zero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine (tendsto_poly_mul_rpow_exp_neg_inv_nhdsGT_zero (P * R) (s - 2 * (k : ℝ))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
      simp only [Pi.mul_apply, u, v, f, hReval x hx, eval_mul]; ring
    have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
      have hdeg : (P * R).natDegree ≤ 2 * k + 1 :=
        natDegree_mul_le.trans (by omega)
      have hq : s - 2 * (k : ℝ) + ((2 * k + 1 : ℕ) : ℝ) < 0 := by
        push_cast; linarith
      refine (tendsto_poly_mul_rpow_exp_neg_inv_atTop (P * R) hdeg hq).congr'
        (eventually_of_mem (Ioi_mem_atTop 0) fun x hx => ?_)
      simp only [Pi.mul_apply, u, v, f, hReval x hx, eval_mul]; ring
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
    change ∫ x in Ioi (0 : ℝ), u x * v' x = _
    rw [hibp, sub_zero, zero_sub]
    change -(∫ x in Ioi (0 : ℝ), P.derivative.eval x * iteratedDeriv k f x) = _
    rw [ih P.derivative hPd, Function.iterate_succ_apply, pow_succ']
    ring

/-- For `(n : ℝ) < α`, `(invGammaRodrigues n α)^2` is integrable against the Inverse-Gamma
density `x^{-(2α + 1)} e^{-1/x} / Γ(2α)` on `(0, ∞)`. -/
theorem integrableOn_invGammaRodrigues_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    IntegrableOn (fun x : ℝ =>
      (invGammaRodrigues n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α))) (Ioi 0) := by
  obtain ⟨Q, hdeg, _, heval⟩ := exists_polynomial_invGammaRodrigues n α
  have hdeg2 : (Q ^ 2).natDegree ≤ 2 * n := natDegree_pow_le.trans (by omega)
  have hq : -(2 * α + 1) + ((2 * n : ℕ) : ℝ) < -1 := by push_cast; linarith
  have hint := (integrableOn_poly_mul_rpow_exp_neg_inv_Ioi (Q ^ 2) hdeg2 hq).div_const
    (Real.Gamma (2 * α))
  refine IntegrableOn.congr_fun hint (fun x hx => ?_) measurableSet_Ioi
  rw [heval x hx, eval_pow, mul_div_assoc]

/-- Exact weighted `L^2(0, ∞)` norm of `invGammaRodrigues n α` for `(n : ℝ) < α`:
`∫_0^∞ R_n(x; α)^2 (x^{-(2α + 1)} e^{-1/x} / Γ(2α)) dx = n! Γ(2α + 1 - n) / (2(α - n) Γ(2α))`. -/
theorem integral_invGammaRodrigues_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∫ x in Ioi (0 : ℝ),
      (invGammaRodrigues n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) =
      (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) /
        (2 * (α - (n : ℝ)) * Real.Gamma (2 * α)) := by
  obtain ⟨Q, hdeg, hcoeff, heval⟩ := exists_polynomial_invGammaRodrigues n α
  let s : ℝ := 2 * (n : ℝ) - 2 * α - 1
  have hs : s < -1 := by dsimp only [s]; linarith
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (invGammaRodrigues n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) =
      (Real.Gamma (2 * α))⁻¹ * ∫ x in Ioi (0 : ℝ),
        Q.eval x * iteratedDeriv n (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    have hR1 : invGammaRodrigues n α x = Q.eval x := heval x hx_pos
    have hR2 : invGammaRodrigues n α x =
        x ^ (2 * α + 1) * Real.exp x⁻¹ *
          iteratedDeriv n (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x := rfl
    have hp : x ^ (2 * α + 1) * x ^ (-(2 * α + 1)) = 1 := by
      rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
    have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sq]
    nth_rw 1 [hR1]
    rw [hR2, div_eq_mul_inv]
    calc
      Q.eval x * (x ^ (2 * α + 1) * Real.exp x⁻¹ *
            iteratedDeriv n (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x) *
          (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) * (Real.Gamma (2 * α))⁻¹)
        = (Real.Gamma (2 * α))⁻¹ *
            (Q.eval x * iteratedDeriv n (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x) *
            ((x ^ (2 * α + 1) * x ^ (-(2 * α + 1))) * (Real.exp x⁻¹ * Real.exp (-x⁻¹))) := by
          ring
      _ = (Real.Gamma (2 * α))⁻¹ *
            (Q.eval x * iteratedDeriv n (fun y : ℝ => y ^ s * Real.exp (-y⁻¹)) x) := by
          rw [hp, he, mul_one, mul_one]
  rw [hcongr, integral_poly_mul_iteratedDeriv_invGammaBase_Ioi hs n Q hdeg]
  have hconst : ∀ x : ℝ, ((derivative^[n]) Q).eval x = (n ! : ℝ) * Q.coeff n := fun x => by
    rw [← iteratedDeriv_eval_poly, iteratedDeriv_poly_eval Q hdeg x]
  simp_rw [hconst, integral_const_mul, integral_rpow_mul_exp_neg_inv_Ioi hs, hcoeff]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have harg_s : -s - 1 = 2 * α - 2 * (n : ℝ) := by dsimp only [s]; ring
  rw [harg_s]
  have hpos_t : 0 < 2 * α - 2 * (n : ℝ) := by linarith
  have hG_step : Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) =
      (2 * α - 2 * (n : ℝ)) * Real.Gamma (2 * α - 2 * (n : ℝ)) := by
    rw [show 2 * α + 1 - 2 * (n : ℝ) = (2 * α - 2 * (n : ℝ)) + 1 by ring,
      Real.Gamma_add_one hpos_t.ne']
  have hpoch : (ascPochhammer ℝ n).eval (2 * α + 1 - 2 * (n : ℝ)) =
      Real.Gamma (2 * α + 1 - (n : ℝ)) / Real.Gamma (2 * α + 1 - 2 * (n : ℝ)) := by
    have hne : ∀ k : ℕ, 2 * α + 1 - 2 * (n : ℝ) ≠ -(k : ℝ) := fun k => by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h := Real.Gamma_add_nat_div_Gamma_eq (n := n) (2 * α + 1 - 2 * (n : ℝ)) hne
    rw [show 2 * α + 1 - 2 * (n : ℝ) + (n : ℝ) = 2 * α + 1 - (n : ℝ) by ring] at h
    exact h.symm
  have hG_2a_ne : Real.Gamma (2 * α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsub_ne : α - (n : ℝ) ≠ 0 := by linarith
  rw [hpoch]
  calc
    (Real.Gamma (2 * α))⁻¹ *
        ((-1) ^ n *
          ((n ! : ℝ) *
            ((-1) ^ n *
              (Real.Gamma (2 * α + 1 - (n : ℝ)) / Real.Gamma (2 * α + 1 - 2 * (n : ℝ)))) *
            Real.Gamma (2 * α - 2 * (n : ℝ))))
      = ((-1) ^ n * (-1) ^ n) *
          ((Real.Gamma (2 * α))⁻¹ * (n ! : ℝ) *
            (Real.Gamma (2 * α + 1 - (n : ℝ)) / Real.Gamma (2 * α + 1 - 2 * (n : ℝ))) *
            Real.Gamma (2 * α - 2 * (n : ℝ))) := by ring
    _ = (Real.Gamma (2 * α))⁻¹ * (n ! : ℝ) *
          (Real.Gamma (2 * α + 1 - (n : ℝ)) / Real.Gamma (2 * α + 1 - 2 * (n : ℝ))) *
          Real.Gamma (2 * α - 2 * (n : ℝ)) := by rw [hsign, one_mul]
    _ = (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) /
          (2 * (α - (n : ℝ)) * Real.Gamma (2 * α)) := by
        rw [hG_step]
        have hG_t_ne : Real.Gamma (2 * α - 2 * (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hpos_t).ne'
        field_simp [hG_2a_ne, hG_t_ne, hsub_ne]

/-! ### Normalized Inverse-Gamma Eigenfunctions -/

/-- Normalized Inverse-Gamma Rodrigues eigenfunction
`φ_n(x; α) = (-1)^n √(2(α - n) Γ(2α) / (n! Γ(2α + 1 - n))) R_n(x; α)`. -/
def invGammaEigenfn (n : ℕ) (α x : ℝ) : ℝ :=
  (-1) ^ n *
      Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
        ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)))) *
    invGammaRodrigues n α x

/-- Definitional unfolding of `invGammaEigenfn`. -/
theorem invGammaEigenfn_def (n : ℕ) (α x : ℝ) :
    invGammaEigenfn n α x =
      (-1) ^ n *
          Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
            ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)))) *
        invGammaRodrigues n α x := (rfl)

/-- `invGammaEigenfn n α` is `C^∞`-smooth on `Set.Ioi 0`. -/
theorem contDiffOn_invGammaEigenfn (n : ℕ) (α : ℝ) :
    ContDiffOn ℝ ⊤ (invGammaEigenfn n α) (Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_invGammaRodrigues n α)

/-- Reciprocal-Gamma differential equation on `(0, ∞)` for `invGammaEigenfn n α`:
for `0 < x`, `x^2 φ''(x) + (1 - (2α - 1) x) φ'(x) + n (2α - n) φ(x) = 0`. -/
theorem invGammaEigenfn_ode (n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (invGammaEigenfn n α)) x +
      (1 - (2 * α - 1) * x) * deriv (invGammaEigenfn n α) x +
      (n : ℝ) * (2 * α - (n : ℝ)) * invGammaEigenfn n α x = 0 := by
  let c : ℝ := (-1) ^ n *
    Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
      ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ))))
  have hfn : invGammaEigenfn n α = fun y => c * invGammaRodrigues n α y := rfl
  have hd1 : deriv (invGammaEigenfn n α) = fun y => c * deriv (invGammaRodrigues n α) y := by
    ext y; rw [hfn]; exact deriv_const_mul_field c
  have hd2 : deriv (deriv (invGammaEigenfn n α)) x =
      c * deriv (deriv (invGammaRodrigues n α)) x := by
    rw [hd1]; exact deriv_const_mul_field c
  rw [hd2, hd1, hfn]
  dsimp only
  linear_combination c * invGammaRodrigues_ode n α hx

/-- For `(n : ℝ) < α`, `(invGammaEigenfn n α)^2` is integrable against the Inverse-Gamma
density `x^{-(2α + 1)} e^{-1/x} / Γ(2α)` on `(0, ∞)`. -/
theorem integrableOn_invGammaEigenfn_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    IntegrableOn (fun x : ℝ =>
      (invGammaEigenfn n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α))) (Ioi 0) := by
  let c : ℝ := (-1) ^ n *
    Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
      ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ))))
  refine IntegrableOn.congr_fun
    ((integrableOn_invGammaRodrigues_sq_mul_weight n hn).const_mul (c ^ 2))
    (fun x _ => ?_) measurableSet_Ioi
  change c ^ 2 * _ = (c * invGammaRodrigues n α x) ^ 2 * _
  ring

/-- Unit weighted `L^2(0, ∞)` normalization of `invGammaEigenfn n α` for `(n : ℝ) < α`. -/
theorem integral_invGammaEigenfn_sq_mul_weight (n : ℕ) {α : ℝ} (hn : (n : ℝ) < α) :
    ∫ x in Ioi (0 : ℝ),
      (invGammaEigenfn n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) = 1 := by
  let r : ℝ := 2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
    ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)))
  let c : ℝ := (-1) ^ n * Real.sqrt r
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (invGammaEigenfn n α x) ^ 2 *
        (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) =
      c ^ 2 * ∫ x in Ioi (0 : ℝ),
        (invGammaRodrigues n α x) ^ 2 *
          (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    change (c * invGammaRodrigues n α x) ^ 2 * _ = c ^ 2 * _
    ring
  rw [hcongr, integral_invGammaRodrigues_sq_mul_weight n hn]
  have hα_pos : 0 < 2 * α := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hG2a_pos : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos hα_pos
  have hGnum_pos : 0 < Real.Gamma (2 * α + 1 - (n : ℝ)) := by
    refine Real.Gamma_pos_of_pos ?_
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsub_pos : 0 < α - (n : ℝ) := by linarith
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hc2 : c ^ 2 = r := by
    dsimp only [c]
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul,
      Real.sq_sqrt hr_pos.le]
  rw [hc2]
  dsimp only [r]
  field_simp [hG2a_pos.ne', hGnum_pos.ne', hfac_pos.ne', hsub_pos.ne']

end InvGammaEigenfunctions

end Papers.arxiv_2412_20934
