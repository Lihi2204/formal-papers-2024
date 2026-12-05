module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto S. Costas-Santos, "On Polar Jacobi
   Polynomials", arXiv:2409.04502 (v1), https://arxiv.org/abs/2409.04502, DOI:
   https://doi.org/10.3390/math12172767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.04502/README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.NodalAsymptotics
public import PaperLib.Analysis.OrthogonalPolynomials.MonicJacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Core Definitions for Polar Jacobi Polynomials

Defines the discrete--continuous Jacobi--Sobolev inner product, the polar differential operator
`L_ξ`, the monic polar Jacobi polynomials `P_n(X; α, β; ξ)`, the primitive polynomials `Π_{n+1, ξ}`,
the Sobolev orthogonal sequence `Q_n`, the polar recurrence coefficients `a_n, b_n`, the level-set
curve `mathscr{Z}_n(ξ)`, and the asymptotic ellipse `mathscr{Z}(ξ)`, together with basic algebraic
API lemmas.

## Main declarations

* `Papers.«arxiv-2409.04502».sobolevJacobiInner`: discrete--continuous Jacobi--Sobolev inner
  product.
* `Papers.«arxiv-2409.04502».polarDiffOp`: differential operator `f ↦ f + (X - C ξ) * f'`.
* `Papers.«arxiv-2409.04502».polarJacobiPoly`: monic polar Jacobi polynomial `P_n(X; α, β; ξ)`.
* `Papers.«arxiv-2409.04502».polarPrimitivePoly`,
  `Papers.«arxiv-2409.04502».sobolevJacobiOrthogPoly`: primitive `Π_{n+1, ξ}` and Sobolev
  orthogonal polynomial `Q_n`.
* `Papers.«arxiv-2409.04502».polarJacobiRecA`, `Papers.«arxiv-2409.04502».polarJacobiRecB`:
  polar three-term recurrence coefficients.
* `Papers.«arxiv-2409.04502».polarJacobiLevelSet`,
  `Papers.«arxiv-2409.04502».polarJacobiAsymptoticEllipse`: zero-location level curve and
  asymptotic limit ellipse.

## Source correspondence

* `mathematics-3160533.tex` (`arXiv:2409.04502v1`):
  - `\label{eq:orthsob}`, `\label{eq:orthsobjac}`: `sobolevJacobiInner`.
  - `\label{eq:primitive}`, `\label{eq:operatorL}`, `\label{eq:relpoljac}`: `polarPrimitivePoly`,
    `sobolevJacobiOrthogPoly`, `polarDiffOp`, `polarJacobiPoly`.
  - `\label{thm:2}`, `\label{rem:1}`: `polarJacobiRecA`, `polarJacobiRecB`.
  - `\label{eq:34}`, `\label{thm:7}`: `polarJacobiLevelSet`, `polarJacobiAsymptoticEllipse`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2409_04502

section InnerProduct

/-- The discrete--continuous Jacobi--Sobolev bilinear pairing
`⟨f, g⟩_{M, ξ} = M * f(ξ) * g(ξ) + ∫_{-1}^1 f'(x) g'(x) (1 - x)^α (1 + x)^β dx`
on complex univariate polynomials (`M = 1` gives the paper's Sobolev inner product). -/
def sobolevJacobiInner (α β M ξ : ℂ) (f g : ℂ[X]) : ℂ :=
  M * f.eval ξ * g.eval ξ +
    ∫ x in (-1 : ℝ)..1,
      f.derivative.eval (x : ℂ) * g.derivative.eval (x : ℂ) * jacobiComplexWeight α β x

/-- Definitional unfolding of `sobolevJacobiInner`. -/
theorem sobolevJacobiInner_def (α β M ξ : ℂ) (f g : ℂ[X]) :
    sobolevJacobiInner α β M ξ f g =
      M * f.eval ξ * g.eval ξ +
        ∫ x in (-1 : ℝ)..1,
          f.derivative.eval (x : ℂ) * g.derivative.eval (x : ℂ) * jacobiComplexWeight α β x := by
  unfold sobolevJacobiInner; rfl

end InnerProduct

section PolarOperator

variable (K : Type*) [CommRing K]

/-- The polar differential operator `L_ξ(f) = f + (X - C ξ) * f'` on `K[X]`. -/
def polarDiffOp (ξ : K) : K[X] →ₗ[K] K[X] where
  toFun f := f + (X - C ξ) * f.derivative
  map_add' f g := by simp only [derivative_add]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, derivative_mul, derivative_C,
      zero_mul, zero_add]
    ring

variable {K}

/-- Pointwise evaluation formula for `polarDiffOp`. -/
@[simp]
theorem polarDiffOp_apply (ξ : K) (f : K[X]) :
    polarDiffOp K ξ f = f + (X - C ξ) * f.derivative := by
  unfold polarDiffOp; rfl

/-- Action of `polarDiffOp K ξ` on shifted monomials `(X - C ξ) ^ k`. -/
theorem polarDiffOp_X_sub_C_pow (ξ : K) (k : ℕ) :
    polarDiffOp K ξ ((X - C ξ) ^ k) = C ((k : K) + 1) * (X - C ξ) ^ k := by
  cases k with
  | zero => simp [polarDiffOp_apply]
  | succ m =>
    rw [polarDiffOp_apply, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one, pow_succ (X - C ξ) m]
    simp only [Nat.cast_succ, Nat.succ_sub_one, map_add, map_natCast, map_one]
    ring

/-- Over a characteristic-zero field `K`, `polarDiffOp K ξ` is injective on `K[X]`. -/
theorem polarDiffOp_injective {F : Type*} [Field F] [CharZero F] (ξ : F) :
    Function.Injective (polarDiffOp F ξ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  set d : ℕ := f.natDegree
  have hcoeff_der : f.derivative.coeff d = 0 := by
    by_cases hd0 : d = 0
    · rw [eq_C_of_natDegree_eq_zero hd0, derivative_C, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_derivative_le f).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hd0) zero_lt_one))
  have hX_der : (X * f.derivative).coeff d = (d : F) * f.coeff d := by
    cases d with
    | zero => simp
    | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have htop : (polarDiffOp F ξ f).coeff d = ((d : F) + 1) * f.coeff d := by
    rw [polarDiffOp_apply, sub_mul, coeff_add, coeff_sub, coeff_C_mul, hX_der, hcoeff_der]
    ring
  rw [hf, coeff_zero] at htop
  have hd1 : ((d : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  exact leadingCoeff_ne_zero.mpr hf0 ((mul_eq_zero.mp htop.symm).resolve_left hd1)

end PolarOperator

section PolarJacobiDefinition

variable (K : Type*) [Field K] [CharZero K]

/-- The degree-`n` monic polar Jacobi polynomial `P_n(X; α, β; ξ) ∈ K[X]` with parameters
`(α, β)` and pole `ξ`, characterized by `P_n + (X - C ξ) * P_n' = (n + 1) * \widehat{P}_n^{(α, β)}`.
-/
def polarJacobiPoly (α β ξ : K) (n : ℕ) : K[X] :=
  let Q := (monicJacobiPoly K α β n).comp (X + C ξ)
  ∑ k ∈ range (n + 1), C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k

variable {K}

/-- Definitional unfolding of `polarJacobiPoly`. -/
theorem polarJacobiPoly_def (α β ξ : K) (n : ℕ) :
    polarJacobiPoly K α β ξ n =
      let Q := (monicJacobiPoly K α β n).comp (X + C ξ)
      ∑ k ∈ range (n + 1), C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k := by
  unfold polarJacobiPoly; rfl

/-- Fundamental differential relation `P_n + (X - C ξ) P_n' = (n + 1) \widehat{P}_n^{(α, β)}`. -/
theorem polarDiffOp_polarJacobiPoly (α β ξ : K) (n : ℕ) :
    polarDiffOp K ξ (polarJacobiPoly K α β ξ n) =
      C ((n : K) + 1) * monicJacobiPoly K α β n := by
  rw [polarJacobiPoly_def]
  set Q := (monicJacobiPoly K α β n).comp (X + C ξ)
  have hQ_deg : Q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have hdeg_j : (jacobiPoly K α β n).natDegree ≤ n := by
      by_cases hj0 : jacobiPoly K α β n = 0
      · simp [hj0]
      · exact Nat.cast_le.mp
          ((degree_eq_natDegree hj0).symm.trans_le (degree_jacobiPoly_le K α β n))
    have hdeg_m : (monicJacobiPoly K α β n).natDegree ≤ n := by
      rw [monicJacobiPoly_def]
      exact (natDegree_C_mul_le _ _).trans hdeg_j
    have hdeg_X : (X + C ξ : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hdeg_X).trans (by omega)
  rw [map_sum]
  have hsum :
      ∑ k ∈ range (n + 1),
        polarDiffOp K ξ (C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k) =
      ∑ k ∈ range (n + 1), C (((n : K) + 1) * Q.coeff k) * (X - C ξ) ^ k := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hsmul : C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k =
        (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) • (X - C ξ) ^ k :=
      (Polynomial.smul_eq_C_mul _).symm
    rw [hsmul, map_smul, polarDiffOp_X_sub_C_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    congr 2
    field_simp [hk1]
  rw [hsum]
  have hQ_eq : Q = ∑ k ∈ range (n + 1), C (Q.coeff k) * X ^ k := by
    conv_lhs => rw [as_sum_range' Q (n + 1) (Nat.lt_succ_of_le hQ_deg)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [C_mul_X_pow_eq_monomial]
  have hcomp : monicJacobiPoly K α β n = Q.comp (X - C ξ) := by
    dsimp only [Q]
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hcomp]
  conv_rhs => rw [hQ_eq]
  rw [Polynomial.sum_comp, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_comp, C_comp, X_pow_comp, ← mul_assoc, ← map_mul]

/-- Uniqueness characterization: any polynomial `P` solving `L_ξ P = (n + 1) \widehat{P}_n^{(α, β)}`
equals `polarJacobiPoly K α β ξ n`. -/
theorem eq_polarJacobiPoly_of_polarDiffOp {α β ξ : K} {n : ℕ} {P : K[X]}
    (hP : polarDiffOp K ξ P = C ((n : K) + 1) * monicJacobiPoly K α β n) :
    P = polarJacobiPoly K α β ξ n :=
  polarDiffOp_injective ξ (hP.trans (polarDiffOp_polarJacobiPoly α β ξ n).symm)

/-- Degree-zero polar Jacobi polynomial equals `1`. -/
@[simp]
theorem polarJacobiPoly_zero (α β ξ : K) :
    polarJacobiPoly K α β ξ 0 = 1 := by
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  simp [monicJacobiPoly_zero, polarDiffOp_apply]

/-- Degree-one polar Jacobi polynomial `P_1(X; α, β; ξ) = X + ξ + 2(α - β) / (α + β + 2)` when
`α + β + 2 ≠ 0`. -/
theorem polarJacobiPoly_one (α β ξ : K) (h : α + β + 2 ≠ 0) :
    polarJacobiPoly K α β ξ 1 = X + C (ξ + 2 * (α - β) / (α + β + 2)) := by
  symm
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  rw [monicJacobiPoly_one α β h, polarDiffOp_apply, derivative_add, derivative_X, derivative_C,
    add_zero, mul_one, Nat.cast_one, one_add_one_eq_two, mul_div_assoc, C_add, C_mul, map_ofNat]
  ring

/-- Value of `polarJacobiPoly K α β ξ n` at the pole `ξ`:
`P_n(ξ; α, β; ξ) = (n + 1) \widehat{P}_n^{(α, β)}(ξ)`. -/
@[simp]
theorem eval_xi_polarJacobiPoly (α β ξ : K) (n : ℕ) :
    (polarJacobiPoly K α β ξ n).eval ξ =
      ((n : K) + 1) * (monicJacobiPoly K α β n).eval ξ := by
  have h := congrArg (eval ξ) (polarDiffOp_polarJacobiPoly α β ξ n)
  simpa [polarDiffOp_apply] using h

/-- Base-change functoriality of `polarJacobiPoly` along any ring homomorphism `K →+* L`. -/
theorem polarJacobiPoly_map {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (α β ξ : K) (n : ℕ) :
    (polarJacobiPoly K α β ξ n).map f = polarJacobiPoly L (f α) (f β) (f ξ) n := by
  refine eq_polarJacobiPoly_of_polarDiffOp ?_
  have h := congrArg (Polynomial.map f) (polarDiffOp_polarJacobiPoly α β ξ n)
  simpa [polarDiffOp_apply, Polynomial.derivative_map, monicJacobiPoly_map] using h

/-- The `n`-th coefficient of `polarJacobiPoly K α β ξ n` equals `1` under regularity. -/
theorem coeff_polarJacobiPoly_self (α β ξ : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (polarJacobiPoly K α β ξ n).coeff n = 1 := by
  rw [polarJacobiPoly_def]
  set Q := (monicJacobiPoly K α β n).comp (X + C ξ)
  have hQ_n : Q.coeff n = 1 := by
    have hmon : (X + C ξ : K[X]).Monic := by
      simpa [add_comm] using monic_X_add_C ξ
    have hdegX : (X + C ξ : K[X]).natDegree = 1 := by
      simp
    have hlead : Q.leadingCoeff = 1 := by
      dsimp only [Q]
      rw [leadingCoeff_comp (by rw [hdegX]; exact one_ne_zero),
        (monicJacobiPoly_monic α β n hreg).leadingCoeff, hmon.leadingCoeff, one_pow, mul_one]
    have hdegQ : Q.natDegree = n := by
      dsimp only [Q]
      rw [natDegree_comp, natDegree_monicJacobiPoly α β n hreg, hdegX, mul_one]
    change Q.coeff Q.natDegree = 1 at hlead
    rw [← hdegQ, hlead]
  have hsum :
      (∑ k ∈ range (n + 1), C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k).coeff n =
      ∑ k ∈ range (n + 1),
        (C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k).coeff n := by
    simpa only [lcoeff_apply] using map_sum (lcoeff K n)
      (fun (k : ℕ) ↦ C (((n : K) + 1) / ((k : K) + 1) * Q.coeff k) * (X - C ξ) ^ k)
      (range (n + 1))
  rw [hsum, sum_eq_single n]
  · have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hmon_pow : ((X - C ξ : K[X]) ^ n).coeff n = 1 := by
      have hm := ((monic_X_sub_C ξ).pow n).coeff_natDegree
      rwa [(monic_X_sub_C ξ).natDegree_pow, natDegree_X_sub_C, mul_one] at hm
    rw [coeff_C_mul, hmon_pow, hQ_n, div_self hn1, one_mul, mul_one]
  · intro k hk hne
    have hkn : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hne
    rw [coeff_C_mul]
    have h0 : ((X - C ξ : K[X]) ^ k).coeff n = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact hkn
    rw [h0, mul_zero]
  · intro hnot
    exact False.elim (hnot (mem_range.mpr (Nat.lt_succ_self n)))

/-- Exact degree of `polarJacobiPoly K α β ξ n` under regularity. -/
theorem natDegree_polarJacobiPoly (α β ξ : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (polarJacobiPoly K α β ξ n).natDegree = n := by
  refine le_antisymm ?_
    (le_natDegree_of_ne_zero (by rw [coeff_polarJacobiPoly_self α β ξ n hreg]; exact one_ne_zero))
  rw [polarJacobiPoly_def]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun k hk ↦ ?_⟩
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact hkn

/-- `polarJacobiPoly K α β ξ n` is monic under regularity. -/
theorem polarJacobiPoly_monic (α β ξ : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (polarJacobiPoly K α β ξ n).Monic := by
  rw [Monic, leadingCoeff, natDegree_polarJacobiPoly α β ξ n hreg]
  exact coeff_polarJacobiPoly_self α β ξ n hreg

/-- `polarJacobiPoly K α β ξ n` is nonzero under regularity. -/
theorem polarJacobiPoly_ne_zero (α β ξ : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    polarJacobiPoly K α β ξ n ≠ 0 :=
  (polarJacobiPoly_monic α β ξ n hreg).ne_zero

variable (K) in
/-- The primitive polynomial `Π_{n+1, ξ}(X) = (X - C ξ) * P_n(X; α, β; ξ)` vanishing at `ξ`
with derivative `(n + 1) \widehat{P}_n^{(α, β)}`. -/
def polarPrimitivePoly (α β ξ : K) (n : ℕ) : K[X] :=
  (X - C ξ) * polarJacobiPoly K α β ξ n

/-- Definitional unfolding of `polarPrimitivePoly`. -/
theorem polarPrimitivePoly_def (α β ξ : K) (n : ℕ) :
    polarPrimitivePoly K α β ξ n = (X - C ξ) * polarJacobiPoly K α β ξ n := by
  unfold polarPrimitivePoly; rfl

/-- `polarPrimitivePoly K α β ξ n` vanishes at `ξ`. -/
@[simp]
theorem eval_xi_polarPrimitivePoly (α β ξ : K) (n : ℕ) :
    (polarPrimitivePoly K α β ξ n).eval ξ = 0 := by
  simp [polarPrimitivePoly_def]

/-- Derivative of `polarPrimitivePoly K α β ξ n` equals `(n + 1) \widehat{P}_n^{(α, β)}`. -/
theorem derivative_polarPrimitivePoly (α β ξ : K) (n : ℕ) :
    (polarPrimitivePoly K α β ξ n).derivative =
      C ((n : K) + 1) * monicJacobiPoly K α β n := by
  rw [polarPrimitivePoly_def, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul]
  simpa [polarDiffOp_apply] using polarDiffOp_polarJacobiPoly α β ξ n

variable (K) in
/-- The monic Sobolev orthogonal polynomial sequence `Q_n` with `Q_0 = 1` and
`Q_{n+1} = (X - C ξ) * P_n(X; α, β; ξ)`. -/
def sobolevJacobiOrthogPoly (α β ξ : K) : ℕ → K[X]
  | 0 => 1
  | n + 1 => (X - C ξ) * polarJacobiPoly K α β ξ n

@[simp]
theorem sobolevJacobiOrthogPoly_zero (α β ξ : K) :
    sobolevJacobiOrthogPoly K α β ξ 0 = 1 := by
  unfold sobolevJacobiOrthogPoly; rfl

@[simp]
theorem sobolevJacobiOrthogPoly_succ (α β ξ : K) (n : ℕ) :
    sobolevJacobiOrthogPoly K α β ξ (n + 1) = (X - C ξ) * polarJacobiPoly K α β ξ n := by
  unfold sobolevJacobiOrthogPoly; rfl

/-- `sobolevJacobiOrthogPoly K α β ξ (n + 1)` coincides with `polarPrimitivePoly K α β ξ n`. -/
theorem sobolevJacobiOrthogPoly_succ_eq_polarPrimitivePoly (α β ξ : K) (n : ℕ) :
    sobolevJacobiOrthogPoly K α β ξ (n + 1) = polarPrimitivePoly K α β ξ n := by
  rw [sobolevJacobiOrthogPoly_succ, polarPrimitivePoly_def]

end PolarJacobiDefinition

section RecurrenceAndGeometry

/-- Three-term polar recurrence coefficient `a_n(α, β)`. -/
def polarJacobiRecA {K : Type*} [Field K] (α β : K) (n : ℕ) : K :=
  (α + β - 2) * (α - β) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2))

/-- Definitional unfolding of `polarJacobiRecA`. -/
theorem polarJacobiRecA_def {K : Type*} [Field K] (α β : K) (n : ℕ) :
    polarJacobiRecA α β n =
      (α + β - 2) * (α - β) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2)) := by
  unfold polarJacobiRecA; rfl

/-- Three-term polar recurrence coefficient `b_n(α, β)`. -/
def polarJacobiRecB {K : Type*} [Field K] (α β : K) (n : ℕ) : K :=
  -(4 * ((n : K) + 1) * (α + n) * (β + n) * (α + β + n - 1)) /
    ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1))

/-- Definitional unfolding of `polarJacobiRecB`. -/
theorem polarJacobiRecB_def {K : Type*} [Field K] (α β : K) (n : ℕ) :
    polarJacobiRecB α β n =
      -(4 * ((n : K) + 1) * (α + n) * (β + n) * (α + β + n - 1)) /
        ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1)) := by
  unfold polarJacobiRecB; rfl

/-- The level-set curve `\mathscr{Z}_n(ξ) = {z ∈ ℂ : \widehat{P}_{n+1}^{(α-1, β-1)}(z) =
\widehat{P}_{n+1}^{(α-1, β-1)}(ξ)} \ {ξ}`. -/
def polarJacobiLevelSet (α β ξ : ℂ) (n : ℕ) : Set ℂ :=
  {z : ℂ | (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z =
    (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ} \ {ξ}

/-- Definitional unfolding of `polarJacobiLevelSet`. -/
theorem polarJacobiLevelSet_def (α β ξ : ℂ) (n : ℕ) :
    polarJacobiLevelSet α β ξ n =
      {z : ℂ | (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z =
        (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ} \ {ξ} := by
  unfold polarJacobiLevelSet; rfl

/-- The asymptotic zero-accumulation ellipse `\mathscr{Z}(ξ) = {z ∈ ℂ : |φ(z)| = |φ(ξ)|}`
expressed via `Complex.joukowskyOuterRadius`. -/
def polarJacobiAsymptoticEllipse (ξ : ℂ) : Set ℂ :=
  {z : ℂ | Complex.joukowskyOuterRadius z = Complex.joukowskyOuterRadius ξ}

/-- Definitional unfolding of `polarJacobiAsymptoticEllipse`. -/
theorem polarJacobiAsymptoticEllipse_def (ξ : ℂ) :
    polarJacobiAsymptoticEllipse ξ =
      {z : ℂ | Complex.joukowskyOuterRadius z = Complex.joukowskyOuterRadius ξ} := by
  unfold polarJacobiAsymptoticEllipse; rfl

end RecurrenceAndGeometry

end Papers.arxiv_2409_04502

end
