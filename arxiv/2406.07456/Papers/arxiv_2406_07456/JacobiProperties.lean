module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Afzal Aghaei, "fKAN: Fractional
   Kolmogorov-Arnold Networks with trainable Jacobi basis functions", arXiv:2406.07456 (v1),
   https://arxiv.org/abs/2406.07456v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi Polynomials and Shifted Fractional Jacobi Functions (`arxiv-2406.07456`)

Formalizes the background properties of classical Jacobi polynomials
$\mathcal{J}_n^{(\alpha,\beta)}$ and shifted fractional Jacobi functions
$\mathcal{P}_n^{(\alpha,\beta)}$ from Section 1 (Figure 1) and Section 2.3 of Alireza Afzal
Aghaei, *fKAN: Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis functions*
(`arXiv:2406.07456v1`), proved on canonical `Mathlib` and `PaperLib` carriers under standard
Lean axioms.

## Main declarations

* **Hypergeometric representation and classical hierarchy**: `jacobi_eq_ordinaryHypergeometric`,
  `jacobi_eq_ordinaryHypergeometric_real`, `jacobi_zero_zero_eq_legendre`,
  `jacobi_neg_half_neg_half_eq_chebyshevT`, `jacobi_half_half_eq_chebyshevU`,
  `jacobi_neg_half_half_eq_chebyshevV`, `jacobi_half_neg_half_eq_chebyshevW`,
  `jacobi_diag_eq_gegenbauer`.
* **Sturm–Liouville eigenvalue equation**: `jacobi_sturmLiouville_poly`,
  `jacobi_sturmLiouville_selfAdjoint`.
* **Three-term recurrence**: `jacobiRecA`, `jacobiRecB`, `jacobiRecC`,
  `jacobi_three_term_recurrence`, `jacobi_three_term_recurrence_real`.
* **Orthogonality, symmetry, boundary asymptotics, derivatives, and zeros**:
  `jacobi_orthogonal_on_Icc`, `jacobi_weighted_norm_sq`, `jacobi_symmetry`,
  `jacobi_eval_neg_one_gamma`, `jacobi_eval_one_gamma`, `tendsto_jacobi_eval_one_div_rpow`,
  `iteratedDeriv_jacobi`, `iteratedDeriv_jacobi_of_gt`, `jacobi_card_distinct_roots_in_Ioo`.
* **Affine and fractional interval maps**: `affineIntervalMap`, `affineIntervalMapInv`,
  `fractionalIntervalMap`, `shiftedFractionalJacobi`, `affineIntervalMap_bijOn_Icc`,
  `affineIntervalMap_bijOn_Ioo`, `jacobi_affine_orthogonal_on_Icc`,
  `fractionalIntervalMap_unit_bijOn_Icc`, `fractionalIntervalMap_unit_bijOn_Ioo`,
  `shiftedFractionalJacobi_unit_orthogonal`, `exists_strictMono_roots_shiftedFractionalJacobi_unit`,
  `exists_finset_roots_shiftedFractionalJacobi_unit`.

## Source correspondence

* `main.tex`:
  - Figure 1 (`\label{fig:hypergeometric-hierarchy}`, lines 94–130) & Section 2.3 (line 234):
    `jacobi_eq_ordinaryHypergeometric` through `jacobi_diag_eq_gegenbauer`.
  - Section 2.3 Sturm–Liouville equation (lines 236–242): `jacobi_sturmLiouville_poly`,
    `jacobi_sturmLiouville_selfAdjoint`.
  - Section 2.3 three-term recurrence (lines 243–258): `jacobiRecA` through
    `jacobi_three_term_recurrence_real`.
  - Theorem (`\label{thm:domain}`, lines 260–267): `jacobi_orthogonal_on_Icc`,
    `jacobi_weighted_norm_sq`.
  - Theorem (lines 268–273): `jacobi_symmetry`.
  - Corollary (lines 275–283): `jacobi_eval_neg_one_gamma`, `jacobi_eval_one_gamma`,
    `tendsto_jacobi_eval_one_div_rpow`.
  - Theorem (lines 285–296): `iteratedDeriv_jacobi`, `iteratedDeriv_jacobi_of_gt`.
  - Theorem (`\label{thm:roots}`, lines 297–300): `jacobi_card_distinct_roots_in_Ioo`.
  - Theorem (lines 301–314): `affineIntervalMap` through
    `exists_finset_roots_shiftedFractionalJacobi_unit`.

## Formalization Notes

* Section 2.3 Corollary (line 280) writes $\mathcal{J}_n^{(\alpha,\beta)}(+1) \approx n^\alpha$ for
  $n \gg 1$, omitting the factor $1 / \Gamma(1 + \alpha)$; `tendsto_jacobi_eval_one_div_rpow`
  establishes the sharp limit
  $\mathcal{J}_n^{(\alpha,\beta)}(1) / n^\alpha \to 1 / \Gamma(1 + \alpha)$.
* Section 2.3 Derivative Theorem (line 288) prints $\Gamma(m + 1 + \alpha + \beta)$ in the
  denominator instead of $\Gamma(n + 1 + \alpha + \beta)$; `iteratedDeriv_jacobi` establishes the
  corrected formula with $\Gamma(n + 1 + \alpha + \beta)$ (for
  $n \neq 0 \lor \alpha + \beta + 1 \neq 0$).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2406_07456

section Helpers

private lemma factorial_mul_choose_eq_pochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + (n : K) - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_eq_prod {K : Type*} [CommRing K] (x : K) (n : ℕ) :
    (ascPochhammer K n).eval x = ∏ j ∈ range n, (x + (j : K)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      Finset.prod_range_succ]

private lemma choose_pos_add_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Ring.choose (x + (n : ℝ) - 1) n ≠ 0 := by
  intro h0
  have h1 := factorial_mul_choose_eq_pochhammer x n
  rw [h0, mul_zero, eq_comm, ascPochhammer_eval_eq_zero_iff] at h1
  rcases h1 with ⟨k, _, hk⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma iterate_deriv_poly_eval (P : ℝ[X]) (m : ℕ) (ζ : ℝ) :
    iteratedDeriv m (fun t ↦ P.eval t) ζ = (Polynomial.derivative^[m] P).eval ζ := by
  induction m generalizing ζ with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show iteratedDeriv k (fun t ↦ P.eval t) = _ from funext ih]
    exact ((Polynomial.derivative^[k] P).hasDerivAt ζ).deriv

private lemma iterate_derivative_jacobiPoly {K : Type*} [Field K] [CharZero K]
    (α β : K) {m n : ℕ} (hmn : m ≤ n) :
    Polynomial.derivative^[m] (jacobiPoly K α β n) =
      C ((ascPochhammer K m).eval ((n : K) + α + β + 1) / (2 : K) ^ m) *
        jacobiPoly K (α + (m : K)) (β + (m : K)) (n - m) := by
  induction m generalizing α β n with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, Polynomial.derivative_jacobiPoly_succ,
      Polynomial.iterate_derivative_C_mul, ih (α + 1) (β + 1) (Nat.succ_le_succ_iff.mp hmn),
      ← mul_assoc, ← map_mul]
    have hpoch : ((r : K) + α + β + 2) *
        (ascPochhammer K k).eval ((r : K) + (α + 1) + (β + 1) + 1) =
        (ascPochhammer K (k + 1)).eval (((r + 1 : ℕ) : K) + α + β + 1) := by
      rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, Finset.prod_range_succ']
      push_cast
      rw [show (r : K) + 1 + α + β + 1 + 0 = (r : K) + α + β + 2 by ring, mul_comm]
      congr 1
      exact Finset.prod_congr (M := K) rfl fun j _ ↦ by ring
    have hdiv : ((r : K) + α + β + 2) / 2 *
        ((ascPochhammer K k).eval ((r : K) + (α + 1) + (β + 1) + 1) / (2 : K) ^ k) =
        (ascPochhammer K (k + 1)).eval (((r + 1 : ℕ) : K) + α + β + 1) / (2 : K) ^ (k + 1) := by
      rw [pow_succ']; field_simp [two_ne_zero]; linear_combination hpoch
    rw [hdiv]; congr 2 <;> [skip; skip; omega] <;> (push_cast; ring)

end Helpers

/-! ### Hypergeometric Representation and Classical Hierarchy -/

section HypergeometricHierarchy

/-- Gauss hypergeometric `₂F₁` representation of the Jacobi polynomial
$\mathcal{J}_n^{(\alpha,\beta)}(\zeta)$. -/
theorem jacobi_eq_ordinaryHypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (α β : K) (n : ℕ)
    (hα : ∀ k < n, α + 1 + (k : K) ≠ 0) (ζ : K) :
    (jacobiPoly K α β n).eval ζ =
      ((ascPochhammer K n).eval (α + 1) / (n ! : K)) *
        ordinaryHypergeometric (-(n : K)) ((n : K) + α + β + 1) (α + 1) ((1 - ζ) / 2) := by
  rw [jacobiPoly_eval_eq_ordinaryHypergeometric α β n hα ζ]
  have hp := factorial_mul_choose_eq_pochhammer (α + 1) n
  rw [show α + 1 + (n : K) - 1 = α + (n : K) by ring] at hp
  rw [← hp, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Real Gauss hypergeometric `₂F₁` representation of $\mathcal{J}_n^{(\alpha,\beta)}(\zeta)$
for $\alpha > -1$. -/
theorem jacobi_eq_ordinaryHypergeometric_real {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (ζ : ℝ) :
    (jacobiPoly ℝ α β n).eval ζ =
      ((ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)) *
        ordinaryHypergeometric (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - ζ) / 2) :=
  jacobi_eq_ordinaryHypergeometric α β n
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) ζ

/-- Specialization to Legendre polynomials ($\alpha = \beta = 0$). -/
theorem jacobi_zero_zero_eq_legendre (n : ℕ) :
    jacobiPoly ℝ 0 0 n = Polynomial.legendre n := by
  have hode : (1 - X ^ 2) * (Polynomial.legendre n).derivative.derivative +
      (C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * X) * (Polynomial.legendre n).derivative +
      C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * Polynomial.legendre n = 0 := by
    have hL := Polynomial.legendre_ode n
    rw [Function.iterate_succ_apply', Function.iterate_one] at hL
    have h0 : (C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * X : ℝ[X]) = -C (2 : ℝ) * X := by
      simp only [sub_self, map_zero, zero_add, zero_sub, neg_mul]
    rw [h0, show (n : ℝ) + 0 + 0 + 1 = (n : ℝ) + 1 by ring]
    linear_combination hL
  have hmul := eq_C_mul_jacobiPoly_of_ode (0 : ℝ) 0 n (fun k _ ↦ by positivity)
    (Polynomial.natDegree_legendre n).le hode
  have hev := congrArg (Polynomial.eval (1 : ℝ)) hmul
  simp only [Polynomial.legendre_eval_one, eval_mul, eval_C, eval_one_jacobiPoly,
    zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hev
  rw [hmul, ← hev, map_one, one_mul]

/-- Specialization to Chebyshev polynomials of the first kind ($\alpha = \beta = -1/2$). -/
theorem jacobi_neg_half_neg_half_eq_chebyshevT (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    jacobiPoly K (-(1 / 2)) (-(1 / 2)) n =
      Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) * Polynomial.Chebyshev.T K n :=
  (Polynomial.Chebyshev.T_eq_C_mul_jacobiPoly K n).symm

/-- Specialization to Chebyshev polynomials of the second kind ($\alpha = \beta = 1/2$). -/
theorem jacobi_half_half_eq_chebyshevU (n : ℕ) :
    jacobiPoly ℝ (1 / 2) (1 / 2) n =
      Polynomial.C (Ring.choose ((n : ℝ) + 1 / 2) n / Ring.choose ((n : ℝ) + 1) n) *
        Polynomial.Chebyshev.U ℝ (n : ℤ) := by
  have hg := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1) n
  rw [Polynomial.gegenbauerPoly_one_eq_chebyshevU,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (n : ℝ) + 2 * 1 - 1 = (n : ℝ) + 1 by ring] at hg
  have hne : Ring.choose ((n : ℝ) + 1) n ≠ 0 := by
    rw [show (n : ℝ) + 1 = 2 + (n : ℝ) - 1 by ring]
    exact choose_pos_add_ne_zero (by norm_num : (0 : ℝ) < 2) n
  have hne' : Ring.choose ((n : ℝ) + 1 / 2) n ≠ 0 := by
    rw [show (n : ℝ) + 1 / 2 = 3 / 2 + (n : ℝ) - 1 by ring]
    exact choose_pos_add_ne_zero (by norm_num : (0 : ℝ) < 3 / 2) n
  rw [hg, ← mul_assoc, ← map_mul, show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring,
    div_mul_div_cancel₀ hne, div_self hne', map_one, one_mul]

/-- Specialization to Chebyshev polynomials of the third kind ($\alpha = -1/2$, $\beta = 1/2$). -/
theorem jacobi_neg_half_half_eq_chebyshevV (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    jacobiPoly K (-(1 / 2)) (1 / 2) n =
      Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) * Polynomial.Chebyshev.V K n :=
  (Polynomial.Chebyshev.C_choose_mul_V_eq_jacobiPoly K n).symm

/-- Specialization to Chebyshev polynomials of the fourth kind ($\alpha = 1/2$, $\beta = -1/2$). -/
theorem jacobi_half_neg_half_eq_chebyshevW (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    jacobiPoly K (1 / 2) (-(1 / 2)) n =
      Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) * Polynomial.Chebyshev.W K n :=
  (Polynomial.Chebyshev.C_choose_mul_W_eq_jacobiPoly K n).symm

/-- Specialization to Gegenbauer (ultraspherical) polynomials ($\alpha = \beta > -1/2$). -/
theorem jacobi_diag_eq_gegenbauer {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (n : ℕ) :
    jacobiPoly ℝ α α n =
      Polynomial.C (Ring.choose ((n : ℝ) + α) n / Ring.choose ((n : ℝ) + 2 * α) n) *
        Polynomial.gegenbauerPoly ℝ (α + 1 / 2) n := by
  have hg := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by linarith : 0 < α + 1 / 2) n
  rw [show α + 1 / 2 - 1 / 2 = α by ring,
    show (n : ℝ) + 2 * (α + 1 / 2) - 1 = (n : ℝ) + 2 * α by ring] at hg
  have hne1 : Ring.choose ((n : ℝ) + 2 * α) n ≠ 0 := by
    rw [show (n : ℝ) + 2 * α = (2 * α + 1) + (n : ℝ) - 1 by ring]
    exact choose_pos_add_ne_zero (by linarith : 0 < 2 * α + 1) n
  have hne2 : Ring.choose ((n : ℝ) + α) n ≠ 0 := by
    rw [show (n : ℝ) + α = (α + 1) + (n : ℝ) - 1 by ring]
    exact choose_pos_add_ne_zero (by linarith : 0 < α + 1) n
  rw [hg, ← mul_assoc, ← map_mul, show (n : ℝ) + (α + 1 / 2) - 1 / 2 = (n : ℝ) + α by ring,
    div_mul_div_cancel₀ hne1, div_self hne2, map_one, one_mul]

end HypergeometricHierarchy

/-! ### Sturm–Liouville Eigenvalue Equation -/

section SturmLiouville

/-- Polynomial form of the Jacobi Sturm–Liouville eigenvalue equation:
$(\zeta^2 - 1) P''(\zeta) + (\alpha - \beta + (\alpha + \beta + 2)\zeta) P'(\zeta)
= n(n + 1 + \alpha + \beta) P(\zeta)$. -/
theorem jacobi_sturmLiouville_poly (K : Type*) [Field K] [CharZero K]
    (α β : K) (n : ℕ) (ζ : K) :
    (ζ ^ 2 - 1) * (jacobiPoly K α β n).derivative.derivative.eval ζ +
      (α - β + (α + β + 2) * ζ) * (jacobiPoly K α β n).derivative.eval ζ =
      (n : K) * ((n : K) + 1 + α + β) * (jacobiPoly K α β n).eval ζ := by
  have hev := congrArg (Polynomial.eval ζ) (jacobiPoly_ode K α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hev
  linear_combination -hev

/-- Self-adjoint Sturm–Liouville operator form on $(-1, 1)$:
$-(1 - \zeta)^{-\alpha} (1 + \zeta)^{-\beta} \frac{\mathrm{d}}{\mathrm{d}\zeta}\bigl(
(1 - \zeta)^{\alpha + 1} (1 + \zeta)^{\beta + 1} \frac{\mathrm{d}}{\mathrm{d}\zeta}
\mathcal{J}_n^{(\alpha,\beta)}(\zeta)\bigr) =
n(n + 1 + \alpha + \beta)\mathcal{J}_n^{(\alpha,\beta)}(\zeta)$. -/
theorem jacobi_sturmLiouville_selfAdjoint (α β : ℝ) (n : ℕ)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (-1 : ℝ) 1) :
    -(1 - ζ) ^ (-α) * (1 + ζ) ^ (-β) *
      deriv (fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) *
        deriv (fun s ↦ (jacobiPoly ℝ α β n).eval s) t) ζ =
      (n : ℝ) * ((n : ℝ) + 1 + α + β) * (jacobiPoly ℝ α β n).eval ζ := by
  set P := jacobiPoly ℝ α β n
  have hinner : (fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) *
      deriv (fun s ↦ P.eval s) t) =
      fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * P.derivative.eval t :=
    _root_.funext fun t ↦ by rw [(P.hasDerivAt t).deriv]
  rw [hinner]
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ.2
  have hζ1 : 0 < 1 + ζ := by linarith [hζ.1]
  have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ (α + 1)) (-(α + 1) * (1 - ζ) ^ α) ζ :=
    ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1ζ.ne')).comp ζ
      ((hasDerivAt_id ζ).const_sub 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + ζ) ^ β) ζ :=
    ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hζ1.ne')).comp ζ
      ((hasDerivAt_id ζ).const_add 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hd_prod : HasDerivAt
      (fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * P.derivative.eval t)
      ((-(α + 1) * (1 - ζ) ^ α * (1 + ζ) ^ (β + 1) +
        (1 - ζ) ^ (α + 1) * ((β + 1) * (1 + ζ) ^ β)) * P.derivative.eval ζ +
        (1 - ζ) ^ (α + 1) * (1 + ζ) ^ (β + 1) * P.derivative.derivative.eval ζ) ζ :=
    ((hd1.mul hd2).mul (P.derivative.hasDerivAt ζ)).congr_deriv (by dsimp only [Pi.mul_apply])
  rw [hd_prod.deriv, show (1 - ζ) ^ (α + 1) = (1 - ζ) * (1 - ζ) ^ α by
      rw [Real.rpow_add h1ζ, Real.rpow_one, mul_comm],
    show (1 + ζ) ^ (β + 1) = (1 + ζ) * (1 + ζ) ^ β by
      rw [Real.rpow_add hζ1, Real.rpow_one, mul_comm]]
  have hc1 : (1 - ζ) ^ (-α) * (1 - ζ) ^ α = 1 := by
    rw [← Real.rpow_add h1ζ, neg_add_cancel, Real.rpow_zero]
  have hc2 : (1 + ζ) ^ (-β) * (1 + ζ) ^ β = 1 := by
    rw [← Real.rpow_add hζ1, neg_add_cancel, Real.rpow_zero]
  calc -(1 - ζ) ^ (-α) * (1 + ζ) ^ (-β) *
        ((-(α + 1) * (1 - ζ) ^ α * ((1 + ζ) * (1 + ζ) ^ β) +
          (1 - ζ) * (1 - ζ) ^ α * ((β + 1) * (1 + ζ) ^ β)) * P.derivative.eval ζ +
          (1 - ζ) * (1 - ζ) ^ α * ((1 + ζ) * (1 + ζ) ^ β) * P.derivative.derivative.eval ζ)
      = ((1 - ζ) ^ (-α) * (1 - ζ) ^ α) * ((1 + ζ) ^ (-β) * (1 + ζ) ^ β) *
          ((ζ ^ 2 - 1) * P.derivative.derivative.eval ζ +
            (α - β + (α + β + 2) * ζ) * P.derivative.eval ζ) := by ring
    _ = (n : ℝ) * ((n : ℝ) + 1 + α + β) * P.eval ζ := by
      rw [hc1, hc2, one_mul, one_mul]; exact jacobi_sturmLiouville_poly ℝ α β n ζ

end SturmLiouville

/-! ### Three-Term Recurrence Relation -/

section ThreeTermRecurrence

/-- Leading linear recurrence coefficient $A_n$ for Jacobi polynomials. -/
@[expose]
def jacobiRecA {K : Type*} [Field K] (α β : K) (n : ℕ) : K :=
  ((2 * (n : K) + α + β + 1) * (2 * (n : K) + α + β + 2)) /
    (2 * ((n : K) + 1) * ((n : K) + α + β + 1))

/-- Definitional expansion of `jacobiRecA`. -/
theorem jacobiRecA_def {K : Type*} [Field K] (α β : K) (n : ℕ) :
    jacobiRecA α β n =
      ((2 * (n : K) + α + β + 1) * (2 * (n : K) + α + β + 2)) /
        (2 * ((n : K) + 1) * ((n : K) + α + β + 1)) :=
  rfl

/-- Constant-shift recurrence coefficient $B_n$ for Jacobi polynomials. -/
@[expose]
def jacobiRecB {K : Type*} [Field K] (α β : K) (n : ℕ) : K :=
  ((α ^ 2 - β ^ 2) * (2 * (n : K) + α + β + 1)) /
    (2 * ((n : K) + 1) * ((n : K) + α + β + 1) * (2 * (n : K) + α + β))

/-- Definitional expansion of `jacobiRecB`. -/
theorem jacobiRecB_def {K : Type*} [Field K] (α β : K) (n : ℕ) :
    jacobiRecB α β n =
      ((α ^ 2 - β ^ 2) * (2 * (n : K) + α + β + 1)) /
        (2 * ((n : K) + 1) * ((n : K) + α + β + 1) * (2 * (n : K) + α + β)) :=
  rfl

/-- Previous-degree recurrence coefficient $C_n$ for Jacobi polynomials. -/
@[expose]
def jacobiRecC {K : Type*} [Field K] (α β : K) (n : ℕ) : K :=
  (((n : K) + α) * ((n : K) + β) * (2 * (n : K) + α + β + 2)) /
    (((n : K) + 1) * ((n : K) + α + β + 1) * (2 * (n : K) + α + β))

/-- Definitional expansion of `jacobiRecC`. -/
theorem jacobiRecC_def {K : Type*} [Field K] (α β : K) (n : ℕ) :
    jacobiRecC α β n =
      (((n : K) + α) * ((n : K) + β) * (2 * (n : K) + α + β + 2)) /
        (((n : K) + 1) * ((n : K) + α + β + 1) * (2 * (n : K) + α + β)) :=
  rfl

/-- Three-term recurrence relation
$\mathcal{J}_{n+1}^{(\alpha,\beta)}(\zeta) = (A_n \zeta + B_n)\mathcal{J}_n^{(\alpha,\beta)}(\zeta)
- C_n \mathcal{J}_{n-1}^{(\alpha,\beta)}(\zeta)$ for $n \ge 1$. -/
theorem jacobi_three_term_recurrence {K : Type*} [Field K] [CharZero K]
    (α β : K) {n : ℕ} (hn : 1 ≤ n)
    (hd1 : (n : K) + α + β + 1 ≠ 0)
    (hd2 : 2 * (n : K) + α + β ≠ 0) (ζ : K) :
    (jacobiPoly K α β (n + 1)).eval ζ =
      (jacobiRecA α β n * ζ + jacobiRecB α β n) * (jacobiPoly K α β n).eval ζ -
        jacobiRecC α β n * (jacobiPoly K α β (n - 1)).eval ζ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hcl := congrArg (Polynomial.eval ζ) (jacobiPoly_three_term_cleared K α β m)
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X] at hcl
  set a : K := ((m + 1 : ℕ) : K)
  have ha1 : a + 1 ≠ 0 := by
    have : a + 1 = ((m + 2 : ℕ) : K) := by dsimp only [a]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hd1' : a + α + β + 1 ≠ 0 := hd1
  have hd2' : 2 * a + α + β ≠ 0 := hd2
  rw [jacobiRecA_def, jacobiRecB_def, jacobiRecC_def]
  change (jacobiPoly K α β (m + 2)).eval ζ =
    (((2 * a + α + β + 1) * (2 * a + α + β + 2)) / (2 * (a + 1) * (a + α + β + 1)) * ζ +
      ((α ^ 2 - β ^ 2) * (2 * a + α + β + 1)) /
        (2 * (a + 1) * (a + α + β + 1) * (2 * a + α + β))) *
      (jacobiPoly K α β (m + 1)).eval ζ -
    (((a + α) * (a + β) * (2 * a + α + β + 2)) /
      ((a + 1) * (a + α + β + 1) * (2 * a + α + β))) * (jacobiPoly K α β m).eval ζ
  field_simp [ha1, hd1', hd2']
  have ha_eq : a = (m : K) + 1 := by dsimp only [a]; push_cast; ring
  rw [ha_eq]
  linear_combination hcl

/-- Real three-term recurrence relation for $\alpha, \beta > -1$ and $n \ge 1$. -/
theorem jacobi_three_term_recurrence_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    (jacobiPoly ℝ α β (n + 1)).eval ζ =
      (jacobiRecA α β n * ζ + jacobiRecB α β n) * (jacobiPoly ℝ α β n).eval ζ -
        jacobiRecC α β n * (jacobiPoly ℝ α β (n - 1)).eval ζ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact jacobi_three_term_recurrence α β hn (by linarith) (by linarith) ζ

end ThreeTermRecurrence

/-! ### Orthogonality, Symmetry, Boundary Asymptotics, Derivatives, and Zeros -/

section CoreProperties

/-- Orthogonality of Jacobi polynomials on $[-1, 1]$ for $\alpha, \beta > -1$ and $m \neq n$. -/
theorem jacobi_orthogonal_on_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ ζ in (-1 : ℝ)..1,
      (jacobiPoly ℝ α β m).eval ζ * (jacobiPoly ℝ α β n).eval ζ *
        (1 - ζ) ^ α * (1 + ζ) ^ β = 0 := by
  rw [intervalIntegral.integral_congr (g := fun ζ ↦ (1 - ζ) ^ α * (1 + ζ) ^ β *
      (jacobiPoly ℝ α β m).eval ζ * (jacobiPoly ℝ α β n).eval ζ) fun ζ _ ↦ by ring]
  exact integral_jacobiPoly_mul_eq_zero hα hβ hmn

/-- Weighted $L^2$ squared norm of $\mathcal{J}_n^{(\alpha,\beta)}$ on $[-1, 1]$ for
$\alpha, \beta > -1$ and $n \neq 0 \lor \alpha + \beta + 1 \neq 0$. -/
theorem jacobi_weighted_norm_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ ζ in (-1 : ℝ)..1,
      (jacobiPoly ℝ α β n).eval ζ * (jacobiPoly ℝ α β n).eval ζ *
        (1 - ζ) ^ α * (1 + ζ) ^ β =
      2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          (Real.Gamma ((n : ℝ) + α + β + 1) * (n ! : ℝ))) := by
  rw [intervalIntegral.integral_congr (g := fun ζ ↦ (1 - ζ) ^ α * (1 + ζ) ^ β *
      ((jacobiPoly ℝ α β n).eval ζ) ^ 2) fun ζ _ ↦ by ring]
  exact integral_jacobiPoly_sq hα hβ n hn

/-- Reflection symmetry $\mathcal{J}_n^{(\alpha,\beta)}(-\zeta) =
(-1)^n \mathcal{J}_n^{(\beta,\alpha)}(\zeta)$. -/
theorem jacobi_symmetry {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ) (ζ : K) :
    (jacobiPoly K α β n).eval (-ζ) = (-1 : K) ^ n * (jacobiPoly K β α n).eval ζ :=
  jacobiPoly_eval_neg K α β n ζ

/-- Left boundary value $\mathcal{J}_n^{(\alpha,\beta)}(-1) =
\frac{(-1)^n}{n!} \frac{\Gamma(n + 1 + \beta)}{\Gamma(1 + \beta)}$ for $\beta > -1$. -/
theorem jacobi_eval_neg_one_gamma (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).eval (-1) =
      (-1 : ℝ) ^ n / (n ! : ℝ) * (Real.Gamma ((n : ℝ) + 1 + β) / Real.Gamma (1 + β)) := by
  rw [eval_neg_one_jacobiPoly]
  have hs : ∀ k : ℕ, 1 + β ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := Real.Gamma_add_nat_div_Gamma_eq (1 + β) hs (n := n)
  rw [← factorial_mul_choose_eq_pochhammer (1 + β) n,
    show 1 + β + (n : ℝ) - 1 = β + (n : ℝ) by ring,
    show 1 + β + (n : ℝ) = (n : ℝ) + 1 + β by ring] at hΓ
  rw [hΓ]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Right boundary value $\mathcal{J}_n^{(\alpha,\beta)}(1) =
\frac{1}{n!} \frac{\Gamma(n + 1 + \alpha)}{\Gamma(1 + \alpha)}$ for $\alpha > -1$. -/
theorem jacobi_eval_one_gamma {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (jacobiPoly ℝ α β n).eval 1 =
      (1 / (n ! : ℝ)) * (Real.Gamma ((n : ℝ) + 1 + α) / Real.Gamma (1 + α)) := by
  have hs := jacobi_symmetry β α n 1
  rw [jacobi_eval_neg_one_gamma β hα n] at hs
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
  linear_combination -hs

/-- Large-degree endpoint asymptotic
$\mathcal{J}_n^{(\alpha,\beta)}(1) / n^\alpha \to 1 / \Gamma(1 + \alpha)$ as $n \to \infty$
for $\alpha > -1$. -/
theorem tendsto_jacobi_eval_one_div_rpow {α : ℝ} (hα : -1 < α) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (jacobiPoly ℝ α β n).eval 1 / (n : ℝ) ^ α)
      atTop (nhds (1 / Real.Gamma (1 + α))) := by
  have hlim_rat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + α + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (α + 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := α + 1)).div_atTop tendsto_natCast_atTop_atTop)
    rw [← inv_one]
    refine (hinv.inv₀ one_ne_zero).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hden : 1 + (n : ℝ) + α ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith
    field_simp [hn, hden]; ring
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + α + 1)) / Real.GammaSeq (α + 1) n)
      atTop (nhds (1 / Real.Gamma (1 + α))) := by
    rw [show 1 + α = α + 1 by ring]
    exact hlim_rat.div (Real.GammaSeq_tendsto_Gamma (α + 1))
      (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden : (n : ℝ) + α + 1 ≠ 0 := by linarith
  have hpoch := factorial_mul_choose_eq_pochhammer (α + 1) n
  rw [show α + 1 + (n : ℝ) - 1 = α + (n : ℝ) by ring, ascPochhammer_eval_eq_prod] at hpoch
  have hprod_ne : (∏ i ∈ range n, (α + 1 + (i : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [eval_one_jacobiPoly, Real.GammaSeq, Finset.prod_range_succ, Real.rpow_add hn_pos,
    Real.rpow_one, show Ring.choose (α + (n : ℝ)) n =
      (∏ j ∈ range n, (α + 1 + (j : ℝ))) / (n ! : ℝ) by
        field_simp [hfac]; linear_combination hpoch]
  field_simp [hfac, hden, hprod_ne, (Real.rpow_pos_of_pos hn_pos α).ne']
  ring

/-- Higher-order derivative identity for $m \le n$ and $\alpha, \beta > -1$ (assuming
$n \neq 0 \lor \alpha + \beta + 1 \neq 0$ so $\Gamma(n + 1 + \alpha + \beta) \neq 0$):
$\frac{\mathrm{d}^m}{\mathrm{d}\zeta^m}\mathcal{J}_n^{(\alpha,\beta)}(\zeta) =
\frac{\Gamma(n + m + 1 + \alpha + \beta)}{2^m \Gamma(n + 1 + \alpha + \beta)}
\mathcal{J}_{n-m}^{(\alpha+m,\beta+m)}(\zeta)$. -/
theorem iteratedDeriv_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) (ζ : ℝ) :
    iteratedDeriv m (fun t ↦ (jacobiPoly ℝ α β n).eval t) ζ =
      (Real.Gamma ((n : ℝ) + m + 1 + α + β) /
        (2 ^ m * Real.Gamma ((n : ℝ) + 1 + α + β))) *
        (jacobiPoly ℝ (α + m) (β + m) (n - m)).eval ζ := by
  rw [iterate_deriv_poly_eval, iterate_derivative_jacobiPoly α β hmn, eval_mul, eval_C]
  have hs : ∀ k : ℕ, (n : ℝ) + 1 + α + β ≠ -(k : ℝ) := by
    intro k hk
    rcases eq_or_ne n 0 with rfl | hn0
    · cases k with
      | zero => exact (hn.resolve_left (by simp)) (by linear_combination hk)
      | succ k' => push_cast at hk; linarith [Nat.cast_nonneg (α := ℝ) k']
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := Real.Gamma_add_nat_div_Gamma_eq ((n : ℝ) + 1 + α + β) hs (n := m)
  rw [show (n : ℝ) + 1 + α + β + (m : ℝ) = (n : ℝ) + (m : ℝ) + 1 + α + β by ring,
    show (n : ℝ) + 1 + α + β = (n : ℝ) + α + β + 1 by ring] at hΓ
  rw [← hΓ, div_div, mul_comm (Real.Gamma _),
    show (n : ℝ) + α + β + 1 = (n : ℝ) + 1 + α + β by ring]

/-- Higher-order derivatives of $\mathcal{J}_n^{(\alpha,\beta)}$ vanish when $n < m$. -/
theorem iteratedDeriv_jacobi_of_gt (α β : ℝ) {m n : ℕ} (hnm : n < m) (ζ : ℝ) :
    iteratedDeriv m (fun t ↦ (jacobiPoly ℝ α β n).eval t) ζ = 0 := by
  rw [iterate_deriv_poly_eval,
    Polynomial.iterate_derivative_eq_zero ((natDegree_jacobiPoly_le ℝ α β n).trans_lt hnm),
    eval_zero]

/-- For $\alpha, \beta > -1$, $\mathcal{J}_n^{(\alpha,\beta)}$ has $n$ distinct real roots,
all lying in $(-1, 1)$. -/
theorem jacobi_card_distinct_roots_in_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).roots.toFinset.card = n ∧
      ∀ r ∈ (jacobiPoly ℝ α β n).roots, r ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨card_roots_toFinset_jacobiPoly hα hβ n, fun _ hr ↦ mem_Ioo_of_mem_roots_jacobiPoly hα hβ hr⟩

end CoreProperties

/-! ### Affine and Fractional Interval Maps and Shifted Fractional Jacobi Functions -/

section ShiftedFractional

/-- Linear interval bijection $\varphi_{(d_0, d_1)}(\zeta) = \frac{2\zeta - d_0 - d_1}{d_1 - d_0}$
mapping $[d_0, d_1]$ onto $[-1, 1]$. -/
@[expose]
def affineIntervalMap (d₀ d₁ ζ : ℝ) : ℝ :=
  (2 * ζ - d₀ - d₁) / (d₁ - d₀)

/-- Definitional expansion of `affineIntervalMap`. -/
theorem affineIntervalMap_def (d₀ d₁ ζ : ℝ) :
    affineIntervalMap d₀ d₁ ζ = (2 * ζ - d₀ - d₁) / (d₁ - d₀) :=
  rfl

/-- Inverse linear interval map $\varphi_{(d_0, d_1)}^{-1}(x) = \frac{(d_1 - d_0)x + d_0 + d_1}{2}$
mapping $[-1, 1]$ onto $[d_0, d_1]$. -/
@[expose]
def affineIntervalMapInv (d₀ d₁ x : ℝ) : ℝ :=
  ((d₁ - d₀) * x + d₀ + d₁) / 2

/-- Definitional expansion of `affineIntervalMapInv`. -/
theorem affineIntervalMapInv_def (d₀ d₁ x : ℝ) :
    affineIntervalMapInv d₀ d₁ x = ((d₁ - d₀) * x + d₀ + d₁) / 2 :=
  rfl

/-- Fractional interval map
$\varphi_{(d_0, d_1, \gamma)}(\zeta) = \frac{2\zeta^\gamma - d_0 - d_1}{d_1 - d_0}$. -/
@[expose]
def fractionalIntervalMap (d₀ d₁ γ ζ : ℝ) : ℝ :=
  (2 * ζ ^ γ - d₀ - d₁) / (d₁ - d₀)

/-- Definitional expansion of `fractionalIntervalMap`. -/
theorem fractionalIntervalMap_def (d₀ d₁ γ ζ : ℝ) :
    fractionalIntervalMap d₀ d₁ γ ζ = (2 * ζ ^ γ - d₀ - d₁) / (d₁ - d₀) :=
  rfl

/-- Shifted fractional Jacobi function
$\mathcal{P}_n^{(\alpha,\beta)}(\zeta) =
\mathcal{J}_n^{(\alpha,\beta)}(\varphi_{(d_0, d_1, \gamma)}(\zeta))$. -/
@[expose]
def shiftedFractionalJacobi (α β d₀ d₁ γ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  (jacobiPoly ℝ α β n).eval (fractionalIntervalMap d₀ d₁ γ ζ)

/-- Definitional expansion of `shiftedFractionalJacobi`. -/
theorem shiftedFractionalJacobi_def (α β d₀ d₁ γ : ℝ) (n : ℕ) (ζ : ℝ) :
    shiftedFractionalJacobi α β d₀ d₁ γ n ζ =
      (jacobiPoly ℝ α β n).eval (fractionalIntervalMap d₀ d₁ γ ζ) :=
  rfl

@[simp]
theorem fractionalIntervalMap_one (d₀ d₁ ζ : ℝ) :
    fractionalIntervalMap d₀ d₁ 1 ζ = affineIntervalMap d₀ d₁ ζ := by
  simp [fractionalIntervalMap_def, affineIntervalMap_def]

@[simp]
theorem shiftedFractionalJacobi_zero (α β d₀ d₁ γ ζ : ℝ) :
    shiftedFractionalJacobi α β d₀ d₁ γ 0 ζ = 1 := by
  simp [shiftedFractionalJacobi_def]

@[simp]
theorem shiftedFractionalJacobi_gamma_one (α β d₀ d₁ : ℝ) (n : ℕ) (ζ : ℝ) :
    shiftedFractionalJacobi α β d₀ d₁ 1 n ζ =
      (jacobiPoly ℝ α β n).eval (affineIntervalMap d₀ d₁ ζ) := by
  simp [shiftedFractionalJacobi_def]

theorem affineIntervalMap_left {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) :
    affineIntervalMap d₀ d₁ d₀ = -1 := by
  rw [affineIntervalMap_def]; field_simp [sub_ne_zero.mpr hd.symm]; ring

theorem affineIntervalMap_right {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) :
    affineIntervalMap d₀ d₁ d₁ = 1 := by
  rw [affineIntervalMap_def]; field_simp [sub_ne_zero.mpr hd.symm]; ring

theorem fractionalIntervalMap_unit_zero {γ : ℝ} (hγ : 0 < γ) :
    fractionalIntervalMap 0 1 γ 0 = -1 := by
  simp [fractionalIntervalMap_def, Real.zero_rpow hγ.ne']

theorem fractionalIntervalMap_unit_one (γ : ℝ) :
    fractionalIntervalMap 0 1 γ 1 = 1 := by
  rw [fractionalIntervalMap_def]; norm_num

theorem affineIntervalMap_leftInv {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) (ζ : ℝ) :
    affineIntervalMapInv d₀ d₁ (affineIntervalMap d₀ d₁ ζ) = ζ := by
  rw [affineIntervalMapInv_def, affineIntervalMap_def]; field_simp [sub_ne_zero.mpr hd.symm]; ring

theorem affineIntervalMap_rightInv {d₀ d₁ : ℝ} (hd : d₀ ≠ d₁) (x : ℝ) :
    affineIntervalMap d₀ d₁ (affineIntervalMapInv d₀ d₁ x) = x := by
  rw [affineIntervalMap_def, affineIntervalMapInv_def]; field_simp [sub_ne_zero.mpr hd.symm]; ring

/-- For $d_0 < d_1$, $\varphi_{(d_0, d_1)}$ is a bijection from $[d_0, d_1]$ onto $[-1, 1]$. -/
theorem affineIntervalMap_bijOn_Icc {d₀ d₁ : ℝ} (hd : d₀ < d₁) :
    Set.BijOn (affineIntervalMap d₀ d₁) (Set.Icc d₀ d₁) (Set.Icc (-1) 1) := by
  have hpos : 0 < d₁ - d₀ := sub_pos.mpr hd
  refine Set.InvOn.bijOn ⟨fun ζ _ ↦ affineIntervalMap_leftInv hd.ne ζ,
    fun x _ ↦ affineIntervalMap_rightInv hd.ne x⟩ ?_ ?_
  · intro ζ hζ; rw [affineIntervalMap_def]
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hζ.1]), (div_le_iff₀ hpos).mpr (by linarith [hζ.2])⟩
  · intro x hx; rw [affineIntervalMapInv_def]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- For $d_0 < d_1$, $\varphi_{(d_0, d_1)}$ is a bijection from $(d_0, d_1)$ onto $(-1, 1)$. -/
theorem affineIntervalMap_bijOn_Ioo {d₀ d₁ : ℝ} (hd : d₀ < d₁) :
    Set.BijOn (affineIntervalMap d₀ d₁) (Set.Ioo d₀ d₁) (Set.Ioo (-1) 1) := by
  have hpos : 0 < d₁ - d₀ := sub_pos.mpr hd
  refine Set.InvOn.bijOn ⟨fun ζ _ ↦ affineIntervalMap_leftInv hd.ne ζ,
    fun x _ ↦ affineIntervalMap_rightInv hd.ne x⟩ ?_ ?_
  · intro ζ hζ; rw [affineIntervalMap_def]
    exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [hζ.1]), (div_lt_iff₀ hpos).mpr (by linarith [hζ.2])⟩
  · intro x hx; rw [affineIntervalMapInv_def]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Transported orthogonality of shifted Jacobi polynomials on $[d_0, d_1]$ ($d_0 < d_1$) with
weight $(d_1 - \zeta)^\alpha (\zeta - d_0)^\beta$ for $\alpha, \beta > -1$ and $m \neq n$. -/
theorem jacobi_affine_orthogonal_on_Icc {α β d₀ d₁ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hd : d₀ < d₁) {m n : ℕ} (hmn : m ≠ n) :
    ∫ ζ in d₀..d₁,
      (jacobiPoly ℝ α β m).eval (affineIntervalMap d₀ d₁ ζ) *
        (jacobiPoly ℝ α β n).eval (affineIntervalMap d₀ d₁ ζ) *
        (d₁ - ζ) ^ α * (ζ - d₀) ^ β = 0 := by
  have hlen : 0 < d₁ - d₀ := sub_pos.mpr hd
  set c : ℝ := 2 / (d₁ - d₀)
  set d : ℝ := -(d₀ + d₁) / (d₁ - d₀)
  set g : ℝ → ℝ := fun x ↦
    (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x *
      (d₁ - affineIntervalMapInv d₀ d₁ x) ^ α * (affineIntervalMapInv d₀ d₁ x - d₀) ^ β
  have hrewrite : (∫ ζ in d₀..d₁,
      (jacobiPoly ℝ α β m).eval (affineIntervalMap d₀ d₁ ζ) *
        (jacobiPoly ℝ α β n).eval (affineIntervalMap d₀ d₁ ζ) *
        (d₁ - ζ) ^ α * (ζ - d₀) ^ β) = ∫ ζ in d₀..d₁, g (c * ζ + d) :=
    intervalIntegral.integral_congr fun ζ _ ↦ by
      dsimp only [g, c, d]
      rw [show 2 / (d₁ - d₀) * ζ + -(d₀ + d₁) / (d₁ - d₀) = affineIntervalMap d₀ d₁ ζ by
        rw [affineIntervalMap_def]; ring, affineIntervalMap_leftInv hd.ne]
  rw [hrewrite,
    intervalIntegral.integral_comp_mul_add (f := g) (div_ne_zero two_ne_zero hlen.ne') d,
    show c * d₀ + d = -1 by dsimp only [c, d]; field_simp [hlen.ne']; ring,
    show c * d₁ + d = 1 by dsimp only [c, d]; field_simp [hlen.ne']; ring, smul_eq_mul]
  have hint_eq : (∫ x in (-1 : ℝ)..1, g x) =
      (((d₁ - d₀) / 2) ^ (α + β)) *
        ∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x *
          (1 - x) ^ α * (1 + x) ^ β := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hhalf : 0 < (d₁ - d₀) / 2 := by linarith
    dsimp only [g]
    rw [show d₁ - affineIntervalMapInv d₀ d₁ x = ((d₁ - d₀) / 2) * (1 - x) by
        rw [affineIntervalMapInv_def]; ring,
      show affineIntervalMapInv d₀ d₁ x - d₀ = ((d₁ - d₀) / 2) * (1 + x) by
        rw [affineIntervalMapInv_def]; ring,
      Real.mul_rpow hhalf.le (sub_nonneg.mpr hx.2),
      Real.mul_rpow hhalf.le (by linarith [hx.1]), Real.rpow_add hhalf]
    ring
  rw [hint_eq, jacobi_orthogonal_on_Icc hα hβ hmn, mul_zero, mul_zero]

private lemma fractionalIntervalMap_unit_leftInv {γ : ℝ} (hγ : 0 < γ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ((fractionalIntervalMap 0 1 γ ζ + 1) / 2) ^ (1 / γ) = ζ := by
  rw [fractionalIntervalMap_def, show ((2 * ζ ^ γ - 0 - 1) / (1 - 0) + 1) / 2 = ζ ^ γ by ring,
    one_div]
  exact Real.rpow_rpow_inv hζ hγ.ne'

private lemma fractionalIntervalMap_unit_rightInv {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : -1 ≤ x) :
    fractionalIntervalMap 0 1 γ (((x + 1) / 2) ^ (1 / γ)) = x := by
  rw [fractionalIntervalMap_def, show (2 * (((x + 1) / 2) ^ (1 / γ)) ^ γ - 0 - 1) / (1 - 0) =
    2 * (((x + 1) / 2) ^ (1 / γ)) ^ γ - 1 by ring, ← Real.rpow_mul (by linarith),
    one_div_mul_cancel hγ.ne', Real.rpow_one]
  ring

/-- On $[0, 1]$ with $\gamma > 0$, $\varphi_{(0, 1, \gamma)}(\zeta) = 2\zeta^\gamma - 1$ is a
bijection onto $[-1, 1]$. -/
theorem fractionalIntervalMap_unit_bijOn_Icc {γ : ℝ} (hγ : 0 < γ) :
    Set.BijOn (fractionalIntervalMap 0 1 γ) (Set.Icc 0 1) (Set.Icc (-1) 1) := by
  refine Set.InvOn.bijOn
    ⟨fun ζ hζ ↦ fractionalIntervalMap_unit_leftInv hγ hζ.1,
     fun x hx ↦ fractionalIntervalMap_unit_rightInv hγ hx.1⟩ ?_ ?_
  · intro ζ hζ; rw [fractionalIntervalMap_def,
      show (2 * ζ ^ γ - 0 - 1) / (1 - 0) = 2 * ζ ^ γ - 1 by ring]
    exact ⟨by linarith [Real.rpow_nonneg hζ.1 γ], by linarith [Real.rpow_le_one hζ.1 hζ.2 hγ.le]⟩
  · intro x hx
    exact ⟨Real.rpow_nonneg (by linarith [hx.1]) (1 / γ),
      Real.rpow_le_one (by linarith [hx.1]) (by linarith [hx.2]) (one_div_nonneg.mpr hγ.le)⟩

/-- On $(0, 1)$ with $\gamma > 0$, $\varphi_{(0, 1, \gamma)}(\zeta) = 2\zeta^\gamma - 1$ is a
bijection onto $(-1, 1)$. -/
theorem fractionalIntervalMap_unit_bijOn_Ioo {γ : ℝ} (hγ : 0 < γ) :
    Set.BijOn (fractionalIntervalMap 0 1 γ) (Set.Ioo 0 1) (Set.Ioo (-1) 1) := by
  refine Set.InvOn.bijOn
    ⟨fun ζ hζ ↦ fractionalIntervalMap_unit_leftInv hγ hζ.1.le,
     fun x hx ↦ fractionalIntervalMap_unit_rightInv hγ hx.1.le⟩ ?_ ?_
  · intro ζ hζ; rw [fractionalIntervalMap_def,
      show (2 * ζ ^ γ - 0 - 1) / (1 - 0) = 2 * ζ ^ γ - 1 by ring]
    exact ⟨by linarith [Real.rpow_pos_of_pos hζ.1 γ],
      by linarith [Real.rpow_lt_one hζ.1.le hζ.2 hγ]⟩
  · intro x hx
    exact ⟨Real.rpow_pos_of_pos (by linarith [hx.1]) (1 / γ),
      Real.rpow_lt_one (by linarith [hx.1]) (by linarith [hx.2]) (one_div_pos.mpr hγ)⟩

/-- Orthogonality of shifted fractional Jacobi functions $\mathcal{P}_n^{(\alpha,\beta)}$ on
$[0, 1]$ with weight $(1 - \zeta^\gamma)^\alpha \zeta^{\gamma\beta + \gamma - 1}$ for
$\alpha, \beta > -1$, $\gamma > 0$, and $m \neq n$. -/
theorem shiftedFractionalJacobi_unit_orthogonal {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    ∫ ζ in (0 : ℝ)..1,
      shiftedFractionalJacobi α β 0 1 γ m ζ *
        shiftedFractionalJacobi α β 0 1 γ n ζ *
        (1 - ζ ^ γ) ^ α * ζ ^ (γ * β + γ - 1) = 0 := by
  set phi : ℝ → ℝ := fractionalIntervalMap 0 1 γ
  set dphi : ℝ → ℝ := fun ζ ↦ 2 * γ * ζ ^ (γ - 1)
  set g : ℝ → ℝ := fun u ↦
    (jacobiPoly ℝ α β m).eval u * (jacobiPoly ℝ α β n).eval u *
      (1 - u) ^ α * (1 + u) ^ β
  have hphi_eq : phi = fun ζ ↦ 2 * ζ ^ γ - 1 :=
    _root_.funext fun ζ ↦ by dsimp only [phi]; rw [fractionalIntervalMap_def]; ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := phi) (f' := dphi) (g := g)
    (by rw [hphi_eq]; exact ((continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le)).sub continuous_const).continuousOn)
    (fun ζ hζ ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hζ; rw [hphi_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * ζ ^ (γ - 1)) ζ := by
        simpa using (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hζ.1.ne')).comp ζ (hasDerivAt_id ζ)
      exact ((hd.const_mul 2).sub_const 1).congr_deriv (by dsimp only [dphi]; ring))
    (fun ζ hζ ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hζ
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hζ.1.le _))
  rw [show phi 0 = -1 from fractionalIntervalMap_unit_zero hγ,
    show phi 1 = 1 from fractionalIntervalMap_unit_one γ,
    jacobi_orthogonal_on_Icc hα hβ hmn] at hsub
  have hae : Set.EqOn (fun ζ ↦ (g ∘ phi) ζ * dphi ζ)
      (fun ζ ↦ (2 ^ (α + β + 1) * γ) *
        (shiftedFractionalJacobi α β 0 1 γ m ζ *
          shiftedFractionalJacobi α β 0 1 γ n ζ *
          (1 - ζ ^ γ) ^ α * ζ ^ (γ * β + γ - 1))) (Set.Ioc 0 1) := by
    intro ζ hζ
    have hphiζ : phi ζ = 2 * ζ ^ γ - 1 := congrFun hphi_eq ζ
    dsimp only [Function.comp_apply, g, dphi, shiftedFractionalJacobi]
    rw [show 1 - phi ζ = 2 * (1 - ζ ^ γ) by rw [hphiζ]; ring,
      show 1 + phi ζ = 2 * ζ ^ γ by rw [hphiζ]; ring,
      Real.mul_rpow zero_le_two (by linarith [Real.rpow_le_one hζ.1.le hζ.2 hγ.le]),
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hζ.1.le γ),
      ← Real.rpow_mul hζ.1.le, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
    have hrp : ζ ^ (γ * β) * ζ ^ (γ - 1) = ζ ^ (γ * β + γ - 1) := by
      rw [← Real.rpow_add hζ.1, add_sub_assoc]
    calc (jacobiPoly ℝ α β m).eval (phi ζ) * (jacobiPoly ℝ α β n).eval (phi ζ) *
          (2 ^ α * (1 - ζ ^ γ) ^ α) * (2 ^ β * ζ ^ (γ * β)) * (2 * γ * ζ ^ (γ - 1))
        = 2 ^ α * 2 ^ β * 2 * γ *
            ((jacobiPoly ℝ α β m).eval (phi ζ) * (jacobiPoly ℝ α β n).eval (phi ζ) *
              (1 - ζ ^ γ) ^ α * (ζ ^ (γ * β) * ζ ^ (γ - 1))) := by ring
      _ = _ := by rw [hrp]
  rw [intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun ζ hζ ↦ hae (by rwa [Set.uIoc_of_le zero_le_one] at hζ)),
    intervalIntegral.integral_const_mul] at hsub
  exact (mul_eq_zero.mp hsub).resolve_left
    (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' hγ.ne')

/-- Existence of a strictly increasing family of $n$ zeros of
$\mathcal{P}_n^{(\alpha,\beta)}$ in $(0, 1)$ for $\alpha, \beta > -1$ and $\gamma > 0$. -/
theorem exists_strictMono_roots_shiftedFractionalJacobi_unit {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : 0 < γ) (n : ℕ) :
    ∃ z : Fin n → ℝ, StrictMono z ∧
      ∀ k : Fin n, z k ∈ Set.Ioo (0 : ℝ) 1 ∧ shiftedFractionalJacobi α β 0 1 γ n (z k) = 0 := by
  refine ⟨fun k ↦ ((jacobiZero α β n k + 1) / 2) ^ (1 / γ), fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · have hi := jacobiZero_mem_Ioo hα hβ n i
    exact Real.rpow_lt_rpow (by linarith [hi.1])
      (by linarith [strictMono_jacobiZero hα hβ n hij]) (one_div_pos.mpr hγ)
  · have hk := jacobiZero_mem_Ioo hα hβ n k
    refine ⟨⟨Real.rpow_pos_of_pos (by linarith [hk.1]) (1 / γ),
        Real.rpow_lt_one (by linarith [hk.1]) (by linarith [hk.2]) (one_div_pos.mpr hγ)⟩, ?_⟩
    rw [shiftedFractionalJacobi_def, fractionalIntervalMap_unit_rightInv hγ hk.1.le,
      eval_jacobiZero hα hβ n k]

/-- Existence of a `Finset` of $n$ distinct roots of $\mathcal{P}_n^{(\alpha,\beta)}$ in $(0, 1)$
for $\alpha, \beta > -1$ and $\gamma > 0$. -/
theorem exists_finset_roots_shiftedFractionalJacobi_unit {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : 0 < γ) (n : ℕ) :
    ∃ S : Finset ℝ, S.card = n ∧
      ∀ ζ ∈ S, ζ ∈ Set.Ioo (0 : ℝ) 1 ∧ shiftedFractionalJacobi α β 0 1 γ n ζ = 0 := by
  rcases exists_strictMono_roots_shiftedFractionalJacobi_unit hα hβ hγ n with ⟨z, hz_mono, hz⟩
  refine ⟨Finset.univ.image z, ?_, fun ζ hζ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hz_mono.injective, Finset.card_univ, Fintype.card_fin]
  · rcases Finset.mem_image.mp hζ with ⟨k, _, rfl⟩; exact hz k

end ShiftedFractional

end Papers.arxiv_2406_07456
