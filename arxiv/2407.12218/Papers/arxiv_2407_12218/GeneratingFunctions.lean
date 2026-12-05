module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Exploring Werner Krandick's Binary Tree Jump Statistics",
arXiv:2407.12218 (v2), https://arxiv.org/abs/2407.12218. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_12218/README.md.
-/

public import Papers.arxiv_2407_12218.WeightEnumerators

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jump, Rightmost-Leaf Depth, and Jump-Distance Generating Functions

This module formalizes the closed-form radical generating functions, Laurent fraction formulas,
box-derivative moment-extraction identities, and Taylor shifts for the weight-enumerators
$W_1(\mathcal{B}) = F(x, t, q)$, $W_2(\mathcal{B}) = H(x, q)$, $W_3(\mathcal{B}) = J(x, t)$,
and $W_4(\mathcal{B}) = K(x, q)$ under standard Lean axioms, corresponding to Shalosh B. Ekhad and
Doron Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics* (`arXiv:2407.12218v2`).

## Main declarations

* Cleared-denominator and Laurent fraction radical formulas for $F(x, t, q)$:
  `Papers.arxiv_2407_12218.two_mul_denom_mul_trivariateJumpSeriesQ`,
  `Papers.arxiv_2407_12218.toMvLaurent`, and
  `Papers.arxiv_2407_12218.trivariateJumpSeriesLaurent_eq_div`.
* Jump weight-enumerator $H(x, q) = W_2(\mathcal{B})$, radical formula, box-derivative moment
  extraction, and Taylor shift at $q = 1 + u$:
  `Papers.arxiv_2407_12218.jumpWeight`, `Papers.arxiv_2407_12218.jumpSeries`,
  `Papers.arxiv_2407_12218.jumpSeriesQ`, `Papers.arxiv_2407_12218.hasSum_jumpWeight`,
  `Papers.arxiv_2407_12218.two_mul_q_mul_X_mul_jumpSeriesQ`,
  `Papers.arxiv_2407_12218.toRatFuncLaurent`,
  `Papers.arxiv_2407_12218.jumpSeriesLaurent_eq_div`,
  `Papers.arxiv_2407_12218.polyBoxDeriv`, `Papers.arxiv_2407_12218.seriesBoxDeriv`,
  `Papers.arxiv_2407_12218.coeff_eval_one_derivative_jumpSeriesQ`,
  `Papers.arxiv_2407_12218.coeff_eval_one_iterate_boxDeriv_jumpSeriesQ`,
  `Papers.arxiv_2407_12218.jumpSeriesShifted`, and
  `Papers.arxiv_2407_12218.two_mul_one_add_u_mul_X_mul_jumpSeriesShifted`.
* Rightmost-leaf depth weight-enumerator $J(x, t) = W_3(\mathcal{B})$, functional equation, radical
  formula, and Taylor shift at $t = 1 + u$:
  `Papers.arxiv_2407_12218.rightDepthWeight`, `Papers.arxiv_2407_12218.rightDepthSeries`,
  `Papers.arxiv_2407_12218.rightDepthSeriesQ`,
  `Papers.arxiv_2407_12218.hasSum_rightDepthWeight`,
  `Papers.arxiv_2407_12218.rightDepthSeries_functional_eq`,
  `Papers.arxiv_2407_12218.denom_mul_rightDepthSeriesQ`,
  `Papers.arxiv_2407_12218.rightDepthSeriesLaurent_eq_div`,
  `Papers.arxiv_2407_12218.rightDepthSeriesShifted`, and
  `Papers.arxiv_2407_12218.one_sub_u_mul_sub_one_mul_rightDepthSeriesShifted`.
* Sum-of-jump-distances weight-enumerator $K(x, q) = W_4(\mathcal{B})$, substitution law
  $K(x, q) = J(q x, 1 / q)$, and radical formula:
  `Papers.arxiv_2407_12218.jumpDistWeight`, `Papers.arxiv_2407_12218.jumpDistSeries`,
  `Papers.arxiv_2407_12218.jumpDistSeriesQ`, `Papers.arxiv_2407_12218.hasSum_jumpDistWeight`,
  `Papers.arxiv_2407_12218.map_jumpDistSeriesQ_eq_rescale_rightDepthSeriesQ`,
  `Papers.arxiv_2407_12218.denom_mul_jumpDistSeriesQ`, and
  `Papers.arxiv_2407_12218.jumpDistSeriesLaurent_eq_div`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.12218v2`):
* Radical formula for $W_1(\mathcal{B}) = F(x, t, q)$ (lines 155–165).
* $W_2(\mathcal{B}) = H(x, q)$, radical formula, and box-derivative moments
  (lines 187–195, 236–252).
* $W_3(\mathcal{B}) = J(x, t)$, functional equation, and radical formula (lines 196–216).
* $W_4(\mathcal{B}) = K(x, q)$, substitution $K(x, q) = J(q x, 1 / q)$, and radical formula
  (lines 219–231).
-/

@[expose] public section

namespace Papers.arxiv_2407_12218

open Finset
open scoped BinaryTree PowerSeries PowerSeries.WithPiTopology LaurentSeries
  Papers.arxiv_2407_12218

/-! ### Jump weight-enumerator $W_2(\mathcal{B}) = H(x, q)$, radical formula, moment extraction,
and Taylor shift -/

/-- The jump weight $W_2(T) = x^{V(T)} q^{J(T)}$ in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def jumpWeight (T : BinaryTree Unit) : (Polynomial ℤ)⟦X⟧ :=
  treeMonomial (fun S ↦ Polynomial.X ^ numJumps S) T

/-- Unfolding equation for `jumpWeight`. -/
theorem jumpWeight_def (T : BinaryTree Unit) :
    jumpWeight T = treeMonomial (fun S ↦ Polynomial.X ^ numJumps S) T := rfl

/-- The integer jump weight-enumerator $H(x, q) = W_2(\mathcal{B})$ in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def jumpSeries : (Polynomial ℤ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ numJumps T)

/-- Unfolding equation for `jumpSeries`. -/
theorem jumpSeries_def : jumpSeries = treeGeneratingSeries (fun T ↦ Polynomial.X ^ numJumps T) :=
  rfl

/-- The rational jump weight-enumerator $H(x, q) = W_2(\mathcal{B})$ in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def jumpSeriesQ : (Polynomial ℚ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ numJumps T)

/-- Unfolding equation for `jumpSeriesQ`. -/
theorem jumpSeriesQ_def :
    jumpSeriesQ = treeGeneratingSeries (fun T ↦ Polynomial.X ^ numJumps T) := rfl

/-- Casting `jumpSeries` to rational coefficients yields `jumpSeriesQ`. -/
@[simp, grind =]
theorem map_intCast_jumpSeries :
    PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) jumpSeries = jumpSeriesQ := by
  rw [jumpSeries_def, jumpSeriesQ_def, map_treeGeneratingSeries]; congr 1; ext T : 1; simp

/-- Unconditional infinite sum $H(x, q) = \sum_{T \in \mathcal{B}} W_2(T)$ in `(Polynomial ℤ)⟦X⟧`.
-/
theorem hasSum_jumpWeight : HasSum jumpWeight jumpSeries :=
  hasSum_treeMonomial (fun T ↦ Polynomial.X ^ numJumps T)

/-- Topological `tsum` identity $\sum'_{T \in \mathcal{B}} W_2(T) = H(x, q)$. -/
theorem tsum_jumpWeight : ∑' T : BinaryTree Unit, jumpWeight T = jumpSeries :=
  tsum_treeMonomial (fun T ↦ Polynomial.X ^ numJumps T)

/-- The constant term of `jumpSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jumpSeries : PowerSeries.constantCoeff jumpSeries = 1 := by
  simp [jumpSeries_def]

/-- The constant term of `jumpSeriesQ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jumpSeriesQ : PowerSeries.constantCoeff jumpSeriesQ = 1 := by
  simp [jumpSeriesQ_def]

/-- Ring homomorphism `MvPolynomial (Fin 2) R →+* Polynomial R` specializing $t = X_0 \mapsto 1$
and $q = X_1 \mapsto X$. -/
noncomputable def trivariateToJump {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →+* Polynomial R := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

/-- Unfolding equation for `trivariateToJump`. -/
theorem trivariateToJump_def {R : Type*} [CommSemiring R] :
    trivariateToJump (R := R) = MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] := rfl

/-- `trivariateToJump` sends `X 0` ($t$) to `1`. -/
@[simp, grind =]
theorem trivariateToJump_X_zero {R : Type*} [CommSemiring R] :
    trivariateToJump (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 1 := by
  simp [trivariateToJump_def]

/-- `trivariateToJump` sends `X 1` ($q$) to `Polynomial.X`. -/
@[simp, grind =]
theorem trivariateToJump_X_one {R : Type*} [CommSemiring R] :
    trivariateToJump (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [trivariateToJump_def]

/-- Specializing $t = 1$ in $F(x, t, q)$ over `ℤ` recovers $H(x, q)$. -/
@[simp, grind =]
theorem map_trivariateToJump_trivariateJumpSeries :
    PowerSeries.map (trivariateToJump (R := ℤ)) trivariateJumpSeries = jumpSeries := by
  rw [trivariateJumpSeries_def, jumpSeries_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

/-- Specializing $t = 1$ in $F(x, t, q)$ over `ℚ` recovers $H(x, q)$. -/
@[simp, grind =]
theorem map_trivariateToJump_trivariateJumpSeriesQ :
    PowerSeries.map (trivariateToJump (R := ℚ)) trivariateJumpSeriesQ = jumpSeriesQ := by
  rw [trivariateJumpSeriesQ_def, jumpSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

private lemma map_aeval_X_one_jumpSeriesQ :
    PowerSeries.map (Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2))).toRingHom jumpSeriesQ =
      PowerSeries.map (evalTOne (R := ℚ)) trivariateJumpSeriesQ := by
  rw [jumpSeriesQ_def, trivariateJumpSeriesQ_def, map_treeGeneratingSeries,
    map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

private lemma trivariateToJump_comp_evalTOne {R : Type*} [CommSemiring R] :
    (trivariateToJump (R := R)).comp (evalTOne (R := R)) = trivariateToJump (R := R) := by
  ext i
  · simp [trivariateToJump_def, evalTOne_def]
  · fin_cases i <;> simp

/-- Quadratic equation $q x H(x, q)^2 - (1 - x + q x) H(x, q) + 1 = 0$ in `(Polynomial ℚ)⟦X⟧`
obtained by specializing $t = 1$ in the catalytic equation for $F(x, t, q)$. -/
theorem jumpSeriesQ_quadratic_eq :
    PowerSeries.C Polynomial.X * PowerSeries.X * jumpSeriesQ ^ 2 -
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) * jumpSeriesQ + 1 = 0 := by
  have hfe :=
    congrArg (PowerSeries.map (trivariateToJump (R := ℚ))) trivariateJumpSeriesQ_functional_eq
  rw [map_evalTZero_trivariateJumpSeriesQ] at hfe
  have hmap1 :
      PowerSeries.map (trivariateToJump (R := ℚ))
        (PowerSeries.map (evalTOne (R := ℚ)) trivariateJumpSeriesQ) = jumpSeriesQ := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, trivariateToJump_comp_evalTOne,
      map_trivariateToJump_trivariateJumpSeriesQ]
  simp only [map_add, map_sub, map_mul, map_one, PowerSeries.map_X, PowerSeries.map_C,
    trivariateToJump_X_zero, trivariateToJump_X_one,
    map_trivariateToJump_trivariateJumpSeriesQ, hmap1] at hfe
  linear_combination -hfe

/-- Division-free radical identity for $H(x, q)$ in `(Polynomial ℚ)⟦X⟧`:
$2 q x H(x, q) = -(-q x + \sqrt{q^2 x^2 - 2 q x^2 - 2 q x + x^2 - 2 x + 1} + x - 1)$. -/
theorem two_mul_q_mul_X_mul_jumpSeriesQ :
    2 * PowerSeries.C Polynomial.X * PowerSeries.X * jumpSeriesQ =
      -(-PowerSeries.C Polynomial.X * PowerSeries.X +
        PowerSeries.posSqrt jumpDiscriminant + PowerSeries.X - 1) := by
  have hquad := jumpSeriesQ_quadratic_eq
  have hsq :
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X -
          2 * PowerSeries.C Polynomial.X * PowerSeries.X * jumpSeriesQ) ^ 2 = jumpDiscriminant := by
    rw [jumpDiscriminant_def, map_pow]
    linear_combination 4 * PowerSeries.C Polynomial.X * PowerSeries.X * hquad
  have heq := PowerSeries.eq_posSqrt_of_sq_eq (by simp) hsq
  linear_combination -heq

/-- Cleared-denominator radical identity for the trivariate weight-enumerator $F(x, t, q)$ in
`(MvPolynomial (Fin 2) ℚ)⟦X⟧`:
$2 (q t x + t^2 x - t x - t + 1) F(x, t, q) = -(-q t x + t x + \sqrt{\Delta(x, t, q)} + t - 2)$. -/
theorem two_mul_denom_mul_trivariateJumpSeriesQ :
    2 * (PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) + 1) * trivariateJumpSeriesQ =
      -(-PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X +
        trivariateRadical + PowerSeries.C (MvPolynomial.X 0) - 2) := by
  have hfe := trivariateJumpSeriesQ_functional_eq
  rw [map_evalTZero_trivariateJumpSeriesQ] at hfe
  let φ : Polynomial ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)).toRingHom
  have hφX : φ Polynomial.X = MvPolynomial.X 1 := Polynomial.aeval_X _
  have hH := congrArg (PowerSeries.map φ) two_mul_q_mul_X_mul_jumpSeriesQ
  simp only [map_neg, map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, hφX, φ, map_aeval_X_one_jumpSeriesQ] at hH
  have hHsq := congrArg (PowerSeries.map φ) jumpSeriesQ_quadratic_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, PowerSeries.map_C,
    PowerSeries.map_X, hφX, φ, map_aeval_X_one_jumpSeriesQ] at hHsq
  let t : (MvPolynomial (Fin 2) ℚ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 0)
  let q : (MvPolynomial (Fin 2) ℚ)⟦X⟧ := PowerSeries.C (MvPolynomial.X 1)
  let x : (MvPolynomial (Fin 2) ℚ)⟦X⟧ := PowerSeries.X
  let H : (MvPolynomial (Fin 2) ℚ)⟦X⟧ := PowerSeries.map evalTOne trivariateJumpSeriesQ
  have hmul : (1 - x * t * (1 + q * (H - 1))) *
      (2 * (PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) + 1) * trivariateJumpSeriesQ -
      (-(-PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X +
        trivariateRadical + PowerSeries.C (MvPolynomial.X 0) - 2))) = 0 := by
    rw [trivariateRadical_def]; simp only [map_mul, map_pow]
    linear_combination 2 * (q * t * x + t ^ 2 * x - t * x - t + 1) * hfe +
      (1 - x * t * (1 + q * (H - 1))) * t * hH + 2 * t ^ 2 * x * q * hHsq
  have hunit : IsUnit (1 - x * t * (1 + q * (H - 1))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [x, t, q, H]
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

/-- Canonical ring homomorphism embedding `(MvPolynomial (Fin 2) ℚ)⟦X⟧` into
`(FractionRing (MvPolynomial (Fin 2) ℚ))⸨X⸩`. -/
noncomputable def toMvLaurent :
    (MvPolynomial (Fin 2) ℚ)⟦X⟧ →+* (FractionRing (MvPolynomial (Fin 2) ℚ))⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ (FractionRing (MvPolynomial (Fin 2) ℚ))).comp
    (PowerSeries.map (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))))

/-- Unfolding equation for `toMvLaurent`. -/
theorem toMvLaurent_def : toMvLaurent =
    (HahnSeries.ofPowerSeries ℤ (FractionRing (MvPolynomial (Fin 2) ℚ))).comp
      (PowerSeries.map
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))) := rfl

private lemma toMvLaurent_injective : Function.Injective toMvLaurent := by
  rw [toMvLaurent_def, RingHom.coe_comp]
  refine HahnSeries.ofPowerSeries_injective.comp fun f g hfg ↦ PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (PowerSeries.coeff n) hfg; simp only [PowerSeries.coeff_map] at hn
  exact IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) hn

/-- The denominator $2 (q t x + t^2 x - t x - t + 1)$ of the trivariate radical formula is nonzero
in `(FractionRing (MvPolynomial (Fin 2) ℚ))⸨X⸩`. -/
theorem two_mul_trivariateDenomLaurent_ne_zero :
    toMvLaurent (2 * (PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X -
        PowerSeries.C (MvPolynomial.X 0) + 1)) ≠ 0 := by
  intro h0
  have hc0 := congrArg PowerSeries.constantCoeff
    (toMvLaurent_injective (h0.trans toMvLaurent.map_zero.symm))
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero, zero_sub, map_zero] at hc0
  have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hc0
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, MvPolynomial.eval_X,
    Pi.zero_apply, neg_zero, sub_zero, zero_add, mul_one, map_zero] at hev
  norm_num at hev

/-- Exact fraction radical formula for $F(x, t, q)$ over
`(FractionRing (MvPolynomial (Fin 2) ℚ))⸨X⸩`. -/
theorem trivariateJumpSeriesLaurent_eq_div :
    toMvLaurent trivariateJumpSeriesQ =
      toMvLaurent (-(-PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
          PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X +
          trivariateRadical + PowerSeries.C (MvPolynomial.X 0) - 2)) /
        toMvLaurent (2 * (PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 0) * PowerSeries.X +
          PowerSeries.C (MvPolynomial.X 0 ^ 2) * PowerSeries.X -
          PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X -
          PowerSeries.C (MvPolynomial.X 0) + 1)) := by
  rw [eq_div_iff two_mul_trivariateDenomLaurent_ne_zero]
  have h := congrArg toMvLaurent two_mul_denom_mul_trivariateJumpSeriesQ
  rw [map_mul] at h; rw [mul_comm, h]

/-- Canonical ring homomorphism embedding `(Polynomial ℚ)⟦X⟧` into `(RatFunc ℚ)⸨X⸩`. -/
noncomputable def toRatFuncLaurent : (Polynomial ℚ)⟦X⟧ →+* (RatFunc ℚ)⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
    (PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))

/-- Unfolding equation for `toRatFuncLaurent`. -/
theorem toRatFuncLaurent_def : toRatFuncLaurent =
    (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
      (PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))) := rfl

private lemma toRatFuncLaurent_injective : Function.Injective toRatFuncLaurent := by
  rw [toRatFuncLaurent_def, RingHom.coe_comp]
  refine HahnSeries.ofPowerSeries_injective.comp fun f g hfg ↦ PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (PowerSeries.coeff n) hfg; simp only [PowerSeries.coeff_map] at hn
  exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hn

/-- The denominator $2 q x$ of the jump radical formula is nonzero in `(RatFunc ℚ)⸨X⸩`. -/
theorem two_mul_q_mul_x_laurent_ne_zero :
    toRatFuncLaurent (2 * PowerSeries.C Polynomial.X * PowerSeries.X) ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun f ↦ (PowerSeries.coeff 1 f).coeff 1)
    (toRatFuncLaurent_injective (h0.trans toRatFuncLaurent.map_zero.symm))
  simp at hc1

/-- Exact fraction radical formula
$H(x, q) = -\frac{-q x + \sqrt{q^2 x^2 - 2 q x^2 - 2 q x + x^2 - 2 x + 1} + x - 1}{2 q x}$
in `(RatFunc ℚ)⸨X⸩`. -/
theorem jumpSeriesLaurent_eq_div :
    toRatFuncLaurent jumpSeriesQ =
      toRatFuncLaurent (-(-PowerSeries.C Polynomial.X * PowerSeries.X +
          PowerSeries.posSqrt jumpDiscriminant + PowerSeries.X - 1)) /
        toRatFuncLaurent (2 * PowerSeries.C Polynomial.X * PowerSeries.X) := by
  rw [eq_div_iff two_mul_q_mul_x_laurent_ne_zero]
  have h := congrArg toRatFuncLaurent two_mul_q_mul_X_mul_jumpSeriesQ
  rw [map_mul] at h; rw [mul_comm, h]

/-! ### Moment-generating differential operators and Taylor shift on $H(x, q)$ -/

/-- The Euler box-derivative linear operator $q \frac{\partial}{\partial q}$ on `Polynomial ℚ`
sending $p(q) \mapsto q p'(q)$. -/
noncomputable def polyBoxDeriv : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ :=
  LinearMap.mulLeft ℚ Polynomial.X ∘ₗ Polynomial.derivative

/-- Unfolding equation for `polyBoxDeriv`. -/
theorem polyBoxDeriv_def (p : Polynomial ℚ) :
    polyBoxDeriv p = Polynomial.X * Polynomial.derivative p := rfl

/-- Eigenfunction property `(q ∂/∂q) (q^k) = k q^k` of `polyBoxDeriv`. -/
@[simp, grind =]
theorem polyBoxDeriv_X_pow (k : ℕ) : polyBoxDeriv (Polynomial.X ^ k) = (k : ℚ) • Polynomial.X ^ k :=
  by cases k with
  | zero => simp [polyBoxDeriv_def]
  | succ k =>
    rw [polyBoxDeriv_def, Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast,
      Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_eq_natCast]
    push_cast; ring

private lemma iterate_polyBoxDeriv_X_pow (r k : ℕ) :
    polyBoxDeriv^[r] (Polynomial.X ^ k) = ((k : ℚ) ^ r) • Polynomial.X ^ k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, LinearMap.map_smul,
      polyBoxDeriv_X_pow, smul_smul, pow_succ]

/-- Coefficientwise Euler box-derivative operator $q \frac{\partial}{\partial q}$ on
`(Polynomial ℚ)⟦X⟧`. -/
noncomputable def seriesBoxDeriv (F : (Polynomial ℚ)⟦X⟧) : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ polyBoxDeriv (PowerSeries.coeff n F)

/-- Unfolding equation for `seriesBoxDeriv`. -/
theorem seriesBoxDeriv_def (F : (Polynomial ℚ)⟦X⟧) :
    seriesBoxDeriv F = PowerSeries.mk fun n ↦ polyBoxDeriv (PowerSeries.coeff n F) := rfl

/-- The `n`-th coefficient of `seriesBoxDeriv F` is `polyBoxDeriv (coeff n F)`. -/
@[simp, grind =]
theorem coeff_seriesBoxDeriv (F : (Polynomial ℚ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (seriesBoxDeriv F) = polyBoxDeriv (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n _

/-- The `n`-th coefficient of `seriesBoxDeriv^[r] F` is `polyBoxDeriv^[r] (coeff n F)`. -/
@[simp, grind =]
theorem coeff_iterate_seriesBoxDeriv (r : ℕ) (F : (Polynomial ℚ)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (seriesBoxDeriv^[r] F) = polyBoxDeriv^[r] (PowerSeries.coeff n F) := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih, coeff_seriesBoxDeriv,
      ← Function.comp_apply (f := polyBoxDeriv^[r]), ← Function.iterate_succ]

private lemma linearMap_iterate_map_sum {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (L : V →ₗ[ℚ] V) (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → V) :
    L^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, L^[r] (f i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, map_sum]
    exact sum_congr rfl fun _ _ ↦ rfl

/-- First-moment generating extraction: the coefficient of $x^n$ in
$\frac{\partial}{\partial q} H(x, q)\big|_{q = 1}$ equals `statPowerSum numJumps 1 n`. -/
theorem coeff_eval_one_derivative_jumpSeriesQ (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (Polynomial.evalRingHom 1)
      (PowerSeries.mk fun m ↦ Polynomial.derivative (PowerSeries.coeff m jumpSeriesQ))) =
      statPowerSum numJumps 1 n := by
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, jumpSeriesQ_def, coeff_treeGeneratingSeries,
    map_sum, map_sum, statPowerSum_one]
  refine sum_congr rfl fun T _ ↦ ?_
  cases numJumps T with
  | zero => simp
  | succ k => rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel]; simp

/-- Higher-moment generating extraction: for every $r, n \in \mathbb{N}$, the coefficient of $x^n$
in $(q \frac{\partial}{\partial q})^r H(x, q)\big|_{q = 1}$ equals `statPowerSum numJumps r n`. -/
theorem coeff_eval_one_iterate_boxDeriv_jumpSeriesQ (r n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (Polynomial.evalRingHom 1)
      (seriesBoxDeriv^[r] jumpSeriesQ)) = statPowerSum numJumps r n := by
  rw [PowerSeries.coeff_map, coeff_iterate_seriesBoxDeriv, jumpSeriesQ_def,
    coeff_treeGeneratingSeries, linearMap_iterate_map_sum, map_sum, statPowerSum_def]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [iterate_polyBoxDeriv_X_pow]; simp [Algebra.smul_def]

private lemma coeff_aeval_one_add_X_X_pow (k r : ℕ) :
    (Polynomial.aeval (1 + Polynomial.X : Polynomial ℚ)
      (Polynomial.X ^ k : Polynomial ℚ)).coeff r = (Nat.choose k r : ℚ) := by
  have heq : Polynomial.aeval (1 + Polynomial.X : Polynomial ℚ) (Polynomial.X ^ k : Polynomial ℚ) =
      Polynomial.taylor 1 (Polynomial.monomial k (1 : ℚ)) := by
    simp [Polynomial.taylor_apply, add_comm]
  rw [heq, Polynomial.taylor_coeff, Polynomial.hasseDeriv_monomial, mul_one,
    Polynomial.eval_monomial, one_pow, mul_one]

/-- The Taylor-shifted jump generating series $H(x, 1 + u) \in (\mathbb{Q}[u])⟦X⟧$
(`u = Polynomial.X`). -/
noncomputable def jumpSeriesShifted : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval (1 + Polynomial.X)).toRingHom jumpSeriesQ

/-- Unfolding equation for `jumpSeriesShifted`. -/
theorem jumpSeriesShifted_def : jumpSeriesShifted =
    PowerSeries.map (Polynomial.aeval (1 + Polynomial.X)).toRingHom jumpSeriesQ := rfl

/-- The $(n, r)$-coefficient of `jumpSeriesShifted` equals `statBinomSum numJumps r n`. -/
@[simp, grind =]
theorem coeff_coeff_jumpSeriesShifted (n r : ℕ) :
    (PowerSeries.coeff n jumpSeriesShifted).coeff r = statBinomSum numJumps r n := by
  rw [jumpSeriesShifted_def, PowerSeries.coeff_map, jumpSeriesQ_def, coeff_treeGeneratingSeries,
    map_sum, Polynomial.finsetSum_coeff, statBinomSum_def]
  exact sum_congr rfl fun T _ ↦ coeff_aeval_one_add_X_X_pow (numJumps T) r

/-- Radical identity for the Taylor-shifted jump generating series $H(x, 1 + u)$ in
`(Polynomial ℚ)⟦X⟧` (`u = Polynomial.X`):
$2 (1 + u) x H(x, 1 + u) = 1 + u x - \sqrt{(1 - u x)^2 - 4 x}$. -/
theorem two_mul_one_add_u_mul_X_mul_jumpSeriesShifted :
    2 * PowerSeries.C (1 + Polynomial.X) * PowerSeries.X * jumpSeriesShifted =
      1 + PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.posSqrt
        ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X) := by
  let ψ : Polynomial ℚ →+* Polynomial ℚ :=
    (Polynomial.aeval (R := ℚ) (1 + Polynomial.X : Polynomial ℚ)).toRingHom
  have hψX : ψ Polynomial.X = 1 + Polynomial.X := Polynomial.aeval_X _
  have hmap := congrArg (PowerSeries.map ψ) two_mul_q_mul_X_mul_jumpSeriesQ
  simp only [map_neg, map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, hψX, PowerSeries.map_posSqrt] at hmap
  have hdisc : PowerSeries.map ψ jumpDiscriminant =
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 - 4 * PowerSeries.X := by
    rw [jumpDiscriminant_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
      PowerSeries.map_X, hψX]; ring
  rw [hdisc, ← jumpSeriesShifted_def] at hmap; rw [map_add, map_one]
  linear_combination hmap

/-! ### Rightmost-leaf depth weight-enumerator $W_3(\mathcal{B}) = J(x, t)$, functional equation,
radical formula, and Taylor shift -/

/-- The rightmost-leaf depth weight $W_3(T) = x^{V(T)} t^{D(T)}$ in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def rightDepthWeight (T : BinaryTree Unit) : (Polynomial ℤ)⟦X⟧ :=
  treeMonomial (fun S ↦ Polynomial.X ^ rightLeafDepth S) T

/-- Unfolding equation for `rightDepthWeight`. -/
theorem rightDepthWeight_def (T : BinaryTree Unit) :
    rightDepthWeight T = treeMonomial (fun S ↦ Polynomial.X ^ rightLeafDepth S) T := rfl

/-- The integer rightmost-leaf depth weight-enumerator $J(x, t) = W_3(\mathcal{B})$ in
`(Polynomial ℤ)⟦X⟧`. -/
noncomputable def rightDepthSeries : (Polynomial ℤ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ rightLeafDepth T)

/-- Unfolding equation for `rightDepthSeries`. -/
theorem rightDepthSeries_def :
    rightDepthSeries = treeGeneratingSeries (fun T ↦ Polynomial.X ^ rightLeafDepth T) := rfl

/-- The rational rightmost-leaf depth weight-enumerator $J(x, t) = W_3(\mathcal{B})$ in
`(Polynomial ℚ)⟦X⟧`. -/
noncomputable def rightDepthSeriesQ : (Polynomial ℚ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ rightLeafDepth T)

/-- Unfolding equation for `rightDepthSeriesQ`. -/
theorem rightDepthSeriesQ_def :
    rightDepthSeriesQ = treeGeneratingSeries (fun T ↦ Polynomial.X ^ rightLeafDepth T) := rfl

/-- Casting `rightDepthSeries` to rational coefficients yields `rightDepthSeriesQ`. -/
@[simp, grind =]
theorem map_intCast_rightDepthSeries :
    PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) rightDepthSeries =
      rightDepthSeriesQ := by
  rw [rightDepthSeries_def, rightDepthSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp

/-- Unconditional infinite sum $J(x, t) = \sum_{T \in \mathcal{B}} W_3(T)$ in `(Polynomial ℤ)⟦X⟧`.
-/
theorem hasSum_rightDepthWeight : HasSum rightDepthWeight rightDepthSeries :=
  hasSum_treeMonomial (fun T ↦ Polynomial.X ^ rightLeafDepth T)

/-- Topological `tsum` identity $\sum'_{T \in \mathcal{B}} W_3(T) = J(x, t)$. -/
theorem tsum_rightDepthWeight : ∑' T : BinaryTree Unit, rightDepthWeight T = rightDepthSeries :=
  tsum_treeMonomial (fun T ↦ Polynomial.X ^ rightLeafDepth T)

/-- The constant term of `rightDepthSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_rightDepthSeries : PowerSeries.constantCoeff rightDepthSeries = 1 := by
  simp [rightDepthSeries_def]

/-- The constant term of `rightDepthSeriesQ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_rightDepthSeriesQ : PowerSeries.constantCoeff rightDepthSeriesQ = 1 := by
  simp [rightDepthSeriesQ_def]

/-- Ring homomorphism `MvPolynomial (Fin 2) R →+* Polynomial R` specializing $t = X_0 \mapsto X$
and $q = X_1 \mapsto 1$. -/
noncomputable def trivariateToRightDepth {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 2) R →+* Polynomial R := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]

/-- Unfolding equation for `trivariateToRightDepth`. -/
theorem trivariateToRightDepth_def {R : Type*} [CommSemiring R] :
    trivariateToRightDepth (R := R) = MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1] := rfl

/-- `trivariateToRightDepth` sends `X 0` ($t$) to `Polynomial.X`. -/
@[simp, grind =]
theorem trivariateToRightDepth_X_zero {R : Type*} [CommSemiring R] :
    trivariateToRightDepth (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  simp [trivariateToRightDepth_def]

/-- `trivariateToRightDepth` sends `X 1` ($q$) to `1`. -/
@[simp, grind =]
theorem trivariateToRightDepth_X_one {R : Type*} [CommSemiring R] :
    trivariateToRightDepth (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 1 := by
  simp [trivariateToRightDepth_def]

/-- Specializing $q = 1$ in $F(x, t, q)$ over `ℤ` recovers $J(x, t)$. -/
@[simp, grind =]
theorem map_trivariateToRightDepth_trivariateJumpSeries :
    PowerSeries.map (trivariateToRightDepth (R := ℤ)) trivariateJumpSeries = rightDepthSeries := by
  rw [trivariateJumpSeries_def, rightDepthSeries_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

/-- Specializing $q = 1$ in $F(x, t, q)$ over `ℚ` recovers $J(x, t)$. -/
@[simp, grind =]
theorem map_trivariateToRightDepth_trivariateJumpSeriesQ :
    PowerSeries.map (trivariateToRightDepth (R := ℚ)) trivariateJumpSeriesQ =
      rightDepthSeriesQ := by
  rw [trivariateJumpSeriesQ_def, rightDepthSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp [trivariateCoeffWeight_def]

/-- Evaluating $t = 1$ in $J(x, t)$ over `ℤ` recovers the Catalan generating series $f(x)$. -/
@[simp, grind =]
theorem map_eval_one_rightDepthSeries :
    PowerSeries.map (Polynomial.evalRingHom 1) rightDepthSeries = treeEnumSeries := by
  rw [rightDepthSeries_def, treeEnumSeries_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp

/-- Evaluating $t = 1$ in $J(x, t)$ over `ℚ` recovers the Catalan generating series $f(x)$. -/
@[simp, grind =]
theorem map_eval_one_rightDepthSeriesQ :
    PowerSeries.map (Polynomial.evalRingHom 1) rightDepthSeriesQ = treeEnumSeriesQ := by
  rw [rightDepthSeriesQ_def, treeEnumSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp

/-- Ring endomorphism of `Polynomial R` evaluating $t \mapsto 1$ as a constant polynomial. -/
noncomputable def evalOneToC {R : Type*} [CommSemiring R] : Polynomial R →+* Polynomial R :=
  Polynomial.C.comp (Polynomial.evalRingHom 1)

/-- Unfolding equation for `evalOneToC`. -/
theorem evalOneToC_def {R : Type*} [CommSemiring R] :
    evalOneToC (R := R) = Polynomial.C.comp (Polynomial.evalRingHom 1) := rfl

/-- Applying `evalOneToC` to `p` returns `Polynomial.C (p.eval 1)`. -/
@[simp, grind =]
theorem evalOneToC_apply {R : Type*} [CommSemiring R] (p : Polynomial R) :
    evalOneToC p = Polynomial.C (p.eval 1) := rfl

private lemma map_evalOneToC_rightDepthSeries_eq {R : Type*} [CommSemiring R] :
    PowerSeries.map (evalOneToC (R := R))
        (treeGeneratingSeries (fun T ↦ (Polynomial.X : Polynomial R) ^ rightLeafDepth T)) =
      PowerSeries.map Polynomial.C (treeGeneratingSeries (fun _ ↦ (1 : R))) := by
  rw [map_treeGeneratingSeries, map_treeGeneratingSeries]; congr 1; ext T : 1; simp

private lemma treeGeneratingSeries_rightDepth_functional_eq {R : Type*} [CommSemiring R] :
    let J : (Polynomial R)⟦X⟧ :=
      treeGeneratingSeries (fun T ↦ (Polynomial.X : Polynomial R) ^ rightLeafDepth T)
    J = 1 + PowerSeries.X * PowerSeries.C Polynomial.X * PowerSeries.map evalOneToC J * J := by
  intro J
  have hmul : PowerSeries.X * PowerSeries.C Polynomial.X * PowerSeries.map evalOneToC J * J =
      PowerSeries.X * (PowerSeries.C Polynomial.X * (PowerSeries.map evalOneToC J * J)) := by ring
  rw [hmul]; apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [J, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [J, coeff_treeGeneratingSeries]
    rw [sum_treesOfNumNodesEq_succ, PowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun ij _ ↦ ?_
    simp only [PowerSeries.coeff_map, coeff_treeGeneratingSeries, map_sum, evalOneToC_apply,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.C_1]
    calc
      (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
          (Polynomial.X : Polynomial R) ^ rightLeafDepth (l △ r))
        = ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
            Polynomial.X * ((1 : Polynomial R) * Polynomial.X ^ rightLeafDepth r) :=
            sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
              rw [rightLeafDepth_node, pow_add, pow_one, one_mul]
      _ = Polynomial.X * ((∑ _ ∈ BinaryTree.treesOfNumNodesEq ij.1, (1 : Polynomial R)) *
            ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
              (Polynomial.X : Polynomial R) ^ rightLeafDepth r) := by
            rw [sum_mul]; simp_rw [mul_sum]

/-- Functional equation $J(x, t) = 1 + x t J(x, 1) J(x, t)$ in `(Polynomial ℤ)⟦X⟧`. -/
theorem rightDepthSeries_functional_eq :
    rightDepthSeries = 1 + PowerSeries.X * PowerSeries.C Polynomial.X *
      PowerSeries.map evalOneToC rightDepthSeries * rightDepthSeries :=
  treeGeneratingSeries_rightDepth_functional_eq (R := ℤ)

/-- Functional equation $J(x, t) = 1 + x t J(x, 1) J(x, t)$ in `(Polynomial ℚ)⟦X⟧`. -/
theorem rightDepthSeriesQ_functional_eq :
    rightDepthSeriesQ = 1 + PowerSeries.X * PowerSeries.C Polynomial.X *
      PowerSeries.map evalOneToC rightDepthSeriesQ * rightDepthSeriesQ :=
  treeGeneratingSeries_rightDepth_functional_eq (R := ℚ)

/-- Division-free radical identity for $J(x, t)$ in `(Polynomial ℚ)⟦X⟧`:
$(t \sqrt{1 - 4 x} - t + 2) J(x, t) = 2$. -/
theorem denom_mul_rightDepthSeriesQ :
    (PowerSeries.C Polynomial.X * PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) -
      PowerSeries.C Polynomial.X + 2) * rightDepthSeriesQ = 2 := by
  have hfe := rightDepthSeriesQ_functional_eq
  rw [rightDepthSeriesQ_def, map_evalOneToC_rightDepthSeries_eq, ← treeEnumSeriesQ_def,
    ← rightDepthSeriesQ_def, ← Polynomial.algebraMap_eq] at hfe
  have hrad := congrArg (PowerSeries.map (algebraMap ℚ (Polynomial ℚ)))
    two_mul_X_mul_treeEnumSeriesQ
  simp only [map_mul, map_sub, map_one, map_ofNat, PowerSeries.map_X] at hrad
  linear_combination 2 * hfe + PowerSeries.C Polynomial.X * rightDepthSeriesQ * hrad

/-- The denominator $t \sqrt{1 - 4 x} - t + 2$ of the $J(x, t)$ radical formula is nonzero in
`(RatFunc ℚ)⸨X⸩`. -/
theorem rightDepthDenomLaurent_ne_zero :
    toRatFuncLaurent (PowerSeries.C Polynomial.X * PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) - PowerSeries.C Polynomial.X + 2) ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun f ↦ (PowerSeries.constantCoeff f).eval 0)
    (toRatFuncLaurent_injective (h0.trans toRatFuncLaurent.map_zero.symm))
  have hsqrt0 : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
      (PowerSeries.posSqrt (1 - 4 * PowerSeries.X))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_posSqrt, map_one]
  simp only [map_add, map_sub, map_mul, map_ofNat, PowerSeries.constantCoeff_C, hsqrt0, mul_one,
    sub_self, zero_add, map_zero, Polynomial.eval_ofNat, Polynomial.eval_zero] at hc0
  norm_num at hc0

/-- Exact fraction radical formula $J(x, t) = \frac{2}{t \sqrt{1 - 4 x} - t + 2}$ in
`(RatFunc ℚ)⸨X⸩`. -/
theorem rightDepthSeriesLaurent_eq_div :
    toRatFuncLaurent rightDepthSeriesQ =
      2 / toRatFuncLaurent (PowerSeries.C Polynomial.X *
          PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
            (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) - PowerSeries.C Polynomial.X + 2) := by
  rw [eq_div_iff rightDepthDenomLaurent_ne_zero]
  have h := congrArg toRatFuncLaurent denom_mul_rightDepthSeriesQ
  rw [map_mul, map_ofNat] at h; rw [mul_comm, h]

/-- The Taylor-shifted rightmost-leaf depth generating series $J(x, 1 + u) \in (\mathbb{Q}[u])⟦X⟧$
(`u = Polynomial.X`). -/
noncomputable def rightDepthSeriesShifted : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval (1 + Polynomial.X)).toRingHom rightDepthSeriesQ

/-- Unfolding equation for `rightDepthSeriesShifted`. -/
theorem rightDepthSeriesShifted_def : rightDepthSeriesShifted =
    PowerSeries.map (Polynomial.aeval (1 + Polynomial.X)).toRingHom rightDepthSeriesQ := rfl

/-- The $(n, r)$-coefficient of `rightDepthSeriesShifted` equals
`statBinomSum rightLeafDepth r n`. -/
@[simp, grind =]
theorem coeff_coeff_rightDepthSeriesShifted (n r : ℕ) :
    (PowerSeries.coeff n rightDepthSeriesShifted).coeff r =
      statBinomSum rightLeafDepth r n := by
  rw [rightDepthSeriesShifted_def, PowerSeries.coeff_map, rightDepthSeriesQ_def,
    coeff_treeGeneratingSeries, map_sum, Polynomial.finsetSum_coeff, statBinomSum_def]
  exact sum_congr rfl fun T _ ↦ coeff_aeval_one_add_X_X_pow (rightLeafDepth T) r

/-- Algebraic identity $(1 - u (f(x) - 1)) J(x, 1 + u) = f(x)$ in `(Polynomial ℚ)⟦X⟧`
(`u = Polynomial.X`), expressing `rightDepthSeriesShifted` as a geometric series in
`u * (f(x) - 1)`. -/
theorem one_sub_u_mul_sub_one_mul_rightDepthSeriesShifted :
    (1 - PowerSeries.C Polynomial.X *
        (PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ - 1)) *
      rightDepthSeriesShifted =
      PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ := by
  let ψ : Polynomial ℚ →+* Polynomial ℚ :=
    (Polynomial.aeval (R := ℚ) (1 + Polynomial.X : Polynomial ℚ)).toRingHom
  have hψX : ψ Polynomial.X = 1 + Polynomial.X := Polynomial.aeval_X _
  have hψC : ψ.comp Polynomial.C = Polynomial.C := by ext q; simp [ψ]
  have hfe := rightDepthSeriesQ_functional_eq
  rw [rightDepthSeriesQ_def, map_evalOneToC_rightDepthSeries_eq, ← treeEnumSeriesQ_def,
    ← rightDepthSeriesQ_def] at hfe
  have hshift := congrArg (PowerSeries.map ψ) hfe
  have hmapC : PowerSeries.map ψ (PowerSeries.map Polynomial.C treeEnumSeriesQ) =
      PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hψC, Polynomial.algebraMap_eq]
  simp only [map_add, map_mul, map_one, PowerSeries.map_X, PowerSeries.map_C, hψX,
    hmapC, ← rightDepthSeriesShifted_def, ψ] at hshift
  have hcat := congrArg (PowerSeries.map (algebraMap ℚ (Polynomial ℚ)))
    treeEnumSeriesQ_eq_one_add_X_mul_sq
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at hcat
  let f : (Polynomial ℚ)⟦X⟧ := PowerSeries.map (algebraMap ℚ (Polynomial ℚ)) treeEnumSeriesQ
  let u : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X
  have hmul : (1 - PowerSeries.X * PowerSeries.C (1 + Polynomial.X) * f) *
      ((1 - u * (f - 1)) * rightDepthSeriesShifted - f) = 0 := by
    simp only [map_add, map_one]
    linear_combination (1 - u * (f - 1)) * hshift - (1 + u) * hcat
  have hunit : IsUnit (1 - PowerSeries.X * PowerSeries.C (1 + Polynomial.X) * f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

/-! ### Sum-of-jump-distances weight-enumerator $W_4(\mathcal{B}) = K(x, q)$, substitution
identity, and radical formula -/

/-- The sum-of-jump-distances weight $W_4(T) = x^{V(T)} q^{JD(T)}$ in `(Polynomial ℤ)⟦X⟧`. -/
noncomputable def jumpDistWeight (T : BinaryTree Unit) : (Polynomial ℤ)⟦X⟧ :=
  treeMonomial (fun S ↦ Polynomial.X ^ sumJumpDist S) T

/-- Unfolding equation for `jumpDistWeight`. -/
theorem jumpDistWeight_def (T : BinaryTree Unit) :
    jumpDistWeight T = treeMonomial (fun S ↦ Polynomial.X ^ sumJumpDist S) T := rfl

/-- The integer sum-of-jump-distances weight-enumerator $K(x, q) = W_4(\mathcal{B})$ in
`(Polynomial ℤ)⟦X⟧`. -/
noncomputable def jumpDistSeries : (Polynomial ℤ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ sumJumpDist T)

/-- Unfolding equation for `jumpDistSeries`. -/
theorem jumpDistSeries_def :
    jumpDistSeries = treeGeneratingSeries (fun T ↦ Polynomial.X ^ sumJumpDist T) := rfl

/-- The rational sum-of-jump-distances weight-enumerator $K(x, q) = W_4(\mathcal{B})$ in
`(Polynomial ℚ)⟦X⟧`. -/
noncomputable def jumpDistSeriesQ : (Polynomial ℚ)⟦X⟧ :=
  treeGeneratingSeries (fun T ↦ Polynomial.X ^ sumJumpDist T)

/-- Unfolding equation for `jumpDistSeriesQ`. -/
theorem jumpDistSeriesQ_def :
    jumpDistSeriesQ = treeGeneratingSeries (fun T ↦ Polynomial.X ^ sumJumpDist T) := rfl

/-- Casting `jumpDistSeries` to rational coefficients yields `jumpDistSeriesQ`. -/
@[simp, grind =]
theorem map_intCast_jumpDistSeries :
    PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) jumpDistSeries =
      jumpDistSeriesQ := by
  rw [jumpDistSeries_def, jumpDistSeriesQ_def, map_treeGeneratingSeries]
  congr 1; ext T : 1; simp

/-- Unconditional infinite sum $K(x, q) = \sum_{T \in \mathcal{B}} W_4(T)$ in `(Polynomial ℤ)⟦X⟧`.
-/
theorem hasSum_jumpDistWeight : HasSum jumpDistWeight jumpDistSeries :=
  hasSum_treeMonomial (fun T ↦ Polynomial.X ^ sumJumpDist T)

/-- Topological `tsum` identity $\sum'_{T \in \mathcal{B}} W_4(T) = K(x, q)$. -/
theorem tsum_jumpDistWeight : ∑' T : BinaryTree Unit, jumpDistWeight T = jumpDistSeries :=
  tsum_treeMonomial (fun T ↦ Polynomial.X ^ sumJumpDist T)

/-- The constant term of `jumpDistSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jumpDistSeries : PowerSeries.constantCoeff jumpDistSeries = 1 := by
  simp [jumpDistSeries_def]

/-- The constant term of `jumpDistSeriesQ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_jumpDistSeriesQ : PowerSeries.constantCoeff jumpDistSeriesQ = 1 := by
  simp [jumpDistSeriesQ_def]

/-- Substitution identity $K(x, q) = J(q x, 1 / q)$ over `RatFunc ℚ` (`q = RatFunc.X`), derived
from Krandick's identity $JD(T) + D(T) = V(T)$. -/
theorem map_jumpDistSeriesQ_eq_rescale_rightDepthSeriesQ :
    PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) jumpDistSeriesQ =
      PowerSeries.rescale RatFunc.X
        (PowerSeries.map (Polynomial.aeval (RatFunc.X⁻¹)).toRingHom rightDepthSeriesQ) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, jumpDistSeriesQ_def,
    rightDepthSeriesQ_def, coeff_treeGeneratingSeries, coeff_treeGeneratingSeries, map_sum,
    map_sum, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hk : sumJumpDist T + rightLeafDepth T = n :=
    (sumJumpDist_add_rightLeafDepth T).trans (BinaryTree.mem_treesOfNumNodesEq.mp hT)
  have haev :
      (Polynomial.aeval (R := ℚ) (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom Polynomial.X = RatFunc.X⁻¹ :=
    Polynomial.aeval_X _
  rw [map_pow, RatFunc.algebraMap_X, map_pow, haev, inv_pow, ← hk, pow_add,
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero (rightLeafDepth T) RatFunc.X_ne_zero), mul_one]

/-- Division-free radical identity for $K(x, q)$ in `(Polynomial ℚ)⟦X⟧`:
$(\sqrt{-4 q x + 1} - 1 + 2 q) K(x, q) = 2 q$. -/
theorem denom_mul_jumpDistSeriesQ :
    (PowerSeries.posSqrt (-4 * PowerSeries.C Polynomial.X * PowerSeries.X + 1) - 1 +
        2 * PowerSeries.C Polynomial.X) * jumpDistSeriesQ = 2 * PowerSeries.C Polynomial.X := by
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective (PowerSeries.map ι) := fun f g hfg ↦ PowerSeries.ext fun n ↦ by
    have hn := congrArg (PowerSeries.coeff n) hfg; simp only [PowerSeries.coeff_map] at hn
    exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hn
  apply hι_inj
  let θ : Polynomial ℚ →+* RatFunc ℚ :=
    (Polynomial.aeval (R := ℚ) (RatFunc.X⁻¹ : RatFunc ℚ)).toRingHom
  have hθX : θ Polynomial.X = RatFunc.X⁻¹ := Polynomial.aeval_X _
  have hθC : θ.comp (algebraMap ℚ (Polynomial ℚ)) = algebraMap ℚ (RatFunc ℚ) := by
    ext q; simp [θ, Polynomial.algebraMap_eq]
  have hresc_C : ∀ c : RatFunc ℚ,
      PowerSeries.rescale RatFunc.X (PowerSeries.C c) = PowerSeries.C c :=
    fun c ↦ PowerSeries.ext fun n ↦ by cases n <;> simp [PowerSeries.coeff_rescale]
  have hmap_sqrt : PowerSeries.rescale RatFunc.X
      (PowerSeries.map θ (PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)))) =
      PowerSeries.map ι
        (PowerSeries.posSqrt (-4 * PowerSeries.C Polynomial.X * PowerSeries.X + 1)) := by
    have hcomp : PowerSeries.map θ (PowerSeries.map (algebraMap ℚ (Polynomial ℚ))
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X))) =
        PowerSeries.map (algebraMap ℚ (RatFunc ℚ))
          (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) := by
      rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hθC]
    rw [hcomp, PowerSeries.map_posSqrt, PowerSeries.rescale_posSqrt, PowerSeries.map_posSqrt]
    congr 1
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, PowerSeries.map_C,
      PowerSeries.map_X, RatFunc.algebraMap_X, ι]
    apply PowerSeries.ext; intro n; rcases n with _ | _ | _ <;> simp
  have hJ := congrArg (fun F ↦ PowerSeries.rescale RatFunc.X (PowerSeries.map θ F))
    denom_mul_rightDepthSeriesQ
  simp only [map_add, map_sub, map_mul, map_ofNat, PowerSeries.map_C, hθX, hresc_C, hmap_sqrt] at hJ
  rw [map_jumpDistSeriesQ_eq_rescale_rightDepthSeriesQ.symm] at hJ
  have hXinv : (PowerSeries.C RatFunc.X : (RatFunc ℚ)⟦X⟧) * PowerSeries.C RatFunc.X⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.map_C,
    RatFunc.algebraMap_X, ι] at hJ ⊢
  let S : (RatFunc ℚ)⟦X⟧ := PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))
    (PowerSeries.posSqrt (-4 * PowerSeries.C Polynomial.X * PowerSeries.X + 1))
  let K : (RatFunc ℚ)⟦X⟧ := PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) jumpDistSeriesQ
  linear_combination PowerSeries.C RatFunc.X * hJ - (S - 1) * K * hXinv

/-- The denominator $\sqrt{-4 q x + 1} - 1 + 2 q$ of the $K(x, q)$ radical formula is nonzero in
`(RatFunc ℚ)⸨X⸩`. -/
theorem jumpDistDenomLaurent_ne_zero :
    toRatFuncLaurent (PowerSeries.posSqrt (-4 * PowerSeries.C Polynomial.X * PowerSeries.X + 1) - 1
      + 2 * PowerSeries.C Polynomial.X) ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun f ↦ (PowerSeries.constantCoeff f).coeff 1)
    (toRatFuncLaurent_injective (h0.trans toRatFuncLaurent.map_zero.symm))
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.constantCoeff_posSqrt,
    sub_self, zero_add, PowerSeries.constantCoeff_C, map_zero] at hc0
  simp at hc0

/-- Exact fraction radical formula $K(x, q) = \frac{2 q}{\sqrt{-4 q x + 1} - 1 + 2 q}$ in
`(RatFunc ℚ)⸨X⸩`. -/
theorem jumpDistSeriesLaurent_eq_div :
    toRatFuncLaurent jumpDistSeriesQ =
      toRatFuncLaurent (2 * PowerSeries.C Polynomial.X) /
        toRatFuncLaurent (PowerSeries.posSqrt (-4 * PowerSeries.C Polynomial.X * PowerSeries.X + 1)
          - 1 + 2 * PowerSeries.C Polynomial.X) := by
  rw [eq_div_iff jumpDistDenomLaurent_ne_zero]
  have h := congrArg toRatFuncLaurent denom_mul_jumpDistSeriesQ
  rw [map_mul] at h; rw [mul_comm, h]

end Papers.arxiv_2407_12218
