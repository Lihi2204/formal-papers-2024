module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On Generalized
   Bihyperbolic Third-order Jacobsthal Polynomials", arXiv:2404.05738 (v1),
   https://arxiv.org/abs/2404.05738v1, DOI: https://doi.org/10.21136/MB.2024.0037-24. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05738.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Ordinary Generating Function for Generalized Bihyperbolic Third-Order Jacobsthal Polynomials

Formalizes the repaired Ordinary Generating Function Theorem (Section 2, lines 300–331) of
Gamaliel Cerda-Morales, *"On Generalized Bihyperbolic Third-order Jacobsthal Polynomials"*
(`arXiv:2404.05738v1`), in both formal power series and convergent analytic forms.

## Main declarations

* `Papers.arxiv_2404_05738.genFunBihyperbolicJacobsthal`, `genFunNumer`, `genFunDenom`,
  `genFunPaperDenom`: formal ordinary generating function in `PowerSeries (Bihyperbolic R)`,
  repaired numerator and denominator, and printed denominator from the source paper.
* `Papers.arxiv_2404_05738.genFunDenom_mul_genFunBihyperbolicJacobsthal`,
  `genFunBihyperbolicJacobsthal_mul_genFunDenom`, `isUnit_genFunDenom`,
  `genFunBihyperbolicJacobsthal_eq_numer_mul_inv`,
  `genFunBihyperbolicJacobsthal_eq_numer_mul_invOfUnit`: formal power series identities over `R`.
* `Papers.arxiv_2404_05738.genFunNumerEval`, `genFunDenomEval`, `analyticGenFun`: evaluated
  numerator, scalar denominator, and convergent `tsum` generating function in `Bihyperbolic 𝕜`.
* `Papers.arxiv_2404_05738.summable_eval_thirdOrderJacobsthalPoly_add_mul_pow`,
  `summable_coord₀_genBihyperbolicJacobsthal_mul_pow` through
  `summable_coord₃_genBihyperbolicJacobsthal_mul_pow`: coordinate summability on
  `‖t‖ * (3 + ‖x‖) < 1`.
* `Papers.arxiv_2404_05738.summable_linearEquivTuple_genBihyperbolicJacobsthal_mul_pow`,
  `analyticGenFun_eq_symm_tsum`, `genFunDenomEval_ne_zero`,
  `tsum_eval_thirdOrderJacobsthalPoly_mul_pow`, `genFunDenomEval_smul_analyticGenFun`,
  `analyticGenFun_eq_inv_smul_numer`: tuple representation and analytic identities over `𝕜`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2404.05738v1`), Section 2,
lines 300–331 over `[CommRing R]` via `PowerSeries (Bihyperbolic R)` and over
`[NormedField 𝕜] [CompleteSpace 𝕜]` via `tsum`.

## Formalization Notes

In `main.tex` lines 306, 320, and 330, the denominator of
`g_{\mathcal{BJ}}(t; x)` is printed as `1 - (x - 1)t - (x - 1)t^3 - x t^3` instead of
`1 - (x - 1)t - (x - 1)t^2 - x t^3`, whereas the intermediate proof expansions on lines 312–316
compute `(x - 1)t^2 g_{\mathcal{BJ}}(t; x)`. The formal and analytic theorems here use the
repaired denominator `1 - (x - 1)t - (x - 1)t^2 - x t^3`, while `genFunPaperDenom` records the
printed denominator.
-/

@[expose] public section

namespace Papers.arxiv_2404_05738

/-! ### Formal power series generating function -/

/-- Formal ordinary generating function `∑_{n=0}^∞ BJ^{(a,b,c)}_n(x) t^n` in
`PowerSeries (Bihyperbolic R)`. -/
noncomputable def genFunBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) : PowerSeries (Bihyperbolic R) :=
  PowerSeries.mk fun n ↦ genBihyperbolicJacobsthal x a b c n

/-- The `n`-th coefficient of `genFunBihyperbolicJacobsthal x a b c`. -/
@[simp, grind =]
theorem coeff_genFunBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) :
    PowerSeries.coeff n (genFunBihyperbolicJacobsthal x a b c) =
      genBihyperbolicJacobsthal x a b c n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `genFunBihyperbolicJacobsthal x a b c`. -/
@[simp]
theorem constantCoeff_genFunBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) :
    PowerSeries.constantCoeff (genFunBihyperbolicJacobsthal x a b c) =
      genBihyperbolicJacobsthal x a b c 0 :=
  PowerSeries.constantCoeff_mk

/-- Numerator of the ordinary generating function in `PowerSeries (Bihyperbolic R)`:
`BJ_0 + (BJ_1 - (x - 1) • BJ_0) t + (BJ_2 - (x - 1) • BJ_1 - (x - 1) • BJ_0) t^2`. -/
noncomputable def genFunNumer {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) : PowerSeries (Bihyperbolic R) :=
  PowerSeries.C (genBihyperbolicJacobsthal x a b c 0) +
    PowerSeries.C (genBihyperbolicJacobsthal x a b c 1 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 0) * PowerSeries.X +
    PowerSeries.C (genBihyperbolicJacobsthal x a b c 2 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 1 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 0) * PowerSeries.X ^ 2

private lemma coeff_add_three_genFunNumer {R : Type*} [CommRing R] (x : R) (a b c k : ℕ) :
    PowerSeries.coeff (k + 3) (genFunNumer x a b c) = 0 := by
  have h1 : k + 3 ≠ 1 := by omega
  have h2 : k + 3 ≠ 2 := by omega
  simp only [genFunNumer, map_add, PowerSeries.coeff_C, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
    and_false, ↓reduceIte, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, h1, mul_zero, add_zero,
    PowerSeries.coeff_X_pow, h2]

/-- Repaired denominator of the ordinary generating function in `PowerSeries (Bihyperbolic R)`:
`1 - (x - 1) t - (x - 1) t^2 - x t^3`. -/
noncomputable def genFunDenom {R : Type*} [CommRing R] (x : R) :
    PowerSeries (Bihyperbolic R) :=
  1 - PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * PowerSeries.X -
    PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * PowerSeries.X ^ 2 -
    PowerSeries.C (x • (1 : Bihyperbolic R)) * PowerSeries.X ^ 3

/-- Printed denominator `1 - (x - 1) t - (x - 1) t^3 - x t^3` recorded for errata checks. -/
noncomputable def genFunPaperDenom {R : Type*} [CommRing R] (x : R) :
    PowerSeries (Bihyperbolic R) :=
  1 - PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * PowerSeries.X -
    PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * PowerSeries.X ^ 3 -
    PowerSeries.C (x • (1 : Bihyperbolic R)) * PowerSeries.X ^ 3

/-- The constant coefficient of `genFunDenom x` is `1`. -/
@[simp]
theorem constantCoeff_genFunDenom {R : Type*} [CommRing R] (x : R) :
    PowerSeries.constantCoeff (genFunDenom x) = 1 := by
  simp [genFunDenom]

/-- Left-multiplying `genFunBihyperbolicJacobsthal x a b c` by `genFunDenom x` yields
`genFunNumer x a b c`. -/
theorem genFunDenom_mul_genFunBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) :
    genFunDenom x * genFunBihyperbolicJacobsthal x a b c = genFunNumer x a b c := by
  set g := genFunBihyperbolicJacobsthal x a b c
  have hmul : genFunDenom x * g =
      g - PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * (PowerSeries.X * g) -
        PowerSeries.C ((x - 1) • (1 : Bihyperbolic R)) * (PowerSeries.X ^ 2 * g) -
        PowerSeries.C (x • (1 : Bihyperbolic R)) * (PowerSeries.X ^ 3 * g) := by
    simp only [genFunDenom, sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext; intro n; rw [hmul]
  rcases n with n | n
  · simp [g, genFunNumer]
  · rcases n with n | n
    · have h1 : PowerSeries.coeff 1 (genFunNumer x a b c) = genBihyperbolicJacobsthal x a b c 1 -
          (x - 1) • genBihyperbolicJacobsthal x a b c 0 := by
        simp only [genFunNumer, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X, PowerSeries.coeff_X_pow]; norm_num
      rw [h1]; simp [g, PowerSeries.coeff_X_pow_mul']
    · rcases n with n | k
      · change PowerSeries.coeff 2 _ = PowerSeries.coeff 2 _
        have h2 : PowerSeries.coeff 2 (genFunNumer x a b c) =
            genBihyperbolicJacobsthal x a b c 2 - (x - 1) • genBihyperbolicJacobsthal x a b c 1 -
              (x - 1) • genBihyperbolicJacobsthal x a b c 0 := by
          simp only [genFunNumer, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X, PowerSeries.coeff_X_pow]; norm_num
        rw [h2]; simp [g, PowerSeries.coeff_X_pow_mul']
      · simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          coeff_add_three_genFunNumer]
        rw [show k + 3 = (k + 1) + 2 from rfl, PowerSeries.coeff_X_pow_mul g 2 (k + 1),
          show (k + 1) + 2 = k + 3 from rfl, PowerSeries.coeff_X_pow_mul g 3 k]
        simp only [smul_mul_assoc, one_mul, g, coeff_genFunBihyperbolicJacobsthal]
        rw [genBihyperbolicJacobsthal_add_three x a b c k]; abel

/-- Right-multiplying `genFunBihyperbolicJacobsthal x a b c` by `genFunDenom x` yields
`genFunNumer x a b c`. -/
theorem genFunBihyperbolicJacobsthal_mul_genFunDenom {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) :
    genFunBihyperbolicJacobsthal x a b c * genFunDenom x = genFunNumer x a b c := by
  rw [mul_comm, genFunDenom_mul_genFunBihyperbolicJacobsthal]

/-- `genFunDenom x` is a unit in `PowerSeries (Bihyperbolic R)`. -/
theorem isUnit_genFunDenom {R : Type*} [CommRing R] (x : R) :
    IsUnit (genFunDenom x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_genFunDenom]
  exact isUnit_one

/-- Closed-form formal power series generating function for generalized bihyperbolic third-order
Jacobsthal polynomials over any commutative ring `R`. -/
theorem genFunBihyperbolicJacobsthal_eq_numer_mul_inv {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) :
    genFunBihyperbolicJacobsthal x a b c =
      genFunNumer x a b c * ↑(isUnit_genFunDenom x).unit⁻¹ := by
  set u := (isUnit_genFunDenom x).unit
  have hu : (u : PowerSeries (Bihyperbolic R)) = genFunDenom x := IsUnit.unit_spec _
  rw [← genFunDenom_mul_genFunBihyperbolicJacobsthal, ← hu,
    mul_comm (u : PowerSeries (Bihyperbolic R)), mul_assoc, Units.mul_inv, mul_one]

/-- Explicit `PowerSeries.invOfUnit` form of the formal power series generating function. -/
theorem genFunBihyperbolicJacobsthal_eq_numer_mul_invOfUnit {R : Type*} [CommRing R]
    (x : R) (a b c : ℕ) :
    genFunBihyperbolicJacobsthal x a b c =
      genFunNumer x a b c * PowerSeries.invOfUnit (genFunDenom x) 1 := by
  rw [← genFunDenom_mul_genFunBihyperbolicJacobsthal, mul_comm (genFunDenom x), mul_assoc,
    PowerSeries.mul_invOfUnit (genFunDenom x) 1 (by simp), mul_one]

/-- Formal ordinary generating function identity specialized to `bihyperbolicJacobsthal`. -/
theorem genFunDenom_mul_bihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) :
    genFunDenom x * (PowerSeries.mk fun n ↦ bihyperbolicJacobsthal x n) =
      genFunNumer x 1 2 3 :=
  genFunDenom_mul_genFunBihyperbolicJacobsthal x 1 2 3

/-! ### Analytic generating function over a complete normed field -/

/-- Evaluated numerator of the generating function in `Bihyperbolic R`. -/
noncomputable def genFunNumerEval {R : Type*} [CommRing R]
    (x t : R) (a b c : ℕ) : Bihyperbolic R :=
  genBihyperbolicJacobsthal x a b c 0 +
    t • (genBihyperbolicJacobsthal x a b c 1 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 0) +
    t ^ 2 • (genBihyperbolicJacobsthal x a b c 2 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 1 -
      (x - 1) • genBihyperbolicJacobsthal x a b c 0)

/-- Evaluated scalar denominator `1 - (x - 1) * t - (x - 1) * t^2 - x * t^3`. -/
def genFunDenomEval {R : Type*} [CommRing R] (x t : R) : R :=
  1 - (x - 1) * t - (x - 1) * t ^ 2 - x * t ^ 3

/-- Convergent analytic ordinary generating function `∑_{n=0}^∞ t^n • BJ^{(a,b,c)}_n(x)`
defined coordinatewise in `Bihyperbolic 𝕜`. -/
noncomputable def analyticGenFun {𝕜 : Type*} [NormedField 𝕜]
    (x t : 𝕜) (a b c : ℕ) : Bihyperbolic 𝕜 :=
  Bihyperbolic.mk₄
    (∑' n : ℕ, t ^ n * Bihyperbolic.coord₀ (genBihyperbolicJacobsthal x a b c n))
    (∑' n : ℕ, t ^ n * Bihyperbolic.coord₁ (genBihyperbolicJacobsthal x a b c n))
    (∑' n : ℕ, t ^ n * Bihyperbolic.coord₂ (genBihyperbolicJacobsthal x a b c n))
    (∑' n : ℕ, t ^ n * Bihyperbolic.coord₃ (genBihyperbolicJacobsthal x a b c n))

/-- Zeroth coordinate of `analyticGenFun x t a b c`. -/
@[simp, grind =]
theorem coord₀_analyticGenFun {𝕜 : Type*} [NormedField 𝕜] (x t : 𝕜) (a b c : ℕ) :
    Bihyperbolic.coord₀ (analyticGenFun x t a b c) =
      ∑' n : ℕ, t ^ n * Bihyperbolic.coord₀ (genBihyperbolicJacobsthal x a b c n) := rfl

/-- First coordinate of `analyticGenFun x t a b c`. -/
@[simp, grind =]
theorem coord₁_analyticGenFun {𝕜 : Type*} [NormedField 𝕜] (x t : 𝕜) (a b c : ℕ) :
    Bihyperbolic.coord₁ (analyticGenFun x t a b c) =
      ∑' n : ℕ, t ^ n * Bihyperbolic.coord₁ (genBihyperbolicJacobsthal x a b c n) := rfl

/-- Second coordinate of `analyticGenFun x t a b c`. -/
@[simp, grind =]
theorem coord₂_analyticGenFun {𝕜 : Type*} [NormedField 𝕜] (x t : 𝕜) (a b c : ℕ) :
    Bihyperbolic.coord₂ (analyticGenFun x t a b c) =
      ∑' n : ℕ, t ^ n * Bihyperbolic.coord₂ (genBihyperbolicJacobsthal x a b c n) := rfl

/-- Third coordinate of `analyticGenFun x t a b c`. -/
@[simp, grind =]
theorem coord₃_analyticGenFun {𝕜 : Type*} [NormedField 𝕜] (x t : 𝕜) (a b c : ℕ) :
    Bihyperbolic.coord₃ (analyticGenFun x t a b c) =
      ∑' n : ℕ, t ^ n * Bihyperbolic.coord₃ (genBihyperbolicJacobsthal x a b c n) := rfl

private lemma norm_eval_thirdOrderJacobsthalPoly_le {𝕜 : Type*} [NormedField 𝕜]
    (x : 𝕜) (n : ℕ) :
    ‖(Polynomial.thirdOrderJacobsthalPoly 𝕜 n).eval x‖ ≤ (3 + ‖x‖) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Polynomial.thirdOrderJacobsthalPoly_one, Polynomial.eval_one, norm_one, pow_one]
    linarith [norm_nonneg x]
  | more n ih0 ih1 =>
    rw [Polynomial.eval_thirdOrderJacobsthalPoly_add_two]
    set R := 3 + ‖x‖
    have hxR : ‖x‖ ≤ R := le_add_of_nonneg_left (by norm_num)
    calc ‖-(Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + 1)).eval x -
          (Polynomial.thirdOrderJacobsthalPoly 𝕜 n).eval x + x ^ (n + 1)‖
        ≤ ‖-(Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + 1)).eval x -
            (Polynomial.thirdOrderJacobsthalPoly 𝕜 n).eval x‖ + ‖x ^ (n + 1)‖ := norm_add_le _ _
      _ ≤ (‖(Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + 1)).eval x‖ +
            ‖(Polynomial.thirdOrderJacobsthalPoly 𝕜 n).eval x‖) + ‖x‖ ^ (n + 1) := by
          rw [norm_pow, ← norm_neg ((Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + 1)).eval x)]
          gcongr; exact norm_sub_le _ _
      _ ≤ R ^ (n + 1) + R ^ n + R ^ (n + 1) := by gcongr
      _ = (2 * R + 1) * R ^ n := by ring
      _ ≤ R ^ 2 * R ^ n := by gcongr; nlinarith [norm_nonneg x]
      _ = R ^ (n + 2) := by ring

/-- Summability of `t ^ n * J^{(3)}_{n + k}(x)` over a complete normed field `𝕜` whenever
`‖t‖ * (3 + ‖x‖) < 1`. -/
theorem summable_eval_thirdOrderJacobsthalPoly_add_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ t ^ n * (Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + k)).eval x := by
  set r := ‖t‖ * (3 + ‖x‖)
  have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg t) (by positivity)
  refine ((summable_geometric_of_lt_one hr0 ht).mul_left ((3 + ‖x‖) ^ k)).of_norm_bounded
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖t‖ ^ n * ‖(Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + k)).eval x‖
      ≤ ‖t‖ ^ n * (3 + ‖x‖) ^ (n + k) := by
        gcongr; exact norm_eval_thirdOrderJacobsthalPoly_le x (n + k)
    _ = (3 + ‖x‖) ^ k * r ^ n := by rw [pow_add, mul_pow]; ring

/-- Summability of the zeroth coordinate series of `analyticGenFun`. -/
theorem summable_coord₀_genBihyperbolicJacobsthal_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    Summable fun n : ℕ ↦ t ^ n * Bihyperbolic.coord₀ (genBihyperbolicJacobsthal x a b c n) := by
  simpa using summable_eval_thirdOrderJacobsthalPoly_add_mul_pow ht 0

/-- Summability of the first coordinate series of `analyticGenFun`. -/
theorem summable_coord₁_genBihyperbolicJacobsthal_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    Summable fun n : ℕ ↦ t ^ n * Bihyperbolic.coord₁ (genBihyperbolicJacobsthal x a b c n) :=
  summable_eval_thirdOrderJacobsthalPoly_add_mul_pow ht a

/-- Summability of the second coordinate series of `analyticGenFun`. -/
theorem summable_coord₂_genBihyperbolicJacobsthal_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    Summable fun n : ℕ ↦ t ^ n * Bihyperbolic.coord₂ (genBihyperbolicJacobsthal x a b c n) :=
  summable_eval_thirdOrderJacobsthalPoly_add_mul_pow ht b

/-- Summability of the third coordinate series of `analyticGenFun`. -/
theorem summable_coord₃_genBihyperbolicJacobsthal_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    Summable fun n : ℕ ↦ t ^ n * Bihyperbolic.coord₃ (genBihyperbolicJacobsthal x a b c n) :=
  summable_eval_thirdOrderJacobsthalPoly_add_mul_pow ht c

/-- Summability in `Fin 4 → 𝕜` via `Bihyperbolic.linearEquivTuple`. -/
theorem summable_linearEquivTuple_genBihyperbolicJacobsthal_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    Summable fun n : ℕ ↦
      t ^ n • Bihyperbolic.linearEquivTuple (R := 𝕜) (genBihyperbolicJacobsthal x a b c n) := by
  rw [Pi.summable]; intro i; fin_cases i
  · exact summable_coord₀_genBihyperbolicJacobsthal_mul_pow ht a b c
  · exact summable_coord₁_genBihyperbolicJacobsthal_mul_pow ht a b c
  · exact summable_coord₂_genBihyperbolicJacobsthal_mul_pow ht a b c
  · exact summable_coord₃_genBihyperbolicJacobsthal_mul_pow ht a b c

/-- `analyticGenFun x t a b c` agrees with the `tsum` in `Fin 4 → 𝕜` transported along
`Bihyperbolic.linearEquivTuple`. -/
theorem analyticGenFun_eq_symm_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    analyticGenFun x t a b c =
      (Bihyperbolic.linearEquivTuple (R := 𝕜)).symm
        (∑' n : ℕ,
          t ^ n •
            Bihyperbolic.linearEquivTuple (R := 𝕜) (genBihyperbolicJacobsthal x a b c n)) := by
  have hs := summable_linearEquivTuple_genBihyperbolicJacobsthal_mul_pow ht a b c
  ext <;> simp only [coord₀_analyticGenFun, coord₁_analyticGenFun, coord₂_analyticGenFun,
    coord₃_analyticGenFun, Bihyperbolic.linearEquivTuple_symm_apply, Bihyperbolic.coord₀_mk₄,
    Bihyperbolic.coord₁_mk₄, Bihyperbolic.coord₂_mk₄, Bihyperbolic.coord₃_mk₄,
    Pi.tsum_apply hs, Pi.smul_apply, smul_eq_mul] <;> rfl

/-- Non-vanishing of `genFunDenomEval x t` on the convergence disk `‖t‖ * (3 + ‖x‖) < 1`. -/
theorem genFunDenomEval_ne_zero {𝕜 : Type*} [NormedField 𝕜]
    {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) : genFunDenomEval x t ≠ 0 := by
  set r := ‖t‖; set a := ‖x‖
  have hr : 0 ≤ r := norm_nonneg t; have ha : 0 ≤ a := norm_nonneg x
  have hr3 : 3 * r < 1 := (by nlinarith); have har1 : a * r ≤ 1 := (by linarith)
  have har2 : a * r ^ 2 ≤ r := (by nlinarith); have har3 : a * r ^ 3 ≤ r ^ 2 := (by nlinarith)
  have hr2 : 2 * r ^ 2 ≤ r := by nlinarith
  have hx1 : ‖x - 1‖ ≤ a + 1 := by simpa [a] using norm_sub_le x 1
  have hnorm : ‖(x - 1) * t + (x - 1) * t ^ 2 + x * t ^ 3‖ < 1 := by
    calc ‖(x - 1) * t + (x - 1) * t ^ 2 + x * t ^ 3‖
        ≤ ‖(x - 1) * t + (x - 1) * t ^ 2‖ + ‖x * t ^ 3‖ := norm_add_le _ _
      _ ≤ (‖(x - 1) * t‖ + ‖(x - 1) * t ^ 2‖) + ‖x‖ * ‖t ^ 3‖ := by
          gcongr; exacts [norm_add_le _ _, norm_mul_le _ _]
      _ ≤ ((a + 1) * r + (a + 1) * r ^ 2) + a * r ^ 3 := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]; gcongr
      _ < 1 := by linarith
  intro h0
  have h1 : (x - 1) * t + (x - 1) * t ^ 2 + x * t ^ 3 = 1 := by
    unfold genFunDenomEval at h0; linear_combination -h0
  rw [h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm

private lemma genFunDenomEval_mul_tsum_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (k : ℕ) :
    genFunDenomEval x t *
        (∑' n : ℕ, t ^ n * (Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + k)).eval x) =
      (Polynomial.thirdOrderJacobsthalPoly 𝕜 k).eval x +
        ((Polynomial.thirdOrderJacobsthalPoly 𝕜 (k + 1)).eval x -
          (x - 1) * (Polynomial.thirdOrderJacobsthalPoly 𝕜 k).eval x) * t +
        ((Polynomial.thirdOrderJacobsthalPoly 𝕜 (k + 2)).eval x -
          (x - 1) * (Polynomial.thirdOrderJacobsthalPoly 𝕜 (k + 1)).eval x -
          (x - 1) * (Polynomial.thirdOrderJacobsthalPoly 𝕜 k).eval x) * t ^ 2 := by
  let u : ℕ → 𝕜 := fun n ↦ (Polynomial.thirdOrderJacobsthalPoly 𝕜 (n + k)).eval x
  have hs : ∀ m : ℕ, Summable fun n : ℕ ↦ t ^ n * u (n + m) := fun m ↦ by
    simpa only [u, Nat.add_right_comm, Nat.add_assoc] using
      summable_eval_thirdOrderJacobsthalPoly_add_mul_pow ht (k + m)
  have hshift : ∀ m : ℕ,
      (∑' n, t ^ n * u (n + m)) = u m + t * ∑' n, t ^ n * u (n + (m + 1)) := fun m ↦ by
    rw [(hs m).tsum_eq_zero_add, zero_add, pow_zero, one_mul, ← (hs (m + 1)).tsum_mul_left t]
    congr 1; exact tsum_congr fun n ↦ by rw [pow_succ', mul_assoc, Nat.add_assoc, Nat.add_comm 1 m]
  have hterm : (fun n : ℕ ↦ t ^ n * u (n + 3)) =
      fun n : ℕ ↦ (x - 1) * (t ^ n * u (n + 2)) + (x - 1) * (t ^ n * u (n + 1)) +
        x * (t ^ n * u (n + 0)) := by
    ext n
    have hpoly := congrArg (Polynomial.eval x)
      (Polynomial.thirdOrderJacobsthalPoly_add_three 𝕜 (n + k))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hpoly
    rw [show u (n + 3) = (x - 1) * u (n + 2) + (x - 1) * u (n + 1) + x * u (n + 0) by
      simpa only [u, Nat.add_right_comm, add_zero] using hpoly]
    ring
  have hrec : (∑' n, t ^ n * u (n + 3)) =
      (x - 1) * (∑' n, t ^ n * u (n + 2)) + (x - 1) * (∑' n, t ^ n * u (n + 1)) +
        x * (∑' n, t ^ n * u (n + 0)) := by
    rw [hterm,
      (((hs 2).mul_left (x - 1)).add ((hs 1).mul_left (x - 1))).tsum_add ((hs 0).mul_left x),
      ((hs 2).mul_left (x - 1)).tsum_add ((hs 1).mul_left (x - 1)),
      (hs 2).tsum_mul_left, (hs 1).tsum_mul_left, (hs 0).tsum_mul_left]
  have halg : genFunDenomEval x t * (∑' n, t ^ n * u (n + 0)) =
      u 0 + (u 1 - (x - 1) * u 0) * t + (u 2 - (x - 1) * u 1 - (x - 1) * u 0) * t ^ 2 := by
    unfold genFunDenomEval
    linear_combination (1 - (x - 1) * t - (x - 1) * t ^ 2) * hshift 0 +
      (t - (x - 1) * t ^ 2) * hshift 1 + t ^ 2 * hshift 2 + t ^ 3 * hrec
  simpa only [u, Nat.add_comm _ k, add_zero] using halg

/-- Analytic generating function identity for the scalar third-order Jacobsthal polynomials
over a complete normed field `𝕜`. -/
theorem tsum_eval_thirdOrderJacobsthalPoly_mul_pow {𝕜 : Type*}
    [NormedField 𝕜] [CompleteSpace 𝕜] {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) :
    ∑' n : ℕ, t ^ n * (Polynomial.thirdOrderJacobsthalPoly 𝕜 n).eval x =
      t / genFunDenomEval x t := by
  have h := genFunDenomEval_mul_tsum_shift ht 0
  simp only [add_zero, zero_add, Polynomial.thirdOrderJacobsthalPoly_zero, Polynomial.eval_zero,
    Polynomial.thirdOrderJacobsthalPoly_one, Polynomial.eval_one,
    Polynomial.thirdOrderJacobsthalPoly_two, Polynomial.eval_sub, Polynomial.eval_X, mul_zero,
    sub_zero, one_mul, add_zero] at h
  rw [mul_one, sub_self, zero_mul, add_zero] at h
  exact eq_div_of_mul_eq (genFunDenomEval_ne_zero ht) (by rw [mul_comm]; exact h)

/-- Cleared-denominator analytic generating function identity in `Bihyperbolic 𝕜`. -/
theorem genFunDenomEval_smul_analyticGenFun {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    genFunDenomEval x t • analyticGenFun x t a b c = genFunNumerEval x t a b c := by
  ext
  · simpa [genFunNumerEval, smul_eq_mul, mul_comm t, mul_comm (t ^ 2)] using
      genFunDenomEval_mul_tsum_shift ht 0
  · simpa [genFunNumerEval, smul_eq_mul, Nat.add_comm 1, Nat.add_comm 2,
      mul_comm t, mul_comm (t ^ 2)] using genFunDenomEval_mul_tsum_shift ht a
  · simpa [genFunNumerEval, smul_eq_mul, Nat.add_comm 1, Nat.add_comm 2,
      mul_comm t, mul_comm (t ^ 2)] using genFunDenomEval_mul_tsum_shift ht b
  · simpa [genFunNumerEval, smul_eq_mul, Nat.add_comm 1, Nat.add_comm 2,
      mul_comm t, mul_comm (t ^ 2)] using genFunDenomEval_mul_tsum_shift ht c

/-- Rational-function analytic generating function identity in `Bihyperbolic 𝕜`. -/
theorem analyticGenFun_eq_inv_smul_numer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x t : 𝕜} (ht : ‖t‖ * (3 + ‖x‖) < 1) (a b c : ℕ) :
    analyticGenFun x t a b c = (genFunDenomEval x t)⁻¹ • genFunNumerEval x t a b c := by
  have hne : genFunDenomEval x t ≠ 0 := genFunDenomEval_ne_zero ht
  rw [← genFunDenomEval_smul_analyticGenFun ht a b c, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Papers.arxiv_2404_05738
