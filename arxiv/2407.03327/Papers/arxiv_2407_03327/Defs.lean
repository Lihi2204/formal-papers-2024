module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.Subtype

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Core Carriers and Problem Definitions for Optimal Bivariate Mixed Differentiation

Develops the orthonormal univariate and tensor-product Legendre polynomial bases, the concrete
function spaces $L_2(Q)$ and $C(Q)$ on the unit square $Q = [-1, 1]^2$, the $\ell_p$ sequence
perturbation model, the anisotropic smoothness space and unit-ball class $L^\mu_{s,2}(Q)$, the
high-order mixed derivative operator $f^{(r,r)}$, the hyperbolic-cross and box truncation methods
$\mathcal{D}_\Omega^{(r,r)}$ and $\mathcal{D}_n^{(r,r)}$, and the Galerkin information-based
complexity (IBC) worst-case error $\varepsilon_\delta$ and minimal radius $R_{N,\delta}^{(r,r)}$
in Lean with standard axioms.

## Main declarations

* **Orthonormal Legendre polynomials and derivatives**:
  `Papers.arxiv_2407_03327.legendreOrthonormalPoly`,
  `Papers.arxiv_2407_03327.legendreOrthonormalPoly_rodrigues`,
  `Papers.arxiv_2407_03327.abs_eval_legendreOrthonormalPoly_le`,
  `Papers.arxiv_2407_03327.integral_eval_legendreOrthonormalPoly_mul`,
  `Papers.arxiv_2407_03327.legendreDerivFun`,
  `Papers.arxiv_2407_03327.legendreDerivFun_self`.
* **Function spaces $L_2(Q)$ and $C(Q)$ and tensor-Legendre Hilbert basis**:
  `Papers.arxiv_2407_03327.IntervalIcc`, `Papers.arxiv_2407_03327.UnitSquare`,
  `Papers.arxiv_2407_03327.intervalMeasure`, `Papers.arxiv_2407_03327.squareMeasure`,
  `Papers.arxiv_2407_03327.L2Square`, `Papers.arxiv_2407_03327.ContSquare`,
  `Papers.arxiv_2407_03327.contToL2`, `Papers.arxiv_2407_03327.legendreHilbertBasis`,
  `Papers.arxiv_2407_03327.tensorLegendreHilbertBasis`,
  `Papers.arxiv_2407_03327.fourierLegendreCoeff`,
  `Papers.arxiv_2407_03327.norm_sq_eq_tsum_fourierLegendreCoeff`,
  `Papers.arxiv_2407_03327.tensorLegendreDerivC`,
  `Papers.arxiv_2407_03327.tensorLegendreDerivL2`.
* **Perturbation model and smoothness class $L^\mu_{s,2}(Q)$**:
  `Papers.arxiv_2407_03327.ellPNorm`, `Papers.arxiv_2407_03327.IsDeltaPerturbation`,
  `Papers.arxiv_2407_03327.barNat`, `Papers.arxiv_2407_03327.MemSmoothnessSpace`,
  `Papers.arxiv_2407_03327.smoothnessNorm`, `Papers.arxiv_2407_03327.InSmoothnessUnitBall`.
* **Mixed derivative series, truncation operators, and minimal radius of Galerkin information**:
  `Papers.arxiv_2407_03327.hyperbolicCross`, `Papers.arxiv_2407_03327.boxDomain`,
  `Papers.arxiv_2407_03327.truncationMethodC`, `Papers.arxiv_2407_03327.truncationMethodL2`,
  `Papers.arxiv_2407_03327.hcTruncationC`, `Papers.arxiv_2407_03327.hcTruncationL2`,
  `Papers.arxiv_2407_03327.mixedDerivC`, `Papers.arxiv_2407_03327.mixedDerivL2`,
  `Papers.arxiv_2407_03327.AdmissibleDomain`, `Papers.arxiv_2407_03327.galerkinInfo`,
  `Papers.arxiv_2407_03327.algoErrorL2`, `Papers.arxiv_2407_03327.algoErrorC`,
  `Papers.arxiv_2407_03327.minimalRadiusL2`, `Papers.arxiv_2407_03327.minimalRadiusC`,
  `Papers.arxiv_2407_03327.constTilde`, `Papers.arxiv_2407_03327.constLine`,
  `Papers.arxiv_2407_03327.constDoubleLine`,
  `Papers.arxiv_2407_03327.truncationAlgoC`, `Papers.arxiv_2407_03327.truncationAlgoL2`,
  `Papers.arxiv_2407_03327.minimalRadiusC_ge_of_two_point`,
  `Papers.arxiv_2407_03327.minimalRadiusL2_ge_of_two_point`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex`, Section 1 (pp. 2–5,
  eqs. `(1.1)`–`(1.3)`), Section 2 (p. 5, eq. `(2.1)` and Remark 2.4), and Section 4 (pp. 15–18,
  eqs. `(4.1)`–`(4.3)` and Theorem 4.3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_03327

open MeasureTheory PaperLib PaperLib.Polynomial Polynomial Set
open scoped ENNReal Nat Polynomial

/-! ### 1. Orthonormal Univariate Legendre Polynomials and Derivatives -/

/-- The `k`-th orthonormal Legendre polynomial $\varphi_k \in \mathbb{R}[X]$ on $[-1, 1]$,
normalized so that $\int_{-1}^1 \varphi_k(t) \varphi_j(t)\,dt = \delta_{k,j}$. -/
noncomputable def legendreOrthonormalPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) * (Polynomial.legendre k).map (algebraMap ℚ ℝ)

/-- Definitional unfolding of `legendreOrthonormalPoly`. -/
theorem legendreOrthonormalPoly_def (k : ℕ) :
    legendreOrthonormalPoly k =
      Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) *
        (Polynomial.legendre k).map (algebraMap ℚ ℝ) := rfl

/-- Pointwise evaluation formula for `legendreOrthonormalPoly`. -/
@[simp, grind =]
theorem eval_legendreOrthonormalPoly (k : ℕ) (t : ℝ) :
    (legendreOrthonormalPoly k).eval t =
      Real.sqrt ((k : ℝ) + 1 / 2) * aeval t (Polynomial.legendre k) := by
  rw [legendreOrthonormalPoly_def, eval_mul, eval_C, eval_map, aeval_def]

/-- The degree-zero orthonormal Legendre polynomial is the constant $\sqrt{1/2}$. -/
@[simp, grind =]
theorem legendreOrthonormalPoly_zero :
    legendreOrthonormalPoly 0 = Polynomial.C (Real.sqrt (1 / 2)) := by
  simp [legendreOrthonormalPoly_def]

/-- Agreement of `legendreOrthonormalPoly k` with `Polynomial.orthonormalJacobiPoly 0 0 k`. -/
theorem legendreOrthonormalPoly_eq_orthonormalJacobiPoly (k : ℕ) :
    legendreOrthonormalPoly k = Polynomial.orthonormalJacobiPoly 0 0 k := by
  rw [legendreOrthonormalPoly_def, Polynomial.orthonormalJacobiPoly_def,
    Polynomial.legendre_map_eq_jacobiPoly ℝ k, Polynomial.jacobiNormSq_zero_zero]
  congr 2
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), inv_div,
    show (2 * (k : ℝ) + 1) = 2 * ((k : ℝ) + 1 / 2) by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]

/-- Every orthonormal Legendre polynomial is nonzero. -/
theorem legendreOrthonormalPoly_ne_zero (k : ℕ) : legendreOrthonormalPoly k ≠ 0 := by
  rw [legendreOrthonormalPoly_eq_orthonormalJacobiPoly]
  exact Polynomial.orthonormalJacobiPoly_ne_zero neg_one_lt_zero neg_one_lt_zero k

/-- Exact degree of `legendreOrthonormalPoly k` in `WithBot ℕ`. -/
@[simp]
theorem degree_legendreOrthonormalPoly (k : ℕ) :
    (legendreOrthonormalPoly k).degree = (k : WithBot ℕ) := by
  rw [legendreOrthonormalPoly_eq_orthonormalJacobiPoly]
  exact Polynomial.degree_orthonormalJacobiPoly neg_one_lt_zero neg_one_lt_zero k

/-- Exact natural degree of `legendreOrthonormalPoly k`. -/
@[simp]
theorem natDegree_legendreOrthonormalPoly (k : ℕ) :
    (legendreOrthonormalPoly k).natDegree = k := by
  rw [legendreOrthonormalPoly_eq_orthonormalJacobiPoly]
  exact Polynomial.natDegree_orthonormalJacobiPoly neg_one_lt_zero neg_one_lt_zero k

/-- Endpoint value $\varphi_k(1) = \sqrt{k + 1/2}$. -/
@[grind =]
theorem eval_one_legendreOrthonormalPoly (k : ℕ) :
    (legendreOrthonormalPoly k).eval 1 = Real.sqrt ((k : ℝ) + 1 / 2) := by
  simp [eval_legendreOrthonormalPoly]

/-- Endpoint value $\varphi_k(-1) = (-1)^k \sqrt{k + 1/2}$. -/
@[grind =]
theorem eval_neg_one_legendreOrthonormalPoly (k : ℕ) :
    (legendreOrthonormalPoly k).eval (-1) = (-1 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [eval_legendreOrthonormalPoly, Polynomial.aeval_neg_one_legendre, mul_comm]

/-- Rodrigues formula for the orthonormal Legendre polynomial:
$\varphi_k(X) = \sqrt{k + 1/2}\,(2^k k!)^{-1} \frac{d^k}{dX^k}[(X^2 - 1)^k]$. -/
theorem legendreOrthonormalPoly_rodrigues (k : ℕ) :
    legendreOrthonormalPoly k =
      Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2) * (2 ^ k * (k ! : ℝ))⁻¹) *
        Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k) := by
  have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (Polynomial.legendre_eq_rodrigues k)
  simp only [Polynomial.map_mul, Polynomial.map_C, ← Polynomial.iterate_derivative_map,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_inv₀,
    map_mul, map_pow, map_ofNat, map_natCast] at hmap
  rw [legendreOrthonormalPoly_def, hmap, ← mul_assoc, ← Polynomial.C_mul]

private theorem abs_aeval_legendre_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |aeval t (Polynomial.legendre k)| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, |aeval s (Polynomial.legendre k)| ≤ 1 by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [Polynomial.aeval_neg_legendre, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul] at hneg
  intro s hs
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  let P : ℝ[X] := (Polynomial.legendre k).map (algebraMap ℚ ℝ)
  let P' : ℝ[X] := Polynomial.derivative P
  let E : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * (P'.eval x) ^ 2 + (k : ℝ) * (k + 1) * (P.eval x) ^ 2
  have hP_eval (x : ℝ) : P.eval x = aeval x (Polynomial.legendre k) := by rw [eval_map, aeval_def]
  have hderiv (x : ℝ) : HasDerivAt E (2 * x * (P'.eval x) ^ 2) x := by
    refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
      (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul ((P'.hasDerivAt x).pow 2)).add
      (((P.hasDerivAt x).pow 2).const_mul ((k : ℝ) * (k + 1)))).congr_deriv ?_
    have hode_q := Polynomial.one_sub_X_sq_mul_iterate_derivative_legendre k
    rw [Function.iterate_succ_apply', Function.iterate_one] at hode_q
    have hode_map := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hode_q
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_zero, Polynomial.map_X, Polynomial.map_C,
      ← Polynomial.derivative_map] at hode_map
    have h2 : algebraMap ℚ ℝ 2 = 2 := map_ofNat _ 2
    have hk : algebraMap ℚ ℝ ((k : ℚ) * (k + 1)) = (k : ℝ) * ((k : ℝ) + 1) := by
      simp only [map_mul, map_add, map_natCast, map_one]
    rw [h2, hk] at hode_map
    have hode := congrArg (eval x) hode_map
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C,
      eval_zero] at hode
    change (1 - x ^ 2) * P'.derivative.eval x - 2 * x * P'.eval x +
      (k : ℝ) * (k + 1) * P.eval x = 0 at hode
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination 2 * P'.eval x * hode
  have hEs : E s ≤ E 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x).deriv, interior_Icc] at *; have := hx.1; positivity)
    hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hE1 : E 1 = (k : ℝ) * (k + 1) := by dsimp [E]; rw [hP_eval 1, aeval_one_legendre]; ring
  have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
    mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  have hk_pos : (0 : ℝ) < (k : ℝ) * (k + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
  rw [← hP_eval s]
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [hEs, hE1, hterm, hk_pos])

/-- Uniform bound $|\varphi_k(t)| \le \sqrt{k + 1/2}$ on $[-1, 1]$. -/
theorem abs_eval_legendreOrthonormalPoly_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendreOrthonormalPoly k).eval t| ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [eval_legendreOrthonormalPoly, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_aeval_legendre_le_one k ht)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Interval-integral orthonormality of `legendreOrthonormalPoly` on $[-1, 1]$. -/
theorem integral_eval_legendreOrthonormalPoly_mul (k j : ℕ) :
    (∫ t in (-1 : ℝ)..1,
      (legendreOrthonormalPoly k).eval t * (legendreOrthonormalPoly j).eval t) =
      if k = j then 1 else 0 := by
  have hfun : (fun t : ℝ ↦
      (legendreOrthonormalPoly k).eval t * (legendreOrthonormalPoly j).eval t) =
      fun t : ℝ ↦ (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2)) *
        (aeval t (Polynomial.legendre k) * aeval t (Polynomial.legendre j)) := by
    ext t; simp only [eval_legendreOrthonormalPoly]; ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul]
  split_ifs with hkj
  · subst hkj
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [Real.mul_self_sqrt hpos.le]; field_simp [hden]
  · simp

/-- The `r`-th derivative $\varphi_k^{(r)}(t)$ of the `k`-th orthonormal Legendre polynomial. -/
noncomputable def legendreDerivFun (r k : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.derivative^[r] (legendreOrthonormalPoly k)).eval t

/-- Definitional unfolding of `legendreDerivFun`. -/
theorem legendreDerivFun_def (r k : ℕ) (t : ℝ) :
    legendreDerivFun r k t = (Polynomial.derivative^[r] (legendreOrthonormalPoly k)).eval t := rfl

/-- For `r = 0`, `legendreDerivFun 0 k t` reduces to `(legendreOrthonormalPoly k).eval t`. -/
@[simp, grind =]
theorem legendreDerivFun_zero (k : ℕ) (t : ℝ) :
    legendreDerivFun 0 k t = (legendreOrthonormalPoly k).eval t := rfl

/-- When `k < r`, the `r`-th derivative $\varphi_k^{(r)}$ vanishes identically. -/
@[simp, grind =]
theorem legendreDerivFun_eq_zero_of_lt {r k : ℕ} (hkr : k < r) (t : ℝ) :
    legendreDerivFun r k t = 0 := by
  rw [legendreDerivFun_def, Polynomial.iterate_derivative_eq_zero]
  · simp
  · rwa [natDegree_legendreOrthonormalPoly]

/-- Every derivative function `legendreDerivFun r k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_legendreDerivFun (r k : ℕ) : Continuous (legendreDerivFun r k) :=
  (Polynomial.derivative^[r] (legendreOrthonormalPoly k)).continuous

/-- Exact constant value of the diagonal `r`-th derivative $\varphi_r^{(r)}(t)$ in terms of
$\varphi_0(t)$:
$\varphi_r^{(r)}(t) = \frac{\sqrt{r + 1/2}}{2^{r - 1/2}} \frac{(2r)!}{r!} \varphi_0(t)$. -/
theorem legendreDerivFun_self (r : ℕ) (t : ℝ) :
    legendreDerivFun r r t =
      (Real.sqrt ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ ((r : ℝ) - 1 / 2)) *
        (((2 * r)! : ℝ) / (r ! : ℝ)) * (legendreOrthonormalPoly 0).eval t := by
  let P : ℝ[X] := legendreOrthonormalPoly r
  have hdeg0 : (Polynomial.derivative^[r] P).natDegree = 0 := by
    have hle := Polynomial.natDegree_iterate_derivative P r
    rw [show P.natDegree = r from natDegree_legendreOrthonormalPoly r, Nat.sub_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hiter : Polynomial.derivative^[r] P = Polynomial.C ((r ! : ℝ) * P.leadingCoeff) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, ← natDegree_legendreOrthonormalPoly r,
      Polynomial.coeff_natDegree]
  have hlc_map : ((Polynomial.legendre r).map (algebraMap ℚ ℝ)).leadingCoeff =
      ((2 * r).choose r : ℝ) / 2 ^ r := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)),
      Polynomial.leadingCoeff_legendre]
    simp
  have hlc : P.leadingCoeff =
      Real.sqrt ((r : ℝ) + 1 / 2) * (((2 * r).choose r : ℝ) / 2 ^ r) := by
    dsimp [P]
    rw [legendreOrthonormalPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hlc_map]
  have hchoose : (r ! : ℝ) * ((2 * r).choose r : ℝ) = ((2 * r)! : ℝ) / (r ! : ℝ) := by
    have hnat : (2 * r).choose r * r ! * r ! = (2 * r)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left r two_pos)
      rwa [show 2 * r - r = r by omega] at h
    have hcast : ((2 * r).choose r : ℝ) * (r ! : ℝ) * (r ! : ℝ) = ((2 * r)! : ℝ) := by
      exact_mod_cast hnat
    have hrfac : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    field_simp [hrfac]; linarith
  have hpow : (2 : ℝ) ^ ((r : ℝ) - 1 / 2) * Real.sqrt 2 = (2 : ℝ) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos,
      show (r : ℝ) - 1 / 2 + 1 / 2 = (r : ℝ) by ring, Real.rpow_natCast]
  have hphi0 : (legendreOrthonormalPoly 0).eval t = (Real.sqrt 2)⁻¹ := by
    rw [legendreOrthonormalPoly_zero, eval_C, one_div, Real.sqrt_inv]
  rw [legendreDerivFun_def, show legendreOrthonormalPoly r = P from rfl, hiter, eval_C, hlc,
    hphi0]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have h2rpow : (2 : ℝ) ^ ((r : ℝ) - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  calc (r ! : ℝ) * (Real.sqrt ((r : ℝ) + 1 / 2) * (((2 * r).choose r : ℝ) / 2 ^ r))
      = Real.sqrt ((r : ℝ) + 1 / 2) * ((r ! : ℝ) * ((2 * r).choose r : ℝ)) / (2 : ℝ) ^ r := by
          ring
    _ = Real.sqrt ((r : ℝ) + 1 / 2) * (((2 * r)! : ℝ) / (r ! : ℝ)) /
          ((2 : ℝ) ^ ((r : ℝ) - 1 / 2) * Real.sqrt 2) := by rw [hchoose, hpow]
    _ = (Real.sqrt ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ ((r : ℝ) - 1 / 2)) *
          (((2 * r)! : ℝ) / (r ! : ℝ)) * (Real.sqrt 2)⁻¹ := by field_simp [hsqrt2, h2rpow]

/-! ### 2. Function Spaces $L_2(Q)$ and $C(Q)$ and Tensor-Legendre Hilbert Basis -/

/-- The closed interval $[-1, 1] \subset \mathbb{R}$ as a compact topological subtype. -/
abbrev IntervalIcc : Type := Set.Icc (-1 : ℝ) 1

/-- The compact unit square $Q = [-1, 1] \times [-1, 1]$. -/
abbrev UnitSquare : Type := IntervalIcc × IntervalIcc

local instance instNonemptyIntervalIcc : Nonempty IntervalIcc := ⟨⟨0, by norm_num, by norm_num⟩⟩
local instance instNonemptyUnitSquare : Nonempty UnitSquare := inferInstance

/-- Pullback of Lebesgue measure on $\mathbb{R}$ to the closed interval $[-1, 1]$. -/
noncomputable def intervalMeasure : Measure IntervalIcc :=
  Measure.comap Subtype.val (volume : Measure ℝ)

/-- Definitional unfolding of `intervalMeasure`. -/
theorem intervalMeasure_def :
    intervalMeasure = Measure.comap Subtype.val (volume : Measure ℝ) := rfl

/-- Pushforward of `intervalMeasure` along `(↑) : IntervalIcc → ℝ` equals
`volume.restrict (Set.Icc (-1 : ℝ) 1)`. -/
theorem map_subtypeVal_intervalMeasure :
    Measure.map (Subtype.val : IntervalIcc → ℝ) intervalMeasure =
      volume.restrict (Set.Icc (-1 : ℝ) 1) :=
  map_comap_subtype_coe measurableSet_Icc volume

/-- `intervalMeasure` is a finite measure on `IntervalIcc`. -/
instance instIsFiniteMeasureIntervalMeasure : IsFiniteMeasure intervalMeasure := by
  constructor
  rw [intervalMeasure_def, MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe
    measurableSet_Icc), Subtype.coe_image_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- `intervalMeasure` assigns strictly positive measure to every nonempty open subset of
`IntervalIcc`. -/
instance instIsOpenPosMeasureIntervalMeasure : intervalMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨⟨x, hx1, hx2⟩, hxU⟩ := hUne
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hVopen, rfl⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen x hxU
  let a : ℝ := max (-1) (x - ε / 2)
  let b : ℝ := min 1 (x + ε / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsubIcc : Set.Ioo a b ⊆ Set.Icc (-1 : ℝ) 1 := fun y hy ↦
    ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
  have hsubV : Set.Ioo a b ⊆ V := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : x - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have h2 : y < x + ε / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  let W : Set IntervalIcc := Subtype.val ⁻¹' Set.Ioo a b
  have hWimg : Subtype.val '' W = Set.Ioo a b := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsubIcc]
  have hWpos : intervalMeasure W ≠ 0 := by
    rw [intervalMeasure_def, MeasurableEmbedding.comap_apply
      (MeasurableEmbedding.subtype_coe measurableSet_Icc), hWimg, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact fun h0 ↦ hWpos (measure_mono_null (Set.preimage_mono hsubV) h0)

/-- Product Lebesgue measure on the unit square $Q = [-1, 1] \times [-1, 1]$. -/
noncomputable def squareMeasure : Measure UnitSquare :=
  intervalMeasure.prod intervalMeasure

/-- Definitional unfolding of `squareMeasure`. -/
theorem squareMeasure_def : squareMeasure = intervalMeasure.prod intervalMeasure := rfl

/-- `squareMeasure` is a finite measure on `UnitSquare`. -/
instance instIsFiniteMeasureSquareMeasure : IsFiniteMeasure squareMeasure := by
  rw [squareMeasure_def]; infer_instance

/-- `squareMeasure` assigns strictly positive measure to every nonempty open subset of
`UnitSquare`. -/
instance instIsOpenPosMeasureSquareMeasure : squareMeasure.IsOpenPosMeasure := by
  rw [squareMeasure_def]; infer_instance

/-- Integrating $t \mapsto h(t)$ over `intervalMeasure` recovers $\int_{-1}^1 h(t)\,dt$. -/
theorem integral_comp_subtypeVal_intervalMeasure (h : ℝ → ℝ) :
    ∫ t : IntervalIcc, h t.1 ∂intervalMeasure = ∫ t in (-1 : ℝ)..1, h t := by
  rw [intervalMeasure_def, integral_subtype_comap measurableSet_Icc (f := h),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Bochner integration on `IntervalIcc` equals the interval integral of the zero-extension on
$[-1, 1]$. -/
theorem integral_intervalMeasure_eq_intervalIntegral (g : IntervalIcc → ℝ) :
    ∫ t, g t ∂intervalMeasure =
      ∫ t in (-1 : ℝ)..1, Function.extend (Subtype.val : IntervalIcc → ℝ) g 0 t := by
  have hg : g = fun t : IntervalIcc ↦ Function.extend (Subtype.val : IntervalIcc → ℝ) g 0 t.1 := by
    ext t; exact (Subtype.coe_injective.extend_apply g 0 t).symm
  conv_lhs => rw [hg]
  exact integral_comp_subtypeVal_intervalMeasure _

/-- Equality between `Polynomial.jacobiMeasure 0 0` and `volume.restrict (Set.Icc (-1 : ℝ) 1)`. -/
theorem jacobiMeasure_zero_zero_eq_restrict_Icc :
    Polynomial.jacobiMeasure 0 0 = volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight 0 0 x)) = 1 := by
    ext x; simp [Polynomial.jacobiWeight_def]
  rw [Polynomial.jacobiMeasure_def, hw, withDensity_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Concrete Hilbert space $L_2(Q)$ of square-integrable bivariate functions on $Q = [-1, 1]^2$. -/
abbrev L2Square : Type := MeasureTheory.Lp ℝ 2 squareMeasure

/-- Concrete Banach space $C(Q)$ of continuous bivariate functions on $Q = [-1, 1]^2$ with the
uniform supremum norm. -/
abbrev ContSquare : Type := C(UnitSquare, ℝ)

/-- Canonical continuous linear embedding of $C(Q)$ into $L_2(Q)$. -/
noncomputable def contToL2 : ContSquare →L[ℝ] L2Square := ContinuousMap.toLp 2 squareMeasure ℝ

/-- Definitional unfolding of `contToL2`. -/
theorem contToL2_def (g : ContSquare) : contToL2 g = ContinuousMap.toLp 2 squareMeasure ℝ g := rfl

/-- Almost-everywhere agreement of `contToL2 g` with `g` on `UnitSquare`. -/
theorem coeFn_contToL2 (g : ContSquare) : ⇑(contToL2 g) =ᵐ[squareMeasure] ⇑g :=
  ContinuousMap.coeFn_toLp squareMeasure g

/-- Injectivity of the canonical embedding `contToL2 : C(Q) →L[ℝ] L_2(Q)`. -/
theorem contToL2_injective : Function.Injective contToL2 :=
  ContinuousMap.toLp_injective squareMeasure

/-- Linear isometric equivalence between `Lp ℝ 2 (jacobiMeasure 0 0)` and
`Lp ℝ 2 intervalMeasure`. -/
noncomputable def jacobiZeroToIntervalL2ₗᵢ :
    Lp ℝ 2 (Polynomial.jacobiMeasure 0 0) ≃ₗᵢ[ℝ] Lp ℝ 2 intervalMeasure :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Icc).trans
    (MeasureTheory.Lp.comapSubtypeEquivₗᵢ ℝ volume measurableSet_Icc)

/-- Complete orthonormal Legendre `HilbertBasis` on `Lp ℝ 2 intervalMeasure`. -/
noncomputable def legendreHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 intervalMeasure) :=
  (Polynomial.jacobiHilbertBasis ℝ (α := 0) (β := 0) neg_one_lt_zero neg_one_lt_zero).mapₗᵢ
    jacobiZeroToIntervalL2ₗᵢ

/-- Almost-everywhere representative of `legendreHilbertBasis k` on `IntervalIcc`. -/
theorem coeFn_legendreHilbertBasis (k : ℕ) :
    ⇑(legendreHilbertBasis k) =ᵐ[intervalMeasure]
      fun t : IntervalIcc ↦ (legendreOrthonormalPoly k).eval t.1 := by
  rw [legendreHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  dsimp [jacobiZeroToIntervalL2ₗᵢ]
  have h1 := Polynomial.coeFn_jacobiHilbertBasis ℝ
    (α := 0) (β := 0) neg_one_lt_zero neg_one_lt_zero k
  have h1' : ⇑(Polynomial.jacobiHilbertBasis ℝ neg_one_lt_zero neg_one_lt_zero k) =ᵐ[
      volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun x : ℝ ↦ (legendreOrthonormalPoly k).eval x := by
    rw [← jacobiMeasure_zero_zero_eq_restrict_Icc]
    filter_upwards [h1] with x hx
    rw [hx, Algebra.algebraMap_self, RingHom.id_apply,
      legendreOrthonormalPoly_eq_orthonormalJacobiPoly]
  have h2 : ⇑(TauCeti.castLpₗᵢ (𝕜 := ℝ) jacobiMeasure_zero_zero_eq_restrict_Icc
      (Polynomial.jacobiHilbertBasis ℝ neg_one_lt_zero neg_one_lt_zero k)) =ᵐ[
        volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun x : ℝ ↦ (legendreOrthonormalPoly k).eval x := by
    filter_upwards [h1'] with x hx; rwa [TauCeti.coeFn_castLpₗᵢ]
  have hsub := (ae_restrict_iff_subtype measurableSet_Icc).mp h2
  exact (MeasureTheory.Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) measurableSet_Icc _).trans hsub

/-- Complete orthonormal tensor-product Legendre `HilbertBasis` of $L_2(Q)$. -/
noncomputable def tensorLegendreHilbertBasis : HilbertBasis (ℕ × ℕ) ℝ L2Square :=
  HilbertBasis.prod legendreHilbertBasis legendreHilbertBasis

/-- Factorization of `tensorLegendreHilbertBasis (k, j)` as `Lp.prodMul`. -/
@[simp]
theorem tensorLegendreHilbertBasis_apply (kj : ℕ × ℕ) :
    tensorLegendreHilbertBasis kj =
      Lp.prodMul (legendreHilbertBasis kj.1) (legendreHilbertBasis kj.2) :=
  HilbertBasis.prod_apply legendreHilbertBasis legendreHilbertBasis kj

/-- Almost-everywhere representative of `tensorLegendreHilbertBasis (k, j)` on $Q = [-1, 1]^2$. -/
theorem coeFn_tensorLegendreHilbertBasis (k j : ℕ) :
    ⇑(tensorLegendreHilbertBasis (k, j)) =ᵐ[squareMeasure]
      fun q : UnitSquare ↦
        (legendreOrthonormalPoly k).eval q.1.1 * (legendreOrthonormalPoly j).eval q.2.1 := by
  have hprod := HilbertBasis.coeFn_prod legendreHilbertBasis legendreHilbertBasis (k, j)
  have hfst := TauCeti.ae_of_ae_fst (ν := intervalMeasure) (coeFn_legendreHilbertBasis k)
  have hsnd := TauCeti.ae_of_ae_snd (μ := intervalMeasure) (coeFn_legendreHilbertBasis j)
  filter_upwards [hprod, hfst, hsnd] with q hq h1 h2
  exact hq.trans (by rw [h1, h2])

/-- The `(k, j)`-th Fourier–Legendre coefficient $\langle f, \varphi_{k,j} \rangle$ of
$f \in L_2(Q)$. -/
noncomputable def fourierLegendreCoeff (f : L2Square) (k j : ℕ) : ℝ :=
  inner ℝ f (tensorLegendreHilbertBasis (k, j))

/-- Definitional unfolding of `fourierLegendreCoeff`. -/
theorem fourierLegendreCoeff_def (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j = inner ℝ f (tensorLegendreHilbertBasis (k, j)) := rfl

/-- Agreement of `fourierLegendreCoeff` with `tensorLegendreHilbertBasis.repr`. -/
theorem fourierLegendreCoeff_eq_repr (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j = tensorLegendreHilbertBasis.repr f (k, j) := by
  rw [fourierLegendreCoeff_def, HilbertBasis.repr_apply_apply, real_inner_comm]

/-- `fourierLegendreCoeff 0 k j = 0`. -/
@[simp, grind =]
theorem fourierLegendreCoeff_zero (k j : ℕ) : fourierLegendreCoeff 0 k j = 0 := by
  rw [fourierLegendreCoeff_def, inner_zero_left]

/-- Additivity of `fourierLegendreCoeff`. -/
@[simp]
theorem fourierLegendreCoeff_add (f g : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (f + g) k j =
      fourierLegendreCoeff f k j + fourierLegendreCoeff g k j := by
  simp only [fourierLegendreCoeff_def, inner_add_left]

/-- Subtraction law for `fourierLegendreCoeff`. -/
@[simp]
theorem fourierLegendreCoeff_sub (f g : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (f - g) k j =
      fourierLegendreCoeff f k j - fourierLegendreCoeff g k j := by
  simp only [fourierLegendreCoeff_def, inner_sub_left]

/-- Negation law for `fourierLegendreCoeff`. -/
@[simp]
theorem fourierLegendreCoeff_neg (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (-f) k j = -fourierLegendreCoeff f k j := by
  simp only [fourierLegendreCoeff_def, inner_neg_left]

/-- Scalar homogeneity of `fourierLegendreCoeff`. -/
@[simp]
theorem fourierLegendreCoeff_smul (c : ℝ) (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (c • f) k j = c * fourierLegendreCoeff f k j := by
  simp only [fourierLegendreCoeff_def, real_inner_smul_left]

/-- Biorthogonality of `fourierLegendreCoeff` on `tensorLegendreHilbertBasis (m, n)`. -/
theorem fourierLegendreCoeff_basis (m n k j : ℕ) :
    fourierLegendreCoeff (tensorLegendreHilbertBasis (m, n)) k j =
      if m = k ∧ n = j then 1 else 0 := by
  rw [fourierLegendreCoeff_def, orthonormal_iff_ite.mp tensorLegendreHilbertBasis.orthonormal]
  simp [Prod.mk.injEq]

/-- Explicit Bochner integral representation of `fourierLegendreCoeff` over $Q = [-1, 1]^2$. -/
theorem fourierLegendreCoeff_eq_integral (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j =
      ∫ q : UnitSquare,
        f q * (legendreOrthonormalPoly k).eval q.1.1 * (legendreOrthonormalPoly j).eval q.2.1
          ∂squareMeasure := by
  rw [fourierLegendreCoeff_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorLegendreHilbertBasis k j] with q hq
  rw [hq, RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Square-summability of the Fourier–Legendre coefficients of any $f \in L_2(Q)$. -/
theorem summable_sq_fourierLegendreCoeff (f : L2Square) :
    Summable fun kj : ℕ × ℕ ↦ |fourierLegendreCoeff f kj.1 kj.2| ^ 2 := by
  have h := (lp.memℓp (tensorLegendreHilbertBasis.repr f)).summable
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine h.congr fun kj ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, ← fourierLegendreCoeff_eq_repr]

/-- Parseval's identity in $L_2(Q)$:
$\|f\|_{L_2}^2 = \sum_{(k,j) \in \mathbb{N}^2} |\langle f, \varphi_{k,j} \rangle|^2$. -/
theorem norm_sq_eq_tsum_fourierLegendreCoeff (f : L2Square) :
    ‖f‖ ^ 2 = ∑' kj : ℕ × ℕ, |fourierLegendreCoeff f kj.1 kj.2| ^ 2 := by
  have hiso : ‖f‖ = ‖tensorLegendreHilbertBasis.repr f‖ :=
    (tensorLegendreHilbertBasis.repr.norm_map f).symm
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (tensorLegendreHilbertBasis.repr f)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hiso, hlp]
  refine tsum_congr fun kj ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, ← fourierLegendreCoeff_eq_repr]

/-- Unconditional $L_2(Q)$ Fourier–Legendre expansion of any $f \in L_2(Q)$. -/
theorem hasSum_fourierLegendreCoeff (f : L2Square) :
    HasSum (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreHilbertBasis kj)
      f := by
  simpa only [fourierLegendreCoeff_eq_repr] using tensorLegendreHilbertBasis.hasSum_repr f

/-- Continuous bivariate tensor-product Legendre `r`-th derivative basis function in $C(Q)$. -/
noncomputable def tensorLegendreDerivC (r k j : ℕ) : ContSquare :=
  ⟨fun q ↦ legendreDerivFun r k q.1.1 * legendreDerivFun r j q.2.1,
    ((continuous_legendreDerivFun r k).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_legendreDerivFun r j).comp (continuous_subtype_val.comp continuous_snd))⟩

/-- Pointwise evaluation of `tensorLegendreDerivC`. -/
@[simp, grind =]
theorem tensorLegendreDerivC_apply (r k j : ℕ) (q : UnitSquare) :
    tensorLegendreDerivC r k j q = legendreDerivFun r k q.1.1 * legendreDerivFun r j q.2.1 := rfl

/-- `tensorLegendreDerivC r k j` vanishes when `k < r`. -/
@[simp, grind =]
theorem tensorLegendreDerivC_eq_zero_of_lt_left {r k : ℕ} (hk : k < r) (j : ℕ) :
    tensorLegendreDerivC r k j = 0 := by ext q; simp [legendreDerivFun_eq_zero_of_lt hk]

/-- `tensorLegendreDerivC r k j` vanishes when `j < r`. -/
@[simp, grind =]
theorem tensorLegendreDerivC_eq_zero_of_lt_right {r j : ℕ} (k : ℕ) (hj : j < r) :
    tensorLegendreDerivC r k j = 0 := by ext q; simp [legendreDerivFun_eq_zero_of_lt hj]

/-- Bivariate tensor-product Legendre `r`-th derivative basis element in $L_2(Q)$. -/
noncomputable def tensorLegendreDerivL2 (r k j : ℕ) : L2Square :=
  contToL2 (tensorLegendreDerivC r k j)

/-- Definitional unfolding of `tensorLegendreDerivL2`. -/
theorem tensorLegendreDerivL2_def (r k j : ℕ) :
    tensorLegendreDerivL2 r k j = contToL2 (tensorLegendreDerivC r k j) := rfl

/-- Almost-everywhere evaluation of `tensorLegendreDerivL2`. -/
theorem coeFn_tensorLegendreDerivL2 (r k j : ℕ) :
    ⇑(tensorLegendreDerivL2 r k j) =ᵐ[squareMeasure]
      fun q : UnitSquare ↦ legendreDerivFun r k q.1.1 * legendreDerivFun r j q.2.1 :=
  coeFn_contToL2 (tensorLegendreDerivC r k j)

/-- At order `r = 0`, `tensorLegendreDerivL2 0 k j` coincides with
`tensorLegendreHilbertBasis (k, j)`. -/
@[simp]
theorem tensorLegendreDerivL2_zero (k j : ℕ) :
    tensorLegendreDerivL2 0 k j = tensorLegendreHilbertBasis (k, j) := by
  rw [Lp.ext_iff]
  exact (coeFn_tensorLegendreDerivL2 0 k j).trans (coeFn_tensorLegendreHilbertBasis k j).symm

/-- `tensorLegendreDerivL2 r k j` vanishes when `k < r`. -/
@[simp, grind =]
theorem tensorLegendreDerivL2_eq_zero_of_lt_left {r k : ℕ} (hk : k < r) (j : ℕ) :
    tensorLegendreDerivL2 r k j = 0 := by
  rw [tensorLegendreDerivL2_def, tensorLegendreDerivC_eq_zero_of_lt_left hk, map_zero]

/-- `tensorLegendreDerivL2 r k j` vanishes when `j < r`. -/
@[simp, grind =]
theorem tensorLegendreDerivL2_eq_zero_of_lt_right {r j : ℕ} (k : ℕ) (hj : j < r) :
    tensorLegendreDerivL2 r k j = 0 := by
  rw [tensorLegendreDerivL2_def, tensorLegendreDerivC_eq_zero_of_lt_right k hj, map_zero]

/-- Continuous Fourier–Legendre integral representation for $g \in C(Q)$ over $Q = [-1, 1]^2$. -/
theorem fourierLegendreCoeff_contToL2 (g : ContSquare) (k j : ℕ) :
    fourierLegendreCoeff (contToL2 g) k j =
      ∫ q : UnitSquare,
        g q * (legendreOrthonormalPoly k).eval q.1.1 * (legendreOrthonormalPoly j).eval q.2.1
          ∂squareMeasure := by
  rw [fourierLegendreCoeff_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_contToL2 g] with q hq; rw [hq]

/-- Exact bivariate coefficient sequence $\overline{f} = \{\langle f, \varphi_{k,j} \rangle\}$ of
$f \in L_2(Q)$. -/
noncomputable def coeffSeq (f : L2Square) : ℕ × ℕ → ℝ :=
  fun kj ↦ fourierLegendreCoeff f kj.1 kj.2

/-- Pointwise unfolding of `coeffSeq`. -/
@[simp, grind =]
theorem coeffSeq_apply (f : L2Square) (kj : ℕ × ℕ) :
    coeffSeq f kj = fourierLegendreCoeff f kj.1 kj.2 := rfl

/-! ### 3. Sequence Space $\ell_p$ and $\delta$-Perturbations -/

/-- Norm $\|\overline{x}\|_{\ell_p}$ of a bivariate sequence $x : \mathbb{N}^2 \to \mathbb{R}$
when `Memℓp x p` holds (and `0` outside `Memℓp`; `IsDeltaPerturbation` always bundles `Memℓp`
explicitly). -/
noncomputable def ellPNorm (p : ℝ≥0∞) (x : ℕ × ℕ → ℝ) : ℝ :=
  let _ := Classical.propDecidable (Memℓp x p)
  if h : Memℓp x p then ‖(⟨x, h⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p)‖ else 0

/-- Definitional characterization of `ellPNorm` for `x` satisfying `Memℓp x p`. -/
theorem ellPNorm_eq_norm {p : ℝ≥0∞} {x : ℕ × ℕ → ℝ} (hx : Memℓp x p) :
    ellPNorm p x = ‖(⟨x, hx⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p)‖ := by
  classical dsimp [ellPNorm]; exact dite_eq_left hx

/-- Nonnegativity of `ellPNorm p x`. -/
theorem ellPNorm_nonneg (p : ℝ≥0∞) (x : ℕ × ℕ → ℝ) : 0 ≤ ellPNorm p x := by
  classical
  by_cases hx : Memℓp x p
  · rw [ellPNorm_eq_norm hx]; exact lp.norm_nonneg' _
  · dsimp [ellPNorm]; rw [dite_eq_right hx]

/-- `ellPNorm p 0 = 0`. -/
@[simp, grind =]
theorem ellPNorm_zero (p : ℝ≥0∞) : ellPNorm p 0 = 0 := by
  rw [ellPNorm_eq_norm zero_memℓp]; exact lp.norm_zero

/-- Symmetry `ellPNorm p (-x) = ellPNorm p x`. -/
@[simp]
theorem ellPNorm_neg (p : ℝ≥0∞) (x : ℕ × ℕ → ℝ) : ellPNorm p (-x) = ellPNorm p x := by
  classical
  by_cases hx : Memℓp x p
  · rw [ellPNorm_eq_norm hx.neg, ellPNorm_eq_norm hx]
    exact lp.norm_neg (f := (⟨x, hx⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p))
  · have hnx : ¬ Memℓp (-x) p := by rwa [Memℓp.neg_iff]
    dsimp [ellPNorm]; rw [dite_eq_right hnx, dite_eq_right hx]

/-- Explicit $\ell_\infty$ supremum formula for `ellPNorm ∞ x` when `Memℓp x ∞`. -/
theorem ellPNorm_infty_eq_ciSup {x : ℕ × ℕ → ℝ} (hx : Memℓp x ∞) :
    ellPNorm ∞ x = ⨆ kj : ℕ × ℕ, |x kj| := by
  rw [ellPNorm_eq_norm hx, lp.norm_eq_ciSup]; simp_rw [Real.norm_eq_abs]

/-- Explicit $\ell_p$ series formula for `ellPNorm p x` when `0 < p.toReal` and `Memℓp x p`. -/
theorem ellPNorm_toReal_eq_rpow_tsum {p : ℝ≥0∞} (hp : 0 < p.toReal) {x : ℕ × ℕ → ℝ}
    (hx : Memℓp x p) :
    ellPNorm p x = (∑' kj : ℕ × ℕ, |x kj| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [ellPNorm_eq_norm hx, lp.norm_eq_tsum_rpow hp]; simp_rw [Real.norm_eq_abs]

/-- Perturbation predicate $\|\overline{\xi}\|_{\ell_p} \le \delta$ for perturbed Fourier–Legendre
coefficients `fDelta : ℕ × ℕ → ℝ` of $f \in L_2(Q)$. -/
def IsDeltaPerturbation (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fDelta : ℕ × ℕ → ℝ) : Prop :=
  Memℓp (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj) p ∧
    ellPNorm p (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj) ≤ δ

/-- Unfolding equivalence for `IsDeltaPerturbation`. -/
theorem isDeltaPerturbation_iff (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fDelta : ℕ × ℕ → ℝ) :
    IsDeltaPerturbation p δ f fDelta ↔
      Memℓp (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj) p ∧
        ellPNorm p (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj) ≤ δ := Iff.rfl

/-- Characterization of `IsDeltaPerturbation` via an explicit noise vector in $\ell_p$. -/
theorem isDeltaPerturbation_iff_exists_lp (p : ℝ≥0∞) (δ : ℝ) (f : L2Square)
    (fDelta : ℕ × ℕ → ℝ) :
    IsDeltaPerturbation p δ f fDelta ↔
      ∃ ξ : lp (fun _ : ℕ × ℕ ↦ ℝ) p,
        (∀ k j : ℕ, ξ (k, j) = fourierLegendreCoeff f k j - fDelta (k, j)) ∧ ‖ξ‖ ≤ δ := by
  constructor
  · rintro ⟨hmem, hnorm⟩
    exact ⟨⟨_, hmem⟩, fun _ _ ↦ rfl, by rwa [← ellPNorm_eq_norm hmem]⟩
  · rintro ⟨ξ, hξ, hnorm⟩
    have heq : (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj) = ⇑ξ := by
      ext ⟨k, j⟩; exact (hξ k j).symm
    refine ⟨heq ▸ lp.memℓp ξ, ?_⟩
    rw [ellPNorm_eq_norm (heq ▸ lp.memℓp ξ)]
    have hsub : (⟨fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj,
        heq ▸ lp.memℓp ξ⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p) = ξ := lp.ext heq
    rwa [hsub]

/-- Exact data `coeffSeq f` is a $\delta$-perturbation of `f` whenever $0 \le \delta$. -/
theorem isDeltaPerturbation_self (p : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ) (f : L2Square) :
    IsDeltaPerturbation p δ f (coeffSeq f) := by
  have h0 : (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 - coeffSeq f kj) = 0 := by
    ext ⟨k, j⟩; simp
  rw [IsDeltaPerturbation, h0]
  exact ⟨zero_memℓp, (ellPNorm_zero p).trans_le hδ⟩

/-- Any $\delta$-perturbation forces $0 \le \delta$. -/
theorem nonneg_of_isDeltaPerturbation {p : ℝ≥0∞} {δ : ℝ} {f : L2Square} {fDelta : ℕ × ℕ → ℝ}
    (h : IsDeltaPerturbation p δ f fDelta) : 0 ≤ δ :=
  (ellPNorm_nonneg p _).trans h.2

/-! ### 4. Anisotropic Smoothness Space and Unit-Ball Class $L^\mu_{s,2}(Q)$ -/

/-- Truncated index weight $\underline{k} = \max\{1, k\}$ for $k \in \mathbb{N}$. -/
def barNat (k : ℕ) : ℝ := max 1 (k : ℝ)

/-- Definitional unfolding of `barNat`. -/
theorem barNat_def (k : ℕ) : barNat k = max 1 (k : ℝ) := rfl

/-- `barNat 0 = 1`. -/
@[simp, grind =]
theorem barNat_zero : barNat 0 = 1 := by simp [barNat_def]

/-- `barNat 1 = 1`. -/
@[simp, grind =]
theorem barNat_one : barNat 1 = 1 := by simp [barNat_def]

/-- For $1 \le k$, `barNat k = (k : ℝ)`. -/
theorem barNat_of_one_le {k : ℕ} (hk : 1 ≤ k) : barNat k = (k : ℝ) :=
  max_eq_right (by exact_mod_cast hk)

/-- Lower bound $1 \le \underline{k}$ for all $k \in \mathbb{N}$. -/
theorem one_le_barNat (k : ℕ) : 1 ≤ barNat k := le_max_left 1 (k : ℝ)

/-- Strict positivity $0 < \underline{k}$ for all $k \in \mathbb{N}$. -/
theorem barNat_pos (k : ℕ) : 0 < barNat k := zero_lt_one.trans_le (one_le_barNat k)

/-- Multiplicativity $\underline{k \cdot j} = \underline{k} \cdot \underline{j}$ for $1 \le k$ and
$1 \le j$. -/
theorem barNat_mul_of_one_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    barNat (k * j) = barNat k * barNat j := by
  rw [barNat_of_one_le hk, barNat_of_one_le hj, barNat_of_one_le (Nat.mul_pos hk hj), Nat.cast_mul]

/-- Submultiplicativity $\underline{k \cdot j} \le \underline{k} \cdot \underline{j}$ for all
$k, j \in \mathbb{N}$. -/
theorem barNat_mul_le (k j : ℕ) : barNat (k * j) ≤ barNat k * barNat j := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using one_le_barNat j
  · rcases eq_or_ne j 0 with rfl | hj0
    · simpa using one_le_barNat k
    · exact (barNat_mul_of_one_le (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hj0)).le

/-- Membership predicate for the smoothness space $L^\mu_{s,2}(Q)$. -/
def MemSmoothnessSpace (s μ : ℝ) (f : L2Square) : Prop :=
  Summable fun kj : ℕ × ℕ ↦
    barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s

/-- Definitional unfolding of `MemSmoothnessSpace`. -/
theorem memSmoothnessSpace_iff (s μ : ℝ) (f : L2Square) :
    MemSmoothnessSpace s μ f ↔
      Summable fun kj : ℕ × ℕ ↦
        barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s := Iff.rfl

/-- Norm $\|f\|_{s,\mu}$ on the smoothness space $L^\mu_{s,2}(Q)$. -/
noncomputable def smoothnessNorm (s μ : ℝ) (f : L2Square) : ℝ :=
  (∑' kj : ℕ × ℕ,
    barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s) ^ (1 / s)

/-- Definitional unfolding of `smoothnessNorm`. -/
theorem smoothnessNorm_def (s μ : ℝ) (f : L2Square) :
    smoothnessNorm s μ f =
      (∑' kj : ℕ × ℕ,
        barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s) ^ (1 / s) := rfl

/-- Unit-ball smoothness class $L^\mu_{s,2} = \{f \in L^\mu_{s,2}(Q) : \|f\|_{s,\mu} \le 1\}$. -/
def InSmoothnessUnitBall (s μ : ℝ) (f : L2Square) : Prop :=
  MemSmoothnessSpace s μ f ∧ smoothnessNorm s μ f ≤ 1

/-- Definitional equivalence for `InSmoothnessUnitBall`. -/
theorem inSmoothnessUnitBall_iff (s μ : ℝ) (f : L2Square) :
    InSmoothnessUnitBall s μ f ↔ MemSmoothnessSpace s μ f ∧ smoothnessNorm s μ f ≤ 1 := Iff.rfl

/-- Nonnegativity of `smoothnessNorm s μ f`. -/
theorem smoothnessNorm_nonneg (s μ : ℝ) (f : L2Square) : 0 ≤ smoothnessNorm s μ f := by
  rw [smoothnessNorm_def]
  exact Real.rpow_nonneg (tsum_nonneg fun kj ↦
    mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Raising `smoothnessNorm s μ f` to the $s$-th power for $0 < s$ recovers the defining series. -/
theorem smoothnessNorm_rpow_s {s : ℝ} (hs : 0 < s) (μ : ℝ) (f : L2Square) :
    smoothnessNorm s μ f ^ s =
      ∑' kj : ℕ × ℕ, barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s := by
  have hnn : 0 ≤ ∑' kj : ℕ × ℕ,
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s :=
    tsum_nonneg fun kj ↦
      mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [smoothnessNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hs.ne', Real.rpow_one]

/-- For $0 < s$, the zero function belongs to $L^\mu_{s,2}(Q)$. -/
theorem memSmoothnessSpace_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : MemSmoothnessSpace s μ 0 := by
  rw [memSmoothnessSpace_iff]
  have h0 : (fun kj : ℕ × ℕ ↦
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff 0 kj.1 kj.2| ^ s) = fun _ ↦ 0 := by
    ext kj; simp [Real.zero_rpow hs.ne']
  rw [h0]
  exact summable_zero

/-- For $0 < s$, `smoothnessNorm s μ 0 = 0`. -/
theorem smoothnessNorm_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : smoothnessNorm s μ 0 = 0 := by
  rw [smoothnessNorm_def]
  have h0 : (fun kj : ℕ × ℕ ↦
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff 0 kj.1 kj.2| ^ s) = fun _ ↦ 0 := by
    ext kj; simp [Real.zero_rpow hs.ne']
  rw [h0, tsum_zero, Real.zero_rpow (one_div_ne_zero hs.ne')]

/-- For $0 < s$, the zero function lies in `InSmoothnessUnitBall s μ`. -/
theorem inSmoothnessUnitBall_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : InSmoothnessUnitBall s μ 0 :=
  ⟨memSmoothnessSpace_zero hs μ, (smoothnessNorm_zero hs μ).trans_le zero_le_one⟩

/-- Scaling invariance of `MemSmoothnessSpace`. -/
theorem memSmoothnessSpace_smul (s μ c : ℝ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) : MemSmoothnessSpace s μ (c • f) := by
  rw [memSmoothnessSpace_iff] at hf ⊢
  have heq : (fun kj : ℕ × ℕ ↦
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff (c • f) kj.1 kj.2| ^ s) =
      fun kj : ℕ × ℕ ↦ |c| ^ s *
        (barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s) := by
    ext kj; rw [fourierLegendreCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [heq]; exact hf.mul_left (|c| ^ s)

/-- Homogeneity $\|c \cdot f\|_{s,\mu} = |c| \cdot \|f\|_{s,\mu}$ for $0 < s$. -/
theorem smoothnessNorm_smul {s : ℝ} (hs : 0 < s) (μ c : ℝ) (f : L2Square) :
    smoothnessNorm s μ (c • f) = |c| * smoothnessNorm s μ f := by
  rw [smoothnessNorm_def, smoothnessNorm_def]
  have heq : (fun kj : ℕ × ℕ ↦
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff (c • f) kj.1 kj.2| ^ s) =
      fun kj : ℕ × ℕ ↦ |c| ^ s *
        (barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s) := by
    ext kj; rw [fourierLegendreCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  have hnn : 0 ≤ ∑' kj : ℕ × ℕ,
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s :=
    tsum_nonneg fun kj ↦
      mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [heq, tsum_mul_left, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) s) hnn,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Finite-support membership and finite-sum norm evaluation in $L^\mu_{s,2}(Q)$ for $0 < s$. -/
theorem memSmoothnessSpace_of_support_subset_finset {s : ℝ} (hs : 0 < s) (μ : ℝ)
    {f : L2Square} (S : Finset (ℕ × ℕ))
    (hsupp : ∀ kj : ℕ × ℕ, kj ∉ S → fourierLegendreCoeff f kj.1 kj.2 = 0) :
    MemSmoothnessSpace s μ f ∧
      smoothnessNorm s μ f ^ s =
        ∑ kj ∈ S, barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s := by
  have hzero : ∀ kj : ℕ × ℕ, kj ∉ S →
      barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s = 0 := by
    intro kj hkj; rw [hsupp kj hkj, abs_zero, Real.zero_rpow hs.ne', mul_zero]
  exact ⟨summable_of_ne_finset_zero hzero, by rw [smoothnessNorm_rpow_s hs μ f, tsum_eq_sum hzero]⟩

/-! ### 5. Mixed Derivative Series $f^{(r,r)}$ and Truncation Operators -/

/-- Hyperbolic cross index set
$\Gamma_n = \{(k, j) \in [r, n) \times [r, n) : k \cdot j + 1 \le r \cdot n\}$. -/
def hyperbolicCross (r n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico r n) ×ˢ (Finset.Ico r n)).filter fun kj ↦ kj.1 * kj.2 + 1 ≤ r * n

/-- Membership characterization for `hyperbolicCross r n`. -/
@[simp, grind =]
theorem mem_hyperbolicCross_iff {r n : ℕ} {kj : ℕ × ℕ} :
    kj ∈ hyperbolicCross r n ↔
      r ≤ kj.1 ∧ kj.1 < n ∧ r ≤ kj.2 ∧ kj.2 < n ∧ kj.1 * kj.2 + 1 ≤ r * n := by
  simp only [hyperbolicCross, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; tauto

/-- Integer-subtraction equivalence for `hyperbolicCross r n`: membership holds iff
$r \le k, j$ and $(k : \mathbb{Z}) \cdot j \le r \cdot n - 1$ (without needing $k, j < n$
separately). -/
theorem mem_hyperbolicCross_iff_of_one_le {r n : ℕ} {kj : ℕ × ℕ} :
    kj ∈ hyperbolicCross r n ↔
      r ≤ kj.1 ∧ r ≤ kj.2 ∧ (kj.1 : ℤ) * (kj.2 : ℤ) ≤ (r : ℤ) * (n : ℤ) - 1 := by
  rw [mem_hyperbolicCross_iff]
  constructor
  · rintro ⟨hk, _, hj, _, hprod⟩
    have hz : (kj.1 : ℤ) * (kj.2 : ℤ) + 1 ≤ (r : ℤ) * (n : ℤ) := by exact_mod_cast hprod
    exact ⟨hk, hj, by linarith⟩
  · rintro ⟨hk, hj, hz⟩
    have hz' : (kj.1 : ℤ) * (kj.2 : ℤ) + 1 ≤ (r : ℤ) * (n : ℤ) := by linarith
    have hprod : kj.1 * kj.2 + 1 ≤ r * n := by exact_mod_cast hz'
    have hkn : kj.1 < n := Nat.lt_of_mul_lt_mul_right <|
      calc kj.1 * r ≤ kj.1 * kj.2 := Nat.mul_le_mul_left kj.1 hj
        _ < r * n := Nat.lt_of_succ_le hprod
        _ = n * r := mul_comm r n
    have hjn : kj.2 < n := Nat.lt_of_mul_lt_mul_left <|
      calc r * kj.2 ≤ kj.1 * kj.2 := Nat.mul_le_mul_right kj.2 hk
        _ < r * n := Nat.lt_of_succ_le hprod
    exact ⟨hk, hkn, hj, hjn, hprod⟩

/-- Standard square box domain $\square_n = [r, n] \times [r, n]$. -/
def boxDomain (r n : ℕ) : Finset (ℕ × ℕ) := Finset.Icc r n ×ˢ Finset.Icc r n

/-- Membership characterization for `boxDomain r n`. -/
@[simp, grind =]
theorem mem_boxDomain_iff {r n : ℕ} {kj : ℕ × ℕ} :
    kj ∈ boxDomain r n ↔ r ≤ kj.1 ∧ kj.1 ≤ n ∧ r ≤ kj.2 ∧ kj.2 ≤ n := by
  simp only [boxDomain, Finset.mem_product, Finset.mem_Icc]; tauto

/-- Inclusion $\Gamma_n \subseteq \square_n$ of the hyperbolic cross inside the square box. -/
theorem hyperbolicCross_subset_boxDomain (r n : ℕ) : hyperbolicCross r n ⊆ boxDomain r n := by
  intro kj hkj
  rw [mem_hyperbolicCross_iff] at hkj
  exact mem_boxDomain_iff.mpr ⟨hkj.1, hkj.2.1.le, hkj.2.2.1, hkj.2.2.2.1.le⟩

/-- General Galerkin truncation operator $\mathcal{D}_\Omega^{(r,r)} f^\delta$ valued in $C(Q)$. -/
noncomputable def truncationMethodC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    ContSquare :=
  ∑ kj ∈ Ω, fDelta kj • tensorLegendreDerivC r kj.1 kj.2

/-- Pointwise evaluation of `truncationMethodC`. -/
@[simp, grind =]
theorem truncationMethodC_apply (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ)
    (q : UnitSquare) :
    truncationMethodC r Ω fDelta q =
      ∑ kj ∈ Ω, fDelta kj * (legendreDerivFun r kj.1 q.1.1 * legendreDerivFun r kj.2 q.2.1) := by
  simp [truncationMethodC]

/-- General Galerkin truncation operator $\mathcal{D}_\Omega^{(r,r)} f^\delta$ valued in
$L_2(Q)$. -/
noncomputable def truncationMethodL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    L2Square :=
  ∑ kj ∈ Ω, fDelta kj • tensorLegendreDerivL2 r kj.1 kj.2

/-- Compatibility `truncationMethodL2 r Ω fDelta = contToL2 (truncationMethodC r Ω fDelta)`. -/
theorem truncationMethodL2_eq_contToL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    truncationMethodL2 r Ω fDelta = contToL2 (truncationMethodC r Ω fDelta) := by
  simp only [truncationMethodL2, truncationMethodC, map_sum, map_smul, tensorLegendreDerivL2_def]

/-- Hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)} f^\delta$ valued in $C(Q)$. -/
noncomputable def hcTruncationC (r n : ℕ) (fDelta : ℕ × ℕ → ℝ) : ContSquare :=
  truncationMethodC r (hyperbolicCross r n) fDelta

/-- Definitional unfolding of `hcTruncationC`. -/
theorem hcTruncationC_def (r n : ℕ) (fDelta : ℕ × ℕ → ℝ) :
    hcTruncationC r n fDelta = truncationMethodC r (hyperbolicCross r n) fDelta := rfl

/-- Hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)} f^\delta$ valued in $L_2(Q)$. -/
noncomputable def hcTruncationL2 (r n : ℕ) (fDelta : ℕ × ℕ → ℝ) : L2Square :=
  truncationMethodL2 r (hyperbolicCross r n) fDelta

/-- Definitional unfolding of `hcTruncationL2`. -/
theorem hcTruncationL2_def (r n : ℕ) (fDelta : ℕ × ℕ → ℝ) :
    hcTruncationL2 r n fDelta = truncationMethodL2 r (hyperbolicCross r n) fDelta := rfl

/-- Compatibility `hcTruncationL2 r n fDelta = contToL2 (hcTruncationC r n fDelta)`. -/
theorem hcTruncationL2_eq_contToL2 (r n : ℕ) (fDelta : ℕ × ℕ → ℝ) :
    hcTruncationL2 r n fDelta = contToL2 (hcTruncationC r n fDelta) :=
  truncationMethodL2_eq_contToL2 r (hyperbolicCross r n) fDelta

/-- Mixed derivative series $f^{(r,r)}$ in $C(Q)$. -/
noncomputable def mixedDerivC (r : ℕ) (f : L2Square) : ContSquare :=
  ∑' kj : ℕ × ℕ, fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2

/-- Definitional unfolding of `mixedDerivC`. -/
theorem mixedDerivC_def (r : ℕ) (f : L2Square) :
    mixedDerivC r f =
      ∑' kj : ℕ × ℕ, fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2 := rfl

/-- Mixed derivative series $f^{(r,r)}$ in $L_2(Q)$. -/
noncomputable def mixedDerivL2 (r : ℕ) (f : L2Square) : L2Square :=
  ∑' kj : ℕ × ℕ, fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2

/-- Definitional unfolding of `mixedDerivL2`. -/
theorem mixedDerivL2_def (r : ℕ) (f : L2Square) :
    mixedDerivL2 r f =
      ∑' kj : ℕ × ℕ, fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2 := rfl

/-- Equivalence of summing `mixedDerivC` over `ℕ × ℕ` and over `{p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2}`. -/
theorem mixedDerivC_eq_tsum_subtype (r : ℕ) (f : L2Square) :
    mixedDerivC r f =
      ∑' kj : ({p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2} : Set (ℕ × ℕ)),
        fourierLegendreCoeff f kj.1.1 kj.1.2 • tensorLegendreDerivC r kj.1.1 kj.1.2 := by
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2}
  change mixedDerivC r f =
    ∑' kj : S, fourierLegendreCoeff f kj.1.1 kj.1.2 • tensorLegendreDerivC r kj.1.1 kj.1.2
  rw [mixedDerivC_def, _root_.tsum_subtype S
    (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2)]
  refine tsum_congr fun ⟨k, j⟩ ↦ ?_
  by_cases h : (k, j) ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    rcases not_and_or.mp h with hk | hj
    · simp [tensorLegendreDerivC_eq_zero_of_lt_left (Nat.lt_of_not_ge hk)]
    · simp [tensorLegendreDerivC_eq_zero_of_lt_right k (Nat.lt_of_not_ge hj)]

/-- Equivalence of summing `mixedDerivL2` over `ℕ × ℕ` and over
`{p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2}`. -/
theorem mixedDerivL2_eq_tsum_subtype (r : ℕ) (f : L2Square) :
    mixedDerivL2 r f =
      ∑' kj : ({p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2} : Set (ℕ × ℕ)),
        fourierLegendreCoeff f kj.1.1 kj.1.2 • tensorLegendreDerivL2 r kj.1.1 kj.1.2 := by
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | r ≤ p.1 ∧ r ≤ p.2}
  change mixedDerivL2 r f =
    ∑' kj : S, fourierLegendreCoeff f kj.1.1 kj.1.2 • tensorLegendreDerivL2 r kj.1.1 kj.1.2
  rw [mixedDerivL2_def, _root_.tsum_subtype S
    (fun kj : ℕ × ℕ ↦ fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2)]
  refine tsum_congr fun ⟨k, j⟩ ↦ ?_
  by_cases h : (k, j) ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    rcases not_and_or.mp h with hk | hj
    · simp [tensorLegendreDerivL2_eq_zero_of_lt_left (Nat.lt_of_not_ge hk)]
    · simp [tensorLegendreDerivL2_eq_zero_of_lt_right k (Nat.lt_of_not_ge hj)]

/-- `mixedDerivC r 0 = 0`. -/
@[simp, grind =]
theorem mixedDerivC_zero (r : ℕ) : mixedDerivC r 0 = 0 := by simp [mixedDerivC_def]

/-- `mixedDerivL2 r 0 = 0`. -/
@[simp, grind =]
theorem mixedDerivL2_zero (r : ℕ) : mixedDerivL2 r 0 = 0 := by simp [mixedDerivL2_def]

/-- When the `ContSquare` series of $f^{(r,r)}$ is summable, its image under `contToL2` agrees
with `mixedDerivL2 r f`. -/
theorem contToL2_mixedDerivC_of_summable (r : ℕ) {f : L2Square}
    (hsum : Summable fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2) :
    contToL2 (mixedDerivC r f) = mixedDerivL2 r f := by
  rw [mixedDerivC_def, mixedDerivL2_def, ContinuousLinearMap.map_tsum contToL2 hsum]
  refine tsum_congr fun kj ↦ ?_
  rw [map_smul, tensorLegendreDerivL2_def]

/-! ### 6. Galerkin Information, Worst-Case Error, Minimal Radius, and Explicit Constants -/

/-- Bounded index domain $\Omega \subset [r, \infty) \times [r, \infty)$ in the coordinate plane. -/
def AdmissibleDomain (r : ℕ) (Ω : Finset (ℕ × ℕ)) : Prop :=
  ∀ kj ∈ Ω, r ≤ kj.1 ∧ r ≤ kj.2

/-- Definitional equivalence for `AdmissibleDomain`. -/
theorem admissibleDomain_iff (r : ℕ) (Ω : Finset (ℕ × ℕ)) :
    AdmissibleDomain r Ω ↔ ∀ kj ∈ Ω, r ≤ kj.1 ∧ r ≤ kj.2 := Iff.rfl

/-- The empty domain is admissible for every order `r`. -/
theorem admissibleDomain_empty (r : ℕ) : AdmissibleDomain r ∅ := by simp [AdmissibleDomain]

/-- The hyperbolic cross $\Gamma_n$ is an admissible domain in $[r, \infty)^2$. -/
theorem admissibleDomain_hyperbolicCross (r n : ℕ) :
    AdmissibleDomain r (hyperbolicCross r n) := fun _ hkj ↦
  ⟨(mem_hyperbolicCross_iff.mp hkj).1, (mem_hyperbolicCross_iff.mp hkj).2.2.1⟩

/-- The square box $\square_n = [r, n]^2$ is an admissible domain in $[r, \infty)^2$. -/
theorem admissibleDomain_boxDomain (r n : ℕ) :
    AdmissibleDomain r (boxDomain r n) := fun _ hkj ↦
  ⟨(mem_boxDomain_iff.mp hkj).1, (mem_boxDomain_iff.mp hkj).2.2.1⟩

/-- Galerkin information vector $G(\Omega, \overline{f}^\delta) \in \mathbb{R}^{\Omega}$
extracting the perturbed Fourier–Legendre coefficients indexed by $\Omega$. -/
def galerkinInfo (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) : Ω → ℝ :=
  fun kj ↦ fDelta kj.1

/-- Pointwise evaluation of `galerkinInfo`. -/
@[simp, grind =]
theorem galerkinInfo_apply (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) (kj : Ω) :
    galerkinInfo Ω fDelta kj = fDelta kj.1 := rfl

/-- Worst-case error $\varepsilon_\delta(L^\mu_{s,2}, \psi^{(r,r)}(\Omega), L_2, \ell_p)$ of a
numerical differentiation algorithm $\psi : \mathbb{R}^\Omega \to L_2(Q)$ on the unit ball
$L^\mu_{s,2}$, valued in `ℝ≥0∞`. -/
noncomputable def algoErrorL2 (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ f)
    (fDelta : ℕ × ℕ → ℝ) (_ : IsDeltaPerturbation p δ f fDelta),
    ENNReal.ofReal ‖mixedDerivL2 r f - ψ (galerkinInfo Ω fDelta)‖

/-- Definitional unfolding of `algoErrorL2`. -/
theorem algoErrorL2_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) :
    algoErrorL2 r s μ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ f)
        (fDelta : ℕ × ℕ → ℝ) (_ : IsDeltaPerturbation p δ f fDelta),
        ENNReal.ofReal ‖mixedDerivL2 r f - ψ (galerkinInfo Ω fDelta)‖ := rfl

/-- Worst-case error $\varepsilon_\delta(L^\mu_{s,2}, \psi^{(r,r)}(\Omega), C, \ell_p)$ of a
numerical differentiation algorithm $\psi : \mathbb{R}^\Omega \to C(Q)$ on the unit ball
$L^\mu_{s,2}$, valued in `ℝ≥0∞`. -/
noncomputable def algoErrorC (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContSquare) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ f)
    (fDelta : ℕ × ℕ → ℝ) (_ : IsDeltaPerturbation p δ f fDelta),
    ENNReal.ofReal ‖mixedDerivC r f - ψ (galerkinInfo Ω fDelta)‖

/-- Definitional unfolding of `algoErrorC`. -/
theorem algoErrorC_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContSquare) :
    algoErrorC r s μ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ f)
        (fDelta : ℕ × ℕ → ℝ) (_ : IsDeltaPerturbation p δ f fDelta),
        ENNReal.ofReal ‖mixedDerivC r f - ψ (galerkinInfo Ω fDelta)‖ := rfl

/-- Minimal radius of Galerkin information $R^{(r,r)}_{N,\delta}(L^\mu_{s,2}, L_2, \ell_p)$ in the
$L_2(Q)$ metric over all admissible domains $\Omega$ with $\mathrm{card}(\Omega) \le N$ and all
algorithms $\psi : \mathbb{R}^\Omega \to L_2(Q)$. -/
noncomputable def minimalRadiusL2 (r N : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : AdmissibleDomain r Ω) (_ : Ω.card ≤ N)
    (ψ : (Ω → ℝ) → L2Square),
    algoErrorL2 r s μ p δ Ω ψ

/-- Definitional unfolding of `minimalRadiusL2`. -/
theorem minimalRadiusL2_def (r N : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    minimalRadiusL2 r N s μ p δ =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : AdmissibleDomain r Ω) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → L2Square),
        algoErrorL2 r s μ p δ Ω ψ := rfl

/-- Minimal radius of Galerkin information $R^{(r,r)}_{N,\delta}(L^\mu_{s,2}, C, \ell_p)$ in the
uniform $C(Q)$ metric over all admissible domains $\Omega$ with $\mathrm{card}(\Omega) \le N$ and
all algorithms $\psi : \mathbb{R}^\Omega \to C(Q)$. -/
noncomputable def minimalRadiusC (r N : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : AdmissibleDomain r Ω) (_ : Ω.card ≤ N)
    (ψ : (Ω → ℝ) → ContSquare),
    algoErrorC r s μ p δ Ω ψ

/-- Definitional unfolding of `minimalRadiusC`. -/
theorem minimalRadiusC_def (r N : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    minimalRadiusC r N s μ p δ =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : AdmissibleDomain r Ω) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → ContSquare),
        algoErrorC r s μ p δ Ω ψ := rfl

/-- Equivalence of `inf_{ψ : (Ω → ℝ) → L2Square}` with `inf_{ψ : (Fin Ω.card → ℝ) → L2Square}`
via `Fintype.equivFin Ω`. -/
theorem iInf_algoErrorL2_eq_fin (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ)) :
    (⨅ ψ : (Ω → ℝ) → L2Square, algoErrorL2 r s μ p δ Ω ψ) =
      ⨅ ψFin : (Fin (Fintype.card Ω) → ℝ) → L2Square,
        algoErrorL2 r s μ p δ Ω (fun info ↦ ψFin (info ∘ (Fintype.equivFin Ω).symm)) := by
  let e : ((Fin (Fintype.card Ω) → ℝ) → L2Square) ≃ ((Ω → ℝ) → L2Square) :=
    Equiv.arrowCongr (Equiv.arrowCongr (Fintype.equivFin Ω).symm (Equiv.refl ℝ)) (Equiv.refl _)
  exact (e.iInf_comp (g := algoErrorL2 r s μ p δ Ω)).symm

/-- Equivalence of `inf_{ψ : (Ω → ℝ) → ContSquare}` with
`inf_{ψ : (Fin Ω.card → ℝ) → ContSquare}` via `Fintype.equivFin Ω`. -/
theorem iInf_algoErrorC_eq_fin (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ)) :
    (⨅ ψ : (Ω → ℝ) → ContSquare, algoErrorC r s μ p δ Ω ψ) =
      ⨅ ψFin : (Fin (Fintype.card Ω) → ℝ) → ContSquare,
        algoErrorC r s μ p δ Ω (fun info ↦ ψFin (info ∘ (Fintype.equivFin Ω).symm)) := by
  let e : ((Fin (Fintype.card Ω) → ℝ) → ContSquare) ≃ ((Ω → ℝ) → ContSquare) :=
    Equiv.arrowCongr (Equiv.arrowCongr (Fintype.equivFin Ω).symm (Equiv.refl ℝ)) (Equiv.refl _)
  exact (e.iInf_comp (g := algoErrorC r s μ p δ Ω)).symm

/-- Normalization constant $\widetilde{c} = (1 + 4^{s\mu})^{-1/s}$ in the lower-bound
construction. -/
noncomputable def constTilde (s μ : ℝ) : ℝ := (1 + (4 : ℝ) ^ (s * μ)) ^ (-1 / s)

/-- Definitional unfolding of `constTilde`. -/
theorem constTilde_def (s μ : ℝ) : constTilde s μ = (1 + (4 : ℝ) ^ (s * μ)) ^ (-1 / s) := rfl

/-- Strict positivity $0 < \widetilde{c}$. -/
theorem constTilde_pos (s μ : ℝ) : 0 < constTilde s μ := by
  rw [constTilde_def]
  exact Real.rpow_pos_of_pos
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (s * μ)]) _

/-- Uniform-metric lower-bound constant
$\overline{c} = \frac{\widetilde{c}\sqrt{r + 1/2}}{4^r r^\mu} \frac{(2r)!}{(r!)^2}$. -/
noncomputable def constLine (r : ℕ) (s μ : ℝ) : ℝ :=
  (constTilde s μ * Real.sqrt ((r : ℝ) + 1 / 2) / ((4 : ℝ) ^ r * (r : ℝ) ^ μ)) *
    (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2))

/-- Definitional unfolding of `constLine`. -/
theorem constLine_def (r : ℕ) (s μ : ℝ) :
    constLine r s μ =
      (constTilde s μ * Real.sqrt ((r : ℝ) + 1 / 2) / ((4 : ℝ) ^ r * (r : ℝ) ^ μ)) *
        (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2)) := rfl

/-- Strict positivity $0 < \overline{c}$ for $1 \le r$. -/
theorem constLine_pos {r : ℕ} (hr : 1 ≤ r) (s μ : ℝ) : 0 < constLine r s μ := by
  rw [constLine_def]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact mul_pos
    (div_pos (mul_pos (constTilde_pos s μ) (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hrpos μ)))
    (div_pos (Nat.cast_pos.mpr (2 * r).factorial_pos)
      (pow_pos (Nat.cast_pos.mpr r.factorial_pos) 2))

/-- Integral-metric lower-bound constant $\overline{\overline{c}}$ for $L_2(Q)$ minimal radius. -/
noncomputable def constDoubleLine (r : ℕ) (s μ : ℝ) : ℝ :=
  (constTilde s μ * Real.sqrt ((r : ℝ) + 1 / 2) /
      ((2 : ℝ) ^ (4 * (r : ℝ) - 3 / 2) * (r : ℝ) ^ (μ - 1))) *
    (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2))

/-- Definitional unfolding of `constDoubleLine`. -/
theorem constDoubleLine_def (r : ℕ) (s μ : ℝ) :
    constDoubleLine r s μ =
      (constTilde s μ * Real.sqrt ((r : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (4 * (r : ℝ) - 3 / 2) * (r : ℝ) ^ (μ - 1))) *
        (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2)) := rfl

/-- Strict positivity $0 < \overline{\overline{c}}$ for $1 \le r$. -/
theorem constDoubleLine_pos {r : ℕ} (hr : 1 ≤ r) (s μ : ℝ) : 0 < constDoubleLine r s μ := by
  rw [constDoubleLine_def]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact mul_pos
    (div_pos (mul_pos (constTilde_pos s μ) (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hrpos _)))
    (div_pos (Nat.cast_pos.mpr (2 * r).factorial_pos)
      (pow_pos (Nat.cast_pos.mpr r.factorial_pos) 2))

/-! ### 7. Truncation Algorithm and IBC Upper/Lower Bridges -/

/-- The Galerkin truncation algorithm $\psi_\Omega^{(r,r)} : \mathbb{R}^\Omega \to C(Q)$ acting
solely on the finite information vector `info : Ω → ℝ`. -/
noncomputable def truncationAlgoC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (info : Ω → ℝ) : ContSquare :=
  ∑ kj : Ω, info kj • tensorLegendreDerivC r kj.1.1 kj.1.2

/-- Evaluating `truncationAlgoC r Ω` on `galerkinInfo Ω fDelta` recovers `truncationMethodC`. -/
@[simp, grind =]
theorem truncationAlgoC_galerkinInfo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    truncationAlgoC r Ω (galerkinInfo Ω fDelta) = truncationMethodC r Ω fDelta := by
  rw [truncationAlgoC, truncationMethodC, ← Finset.sum_coe_sort Ω]; rfl

/-- The Galerkin truncation algorithm $\psi_\Omega^{(r,r)} : \mathbb{R}^\Omega \to L_2(Q)$ acting
solely on the finite information vector `info : Ω → ℝ`. -/
noncomputable def truncationAlgoL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (info : Ω → ℝ) : L2Square :=
  ∑ kj : Ω, info kj • tensorLegendreDerivL2 r kj.1.1 kj.1.2

/-- Evaluating `truncationAlgoL2 r Ω` on `galerkinInfo Ω fDelta` recovers `truncationMethodL2`. -/
@[simp, grind =]
theorem truncationAlgoL2_galerkinInfo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    truncationAlgoL2 r Ω (galerkinInfo Ω fDelta) = truncationMethodL2 r Ω fDelta := by
  rw [truncationAlgoL2, truncationMethodL2, ← Finset.sum_coe_sort Ω]; rfl

/-- General IBC upper-bound bridge in $L_2(Q)$ via `truncationAlgoL2`. -/
theorem minimalRadiusL2_le_truncationAlgoL2 {r N : ℕ} {Ω : Finset (ℕ × ℕ)}
    (hΩ : AdmissibleDomain r Ω) (hcard : Ω.card ≤ N) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    minimalRadiusL2 r N s μ p δ ≤ algoErrorL2 r s μ p δ Ω (truncationAlgoL2 r Ω) :=
  iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le_of_le hcard (iInf_le _ (truncationAlgoL2 r Ω))))

/-- Explicit $L_2(Q)$ upper-bound criterion for `algoErrorL2` of `truncationAlgoL2`. -/
theorem algoErrorL2_truncationAlgoL2_le {r : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    {Ω : Finset (ℕ × ℕ)}
    (hB : ∀ (f : L2Square), InSmoothnessUnitBall s μ f →
      ∀ (fDelta : ℕ × ℕ → ℝ), IsDeltaPerturbation p δ f fDelta →
        ‖mixedDerivL2 r f - truncationMethodL2 r Ω fDelta‖ ≤ B) :
    algoErrorL2 r s μ p δ Ω (truncationAlgoL2 r Ω) ≤ ENNReal.ofReal B := by
  rw [algoErrorL2_def]
  refine iSup₂_le fun f hf ↦ iSup₂_le fun fDelta hpert ↦ ?_
  rw [truncationAlgoL2_galerkinInfo]
  exact ENNReal.ofReal_le_ofReal (hB f hf fDelta hpert)

/-- General IBC upper-bound bridge in $C(Q)$ via `truncationAlgoC`. -/
theorem minimalRadiusC_le_truncationAlgoC {r N : ℕ} {Ω : Finset (ℕ × ℕ)}
    (hΩ : AdmissibleDomain r Ω) (hcard : Ω.card ≤ N) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    minimalRadiusC r N s μ p δ ≤ algoErrorC r s μ p δ Ω (truncationAlgoC r Ω) :=
  iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le_of_le hcard (iInf_le _ (truncationAlgoC r Ω))))

/-- Explicit $C(Q)$ upper-bound criterion for `algoErrorC` of `truncationAlgoC`. -/
theorem algoErrorC_truncationAlgoC_le {r : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    {Ω : Finset (ℕ × ℕ)}
    (hB : ∀ (f : L2Square), InSmoothnessUnitBall s μ f →
      ∀ (fDelta : ℕ × ℕ → ℝ), IsDeltaPerturbation p δ f fDelta →
        ‖mixedDerivC r f - truncationMethodC r Ω fDelta‖ ≤ B) :
    algoErrorC r s μ p δ Ω (truncationAlgoC r Ω) ≤ ENNReal.ofReal B := by
  rw [algoErrorC_def]
  refine iSup₂_le fun f hf ↦ iSup₂_le fun fDelta hpert ↦ ?_
  rw [truncationAlgoC_galerkinInfo]
  exact ENNReal.ofReal_le_ofReal (hB f hf fDelta hpert)

private theorem ofReal_half_le_max_norm_sub {X : Type*} [SeminormedAddCommGroup X]
    {a b y : X} {B : ℝ} (hdist : B ≤ ‖a - b‖) :
    ENNReal.ofReal (B / 2) ≤ max (ENNReal.ofReal ‖a - y‖) (ENNReal.ofReal ‖b - y‖) := by
  have htri : B ≤ ‖a - y‖ + ‖b - y‖ := by
    have heq : a - b = (a - y) - (b - y) := by abel
    calc B ≤ ‖a - b‖ := hdist
      _ = ‖(a - y) - (b - y)‖ := by rw [heq]
      _ ≤ ‖a - y‖ + ‖b - y‖ := norm_sub_le _ _
  rcases le_total ‖a - y‖ ‖b - y‖ with h | h
  · exact le_max_of_le_right (ENNReal.ofReal_le_ofReal (by linarith))
  · exact le_max_of_le_left (ENNReal.ofReal_le_ofReal (by linarith))

/-- Two-point indistinguishable-perturbation lower bound for `algoErrorC`. -/
theorem algoErrorC_ge_of_two_point {r : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    {Ω : Finset (ℕ × ℕ)} (ψ : (Ω → ℝ) → ContSquare)
    {f₁ f₂ : L2Square} (hf₁ : InSmoothnessUnitBall s μ f₁) (hf₂ : InSmoothnessUnitBall s μ f₂)
    {fDelta₁ fDelta₂ : ℕ × ℕ → ℝ}
    (hp₁ : IsDeltaPerturbation p δ f₁ fDelta₁) (hp₂ : IsDeltaPerturbation p δ f₂ fDelta₂)
    (hinfo : galerkinInfo Ω fDelta₁ = galerkinInfo Ω fDelta₂)
    (hdist : B ≤ ‖mixedDerivC r f₁ - mixedDerivC r f₂‖) :
    ENNReal.ofReal (B / 2) ≤ algoErrorC r s μ p δ Ω ψ := by
  refine (ofReal_half_le_max_norm_sub (y := ψ (galerkinInfo Ω fDelta₁)) hdist).trans
    (max_le (le_iSup₂_of_le f₁ hf₁ (le_iSup₂_of_le fDelta₁ hp₁ le_rfl)) ?_)
  rw [hinfo]
  exact le_iSup₂_of_le f₂ hf₂ (le_iSup₂_of_le fDelta₂ hp₂ le_rfl)

/-- General IBC two-point lower-bound bridge in $C(Q)$. -/
theorem minimalRadiusC_ge_of_two_point {r N : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hwit : ∀ (Ω : Finset (ℕ × ℕ)), AdmissibleDomain r Ω → Ω.card ≤ N →
      ∃ (f₁ f₂ : L2Square) (fDelta₁ fDelta₂ : ℕ × ℕ → ℝ),
        InSmoothnessUnitBall s μ f₁ ∧ InSmoothnessUnitBall s μ f₂ ∧
        IsDeltaPerturbation p δ f₁ fDelta₁ ∧ IsDeltaPerturbation p δ f₂ fDelta₂ ∧
        galerkinInfo Ω fDelta₁ = galerkinInfo Ω fDelta₂ ∧
        B ≤ ‖mixedDerivC r f₁ - mixedDerivC r f₂‖) :
    ENNReal.ofReal (B / 2) ≤ minimalRadiusC r N s μ p δ := by
  rw [minimalRadiusC_def]
  refine le_iInf₂ fun Ω hΩ ↦ le_iInf fun hcard ↦ ?_
  obtain ⟨f₁, f₂, fDelta₁, fDelta₂, hf₁, hf₂, hp₁, hp₂, hinfo, hdist⟩ := hwit Ω hΩ hcard
  exact le_iInf fun ψ ↦ algoErrorC_ge_of_two_point ψ hf₁ hf₂ hp₁ hp₂ hinfo hdist

/-- Two-point indistinguishable-perturbation lower bound for `algoErrorL2`. -/
theorem algoErrorL2_ge_of_two_point {r : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    {Ω : Finset (ℕ × ℕ)} (ψ : (Ω → ℝ) → L2Square)
    {f₁ f₂ : L2Square} (hf₁ : InSmoothnessUnitBall s μ f₁) (hf₂ : InSmoothnessUnitBall s μ f₂)
    {fDelta₁ fDelta₂ : ℕ × ℕ → ℝ}
    (hp₁ : IsDeltaPerturbation p δ f₁ fDelta₁) (hp₂ : IsDeltaPerturbation p δ f₂ fDelta₂)
    (hinfo : galerkinInfo Ω fDelta₁ = galerkinInfo Ω fDelta₂)
    (hdist : B ≤ ‖mixedDerivL2 r f₁ - mixedDerivL2 r f₂‖) :
    ENNReal.ofReal (B / 2) ≤ algoErrorL2 r s μ p δ Ω ψ := by
  refine (ofReal_half_le_max_norm_sub (y := ψ (galerkinInfo Ω fDelta₁)) hdist).trans
    (max_le (le_iSup₂_of_le f₁ hf₁ (le_iSup₂_of_le fDelta₁ hp₁ le_rfl)) ?_)
  rw [hinfo]
  exact le_iSup₂_of_le f₂ hf₂ (le_iSup₂_of_le fDelta₂ hp₂ le_rfl)

/-- General IBC two-point lower-bound bridge in $L_2(Q)$. -/
theorem minimalRadiusL2_ge_of_two_point {r N : ℕ} {s μ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hwit : ∀ (Ω : Finset (ℕ × ℕ)), AdmissibleDomain r Ω → Ω.card ≤ N →
      ∃ (f₁ f₂ : L2Square) (fDelta₁ fDelta₂ : ℕ × ℕ → ℝ),
        InSmoothnessUnitBall s μ f₁ ∧ InSmoothnessUnitBall s μ f₂ ∧
        IsDeltaPerturbation p δ f₁ fDelta₁ ∧ IsDeltaPerturbation p δ f₂ fDelta₂ ∧
        galerkinInfo Ω fDelta₁ = galerkinInfo Ω fDelta₂ ∧
        B ≤ ‖mixedDerivL2 r f₁ - mixedDerivL2 r f₂‖) :
    ENNReal.ofReal (B / 2) ≤ minimalRadiusL2 r N s μ p δ := by
  rw [minimalRadiusL2_def]
  refine le_iInf₂ fun Ω hΩ ↦ le_iInf fun hcard ↦ ?_
  obtain ⟨f₁, f₂, fDelta₁, fDelta₂, hf₁, hf₂, hp₁, hp₂, hinfo, hdist⟩ := hwit Ω hΩ hcard
  exact le_iInf fun ψ ↦ algoErrorL2_ge_of_two_point ψ hf₁ hf₂ hp₁ hp₂ hinfo hdist

end Papers.arxiv_2407_03327
