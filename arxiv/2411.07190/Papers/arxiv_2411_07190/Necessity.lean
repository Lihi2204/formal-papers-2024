module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_07190.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Necessity Direction for Finite Products of Sines

This module formalizes the necessity direction of Favorov's characterization of finite products of
sines among absolutely convergent Dirichlet series with imaginary exponents and only real zeros
(`arXiv:2411.07190`, lines 130–140):

1. **Real-rootedness of finite products of sines**: any non-degenerate affine sine factor
   `z ↦ Complex.sin (α * z + β)` (`α ≠ 0`) and any non-degenerate finite product of sines
   `C * exp (i * a * z) * ∏ j, sin (α_j * z + β_j)` has only real zeros (`HasOnlyRealZeros`).
2. **Dirichlet series representation**: expanding `sin w = (exp (i w) - exp (-i w)) / (2 i)`
   expresses every finite product of sines as a finite exponential polynomial `ExpPoly` and hence
   as an absolutely convergent `DirichletSeries` via `DirichletSeries.ofExpPoly`.
3. **Single-sine logarithmic-derivative expansions**: for `α > 0` and `β ∈ ℝ`, the cotangent
   factor `α * cos (α z + β) / sin (α z + β)` expands into an exponentially decaying geometric
   Dirichlet series in `Im z > 0` (positive frequencies `α * (n + 1) / π`) and in `Im z < 0`
   (negative frequencies `-α * (n + 1) / π`).
4. **Full necessity theorem and concrete non-periodic witness**: summing the logarithmic
   derivatives over the normal-form factors of a real-rooted finite product of sines establishes
   `HasLogDerivHalfPlaneExpansion` and `HasLinearCoeffGrowth`, illustrated on the non-periodic
   two-sine product `sin (π z) * sin (√2 π z)`.

## Main declarations

* `Papers.arxiv_2411_07190.sin_mul_add_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.isFiniteProductOfSines_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.isFiniteProductOfSines_exists_dirichletSeries`
* `Papers.arxiv_2411_07190.hasSum_logDeriv_sin_pos_im`
* `Papers.arxiv_2411_07190.hasSum_logDeriv_sin_neg_im`
* `Papers.arxiv_2411_07190.necessity_of_isFiniteProductOfSines`
* `Papers.arxiv_2411_07190.twoSineProductExpPoly`,
  `Papers.arxiv_2411_07190.twoSineProductSeries`,
  `Papers.arxiv_2411_07190.twoSineProductSeries_apply`,
  `Papers.arxiv_2411_07190.twoSineProductSeries_hasOnlyRealZeros`,
  `Papers.arxiv_2411_07190.twoSineProductSeries_isFiniteProductOfSines`,
  `Papers.arxiv_2411_07190.twoSineProductSeries_necessity`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 105–108: `sin_mul_add_hasOnlyRealZeros`,
  `isFiniteProductOfSines_hasOnlyRealZeros`, `isFiniteProductOfSines_exists_dirichletSeries`
* Lines 130–134: `hasSum_logDeriv_sin_pos_im`, `hasSum_logDeriv_sin_neg_im`
* Lines 136–140: `necessity_of_isFiniteProductOfSines`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### 1. Real-Rootedness and Exponential Polynomial Expansion -/

/-- Any non-constant real-affine sine function `z ↦ Complex.sin (α * z + β)` with `α ≠ 0` has
only real zeros (`z.im = 0`). -/
theorem sin_mul_add_hasOnlyRealZeros {α β : ℝ} (hα : α ≠ 0) :
    HasOnlyRealZeros (fun z : ℂ ↦ Complex.sin ((α : ℂ) * z + (β : ℂ))) := by
  intro z hz
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hz
  have him : ((α : ℂ) * z + (β : ℂ)).im = ((k : ℂ) * (Real.pi : ℂ)).im :=
    congr_arg Complex.im hk
  simp at him
  exact him.resolve_left hα

/-- Any non-degenerate finite product of sines
`C * exp (i * a * z) * ∏ j, sin (α_j * z + β_j)` with `C ≠ 0` and no identically zero constant
factor has only real zeros. -/
theorem isFiniteProductOfSines_hasOnlyRealZeros {f : ℂ → ℂ}
    (hf : ∃ (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ),
      C ≠ 0 ∧ (∀ j, α j = 0 → Complex.sin (β j : ℂ) ≠ 0) ∧
      ∀ z, f z = C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j, Complex.sin ((α j : ℂ) * z + (β j : ℂ))) :
    HasOnlyRealZeros f := by
  obtain ⟨C, a, J, α, β, hC, hnz, hrepr⟩ := hf
  intro z hz
  rw [hrepr z] at hz
  have hexp : C * Complex.exp (Complex.I * (a : ℂ) * z) ≠ 0 :=
    mul_ne_zero hC (Complex.exp_ne_zero _)
  have hprod : (∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ))) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hexp
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
  by_cases hαj : α j = 0
  · exfalso
    apply hnz j hαj
    simpa [hαj] using hj
  · exact sin_mul_add_hasOnlyRealZeros hαj z hj

private def expPolySingleTerm (C : ℂ) (ω : ℝ) : ExpPoly where
  numTerms := 1
  coeff := ![C]
  freq := ![ω]

private theorem expPolySingleTerm_apply (C : ℂ) (ω : ℝ) (z : ℂ) :
    (expPolySingleTerm C ω : ℂ → ℂ) z =
      C * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) := by
  simp [ExpPoly.eval_def, expPolySingleTerm]

private def expPolyMulSin (P : ExpPoly) (α β : ℝ) : ExpPoly where
  numTerms := P.numTerms + P.numTerms
  coeff := Fin.addCases
    (fun j ↦ P.coeff j * (Complex.exp (Complex.I * (β : ℂ)) / (2 * Complex.I)))
    (fun j ↦ P.coeff j * (-Complex.exp (-Complex.I * (β : ℂ)) / (2 * Complex.I)))
  freq := Fin.addCases
    (fun j ↦ P.freq j + α / (2 * Real.pi))
    (fun j ↦ P.freq j - α / (2 * Real.pi))

private theorem complex_sin_affine_decomp (α β : ℝ) (z : ℂ) :
    Complex.sin ((α : ℂ) * z + (β : ℂ)) =
      (Complex.exp (Complex.I * (β : ℂ)) / (2 * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * ((α / (2 * Real.pi) : ℝ) : ℂ) * z) +
      (-Complex.exp (-Complex.I * (β : ℂ)) / (2 * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(α / (2 * Real.pi)) : ℝ) : ℂ) * z) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpos_arg :
      2 * Real.pi * Complex.I * ((α / (2 * Real.pi) : ℝ) : ℂ) * z =
        Complex.I * (α : ℂ) * z := by
    push_cast
    field_simp [hpi]
  have hneg_arg :
      2 * Real.pi * Complex.I * ((-(α / (2 * Real.pi)) : ℝ) : ℂ) * z =
        -(Complex.I * (α : ℂ) * z) := by
    push_cast
    field_simp [hpi]
  rw [hpos_arg, hneg_arg, Complex.sin]
  have he1 : Complex.exp (-((α : ℂ) * z + (β : ℂ)) * Complex.I) =
      Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ) * z)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have he2 : Complex.exp (((α : ℂ) * z + (β : ℂ)) * Complex.I) =
      Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α : ℂ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he1, he2]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  simp only [Complex.I_sq]
  ring

private theorem expPolyMulSin_apply (P : ExpPoly) (α β : ℝ) (z : ℂ) :
    (expPolyMulSin P α β : ℂ → ℂ) z =
      P z * Complex.sin ((α : ℂ) * z + (β : ℂ)) := by
  rw [ExpPoly.eval_def, expPolyMulSin, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hleft :
      (∑ j : Fin P.numTerms,
        P.coeff j * (Complex.exp (Complex.I * (β : ℂ)) / (2 * Complex.I)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((P.freq j + α / (2 * Real.pi) : ℝ) : ℂ) * z)) =
      P z * ((Complex.exp (Complex.I * (β : ℂ)) / (2 * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * ((α / (2 * Real.pi) : ℝ) : ℂ) * z)) := by
    rw [ExpPoly.eval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        ((P.freq j + α / (2 * Real.pi) : ℝ) : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((α / (2 * Real.pi) : ℝ) : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hright :
      (∑ j : Fin P.numTerms,
        P.coeff j * (-Complex.exp (-Complex.I * (β : ℂ)) / (2 * Complex.I)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((P.freq j - α / (2 * Real.pi) : ℝ) : ℂ) * z)) =
      P z * ((-Complex.exp (-Complex.I * (β : ℂ)) / (2 * Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(α / (2 * Real.pi)) : ℝ) : ℂ) * z)) := by
    rw [ExpPoly.eval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        ((P.freq j - α / (2 * Real.pi) : ℝ) : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * (P.freq j : ℂ) * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(α / (2 * Real.pi)) : ℝ) : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [hleft, hright, ← mul_add, ← complex_sin_affine_decomp]

private theorem exists_expPoly_of_sin_prod (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ) :
    ∃ P : ExpPoly, ∀ z : ℂ,
      C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) = P z := by
  induction J with
  | zero =>
    refine ⟨expPolySingleTerm C (a / (2 * Real.pi)), fun z ↦ ?_⟩
    rw [expPolySingleTerm_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    congr 1
    push_cast
    field_simp [hpi]
  | succ J ih =>
    obtain ⟨P, hP⟩ := ih (fun j ↦ α j.succ) (fun j ↦ β j.succ)
    refine ⟨expPolyMulSin P (α 0) (β 0), fun z ↦ ?_⟩
    rw [expPolyMulSin_apply, ← hP z, Fin.prod_univ_succ]
    ring

/-- Every finite product of sines `IsFiniteProductOfSines f` agrees pointwise on `ℂ` with an
absolutely convergent `DirichletSeries` obtained from expanding the sine factors into complex
exponentials. -/
theorem isFiniteProductOfSines_exists_dirichletSeries {f : ℂ → ℂ}
    (hf : IsFiniteProductOfSines f) :
    ∃ Q : DirichletSeries, ∀ z : ℂ, f z = Q z := by
  obtain ⟨C, a, J, α, β, hrepr⟩ := hf
  obtain ⟨P, hP⟩ := exists_expPoly_of_sin_prod C a J α β
  refine ⟨DirichletSeries.ofExpPoly P, fun z ↦ ?_⟩
  rw [DirichletSeries.ofExpPoly_apply, ← hP z, hrepr z]

/-! ### 2. Logarithmic-Derivative Expansions for Single Sine Factors -/

private theorem sin_affine_ne_zero_of_im_ne_zero {α β : ℝ} (hα : α ≠ 0) {z : ℂ}
    (hz : z.im ≠ 0) :
    Complex.sin ((α : ℂ) * z + (β : ℂ)) ≠ 0 := by
  intro h0
  exact hz (sin_mul_add_hasOnlyRealZeros hα z h0)

/-- Upper half-plane geometric Dirichlet series expansion of the logarithmic derivative
`(α * cos (α z + β)) / sin (α z + β)` for `α > 0` and `Im z > 0`. -/
theorem hasSum_logDeriv_sin_pos_im {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.im) :
    HasSum
      (fun n : ℕ ↦
        (-2 * Complex.I * (α : ℂ) *
            Complex.exp (2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z))
      ((α : ℂ) * Complex.cos ((α : ℂ) * z + (β : ℂ)) /
          Complex.sin ((α : ℂ) * z + (β : ℂ)) +
        Complex.I * (α : ℂ)) := by
  let w : ℂ := (α : ℂ) * z + (β : ℂ)
  let q : ℂ := Complex.exp (2 * Complex.I * w)
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * Complex.I * w).re = -2 * α * z.im := by
      simp [w, Complex.mul_re, Complex.mul_im]
      ring
    rw [hre]
    nlinarith
  have hgeom : HasSum (fun n : ℕ ↦ q * q ^ n) (q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hq_norm).mul_left q
  have hscaled := hgeom.mul_left (-2 * Complex.I * (α : ℂ))
  have hterm :
      (fun n : ℕ ↦ (-2 * Complex.I * (α : ℂ)) * (q * q ^ n)) =
      (fun n : ℕ ↦
        (-2 * Complex.I * (α : ℂ) *
            Complex.exp (2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z)) := by
    ext n
    have hqpow : q * q ^ n = Complex.exp (2 * Complex.I * w * ((n + 1 : ℕ) : ℂ)) := by
      rw [← pow_succ', ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp_split :
        Complex.exp (2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ)) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z) =
        Complex.exp (2 * Complex.I * w * ((n + 1 : ℕ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [w]
      push_cast
      field_simp [hpi]
      ring
    rw [hqpow, ← hexp_split]
    ring
  rw [hterm] at hscaled
  convert hscaled using 1
  set ep : ℂ := Complex.exp (Complex.I * w)
  set em : ℂ := Complex.exp (-Complex.I * w)
  have hepm : ep * em = 1 := by
    dsimp only [ep, em]
    rw [← Complex.exp_add]
    simp
  have hqep : q = ep ^ 2 := by
    dsimp only [q, ep]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1q : 1 - q ≠ 0 := by
    intro h0
    have hq1 : q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, norm_one] at hq_norm
    exact lt_irrefl 1 hq_norm
  have hsin_eq : Complex.sin w = (ep - em) / (2 * Complex.I) := by
    rw [Complex.sin]
    have h1 : Complex.exp (-w * Complex.I) = em := by
      dsimp only [em]; congr 1; ring
    have h2 : Complex.exp (w * Complex.I) = ep := by
      dsimp only [ep]; congr 1; ring
    rw [h1, h2]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    simp only [Complex.I_sq]
    ring
  have hcos_eq : Complex.cos w = (ep + em) / 2 := by
    rw [Complex.cos]
    have h1 : Complex.exp (w * Complex.I) = ep := by
      dsimp only [ep]; congr 1; ring
    have h2 : Complex.exp (-w * Complex.I) = em := by
      dsimp only [em]; congr 1; ring
    rw [h1, h2]
  have hdiff_ne : ep - em ≠ 0 := by
    intro h0
    apply sin_affine_ne_zero_of_im_ne_zero hα.ne' hz.ne'
    change Complex.sin w = 0
    rw [hsin_eq, h0, zero_div]
  rw [hsin_eq, hcos_eq, hqep]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1ep2 : 1 - ep ^ 2 ≠ 0 := by
    rw [← hqep]
    exact h1q
  have hepm1 : ep ^ 2 * em = ep := by
    calc ep ^ 2 * em = ep * (ep * em) := by ring
      _ = ep := by rw [hepm, mul_one]
  field_simp [hI, hdiff_ne, h1ep2]
  linear_combination -2 * (α : ℂ) * hepm1

/-- Lower half-plane geometric Dirichlet series expansion of the logarithmic derivative
`(α * cos (α z + β)) / sin (α z + β)` for `α > 0` and `Im z < 0`. -/
theorem hasSum_logDeriv_sin_neg_im {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : z.im < 0) :
    HasSum
      (fun n : ℕ ↦
        (2 * Complex.I * (α : ℂ) *
            Complex.exp (-2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((-α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z))
      ((α : ℂ) * Complex.cos ((α : ℂ) * z + (β : ℂ)) /
          Complex.sin ((α : ℂ) * z + (β : ℂ)) -
        Complex.I * (α : ℂ)) := by
  let w : ℂ := (α : ℂ) * z + (β : ℂ)
  let q : ℂ := Complex.exp (-2 * Complex.I * w)
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (-2 * Complex.I * w).re = 2 * α * z.im := by
      simp [w, Complex.mul_re, Complex.mul_im]
      ring
    rw [hre]
    nlinarith
  have hgeom : HasSum (fun n : ℕ ↦ q * q ^ n) (q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hq_norm).mul_left q
  have hscaled := hgeom.mul_left (2 * Complex.I * (α : ℂ))
  have hterm :
      (fun n : ℕ ↦ (2 * Complex.I * (α : ℂ)) * (q * q ^ n)) =
      (fun n : ℕ ↦
        (2 * Complex.I * (α : ℂ) *
            Complex.exp (-2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ))) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((-α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z)) := by
    ext n
    have hqpow : q * q ^ n = Complex.exp (-2 * Complex.I * w * ((n + 1 : ℕ) : ℂ)) := by
      rw [← pow_succ', ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp_split :
        Complex.exp (-2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ)) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((-α * ((n + 1 : ℕ) : ℝ) / Real.pi : ℝ) : ℂ)) * z) =
        Complex.exp (-2 * Complex.I * w * ((n + 1 : ℕ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [w]
      push_cast
      field_simp [hpi]
      ring
    rw [hqpow, ← hexp_split]
    ring
  rw [hterm] at hscaled
  convert hscaled using 1
  set ep : ℂ := Complex.exp (Complex.I * w)
  set em : ℂ := Complex.exp (-Complex.I * w)
  have hepm : ep * em = 1 := by
    dsimp only [ep, em]
    rw [← Complex.exp_add]
    simp
  have hqem : q = em ^ 2 := by
    dsimp only [q, em]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1q : 1 - q ≠ 0 := by
    intro h0
    have hq1 : q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, norm_one] at hq_norm
    exact lt_irrefl 1 hq_norm
  have hsin_eq : Complex.sin w = (ep - em) / (2 * Complex.I) := by
    rw [Complex.sin]
    have h1 : Complex.exp (-w * Complex.I) = em := by
      dsimp only [em]; congr 1; ring
    have h2 : Complex.exp (w * Complex.I) = ep := by
      dsimp only [ep]; congr 1; ring
    rw [h1, h2]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    simp only [Complex.I_sq]
    ring
  have hcos_eq : Complex.cos w = (ep + em) / 2 := by
    rw [Complex.cos]
    have h1 : Complex.exp (w * Complex.I) = ep := by
      dsimp only [ep]; congr 1; ring
    have h2 : Complex.exp (-w * Complex.I) = em := by
      dsimp only [em]; congr 1; ring
    rw [h1, h2]
  have hdiff_ne : ep - em ≠ 0 := by
    intro h0
    apply sin_affine_ne_zero_of_im_ne_zero hα.ne' hz.ne
    change Complex.sin w = 0
    rw [hsin_eq, h0, zero_div]
  rw [hsin_eq, hcos_eq, hqem]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1em2 : 1 - em ^ 2 ≠ 0 := by
    rw [← hqem]
    exact h1q
  have hepm2 : ep * em ^ 2 = em := by
    calc ep * em ^ 2 = (ep * em) * em := by ring
      _ = em := by rw [hepm, one_mul]
  field_simp [hI, hdiff_ne, h1em2]
  linear_combination -2 * (α : ℂ) * hepm2

/-! ### 3. Logarithmic Derivative of a Finite Product and Necessity Theorem -/

private theorem deriv_sin_affine (α β : ℝ) (z : ℂ) :
    deriv (fun w : ℂ ↦ Complex.sin ((α : ℂ) * w + (β : ℂ))) z =
      (α : ℂ) * Complex.cos ((α : ℂ) * z + (β : ℂ)) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w + (β : ℂ)) (α : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (α : ℂ)).add_const (β : ℂ)
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin ((α : ℂ) * w + (β : ℂ)))
      (Complex.cos ((α : ℂ) * z + (β : ℂ)) * (α : ℂ)) z :=
    (Complex.hasDerivAt_sin _).comp z hlin
  rw [hsin.deriv]
  ring

private theorem logDeriv_mul_finProd {J : ℕ} {g : ℂ → ℂ} {f : Fin J → ℂ → ℂ} {z : ℂ}
    (hg_diff : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0)
    (hf_diff : ∀ j : Fin J, DifferentiableAt ℂ (f j) z) (hf0 : ∀ j : Fin J, f j z ≠ 0) :
    deriv (fun w : ℂ ↦ g w * ∏ j : Fin J, f j w) z / (g z * ∏ j : Fin J, f j z) =
      deriv g z / g z + ∑ j : Fin J, deriv (f j) z / f j z := by
  induction J generalizing g with
  | zero =>
    simp
  | succ J ih =>
    have hprod_eq : (fun w : ℂ ↦ g w * ∏ j : Fin (J + 1), f j w) =
        (fun w : ℂ ↦ (g w * f 0 w) * ∏ j : Fin J, f j.succ w) := by
      ext w
      rw [Fin.prod_univ_succ]
      ring
    have hg0_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g w * f 0 w) z :=
      hg_diff.mul (hf_diff 0)
    have hg0_ne : g z * f 0 z ≠ 0 := mul_ne_zero hg0 (hf0 0)
    have hderiv_mul : deriv (fun w : ℂ ↦ g w * f 0 w) z =
        deriv g z * f 0 z + g z * deriv (f 0) z :=
      (hg_diff.hasDerivAt.mul (hf_diff 0).hasDerivAt).deriv
    rw [hprod_eq, Fin.prod_univ_succ, ← mul_assoc,
      ih hg0_diff hg0_ne (fun j ↦ hf_diff j.succ) (fun j ↦ hf0 j.succ),
      Fin.sum_univ_succ, hderiv_mul]
    have hf00 : f 0 z ≠ 0 := hf0 0
    field_simp [hg0, hf00]
    ring

private theorem logDeriv_sin_prod_form (C : ℂ) (a : ℝ) (J : ℕ) (α β : Fin J → ℝ)
    (hC : C ≠ 0) (hα : ∀ j : Fin J, 0 < α j) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (fun w : ℂ ↦
        C * Complex.exp (Complex.I * (a : ℂ) * w) *
          ∏ j : Fin J, Complex.sin ((α j : ℂ) * w + (β j : ℂ))) z /
      (C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ))) =
      Complex.I * (a : ℂ) +
        ∑ j : Fin J,
          (α j : ℂ) * Complex.cos ((α j : ℂ) * z + (β j : ℂ)) /
            Complex.sin ((α j : ℂ) * z + (β j : ℂ)) := by
  let g : ℂ → ℂ := fun w ↦ C * Complex.exp (Complex.I * (a : ℂ) * w)
  have hg_diff : DifferentiableAt ℂ g z := by
    dsimp only [g]
    fun_prop
  have hg0 : g z ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  have hg_deriv : deriv g z / g z = Complex.I * (a : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (a : ℂ) * w) (Complex.I * (a : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Complex.I * (a : ℂ))
    have hexp : HasDerivAt g (C * (Complex.exp (Complex.I * (a : ℂ) * z) *
        (Complex.I * (a : ℂ)))) z :=
      ((Complex.hasDerivAt_exp _).comp z hlin).const_mul C
    rw [hexp.deriv]
    dsimp only [g]
    field_simp [hg0]
  have hf_diff : ∀ j : Fin J,
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sin ((α j : ℂ) * w + (β j : ℂ))) z := by
    intro j
    fun_prop
  have hf0 : ∀ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) ≠ 0 :=
    fun j ↦ sin_affine_ne_zero_of_im_ne_zero (hα j).ne' hz
  rw [logDeriv_mul_finProd hg_diff hg0 hf_diff hf0, hg_deriv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_sin_affine]

private def singleSineCoeff (α β γ : ℝ) : ℂ := by
  classical
  exact if hpos : ∃ n : ℕ, γ = α * ((n + 1 : ℕ) : ℝ) / Real.pi then
    -2 * Complex.I * (α : ℂ) *
      Complex.exp (2 * Complex.I * (β : ℂ) * ((Classical.choose hpos + 1 : ℕ) : ℂ))
  else if hneg : ∃ n : ℕ, γ = -α * ((n + 1 : ℕ) : ℝ) / Real.pi then
    2 * Complex.I * (α : ℂ) *
      Complex.exp (-2 * Complex.I * (β : ℂ) * ((Classical.choose hneg + 1 : ℕ) : ℂ))
  else
    0

private theorem singleSineCoeff_pos_freq {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    singleSineCoeff α β (α * ((n + 1 : ℕ) : ℝ) / Real.pi) =
      -2 * Complex.I * (α : ℂ) * Complex.exp (2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
  classical
  have hex : ∃ m : ℕ, α * ((n + 1 : ℕ) : ℝ) / Real.pi = α * ((m + 1 : ℕ) : ℝ) / Real.pi :=
    ⟨n, rfl⟩
  dsimp only [singleSineCoeff]
  rw [dite_eq_left hex]
  congr 4
  have hspec : α * ((n + 1 : ℕ) : ℝ) / Real.pi =
      α * ((Classical.choose hex + 1 : ℕ) : ℝ) / Real.pi :=
    Classical.choose_spec hex
  have h1 : ((n + 1 : ℕ) : ℝ) = ((Classical.choose hex + 1 : ℕ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : α * ((n + 1 : ℕ) : ℝ) = α * ((Classical.choose hex + 1 : ℕ) : ℝ) := by
      calc α * ((n + 1 : ℕ) : ℝ)
          = (α * ((n + 1 : ℕ) : ℝ) / Real.pi) * Real.pi := (div_mul_cancel₀ _ hpi).symm
        _ = (α * ((Classical.choose hex + 1 : ℕ) : ℝ) / Real.pi) * Real.pi :=
            congrArg (· * Real.pi) hspec
        _ = α * ((Classical.choose hex + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hpi
    exact mul_left_cancel₀ hα.ne' hmul
  exact (Nat.cast_injective h1).symm

private theorem singleSineCoeff_neg_freq {α β : ℝ} (hα : 0 < α) (n : ℕ) :
    singleSineCoeff α β (-α * ((n + 1 : ℕ) : ℝ) / Real.pi) =
      2 * Complex.I * (α : ℂ) * Complex.exp (-2 * Complex.I * (β : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
  classical
  have hnot_pos : ¬∃ m : ℕ, -α * ((n + 1 : ℕ) : ℝ) / Real.pi =
      α * ((m + 1 : ℕ) : ℝ) / Real.pi := by
    rintro ⟨m, hm⟩
    have hpos1 : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi := by positivity
    have hpos2 : 0 < α * ((m + 1 : ℕ) : ℝ) / Real.pi := by positivity
    have hneg_eq : -α * ((n + 1 : ℕ) : ℝ) / Real.pi = -(α * ((n + 1 : ℕ) : ℝ) / Real.pi) := by
      ring
    linarith
  have hex : ∃ m : ℕ, -α * ((n + 1 : ℕ) : ℝ) / Real.pi =
      -α * ((m + 1 : ℕ) : ℝ) / Real.pi := ⟨n, rfl⟩
  dsimp only [singleSineCoeff]
  rw [dite_eq_right hnot_pos, dite_eq_left hex]
  congr 4
  have hspec : -α * ((n + 1 : ℕ) : ℝ) / Real.pi =
      -α * ((Classical.choose hex + 1 : ℕ) : ℝ) / Real.pi :=
    Classical.choose_spec hex
  have h1 : ((n + 1 : ℕ) : ℝ) = ((Classical.choose hex + 1 : ℕ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : -α * ((n + 1 : ℕ) : ℝ) = -α * ((Classical.choose hex + 1 : ℕ) : ℝ) := by
      calc -α * ((n + 1 : ℕ) : ℝ)
          = (-α * ((n + 1 : ℕ) : ℝ) / Real.pi) * Real.pi := (div_mul_cancel₀ _ hpi).symm
        _ = (-α * ((Classical.choose hex + 1 : ℕ) : ℝ) / Real.pi) * Real.pi :=
            congrArg (· * Real.pi) hspec
        _ = -α * ((Classical.choose hex + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hpi
    exact mul_left_cancel₀ (neg_ne_zero.mpr hα.ne') hmul
  exact (Nat.cast_injective h1).symm

private theorem norm_singleSineCoeff_le {α β γ : ℝ} (hα : 0 < α) :
    ‖singleSineCoeff α β γ‖ ≤ 2 * α := by
  classical
  dsimp only [singleSineCoeff]
  split_ifs with hpos hneg
  · rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hα.le]
    have hexp_re : (2 * Complex.I * (β : ℂ) * ((Classical.choose hpos + 1 : ℕ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, hexp_re, Real.exp_zero]
    nlinarith
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hα.le]
    have hexp_re : (-2 * Complex.I * (β : ℂ) * ((Classical.choose hneg + 1 : ℕ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, hexp_re, Real.exp_zero]
    nlinarith
  · simp [hα.le]

private theorem singleSineCoeff_eq_zero_of_pos_notMem {α β : ℝ} (hα : 0 < α) {γ : Set.Ioi (0 : ℝ)}
    (hnot : γ ∉ Set.range fun n : ℕ ↦
      (⟨α * ((n + 1 : ℕ) : ℝ) / Real.pi,
        Set.mem_Ioi.mpr (div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos)⟩ :
        Set.Ioi (0 : ℝ))) :
    singleSineCoeff α β γ.1 = 0 := by
  classical
  have hnot_pos : ¬∃ n : ℕ, γ.1 = α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
    rintro ⟨n, hn⟩
    apply hnot
    refine ⟨n, Subtype.ext hn.symm⟩
  have hnot_neg : ¬∃ n : ℕ, γ.1 = -α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
    rintro ⟨n, hn⟩
    have hgt : 0 < γ.1 := γ.2
    have hpos : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
      div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos
    have hneg_eq : -α * ((n + 1 : ℕ) : ℝ) / Real.pi = -(α * ((n + 1 : ℕ) : ℝ) / Real.pi) := by
      ring
    linarith
  dsimp only [singleSineCoeff]
  rw [dite_eq_right hnot_pos, dite_eq_right hnot_neg]

private theorem singleSineCoeff_eq_zero_of_neg_notMem {α β : ℝ} (hα : 0 < α) {γ : Set.Iio (0 : ℝ)}
    (hnot : γ ∉ Set.range fun n : ℕ ↦
      (⟨-α * ((n + 1 : ℕ) : ℝ) / Real.pi, Set.mem_Iio.mpr (by
        have hpos : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
          div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos
        have hneg_eq : -α * ((n + 1 : ℕ) : ℝ) / Real.pi =
            -(α * ((n + 1 : ℕ) : ℝ) / Real.pi) := by ring
        linarith)⟩ : Set.Iio (0 : ℝ))) :
    singleSineCoeff α β γ.1 = 0 := by
  classical
  have hnot_pos : ¬∃ n : ℕ, γ.1 = α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
    rintro ⟨n, hn⟩
    have hlt : γ.1 < 0 := γ.2
    have hpos : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
      div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos
    linarith
  have hnot_neg : ¬∃ n : ℕ, γ.1 = -α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
    rintro ⟨n, hn⟩
    apply hnot
    refine ⟨n, Subtype.ext hn.symm⟩
  dsimp only [singleSineCoeff]
  rw [dite_eq_right hnot_pos, dite_eq_right hnot_neg]

private theorem singleSine_hasSum_pos_Ioi {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.im) :
    HasSum
      (fun γ : Set.Ioi (0 : ℝ) ↦
        singleSineCoeff α β γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
      ((α : ℂ) * Complex.cos ((α : ℂ) * z + (β : ℂ)) /
          Complex.sin ((α : ℂ) * z + (β : ℂ)) +
        Complex.I * (α : ℂ)) := by
  let emb : ℕ → Set.Ioi (0 : ℝ) := fun n ↦
    ⟨α * ((n + 1 : ℕ) : ℝ) / Real.pi,
      Set.mem_Ioi.mpr (div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos)⟩
  have hemb : Function.Injective emb := by
    intro m n hmn
    have hval : α * ((m + 1 : ℕ) : ℝ) / Real.pi = α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
      congr_arg Subtype.val hmn
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hα.ne', hpi] at hval
    exact Nat.succ.inj (Nat.cast_injective hval)
  rw [← hemb.hasSum_iff (fun γ hγ ↦ by
    rw [singleSineCoeff_eq_zero_of_pos_notMem hα hγ, zero_mul])]
  simpa only [Function.comp_def, emb, singleSineCoeff_pos_freq hα] using
    hasSum_logDeriv_sin_pos_im (β := β) hα hz

private theorem singleSine_hasSum_neg_Iio {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : z.im < 0) :
    HasSum
      (fun γ : Set.Iio (0 : ℝ) ↦
        singleSineCoeff α β γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
      ((α : ℂ) * Complex.cos ((α : ℂ) * z + (β : ℂ)) /
          Complex.sin ((α : ℂ) * z + (β : ℂ)) -
        Complex.I * (α : ℂ)) := by
  let emb : ℕ → Set.Iio (0 : ℝ) := fun n ↦
    ⟨-α * ((n + 1 : ℕ) : ℝ) / Real.pi, Set.mem_Iio.mpr (by
      have hpos : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
        div_pos (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos n))) Real.pi_pos
      have hneg_eq : -α * ((n + 1 : ℕ) : ℝ) / Real.pi =
          -(α * ((n + 1 : ℕ) : ℝ) / Real.pi) := by ring
      linarith)⟩
  have hemb : Function.Injective emb := by
    intro m n hmn
    have hval : -α * ((m + 1 : ℕ) : ℝ) / Real.pi = -α * ((n + 1 : ℕ) : ℝ) / Real.pi :=
      congr_arg Subtype.val hmn
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hα.ne', hpi] at hval
    exact Nat.succ.inj (Nat.cast_injective (neg_injective hval))
  rw [← hemb.hasSum_iff (fun γ hγ ↦ by
    rw [singleSineCoeff_eq_zero_of_neg_notMem hα hγ, zero_mul])]
  simpa only [Function.comp_def, emb, singleSineCoeff_neg_freq hα] using
    hasSum_logDeriv_sin_neg_im (β := β) hα hz

private theorem singleSine_growth {α β : ℝ} (hα : 0 < α) :
    (∀ r : ℝ, 0 < r → Summable fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦
      ‖singleSineCoeff α β γ.1‖) ∧
    ∀ r : ℝ, 1 ≤ r →
      (∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ‖singleSineCoeff α β γ.1‖) ≤
        (4 * Real.pi + 4 * α) * r := by
  classical
  have hsupp_fin : ∀ r : ℝ, 0 < r →
      ∃ s : Finset {γ : ℝ // |γ| < r ∧ γ ≠ 0},
        s.card ≤ 2 * (Nat.floor (r * Real.pi / α) + 1) ∧
        ∀ γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, γ ∉ s → ‖singleSineCoeff α β γ.1‖ = 0 := by
    intro r hr
    let N : ℕ := Nat.floor (r * Real.pi / α) + 1
    let posList : Finset ℝ := (Finset.range N).image fun n ↦ α * ((n + 1 : ℕ) : ℝ) / Real.pi
    let negList : Finset ℝ := (Finset.range N).image fun n ↦ -α * ((n + 1 : ℕ) : ℝ) / Real.pi
    let ambient : Finset ℝ := posList ∪ negList
    let s : Finset {γ : ℝ // |γ| < r ∧ γ ≠ 0} := ambient.subtype (fun γ ↦ |γ| < r ∧ γ ≠ 0)
    refine ⟨s, ?_, ?_⟩
    · calc s.card = (ambient.filter (fun γ ↦ |γ| < r ∧ γ ≠ 0)).card := Finset.card_subtype _ _
        _ ≤ ambient.card := Finset.card_filter_le _ _
        _ ≤ posList.card + negList.card := Finset.card_union_le _ _
        _ ≤ (Finset.range N).card + (Finset.range N).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * N := by simp [two_mul]
    · intro γ hγ
      rw [norm_eq_zero]
      have hnot_amb : γ.1 ∉ ambient := by
        intro hamb
        exact hγ (Finset.mem_subtype.mpr hamb)
      have hnot_pos : ¬∃ n : ℕ, γ.1 = α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
        rintro ⟨n, hn⟩
        apply hnot_amb
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨n, Finset.mem_range.mpr ?_, hn.symm⟩
        have habs : |γ.1| < r := γ.2.1
        rw [hn, abs_of_pos (by positivity)] at habs
        have hn_lt : (n : ℝ) ≤ r * Real.pi / α := by
          rw [le_div_iff₀ hα]
          have h1 : α * ((n + 1 : ℕ) : ℝ) < r * Real.pi := (div_lt_iff₀ Real.pi_pos).mp habs
          push_cast at h1
          nlinarith
        exact Nat.lt_succ_of_le (Nat.le_floor hn_lt)
      have hnot_neg : ¬∃ n : ℕ, γ.1 = -α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
        rintro ⟨n, hn⟩
        apply hnot_amb
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨n, Finset.mem_range.mpr ?_, hn.symm⟩
        have habs : |γ.1| < r := γ.2.1
        have hpos_val : 0 < α * ((n + 1 : ℕ) : ℝ) / Real.pi := by positivity
        have habs_eq : |-α * ((n + 1 : ℕ) : ℝ) / Real.pi| = α * ((n + 1 : ℕ) : ℝ) / Real.pi := by
          have : -α * ((n + 1 : ℕ) : ℝ) / Real.pi = -(α * ((n + 1 : ℕ) : ℝ) / Real.pi) := by ring
          rw [this, abs_neg, abs_of_pos hpos_val]
        rw [hn, habs_eq] at habs
        have hn_lt : (n : ℝ) ≤ r * Real.pi / α := by
          rw [le_div_iff₀ hα]
          have h1 : α * ((n + 1 : ℕ) : ℝ) < r * Real.pi := (div_lt_iff₀ Real.pi_pos).mp habs
          push_cast at h1
          nlinarith
        exact Nat.lt_succ_of_le (Nat.le_floor hn_lt)
      dsimp only [singleSineCoeff]
      rw [dite_eq_right hnot_pos, dite_eq_right hnot_neg]
  refine ⟨fun r hr ↦ ?_, fun r hr1 ↦ ?_⟩
  · obtain ⟨s, _, hs⟩ := hsupp_fin r hr
    exact summable_of_ne_finset_zero hs
  · obtain ⟨s, hcard, hs⟩ := hsupp_fin r (by linarith)
    rw [tsum_eq_sum hs]
    calc (∑ γ ∈ s, ‖singleSineCoeff α β γ.1‖)
        ≤ ∑ _ ∈ s, (2 * α) := Finset.sum_le_sum fun γ _ ↦ norm_singleSineCoeff_le hα
      _ = (s.card : ℝ) * (2 * α) := by simp
      _ ≤ ((2 * (Nat.floor (r * Real.pi / α) + 1) : ℕ) : ℝ) * (2 * α) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ (4 * Real.pi + 4 * α) * r := by
          have hfloor : (Nat.floor (r * Real.pi / α) : ℝ) ≤ r * Real.pi / α :=
            Nat.floor_le (by positivity)
          have hpi_cancel : (r * Real.pi / α) * α = r * Real.pi := div_mul_cancel₀ _ hα.ne'
          push_cast
          nlinarith [Real.pi_pos]

/-- Necessity direction of Favorov's theorem: if an absolutely convergent `DirichletSeries` `Q`
with only real zeros is a finite product of sines, then its logarithmic derivative `Q'(z) / Q(z)`
admits half-plane Dirichlet series expansions in `Im z > 0` and `Im z < 0` whose coefficients
satisfy the linear growth bound `∑_{0 < |γ| < r} ‖h_γ‖ = O(r)`. -/
theorem necessity_of_isFiniteProductOfSines {Q : DirichletSeries}
    (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    (hsin : IsFiniteProductOfSines (Q : ℂ → ℂ)) :
    ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
      HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg ∧ HasLinearCoeffGrowth h := by
  obtain ⟨C, a, J, α, β, hC, hα, hrepr⟩ := (isFiniteProductOfSines_iff_pos_freq hreal).mp hsin
  let h : ℝ → ℂ := fun γ ↦ ∑ j : Fin J, singleSineCoeff (α j) (β j) γ
  let h₀Pos : ℂ := Complex.I * (a : ℂ) - ∑ j : Fin J, Complex.I * (α j : ℂ)
  let h₀Neg : ℂ := Complex.I * (a : ℂ) + ∑ j : Fin J, Complex.I * (α j : ℂ)
  have hQ_eq : (Q : ℂ → ℂ) = fun z : ℂ ↦
      C * Complex.exp (Complex.I * (a : ℂ) * z) *
        ∏ j : Fin J, Complex.sin ((α j : ℂ) * z + (β j : ℂ)) :=
    funext hrepr
  refine ⟨h, h₀Pos, h₀Neg, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro z hz
    have hterm : ∀ j : Fin J,
        HasSum
          (fun γ : Set.Ioi (0 : ℝ) ↦
            singleSineCoeff (α j) (β j) γ.1 *
              Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
          ((α j : ℂ) * Complex.cos ((α j : ℂ) * z + (β j : ℂ)) /
              Complex.sin ((α j : ℂ) * z + (β j : ℂ)) +
            Complex.I * (α j : ℂ)) :=
      fun j ↦ singleSine_hasSum_pos_Ioi (hα j) hz
    have hsum_all :
        HasSum
          (fun γ : Set.Ioi (0 : ℝ) ↦
            h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
          (∑ j : Fin J,
            ((α j : ℂ) * Complex.cos ((α j : ℂ) * z + (β j : ℂ)) /
                Complex.sin ((α j : ℂ) * z + (β j : ℂ)) +
              Complex.I * (α j : ℂ))) := by
      have hfn :
          (fun γ : Set.Ioi (0 : ℝ) ↦
            h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) =
          (fun γ : Set.Ioi (0 : ℝ) ↦
            ∑ j : Fin J,
              singleSineCoeff (α j) (β j) γ.1 *
                Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) := by
        ext γ
        dsimp only [h]
        rw [Finset.sum_mul]
      rw [hfn]
      exact hasSum_sum fun j _ ↦ hterm j
    refine ⟨hsum_all.summable, ?_⟩
    rw [hsum_all.tsum_eq, Finset.sum_add_distrib, hQ_eq,
      logDeriv_sin_prod_form C a J α β hC hα hz.ne']
    dsimp only [h₀Pos]
    ring
  · intro z hz
    have hterm : ∀ j : Fin J,
        HasSum
          (fun γ : Set.Iio (0 : ℝ) ↦
            singleSineCoeff (α j) (β j) γ.1 *
              Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
          ((α j : ℂ) * Complex.cos ((α j : ℂ) * z + (β j : ℂ)) /
              Complex.sin ((α j : ℂ) * z + (β j : ℂ)) -
            Complex.I * (α j : ℂ)) :=
      fun j ↦ singleSine_hasSum_neg_Iio (hα j) hz
    have hsum_all :
        HasSum
          (fun γ : Set.Iio (0 : ℝ) ↦
            h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
          (∑ j : Fin J,
            ((α j : ℂ) * Complex.cos ((α j : ℂ) * z + (β j : ℂ)) /
                Complex.sin ((α j : ℂ) * z + (β j : ℂ)) -
              Complex.I * (α j : ℂ))) := by
      have hfn :
          (fun γ : Set.Iio (0 : ℝ) ↦
            h γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) =
          (fun γ : Set.Iio (0 : ℝ) ↦
            ∑ j : Fin J,
              singleSineCoeff (α j) (β j) γ.1 *
                Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z)) := by
        ext γ
        dsimp only [h]
        rw [Finset.sum_mul]
      rw [hfn]
      exact hasSum_sum fun j _ ↦ hterm j
    refine ⟨hsum_all.summable, ?_⟩
    rw [hsum_all.tsum_eq, Finset.sum_sub_distrib, hQ_eq,
      logDeriv_sin_prod_form C a J α β hC hα hz.ne]
    dsimp only [h₀Neg]
    ring
  · intro r hr
    have hsum_j : Summable fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦
        ∑ j : Fin J, ‖singleSineCoeff (α j) (β j) γ.1‖ :=
      summable_sum fun j _ ↦ (singleSine_growth (hα j)).1 r hr
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun γ ↦ norm_sum_le _ _) hsum_j
  · refine ⟨1 + ∑ j : Fin J, (4 * Real.pi + 4 * α j), ?_, 1, zero_lt_one, fun r hr1 ↦ ?_⟩
    · have hsum_nonneg : 0 ≤ ∑ j : Fin J, (4 * Real.pi + 4 * α j) :=
        Finset.sum_nonneg fun j _ ↦ by linarith [Real.pi_pos, hα j]
      linarith
    · have hsum_j : Summable fun γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0} ↦
          ∑ j : Fin J, ‖singleSineCoeff (α j) (β j) γ.1‖ :=
        summable_sum fun j _ ↦ (singleSine_growth (hα j)).1 r (by linarith)
      have htri : (∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ‖h γ.1‖) ≤
          ∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ∑ j : Fin J, ‖singleSineCoeff (α j) (β j) γ.1‖ :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ norm_sum_le _ _)
          hsum_j).tsum_le_tsum (fun γ ↦ norm_sum_le _ _) hsum_j
      calc (∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0}, ‖h γ.1‖)
          ≤ ∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0},
              ∑ j : Fin J, ‖singleSineCoeff (α j) (β j) γ.1‖ := htri
        _ = ∑ j : Fin J, ∑' γ : {γ : ℝ // |γ| < r ∧ γ ≠ 0},
              ‖singleSineCoeff (α j) (β j) γ.1‖ :=
            Summable.tsum_finsetSum fun j _ ↦ (singleSine_growth (hα j)).1 r (by linarith)
        _ ≤ ∑ j : Fin J, (4 * Real.pi + 4 * α j) * r :=
            Finset.sum_le_sum fun j _ ↦ (singleSine_growth (hα j)).2 r hr1
        _ = (∑ j : Fin J, (4 * Real.pi + 4 * α j)) * r := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + ∑ j : Fin J, (4 * Real.pi + 4 * α j)) * r := by nlinarith

/-! ### 4. Concrete Non-Periodic Real-Rooted Witness -/

/-- Four-term exponential polynomial expanding `z ↦ Complex.sin (π * z) * Complex.sin (√2 * π * z)`
with incommensurable frequencies `(±1 ± √2) / 2`. -/
def twoSineProductExpPoly : ExpPoly where
  numTerms := 4
  coeff := ![-1 / 4, 1 / 4, 1 / 4, -1 / 4]
  freq := ![(1 + Real.sqrt 2) / 2, (1 - Real.sqrt 2) / 2,
    (-1 + Real.sqrt 2) / 2, (-1 - Real.sqrt 2) / 2]

/-- Concrete non-periodic real-rooted `DirichletSeries` representing
`z ↦ Complex.sin (π * z) * Complex.sin (√2 * π * z)`. -/
def twoSineProductSeries : DirichletSeries :=
  DirichletSeries.ofExpPoly twoSineProductExpPoly

/-- Evaluation identity showing `twoSineProductSeries z = sin (π * z) * sin (√2 * π * z)`. -/
theorem twoSineProductSeries_apply (z : ℂ) :
    (twoSineProductSeries : ℂ → ℂ) z =
      Complex.sin (Real.pi * z) * Complex.sin (Real.sqrt 2 * Real.pi * z) := by
  have heval : (twoSineProductSeries : ℂ → ℂ) z =
      (-1 / 4 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 + Real.sqrt 2) / 2 : ℝ) : ℂ) * z) +
        (1 / 4 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((1 - Real.sqrt 2) / 2 : ℝ) : ℂ) * z) +
        (1 / 4 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((-1 + Real.sqrt 2) / 2 : ℝ) : ℂ) * z) +
        (-1 / 4 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((-1 - Real.sqrt 2) / 2 : ℝ) : ℂ) * z) := by
    rw [twoSineProductSeries, DirichletSeries.ofExpPoly_apply, ExpPoly.eval_def,
      twoSineProductExpPoly, Fin.sum_univ_four]
    rfl
  have h1 : Complex.exp (2 * Real.pi * Complex.I *
      (((1 + Real.sqrt 2) / 2 : ℝ) : ℂ) * z) =
      Complex.exp ((Real.pi : ℂ) * z * Complex.I) *
        Complex.exp ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * z * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I *
      (((1 - Real.sqrt 2) / 2 : ℝ) : ℂ) * z) =
      Complex.exp ((Real.pi : ℂ) * z * Complex.I) *
        Complex.exp (-((Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (2 * Real.pi * Complex.I *
      (((-1 + Real.sqrt 2) / 2 : ℝ) : ℂ) * z) =
      Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) *
        Complex.exp ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * z * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h4 : Complex.exp (2 * Real.pi * Complex.I *
      (((-1 - Real.sqrt 2) / 2 : ℝ) : ℂ) * z) =
      Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) *
        Complex.exp (-((Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * z) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heval, h1, h2, h3, h4, Complex.sin, Complex.sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  simp only [Complex.I_sq]
  ring

/-- The concrete two-sine product series `twoSineProductSeries` is a finite product of sines. -/
theorem twoSineProductSeries_isFiniteProductOfSines :
    IsFiniteProductOfSines (twoSineProductSeries : ℂ → ℂ) := by
  refine ⟨1, 0, 2, ![Real.pi, Real.sqrt 2 * Real.pi], ![0, 0], fun z ↦ ?_⟩
  rw [twoSineProductSeries_apply, Fin.prod_univ_two]
  simp

/-- The concrete two-sine product series `twoSineProductSeries` has only real zeros. -/
theorem twoSineProductSeries_hasOnlyRealZeros :
    HasOnlyRealZeros (twoSineProductSeries : ℂ → ℂ) := by
  refine isFiniteProductOfSines_hasOnlyRealZeros
    ⟨1, 0, 2, ![Real.pi, Real.sqrt 2 * Real.pi], ![0, 0], one_ne_zero, ?_, fun z ↦ ?_⟩
  · intro j hj
    fin_cases j
    · exact absurd hj Real.pi_ne_zero
    · exact absurd hj (mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) Real.pi_ne_zero)
  · rw [twoSineProductSeries_apply, Fin.prod_univ_two]
    simp

/-- The concrete non-periodic real-rooted witness `twoSineProductSeries` satisfies both the
half-plane logarithmic-derivative expansion and the linear coefficient growth bound. -/
theorem twoSineProductSeries_necessity :
    ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ),
      HasLogDerivHalfPlaneExpansion twoSineProductSeries h h₀Pos h₀Neg ∧ HasLinearCoeffGrowth h :=
  necessity_of_isFiniteProductOfSines
    twoSineProductSeries_hasOnlyRealZeros
    twoSineProductSeries_isFiniteProductOfSines

end Papers.arxiv_2411_07190
