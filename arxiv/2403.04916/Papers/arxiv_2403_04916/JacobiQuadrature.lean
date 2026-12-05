module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

/-!
# Shifted Jacobi Basis, Gauss–Jacobi Quadrature, and Fractional Integral Matrices for FHBVMs

Develops the shifted Jacobi weight, orthonormal polynomial basis on `[0, 1]`, local and history
fractional integrals of the basis polynomials, order-`2k` shifted Gauss–Jacobi quadrature rules,
exact rescaled Gauss–Jacobi quadrature identities for local and history fractional integrals, and
the nodal/quadrature/fractional-integral matrices underlying Fractional Hamiltonian Boundary Value
Methods (`FHBVM(k, s)`), including discrete basis orthonormality and nonsingularity of `X_s^α`.

## Main declarations

* **Shifted Jacobi weight and orthonormal basis**: `fhbvmWeight`, `integral_fhbvmWeight`,
  `fhbvmJacobiPoly`, `fhbvmJacobiPoly_eq_shiftedJacobiPoly`, `fhbvmJacobiPoly_zero`,
  `natDegree_fhbvmJacobiPoly`, `degree_fhbvmJacobiPoly`, `fhbvmJacobiPoly_ne_zero`,
  `integral_fhbvmWeight_mul_fhbvmJacobiPoly`, `fourierJacobiCoeff`,
  `poly_eq_sum_fhbvmJacobiPoly`, `eqOn_Icc_of_forall_fourierJacobiCoeff_eq`.
* **Local and history fractional integrals**: `localFracIntegral`,
  `localFracIntegral_eq_intervalIntegral`, `historyFracIntegral`, `localFracIntegral_one`,
  `historyFracIntegral_one`, `localFracIntegral_zero_index`, `historyFracIntegral_alpha_one`.
* **Order-`2k` shifted Gauss–Jacobi quadrature**: `fhbvmNode`, `fhbvmQuadWeight`,
  `strictMono_fhbvmNode`, `fhbvmNode_injective`, `fhbvmNode_mem_Ioo`,
  `eval_fhbvmNode_fhbvmJacobiPoly`, `fhbvmQuadWeight_pos`, `sum_fhbvmQuadWeight`,
  `fhbvmQuadWeight_eq_integral_lagrangeBasis`, `integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight`,
  `integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight_of_natDegree_lt`,
  `sum_fhbvmQuadWeight_mul_fhbvmJacobiPoly`.
* **Exact quadrature of fractional integrals**: `localFracIntegral_fhbvmNode_eq_sum`,
  `localFracIntegral_fhbvmNode_eq_sum_of_le`, `historyFracIntegral_eq_sum_sub_sum`,
  `historyFracIntegral_eq_sum_sub_sum_of_le`, `one_lt_gradedMeshHistoryArg`,
  `one_lt_natCast_add_fhbvmNode`.
* **FHBVM matrices and nonsingularity of `X_s^α`**: `fhbvmBasisMatrix`, `fhbvmIntegralMatrix`,
  `fhbvmOmegaMatrix`, `fhbvmXMatrix`, `transpose_fhbvmBasisMatrix_mul_omega_mul_self`,
  `isUnit_fhbvmOmegaMatrix`, `isUnit_fhbvmBasisMatrix_self`, `isUnit_fhbvmIntegralMatrix_self`,
  `isUnit_fhbvmXMatrix_one`, `isUnit_fhbvmXMatrix_self`, `isUnit_fhbvmXMatrix`.

## Source correspondence

* `fhbvm_code1.tex`:
  - `\label{sigma}` (`\label{om}`, `\label{expf}`–`\label{gammaj}`): shifted Jacobi weight,
    orthonormal basis,
    Fourier–Jacobi expansion/uniqueness, and local/history fractional integrals.
  - `\label{fhbvms}` (`\label{gammajn}`, `\label{vform}`–`\label{fhbvmks}`): order-`2k` shifted
    Gauss–Jacobi quadrature and FHBVM collocation matrices.
  - `\label{fractint}`: exact rescaled
    quadrature formulas and strict `> 1` history-argument bounds on graded and uniform meshes.
  - `\label{Xs}`: simplified-Newton / blended-iteration matrix `fhbvmXMatrix` and nonsingularity.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_04916

open Finset MeasureTheory
open scoped Nat

/-! ### Shifted Jacobi Weight and Orthonormal Basis on `[0, 1]` -/

section BasisAndWeight

/-- The normalized shifted Jacobi weight `ω(x) = α * (1 - x) ^ (α - 1)` on `[0, 1]`. -/
def fhbvmWeight (α x : ℝ) : ℝ := α * (1 - x) ^ (α - 1)
/-- Definitional formula for `fhbvmWeight`. -/
theorem fhbvmWeight_def (α x : ℝ) : fhbvmWeight α x = α * (1 - x) ^ (α - 1) := by rfl
@[simp, grind =] theorem fhbvmWeight_zero (α : ℝ) : fhbvmWeight α 0 = α := by
  rw [fhbvmWeight_def, sub_zero, Real.one_rpow, mul_one]
@[simp, grind =] theorem fhbvmWeight_one_left (x : ℝ) : fhbvmWeight 1 x = 1 := by
  rw [fhbvmWeight_def, sub_self, Real.rpow_zero, mul_one]

/-- Strict positivity of `fhbvmWeight α` on `[0, 1)` for `0 < α`. -/
theorem fhbvmWeight_pos {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ico 0 1) : 0 < fhbvmWeight α x := by
  rw [fhbvmWeight_def]; exact mul_pos hα (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) (α - 1))

/-- Nonnegativity of `fhbvmWeight α x` for `0 ≤ α` and `x ≤ 1`. -/
theorem fhbvmWeight_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : x ≤ 1) : 0 ≤ fhbvmWeight α x := by
  rw [fhbvmWeight_def]; exact mul_nonneg hα (Real.rpow_nonneg (sub_nonneg.mpr hx) (α - 1))

/-- Interval integrability on `[0, 1]` of `fhbvmWeight α x * f x` for `0 < α` and `f` continuous on
`[0, 1]`. -/
theorem intervalIntegrable_fhbvmWeight_mul {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable (fun x ↦ fhbvmWeight α x * f x) volume 0 1 := by
  have hw0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hw : IntervalIntegrable (fhbvmWeight α) volume 0 1 := by
    rw [show fhbvmWeight α = fun x ↦ α * (1 - x) ^ (α - 1) from funext (fhbvmWeight_def α)]
    exact (by simpa [sub_self, sub_zero] using (hw0.comp_sub_left 1).symm :
      IntervalIntegrable (fun x ↦ (1 - x) ^ (α - 1)) volume 0 1).const_mul α
  exact hw.mul_continuousOn (by simpa [Set.uIcc_of_le zero_le_one] using hf)

/-- Interval integrability of `fhbvmWeight α` on `[0, 1]` for `0 < α`. -/
theorem intervalIntegrable_fhbvmWeight {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fhbvmWeight α) volume 0 1 := by
  simpa using intervalIntegrable_fhbvmWeight_mul hα continuousOn_const (f := fun _ ↦ (1 : ℝ))

private lemma integral_fhbvmWeight_comp_two_mul_sub_one (α : ℝ) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, fhbvmWeight α x * g (2 * x - 1) =
      (α / 2 ^ α) * ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1) 0 u * g u := by
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ Polynomial.jacobiWeight (α - 1) 0 u * g u) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [← hsub, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [Polynomial.jacobiWeight_def, Real.rpow_zero, mul_one, fhbvmWeight_def,
    show 1 - (2 * x - 1) = 2 * (1 - x) by ring, Real.mul_rpow two_pos.le (sub_nonneg.mpr hx.2)]
  have h2pow : (2 : ℝ) * 2 ^ (α - 1) = 2 ^ α := by
    nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos]; ring_nf
  calc α * (1 - x) ^ (α - 1) * g (2 * x - 1)
      = (α / 2 ^ α) * ((2 * 2 ^ (α - 1)) * (1 - x) ^ (α - 1) * g (2 * x - 1)) := by
        rw [h2pow]; field_simp [(Real.rpow_pos_of_pos two_pos α).ne']
    _ = α / 2 ^ α * 2 * (2 ^ (α - 1) * (1 - x) ^ (α - 1) * g (2 * x - 1)) := by ring

private lemma integral_fhbvmWeight_mul_eq_jacobiWeight (α : ℝ) (h : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, fhbvmWeight α x * h x =
      (α / 2 ^ α) * ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1) 0 u * h ((u + 1) / 2) := by
  rw [← integral_fhbvmWeight_comp_two_mul_sub_one α (fun u ↦ h ((u + 1) / 2))]
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; ring

private lemma jacobiNormSq_sub_one_zero_eq {α : ℝ} (hα : 0 < α) (j : ℕ) :
    Polynomial.jacobiNormSq (α - 1) 0 j = 2 ^ α / (2 * (j : ℝ) + α) := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Polynomial.jacobiNormSq_zero_eq (by linarith) neg_one_lt_zero, ProbabilityTheory.beta,
      sub_add_cancel, zero_add, Real.Gamma_one, mul_one, Real.Gamma_add_one hα.ne',
      show α - 1 + 0 + 1 = α by ring]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']
  · rw [Polynomial.jacobiNormSq_eq (by linarith) neg_one_lt_zero j (Or.inl hj),
      show α - 1 + 0 + 1 = α by ring, show 2 * (j : ℝ) + (α - 1) + 0 + 1 = 2 * (j : ℝ) + α by ring,
      show (j : ℝ) + (α - 1) + 1 = (j : ℝ) + α by ring, show (j : ℝ) + 0 + 1 = (j : ℝ) + 1 by ring,
      show (j : ℝ) + (α - 1) + 0 + 1 = (j : ℝ) + α by ring, Real.Gamma_nat_eq_factorial]
    field_simp [(Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne',
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j ! : ℝ) ≠ 0)]

/-- Unit-mass normalization `∫ x in 0..1, fhbvmWeight α x = 1` for `0 < α`. -/
theorem integral_fhbvmWeight {α : ℝ} (hα : 0 < α) : ∫ x in (0 : ℝ)..1, fhbvmWeight α x = 1 := by
  have h1 := integral_fhbvmWeight_comp_two_mul_sub_one α (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1, show (∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1) 0 u) =
    Polynomial.jacobiNormSq (α - 1) 0 0 by simp [Polynomial.jacobiNormSq_def],
    jacobiNormSq_sub_one_zero_eq hα 0]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  field_simp [hα.ne', (Real.rpow_pos_of_pos two_pos α).ne']

/-- The `j`-th scaled and shifted Jacobi polynomial
`P_j(x) = √((2j + α) / α) * P_j^{(α - 1, 0)}(2x - 1)` on `[0, 1]`. -/
def fhbvmJacobiPoly (α : ℝ) (j : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt ((2 * (j : ℝ) + α) / α)) *
    (Polynomial.jacobiPoly ℝ (α - 1) 0 j).comp (Polynomial.C 2 * Polynomial.X - 1)
/-- Definitional formula for `fhbvmJacobiPoly`. -/
theorem fhbvmJacobiPoly_def (α : ℝ) (j : ℕ) :
    fhbvmJacobiPoly α j = Polynomial.C (Real.sqrt ((2 * (j : ℝ) + α) / α)) *
      (Polynomial.jacobiPoly ℝ (α - 1) 0 j).comp (Polynomial.C 2 * Polynomial.X - 1) := by rfl
/-- Pointwise evaluation formula for `fhbvmJacobiPoly`. -/
theorem eval_fhbvmJacobiPoly (α : ℝ) (j : ℕ) (x : ℝ) :
    (fhbvmJacobiPoly α j).eval x = Real.sqrt ((2 * (j : ℝ) + α) / α) *
      (Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval (2 * x - 1) := by simp [fhbvmJacobiPoly_def]

/-- Exact identification of `fhbvmJacobiPoly α j` with the scaled shifted Jacobi polynomial
`Polynomial.shiftedJacobiPoly ℝ 1 α j`. -/
theorem fhbvmJacobiPoly_eq_shiftedJacobiPoly (α : ℝ) (j : ℕ) :
    fhbvmJacobiPoly α j =
      Polynomial.C (Real.sqrt ((2 * (j : ℝ) + α) / α)) * Polynomial.shiftedJacobiPoly ℝ 1 α j := by
  rw [fhbvmJacobiPoly_def, Polynomial.shiftedJacobiPoly_def, sub_self]

private lemma scale_fhbvmJacobiPoly_pos {α : ℝ} (hα : 0 < α) (j : ℕ) :
    0 < Real.sqrt ((2 * (j : ℝ) + α) / α) :=
  Real.sqrt_pos.mpr (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hα)

/-- For `0 < α`, the degree-zero basis polynomial `fhbvmJacobiPoly α 0` equals `1`. -/
@[simp] theorem fhbvmJacobiPoly_zero {α : ℝ} (hα : 0 < α) : fhbvmJacobiPoly α 0 = 1 := by
  rw [fhbvmJacobiPoly_def, Polynomial.jacobiPoly_zero, Polynomial.one_comp, mul_one]
  simp [div_self hα.ne']

/-- Exact natural degree `(fhbvmJacobiPoly α j).natDegree = j` for `0 < α`. -/
theorem natDegree_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (fhbvmJacobiPoly α j).natDegree = j := by
  rw [fhbvmJacobiPoly_eq_shiftedJacobiPoly,
    Polynomial.natDegree_C_mul (scale_fhbvmJacobiPoly_pos hα j).ne',
    Polynomial.natDegree_shiftedJacobiPoly_of_pos one_pos hα j]

/-- Nonvanishing of `fhbvmJacobiPoly α j` for `0 < α`. -/
theorem fhbvmJacobiPoly_ne_zero {α : ℝ} (hα : 0 < α) (j : ℕ) : fhbvmJacobiPoly α j ≠ 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [fhbvmJacobiPoly_zero hα]; exact one_ne_zero
  · exact fun hz ↦ hj (by simpa [hz] using (natDegree_fhbvmJacobiPoly hα j).symm)

/-- Exact degree `(fhbvmJacobiPoly α j).degree = j` in `WithBot ℕ` for `0 < α`. -/
theorem degree_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) (j : ℕ) : (fhbvmJacobiPoly α j).degree = j := by
  rw [Polynomial.degree_eq_natDegree (fhbvmJacobiPoly_ne_zero hα j),
    natDegree_fhbvmJacobiPoly hα j]

/-- Orthonormality of the polynomial family `fhbvmJacobiPoly α` on `[0, 1]` against
`fhbvmWeight α` for `0 < α`. -/
theorem integral_fhbvmWeight_mul_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) (i j : ℕ) :
    ∫ x in (0 : ℝ)..1,
        fhbvmWeight α x * (fhbvmJacobiPoly α i).eval x * (fhbvmJacobiPoly α j).eval x =
      if i = j then 1 else 0 := by
  let g : ℝ → ℝ := fun u ↦
    (Polynomial.jacobiPoly ℝ (α - 1) 0 i).eval u * (Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval u
  have hfun : (fun x : ℝ ↦
        fhbvmWeight α x * (fhbvmJacobiPoly α i).eval x * (fhbvmJacobiPoly α j).eval x) =
      fun x : ℝ ↦ (Real.sqrt ((2 * (i : ℝ) + α) / α) * Real.sqrt ((2 * (j : ℝ) + α) / α)) *
        (fhbvmWeight α x * g (2 * x - 1)) := by
    ext x; simp only [g, eval_fhbvmJacobiPoly]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_fhbvmWeight_comp_two_mul_sub_one α g]
  split_ifs with hij
  · subst hij
    have hsq : ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1) 0 u * g u =
        Polynomial.jacobiNormSq (α - 1) 0 i := by
      rw [Polynomial.jacobiNormSq_def]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [g]; rw [sq]
    rw [hsq, jacobiNormSq_sub_one_zero_eq hα i,
      Real.mul_self_sqrt (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) hα.le)]
    field_simp [hα.ne', (Real.rpow_pos_of_pos two_pos α).ne',
      (by linarith [Nat.cast_nonneg (α := ℝ) i] : 2 * (i : ℝ) + α ≠ 0)]
  · have horth : ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight (α - 1) 0 u * g u = 0 := by
      rw [show (fun u : ℝ ↦ Polynomial.jacobiWeight (α - 1) 0 u * g u) =
          fun u : ℝ ↦ (1 - u) ^ (α - 1) * (1 + u) ^ (0 : ℝ) *
            (Polynomial.jacobiPoly ℝ (α - 1) 0 i).eval u *
            (Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval u by
        ext u; dsimp only [g]; rw [Polynomial.jacobiWeight_def]; ring]
      exact Polynomial.integral_jacobiPoly_mul_eq_zero (by linarith) neg_one_lt_zero hij
    rw [horth, mul_zero, mul_zero]

/-- The `j`-th continuous Fourier–Jacobi coefficient `γ_j(g) = ∫_0^1 ω(τ) P_j(τ) g(τ) dτ` on
`[0, 1]`. -/
def fourierJacobiCoeff (α : ℝ) (j : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * g τ
/-- Definitional formula for `fourierJacobiCoeff`. -/
theorem fourierJacobiCoeff_def (α : ℝ) (j : ℕ) (g : ℝ → ℝ) :
    fourierJacobiCoeff α j g =
      ∫ τ in (0 : ℝ)..1, fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * g τ := by rfl
@[simp, grind =] theorem fourierJacobiCoeff_zero_right (α : ℝ) (j : ℕ) :
    fourierJacobiCoeff α j 0 = 0 := by simp [fourierJacobiCoeff_def]

/-- Subtractivity of `fourierJacobiCoeff` on functions continuous on `[0, 1]` for `0 < α`. -/
theorem fourierJacobiCoeff_sub {α : ℝ} (hα : 0 < α) (j : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) :
    fourierJacobiCoeff α j (f - g) = fourierJacobiCoeff α j f - fourierJacobiCoeff α j g := by
  rw [fourierJacobiCoeff_def, fourierJacobiCoeff_def, fourierJacobiCoeff_def]
  have hint (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1)) :
      IntervalIntegrable (fun τ ↦ fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * u τ)
        volume 0 1 := by
    simpa [mul_assoc] using intervalIntegrable_fhbvmWeight_mul hα
      ((fhbvmJacobiPoly α j).continuous.continuousOn.mul hu)
  rw [show (fun τ ↦ fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * (f - g) τ) =
      fun τ ↦ fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * f τ -
        fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * g τ by ext τ; simp [Pi.sub_apply, mul_sub]]
  exact intervalIntegral.integral_sub (hint f hf) (hint g hg)

private lemma degree_comp_linear_le (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).degree ≤ p.degree := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)))
    have hnd : (p.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (mul_one _).le)
    rw [Polynomial.degree_eq_natDegree hp0]
    exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnd)

private lemma exists_poly_eq_sum_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) (s : ℕ) {p : Polynomial ℝ}
    (hp : p.degree < (s : ℕ)) :
    ∃ c : Fin s → ℝ, p = ∑ j : Fin s, Polynomial.C (c j) * fhbvmJacobiPoly α j := by
  let q := p.comp (Polynomial.C (2⁻¹ : ℝ) + Polynomial.C (2⁻¹ : ℝ) * Polynomial.X)
  obtain ⟨d, hd, -⟩ := Polynomial.existsUnique_poly_eq_sum_jacobiPoly
    (by linarith : -1 < α - 1) neg_one_lt_zero s ((degree_comp_linear_le p 2⁻¹ 2⁻¹).trans_lt hp)
  refine ⟨fun j ↦ d j * (Real.sqrt ((2 * (j : ℝ) + α) / α))⁻¹, ?_⟩
  have hcomp := congrArg (fun r : Polynomial ℝ ↦ r.comp (Polynomial.C 2 * Polynomial.X - 1)) hd
  have hqp : q.comp (Polynomial.C 2 * Polynomial.X - 1) = p := by
    rw [Polynomial.comp_assoc]
    have h2 : (Polynomial.C (2⁻¹ : ℝ) * Polynomial.C 2 : Polynomial ℝ) = 1 := by
      rw [← map_mul]; norm_num
    have hid : (Polynomial.C (2⁻¹ : ℝ) + Polynomial.C (2⁻¹ : ℝ) * Polynomial.X).comp
        (Polynomial.C 2 * Polynomial.X - 1) = Polynomial.X := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      linear_combination Polynomial.X * h2
    rw [hid, Polynomial.comp_X]
  rw [hqp, Polynomial.sum_comp] at hcomp; rw [hcomp]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Polynomial.mul_comp, Polynomial.C_comp, fhbvmJacobiPoly_def, ← mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel₀ (scale_fhbvmJacobiPoly_pos hα j).ne', mul_one]

/-- Coefficient formula for any finite expansion `p = ∑ j : Fin s, C (c j) * fhbvmJacobiPoly α j`
in the orthonormal shifted Jacobi basis. -/
theorem fhbvmJacobiPoly_expansion_coeff_eq {α : ℝ} (hα : 0 < α) {s : ℕ} {p : Polynomial ℝ}
    {c : Fin s → ℝ} (hp : p = ∑ j : Fin s, Polynomial.C (c j) * fhbvmJacobiPoly α j)
    (j : Fin s) : c j = fourierJacobiCoeff α j (fun τ ↦ p.eval τ) := by
  rw [fourierJacobiCoeff_def, show (fun τ : ℝ ↦ fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ *
        p.eval τ) = fun τ : ℝ ↦ ∑ m : Fin s, c m *
          (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * (fhbvmJacobiPoly α m).eval τ) by
      ext τ; rw [hp, Polynomial.eval_finsetSum, mul_sum]
      exact sum_congr rfl fun m _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring,
    intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul, integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j j]
      simp
    · intro m _ hmj
      rw [intervalIntegral.integral_const_mul, integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j m]
      simp [Fin.val_ne_of_ne hmj.symm]
    · exact fun hj ↦ absurd (mem_univ j) hj
  · intro m _
    refine IntervalIntegrable.const_mul ?_ (c m)
    simpa [mul_assoc] using intervalIntegrable_fhbvmWeight_mul hα
      (((fhbvmJacobiPoly α j).continuous.mul (fhbvmJacobiPoly α m).continuous).continuousOn)

/-- Exact expansion of any polynomial `p : ℝ[X]` of degree `< s` in `WithBot ℕ` along the
first `s` orthonormal shifted Jacobi polynomials `fhbvmJacobiPoly α`. -/
theorem poly_eq_sum_fhbvmJacobiPoly_of_degree_lt {α : ℝ} (hα : 0 < α) (s : ℕ) {p : Polynomial ℝ}
    (hp : p.degree < (s : ℕ)) :
    p = ∑ j : Fin s,
      Polynomial.C (fourierJacobiCoeff α j (fun τ ↦ p.eval τ)) * fhbvmJacobiPoly α j := by
  rcases exists_poly_eq_sum_fhbvmJacobiPoly hα s hp with ⟨c, hc⟩
  conv_lhs => rw [hc]
  exact sum_congr rfl fun j _ ↦ by rw [fhbvmJacobiPoly_expansion_coeff_eq hα hc j]

/-- Exact expansion of any polynomial `p : ℝ[X]` satisfying `p.natDegree < s` along the first `s`
orthonormal shifted Jacobi polynomials `fhbvmJacobiPoly α`. -/
theorem poly_eq_sum_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) {s : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree < s) :
    p = ∑ j : Fin s,
      Polynomial.C (fourierJacobiCoeff α j (fun τ ↦ p.eval τ)) * fhbvmJacobiPoly α j :=
  poly_eq_sum_fhbvmJacobiPoly_of_degree_lt hα s
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp))

private lemma eqOn_zero_Icc_of_ae_eq_zero_Ioo {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Icc (-1 : ℝ) 1))
    (hae : H =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0) : Set.EqOn H 0 (Set.Icc (-1 : ℝ) 1) := by
  intro u₀ hu₀; change H u₀ = 0; by_contra hne
  have hpos : 0 < |H u₀| := abs_pos.mpr hne
  rcases Metric.continuousOn_iff.mp hcont u₀ hu₀ (|H u₀| / 2) (half_pos hpos) with ⟨δ, hδ, hball⟩
  set a : ℝ := max (-1) (u₀ - δ); set b : ℝ := min 1 (u₀ + δ)
  have hab : a < b := by
    have h1 := hu₀.1; have h2 := hu₀.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ {u : ℝ | H u ≠ 0} ∩ Set.Ioo (-1 : ℝ) 1 := fun u hu ↦ by
    have huIoo : u ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    have hdist : dist u u₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (-1) (u₀ - δ), hu.1],
        by linarith [min_le_right 1 (u₀ + δ), hu.2]⟩
    have hclose := hball u (Set.Ioo_subset_Icc_self huIoo) hdist
    rw [Real.dist_eq] at hclose
    exact ⟨fun h0 ↦ by rw [h0, zero_sub, abs_neg] at hclose; linarith, huIoo⟩
  have hnull : volume ({u : ℝ | H u ≠ 0} ∩ Set.Ioo (-1 : ℝ) 1) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hae
  have hvol0 : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0

/-- Continuous-function `L²` completeness on `[0, 1]` for `fhbvmJacobiPoly α`: if `0 < α` and a
continuous function `f` on `[0, 1]` has vanishing `fourierJacobiCoeff α j f` for all `j : ℕ`,
then `f` vanishes identically on `[0, 1]`. -/
theorem eqOn_zero_Icc_of_forall_fourierJacobiCoeff_eq_zero {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hcoeff : ∀ j : ℕ, fourierJacobiCoeff α j f = 0) :
    Set.EqOn f 0 (Set.Icc 0 1) := by
  let H : ℝ → ℝ := fun u ↦ f ((u + 1) / 2)
  have hmap_cont : Continuous (fun u : ℝ ↦ (u + 1) / 2) := by continuity
  have hH_cont : ContinuousOn H (Set.Icc (-1 : ℝ) 1) :=
    hf.comp hmap_cont.continuousOn fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hH_lp : MemLp H 2 (Polynomial.jacobiMeasure (α - 1) 0) := by
    rw [Polynomial.memLp_two_jacobiMeasure_iff (α - 1) 0
      ((hH_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
    have hint := Polynomial.intervalIntegrable_jacobiWeight_mul
      (by linarith : -1 < α - 1) neg_one_lt_zero (f := fun u ↦ H u ^ 2) (hH_cont.pow 2)
    rw [show (fun u : ℝ ↦ (1 - u) ^ (α - 1) * (1 + u) ^ (0 : ℝ) * H u ^ 2) =
      fun u : ℝ ↦ Polynomial.jacobiWeight (α - 1) 0 u * H u ^ 2 by
        ext u; rw [Polynomial.jacobiWeight_def]] at hint
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hint
  have hH_orth : ∀ j : ℕ, ∫ u in (-1 : ℝ)..1,
      H u * (Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval u *
        Polynomial.jacobiWeight (α - 1) 0 u = 0 := by
    intro j; have hj0 := hcoeff j
    rw [fourierJacobiCoeff_def, show (fun τ : ℝ ↦ fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ *
        f τ) = fun τ : ℝ ↦ Real.sqrt ((2 * (j : ℝ) + α) / α) *
          (fhbvmWeight α τ * ((Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval (2 * τ - 1) * f τ)) by
      ext τ; rw [eval_fhbvmJacobiPoly]; ring,
      intervalIntegral.integral_const_mul, integral_fhbvmWeight_mul_eq_jacobiWeight,
      show (fun u : ℝ ↦ Polynomial.jacobiWeight (α - 1) 0 u *
          ((Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval (2 * ((u + 1) / 2) - 1) * H u)) =
        fun u : ℝ ↦ H u * (Polynomial.jacobiPoly ℝ (α - 1) 0 j).eval u *
          Polynomial.jacobiWeight (α - 1) 0 u by
        ext u; rw [show 2 * ((u + 1) / 2) - 1 = u by ring]; ring] at hj0
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left
      (scale_fhbvmJacobiPoly_pos hα j).ne')).resolve_left
      (div_pos hα (Real.rpow_pos_of_pos two_pos α)).ne')
  have hH_zero := eqOn_zero_Icc_of_ae_eq_zero_Ioo hH_cont
    (Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
      (by linarith : -1 < α - 1) neg_one_lt_zero hH_lp hH_orth)
  intro x hx
  have hval := hH_zero ⟨by linarith [hx.1], by linarith [hx.2]⟩ (x := 2 * x - 1)
  dsimp only [H, Pi.zero_apply] at hval
  rwa [show (2 * x - 1 + 1) / 2 = x by ring] at hval

/-- Uniqueness of continuous functions on `[0, 1]` from their shifted Fourier–Jacobi coefficients:
if `0 < α` and `f, g` are continuous on `[0, 1]` with `fourierJacobiCoeff α j f =
fourierJacobiCoeff α j g` for every `j : ℕ`, then `Set.EqOn f g (Set.Icc 0 1)`. -/
theorem eqOn_Icc_of_forall_fourierJacobiCoeff_eq {α : ℝ} (hα : 0 < α) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hcoeff : ∀ j : ℕ, fourierJacobiCoeff α j f = fourierJacobiCoeff α j g) :
    Set.EqOn f g (Set.Icc 0 1) := by
  have hz := eqOn_zero_Icc_of_forall_fourierJacobiCoeff_eq_zero hα (hf.sub hg) fun j ↦ by
    rw [fourierJacobiCoeff_sub hα j hf hg, hcoeff j, sub_self]
  exact fun x hx ↦ sub_eq_zero.mp (hz hx)

end BasisAndWeight

/-! ### Local and History Fractional Integrals of `P_j` -/

section FractionalIntegrals

/-- Left-sided Riemann–Liouville fractional integral `I^α P_j(c)` of `fhbvmJacobiPoly α j`
anchored at `0`. -/
def localFracIntegral (α : ℝ) (j : ℕ) (c : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ (fhbvmJacobiPoly α j).eval τ) c
/-- Definitional formula for `localFracIntegral`. -/
theorem localFracIntegral_def (α : ℝ) (j : ℕ) (c : ℝ) :
    localFracIntegral α j c =
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ (fhbvmJacobiPoly α j).eval τ) c := by rfl
@[simp, grind =] theorem localFracIntegral_zero_right (α : ℝ) (j : ℕ) :
    localFracIntegral α j 0 = 0 := by
  rw [localFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_same]
/-- Vanishing of `localFracIntegral α j c` for `c ≤ 0`. -/
theorem localFracIntegral_of_nonpos (α : ℝ) (j : ℕ) {c : ℝ} (hc : c ≤ 0) :
    localFracIntegral α j c = 0 := by
  rw [localFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_of_le hc]

/-- Interval-integral characterization of `localFracIntegral α j c` for `0 ≤ c`. -/
theorem localFracIntegral_eq_intervalIntegral {α : ℝ} {j : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    localFracIntegral α j c =
      (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..c, (c - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ := by
  rw [localFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    intervalIntegral.integral_of_le hc, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring

/-- Continuity of `c ↦ localFracIntegral α j c` on `[0, b]` for `0 < α` and `0 ≤ b`. -/
theorem continuousOn_localFracIntegral {α : ℝ} (hα : 0 < α) (j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (localFracIntegral α j) (Set.Icc 0 b) :=
  MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hb
    (fhbvmJacobiPoly α j).continuous.continuousOn

/-- The history fractional integral
`J_j^α(x) = (Real.Gamma α)⁻¹ * ∫ τ in 0..1, (x - τ) ^ (α - 1) * P_j(τ) dτ`. -/
def historyFracIntegral (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..1, (x - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ
/-- Definitional formula for `historyFracIntegral`. -/
theorem historyFracIntegral_def (α : ℝ) (j : ℕ) (x : ℝ) :
    historyFracIntegral α j x =
      (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..1, (x - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ := by
  rfl

/-- Coincidence `localFracIntegral α j 1 = historyFracIntegral α j 1` at the unit endpoint `1`. -/
theorem localFracIntegral_one_eq_historyFracIntegral_one (α : ℝ) (j : ℕ) :
    localFracIntegral α j 1 = historyFracIntegral α j 1 := by
  rw [localFracIntegral_eq_intervalIntegral zero_le_one, historyFracIntegral_def]

/-- Endpoint evaluation `historyFracIntegral α j 1 = δ_{j, 0} / Γ(α + 1)` for `0 < α`. -/
theorem historyFracIntegral_one {α : ℝ} (hα : 0 < α) (j : ℕ) :
    historyFracIntegral α j 1 = if j = 0 then (Real.Gamma (α + 1))⁻¹ else 0 := by
  rw [historyFracIntegral_def, show (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ) =
      fun τ : ℝ ↦ α⁻¹ *
        (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * (fhbvmJacobiPoly α 0).eval τ) by
    ext τ; rw [fhbvmJacobiPoly_zero hα, Polynomial.eval_one, mul_one, fhbvmWeight_def]
    field_simp [hα.ne'],
    intervalIntegral.integral_const_mul, integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j 0]
  split_ifs
  · rw [mul_one, ← mul_inv, mul_comm (Real.Gamma α) α, ← Real.Gamma_add_one hα.ne']
  · simp

/-- Endpoint evaluation `localFracIntegral α j 1 = δ_{j, 0} / Γ(α + 1)` for `0 < α`. -/
theorem localFracIntegral_one {α : ℝ} (hα : 0 < α) (j : ℕ) :
    localFracIntegral α j 1 = if j = 0 then (Real.Gamma (α + 1))⁻¹ else 0 := by
  rw [localFracIntegral_one_eq_historyFracIntegral_one, historyFracIntegral_one hα j]

/-- Closed-form degree-zero local fractional integral `I^α P_0(c) = c ^ α / Γ(α + 1)` for `0 < α`
and `0 ≤ c`. -/
theorem localFracIntegral_zero_index {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 ≤ c) :
    localFracIntegral α 0 c = c ^ α / Real.Gamma (α + 1) := by
  rw [localFracIntegral_def, fhbvmJacobiPoly_zero hα,
    show (fun τ : ℝ ↦ (1 : Polynomial ℝ).eval τ) = fun _ : ℝ ↦ (1 : ℝ) by ext; simp,
    MeasureTheory.riemannLiouvilleIntegral_const hα hc (1 : ℝ), sub_zero, smul_eq_mul, mul_one]

/-- Classical ODE (`α = 1`) reduction `historyFracIntegral 1 j x = δ_{j, 0}` for all `x : ℝ`. -/
@[simp] theorem historyFracIntegral_alpha_one (j : ℕ) (x : ℝ) :
    historyFracIntegral 1 j x = if j = 0 then 1 else 0 := by
  rw [historyFracIntegral_def, sub_self, Real.Gamma_one, inv_one, one_mul,
    show (fun τ : ℝ ↦ (x - τ) ^ (0 : ℝ) * (fhbvmJacobiPoly 1 j).eval τ) =
      fun τ : ℝ ↦ fhbvmWeight 1 τ * (fhbvmJacobiPoly 1 j).eval τ * (fhbvmJacobiPoly 1 0).eval τ by
      ext τ; rw [Real.rpow_zero, fhbvmWeight_one_left, fhbvmJacobiPoly_zero one_pos,
        Polynomial.eval_one, mul_one],
    integral_fhbvmWeight_mul_fhbvmJacobiPoly one_pos j 0]

end FractionalIntegrals

/-! ### Shifted Gauss–Jacobi Quadrature of Order `2k` on `(0, 1)` -/

section Quadrature

/-- The `i`-th shifted Gauss–Jacobi node `c_i = (x_i^{(α - 1, 0)} + 1) / 2 ∈ (0, 1)` of order `k`.
-/
def fhbvmNode (α : ℝ) (k : ℕ) (i : Fin k) : ℝ := (Polynomial.jacobiZero (α - 1) 0 k i + 1) / 2
/-- Definitional formula for `fhbvmNode`. -/
theorem fhbvmNode_def (α : ℝ) (k : ℕ) (i : Fin k) :
    fhbvmNode α k i = (Polynomial.jacobiZero (α - 1) 0 k i + 1) / 2 := by rfl

/-- The `i`-th shifted Gauss–Jacobi quadrature weight
`b_i = (α / 2 ^ α) * gaussJacobiWeight (α - 1) 0 k i` on `[0, 1]`. -/
def fhbvmQuadWeight (α : ℝ) (k : ℕ) (i : Fin k) : ℝ :=
  (α / 2 ^ α) * Polynomial.gaussJacobiWeight (α - 1) 0 k i
/-- Definitional formula for `fhbvmQuadWeight`. -/
theorem fhbvmQuadWeight_def (α : ℝ) (k : ℕ) (i : Fin k) :
    fhbvmQuadWeight α k i = (α / 2 ^ α) * Polynomial.gaussJacobiWeight (α - 1) 0 k i := by rfl

/-- Strict monotonicity of the shifted Gauss–Jacobi nodes `fhbvmNode α k` for `0 < α`. -/
theorem strictMono_fhbvmNode {α : ℝ} (hα : 0 < α) (k : ℕ) : StrictMono (fhbvmNode α k) := by
  intro i j hij; rw [fhbvmNode_def, fhbvmNode_def]
  linarith [Polynomial.strictMono_jacobiZero (by linarith : -1 < α - 1) neg_one_lt_zero k hij]

/-- Injectivity of `fhbvmNode α k` for `0 < α`. -/
theorem fhbvmNode_injective {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Function.Injective (fhbvmNode α k) := (strictMono_fhbvmNode hα k).injective

/-- Every shifted Gauss–Jacobi node `fhbvmNode α k i` lies strictly in `(0, 1)` for `0 < α`. -/
theorem fhbvmNode_mem_Ioo {α : ℝ} (hα : 0 < α) {k : ℕ} (i : Fin k) :
    fhbvmNode α k i ∈ Set.Ioo 0 1 := by
  have hz := Polynomial.jacobiZero_mem_Ioo (by linarith : -1 < α - 1) neg_one_lt_zero k i
  rw [fhbvmNode_def]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Every shifted Gauss–Jacobi node `fhbvmNode α k i` is a zero of `fhbvmJacobiPoly α k`
for `0 < α`. -/
@[simp] theorem eval_fhbvmNode_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) {k : ℕ} (i : Fin k) :
    (fhbvmJacobiPoly α k).eval (fhbvmNode α k i) = 0 := by
  rw [eval_fhbvmJacobiPoly, fhbvmNode_def,
    show 2 * ((Polynomial.jacobiZero (α - 1) 0 k i + 1) / 2) - 1 =
      Polynomial.jacobiZero (α - 1) 0 k i by ring,
    Polynomial.eval_jacobiZero (by linarith) neg_one_lt_zero k i, mul_zero]

/-- Strict positivity of every shifted Gauss–Jacobi quadrature weight `fhbvmQuadWeight α k i`
for `0 < α`. -/
theorem fhbvmQuadWeight_pos {α : ℝ} (hα : 0 < α) {k : ℕ} (i : Fin k) :
    0 < fhbvmQuadWeight α k i := by
  rw [fhbvmQuadWeight_def]
  exact mul_pos (div_pos hα (Real.rpow_pos_of_pos two_pos α))
    (Polynomial.gaussJacobiWeight_pos (by linarith) neg_one_lt_zero k i)

/-- **Order-`2k` exactness of shifted Gauss–Jacobi quadrature**: for `0 < α` and any polynomial
`p : ℝ[X]` of degree `< 2 * k`, the weighted integral of `p` against `fhbvmWeight α` on `[0, 1]`
equals the `k`-point shifted Gauss–Jacobi quadrature sum. -/
theorem integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight {α : ℝ} (hα : 0 < α) {k : ℕ}
    {p : Polynomial ℝ} (hp : p.degree < (2 * k : ℕ)) :
    ∫ c in (0 : ℝ)..1, fhbvmWeight α c * p.eval c =
      ∑ i : Fin k, fhbvmQuadWeight α k i * p.eval (fhbvmNode α k i) := by
  let q : Polynomial ℝ := p.comp (Polynomial.C (2⁻¹ : ℝ) + Polynomial.C (2⁻¹ : ℝ) * Polynomial.X)
  have hq_eval : ∀ u : ℝ, q.eval u = p.eval ((u + 1) / 2) := fun u ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; congr 1; ring
  rw [integral_fhbvmWeight_mul_eq_jacobiWeight,
    show (fun u : ℝ ↦ Polynomial.jacobiWeight (α - 1) 0 u * p.eval ((u + 1) / 2)) =
      fun u : ℝ ↦ Polynomial.jacobiWeight (α - 1) 0 u * q.eval u by ext u; rw [hq_eval],
    Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight (by linarith : -1 < α - 1)
      neg_one_lt_zero k ((degree_comp_linear_le p 2⁻¹ 2⁻¹).trans_lt hp), mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [hq_eval, ← fhbvmNode_def, ← mul_assoc, ← fhbvmQuadWeight_def]

/-- Natural-degree form of order-`2k` shifted Gauss–Jacobi quadrature exactness (note
`p.natDegree < 2 * k` automatically implies `0 < k`). -/
theorem integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight_of_natDegree_lt {α : ℝ} (hα : 0 < α)
    {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree < 2 * k) :
    ∫ c in (0 : ℝ)..1, fhbvmWeight α c * p.eval c =
      ∑ i : Fin k, fhbvmQuadWeight α k i * p.eval (fhbvmNode α k i) :=
  integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp))

/-- For `0 < α` and `0 < k`, the `k` shifted Gauss–Jacobi quadrature weights sum to `1`. -/
theorem sum_fhbvmQuadWeight {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, fhbvmQuadWeight α k i = 1 := by
  have h1deg : (1 : Polynomial ℝ).degree < (2 * k : ℕ) := by
    rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < 2 * k)
  simpa [integral_fhbvmWeight hα] using
    (integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα h1deg).symm

/-- Lagrange-basis integral characterization of the shifted Gauss–Jacobi quadrature weights:
`b_i = ∫_0^1 ω(c) ℓ_i(c) dc` for `0 < α`. -/
theorem fhbvmQuadWeight_eq_integral_lagrangeBasis {α : ℝ} (hα : 0 < α) {k : ℕ} (i : Fin k) :
    fhbvmQuadWeight α k i =
      ∫ c in (0 : ℝ)..1,
        fhbvmWeight α c * (Lagrange.basis Finset.univ (fhbvmNode α k) i).eval c := by
  have hinj : Set.InjOn (fhbvmNode α k) (Finset.univ : Finset (Fin k)) :=
    (fhbvmNode_injective hα k).injOn
  have hdeg : (Lagrange.basis Finset.univ (fhbvmNode α k) i).degree < (2 * k : ℕ) := by
    have hk : 0 < k := Fin.pos i
    have hd := Lagrange.degree_basis hinj (mem_univ i)
    simp only [card_univ, Fintype.card_fin] at hd
    rw [hd]; exact_mod_cast (by omega : k - 1 < 2 * k)
  rw [integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα hdeg, Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hinj (mem_univ i), mul_one]
  · intro j _ hji; rw [Lagrange.eval_basis_of_ne hji.symm (mem_univ j), mul_zero]
  · exact fun hi ↦ absurd (mem_univ i) hi

/-- Discrete orthonormality of `fhbvmJacobiPoly α` on the `k`-point shifted Gauss–Jacobi rule
whenever `0 < α` and `j₁ + j₂ < 2 * k`. -/
theorem sum_fhbvmQuadWeight_mul_fhbvmJacobiPoly {α : ℝ} (hα : 0 < α) {k j₁ j₂ : ℕ}
    (hj : j₁ + j₂ < 2 * k) :
    ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j₁).eval (fhbvmNode α k i) *
        (fhbvmJacobiPoly α j₂).eval (fhbvmNode α k i) = if j₁ = j₂ then 1 else 0 := by
  let p : Polynomial ℝ := fhbvmJacobiPoly α j₁ * fhbvmJacobiPoly α j₂
  have hp_deg : p.degree < (2 * k : ℕ) := by
    rw [Polynomial.degree_mul, degree_fhbvmJacobiPoly hα j₁, degree_fhbvmJacobiPoly hα j₂]
    exact_mod_cast hj
  have hsum : ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j₁).eval (fhbvmNode α k i) *
        (fhbvmJacobiPoly α j₂).eval (fhbvmNode α k i) =
      ∫ c in (0 : ℝ)..1, fhbvmWeight α c * p.eval c := by
    rw [integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα hp_deg]
    exact sum_congr rfl fun i _ ↦ by simp only [p, Polynomial.eval_mul, mul_assoc]
  rw [hsum, show (fun c : ℝ ↦ fhbvmWeight α c * p.eval c) = fun c : ℝ ↦
      fhbvmWeight α c * (fhbvmJacobiPoly α j₁).eval c * (fhbvmJacobiPoly α j₂).eval c by
    ext c; simp [p, Polynomial.eval_mul, mul_assoc],
    integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j₁ j₂]

end Quadrature

/-! ### Exact Rescaled Quadrature Formulas for `localFracIntegral` and `historyFracIntegral` -/

section FractionalIntegralQuadrature

private lemma rescaled_frac_integral_eq_sum {α : ℝ} (hα : 0 < α) {k : ℕ} (a : ℝ) {c : ℝ}
    (hc : 0 < c) {P : Polynomial ℝ} (hP : P.degree < (2 * k : ℕ)) :
    (Real.Gamma α)⁻¹ * ∫ τ in a..(a + c), (a + c - τ) ^ (α - 1) * P.eval τ =
      c ^ α / Real.Gamma (α + 1) *
        ∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ * P.eval (a + fhbvmNode α k ℓ * c) := by
  have hshift : ∫ τ in a..(a + c), (a + c - τ) ^ (α - 1) * P.eval τ =
      ∫ u in (0 : ℝ)..c, (c - u) ^ (α - 1) * P.eval (a + u) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun τ ↦ (a + c - τ) ^ (α - 1) * P.eval τ) a (a := (0 : ℝ)) (b := c)
    rw [zero_add, add_comm c a] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show a + c - (u + a) = c - u by ring, add_comm u a]
  have hscale : ∫ u in (0 : ℝ)..c, (c - u) ^ (α - 1) * P.eval (a + u) =
      c * ∫ ξ in (0 : ℝ)..1, (c - c * ξ) ^ (α - 1) * P.eval (a + c * ξ) := by
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun u ↦ (c - u) ^ (α - 1) * P.eval (a + u)) (a := (0 : ℝ)) (b := 1) hc.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hweight : c * ∫ ξ in (0 : ℝ)..1, (c - c * ξ) ^ (α - 1) * P.eval (a + c * ξ) =
      (c ^ α * α⁻¹) * ∫ ξ in (0 : ℝ)..1, fhbvmWeight α ξ * P.eval (a + c * ξ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    have hpow : c * (c - c * ξ) ^ (α - 1) = c ^ α * (1 - ξ) ^ (α - 1) := by
      rw [show c - c * ξ = c * (1 - ξ) by ring, Real.mul_rpow hc.le (sub_nonneg.mpr hξ.2),
        ← mul_assoc]
      congr 1; nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; ring_nf
    calc c * ((c - c * ξ) ^ (α - 1) * P.eval (a + c * ξ))
        = (c * (c - c * ξ) ^ (α - 1)) * P.eval (a + c * ξ) := by ring
      _ = (c ^ α * α⁻¹) * (fhbvmWeight α ξ * P.eval (a + c * ξ)) := by
        rw [hpow, fhbvmWeight_def]; field_simp [hα.ne']
  let Q : Polynomial ℝ := P.comp (Polynomial.C a + Polynomial.C c * Polynomial.X)
  have hQev : ∀ ξ : ℝ, Q.eval ξ = P.eval (a + c * ξ) := fun ξ ↦ by simp [Q]
  have hquad : ∫ ξ in (0 : ℝ)..1, fhbvmWeight α ξ * P.eval (a + c * ξ) =
      ∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ * P.eval (a + fhbvmNode α k ℓ * c) := by
    rw [show (fun ξ : ℝ ↦ fhbvmWeight α ξ * P.eval (a + c * ξ)) =
        fun ξ : ℝ ↦ fhbvmWeight α ξ * Q.eval ξ by ext ξ; rw [hQev],
      integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα
        ((degree_comp_linear_le P a c).trans_lt hP)]
    exact sum_congr rfl fun ℓ _ ↦ by rw [hQev, mul_comm c (fhbvmNode α k ℓ)]
  have hpre : (Real.Gamma α)⁻¹ * (c ^ α * α⁻¹) = c ^ α / Real.Gamma (α + 1) := by
    rw [Real.Gamma_add_one hα.ne']; field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']
  rw [hshift, hscale, hweight, hquad, ← mul_assoc, hpre]

/-- Exact order-`2k` Gauss–Jacobi quadrature formula for the local fractional integral
`localFracIntegral α j (fhbvmNode α k i)` when `0 < α` and `j < 2 * k`. -/
theorem localFracIntegral_fhbvmNode_eq_sum {α : ℝ} (hα : 0 < α) {k j : ℕ} (hj : j < 2 * k)
    (i : Fin k) :
    localFracIntegral α j (fhbvmNode α k i) = (fhbvmNode α k i) ^ α / Real.Gamma (α + 1) *
      ∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ *
        (fhbvmJacobiPoly α j).eval (fhbvmNode α k i * fhbvmNode α k ℓ) := by
  have hci : 0 < fhbvmNode α k i := (fhbvmNode_mem_Ioo hα i).1
  have hdeg : (fhbvmJacobiPoly α j).degree < (2 * k : ℕ) := by
    rw [degree_fhbvmJacobiPoly hα j]; exact_mod_cast hj
  rw [localFracIntegral_eq_intervalIntegral hci.le]
  have hres := rescaled_frac_integral_eq_sum hα 0 hci hdeg
  simp only [zero_add] at hres; rw [hres]; congr 1
  exact sum_congr rfl fun ℓ _ ↦ by rw [mul_comm (fhbvmNode α k ℓ) (fhbvmNode α k i)]

/-- Specialization of `localFracIntegral_fhbvmNode_eq_sum` to `j : Fin s` when `s ≤ k`. -/
theorem localFracIntegral_fhbvmNode_eq_sum_of_le {α : ℝ} (hα : 0 < α) {k s : ℕ} (hsk : s ≤ k)
    (i : Fin k) (j : Fin s) :
    localFracIntegral α j (fhbvmNode α k i) = (fhbvmNode α k i) ^ α / Real.Gamma (α + 1) *
      ∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ *
        (fhbvmJacobiPoly α j).eval (fhbvmNode α k i * fhbvmNode α k ℓ) :=
  localFracIntegral_fhbvmNode_eq_sum hα (by have := j.isLt; omega) i

/-- Exact two-term shifted Gauss–Jacobi quadrature formula for `historyFracIntegral α j x` for
`0 < α`, `j < 2 * k`, and `1 ≤ x` (including `x = 1`). -/
theorem historyFracIntegral_eq_sum_sub_sum {α : ℝ} (hα : 0 < α) {k j : ℕ} (hj : j < 2 * k)
    {x : ℝ} (hx : 1 ≤ x) :
    historyFracIntegral α j x = x ^ α / Real.Gamma (α + 1) *
        (∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ * (fhbvmJacobiPoly α j).eval (fhbvmNode α k ℓ * x)) -
      (x - 1) ^ α / Real.Gamma (α + 1) *
        (∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ *
          (fhbvmJacobiPoly α j).eval (1 + fhbvmNode α k ℓ * (x - 1))) := by
  let P := fhbvmJacobiPoly α j
  have hdeg : P.degree < (2 * k : ℕ) := by rw [degree_fhbvmJacobiPoly hα j]; exact_mod_cast hj
  rcases eq_or_lt_of_le hx with rfl | hx1
  · rw [historyFracIntegral_one hα j, sub_self, Real.zero_rpow hα.ne', zero_div, zero_mul, sub_zero,
      Real.one_rpow, show ∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ * P.eval (fhbvmNode α k ℓ * 1) =
        ∫ c in (0 : ℝ)..1, fhbvmWeight α c * P.eval c by
        rw [integral_fhbvmWeight_mul_eq_sum_fhbvmQuadWeight hα hdeg]
        exact sum_congr rfl fun ℓ _ ↦ by rw [mul_one],
      show (fun c : ℝ ↦ fhbvmWeight α c * P.eval c) =
        fun c : ℝ ↦ fhbvmWeight α c * P.eval c * (fhbvmJacobiPoly α 0).eval c by
        ext c; rw [fhbvmJacobiPoly_zero hα, Polynomial.eval_one, mul_one],
      integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j 0]
    split_ifs <;> simp
  · let F : ℝ → ℝ := fun τ ↦ (x - τ) ^ (α - 1) * P.eval τ
    have hint01 : IntervalIntegrable F volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      exact ((continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.2])).mul P.continuous.continuousOn
    have hint1x : IntervalIntegrable F volume 1 x := by
      have hr0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - 1) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (by simpa [sub_self] using (hr0.comp_sub_left x).symm :
        IntervalIntegrable (fun τ : ℝ ↦ (x - τ) ^ (α - 1)) volume 1 x).mul_continuousOn
        P.continuous.continuousOn
    rw [historyFracIntegral_def]
    change (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..1, F τ = _
    rw [eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals hint01 hint1x), mul_sub]
    have hterm1 := rescaled_frac_integral_eq_sum hα 0 (zero_lt_one.trans hx1) hdeg
    simp only [zero_add] at hterm1
    have hterm2 := rescaled_frac_integral_eq_sum hα 1 (sub_pos.mpr hx1) hdeg
    rw [show 1 + (x - 1) = x by ring] at hterm2
    dsimp only [F, P]; rw [hterm1, hterm2]

/-- Specialization of `historyFracIntegral_eq_sum_sub_sum` to `j : Fin s` when `s ≤ k`. -/
theorem historyFracIntegral_eq_sum_sub_sum_of_le {α : ℝ} (hα : 0 < α) {k s : ℕ} (hsk : s ≤ k)
    (j : Fin s) {x : ℝ} (hx : 1 ≤ x) :
    historyFracIntegral α j x = x ^ α / Real.Gamma (α + 1) *
        (∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ * (fhbvmJacobiPoly α j).eval (fhbvmNode α k ℓ * x)) -
      (x - 1) ^ α / Real.Gamma (α + 1) *
        (∑ ℓ : Fin k, fhbvmQuadWeight α k ℓ *
          (fhbvmJacobiPoly α j).eval (1 + fhbvmNode α k ℓ * (x - 1))) :=
  historyFracIntegral_eq_sum_sub_sum hα (by have := j.isLt; omega) hx

/-- On any graded mesh (`1 < r`, `1 ≤ ν`, `0 < α`), `(r ^ ν - 1) / (r - 1) + c_i * r ^ ν > 1`. -/
theorem one_lt_gradedMeshHistoryArg {α r : ℝ} (hα : 0 < α) (hr : 1 < r) {ν k : ℕ} (hν : 1 ≤ ν)
    (i : Fin k) : 1 < (r ^ ν - 1) / (r - 1) + fhbvmNode α k i * r ^ ν := by
  have hr_pow : r ≤ r ^ ν := by simpa using pow_le_pow_right₀ hr.le hν
  have hdiv : 1 ≤ (r ^ ν - 1) / (r - 1) := by rw [le_div_iff₀ (sub_pos.mpr hr)]; linarith
  linarith [mul_pos (fhbvmNode_mem_Ioo hα i).1 (pow_pos (zero_lt_one.trans hr) ν)]

/-- On a uniform mesh (`1 ≤ ν`, `0 < α`), `(ν : ℝ) + fhbvmNode α k i > 1`. -/
theorem one_lt_natCast_add_fhbvmNode {α : ℝ} (hα : 0 < α) {ν k : ℕ} (hν : 1 ≤ ν) (i : Fin k) :
    1 < (ν : ℝ) + fhbvmNode α k i := by
  linarith [Nat.one_le_cast (α := ℝ).mpr hν, (fhbvmNode_mem_Ioo hα i).1]

end FractionalIntegralQuadrature

/-! ### FHBVM Nodal, Quadrature, and Fractional-Integral Matrices and Nonsingularity of `X_s^α` -/

section Matrices

/-- The `k × s` modal-to-nodal basis evaluation matrix `𝒫_s` with `(i, j)` entry `P_j(c_i)`. -/
def fhbvmBasisMatrix (α : ℝ) (k s : ℕ) : Matrix (Fin k) (Fin s) ℝ :=
  Matrix.of fun (i : Fin k) (j : Fin s) ↦ (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)
/-- Definitional formula for `fhbvmBasisMatrix`. -/
theorem fhbvmBasisMatrix_def (α : ℝ) (k s : ℕ) :
    fhbvmBasisMatrix α k s =
      Matrix.of fun (i : Fin k) (j : Fin s) ↦ (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) := by
  rfl
@[simp, grind =] theorem fhbvmBasisMatrix_apply (α : ℝ) (k s : ℕ) (i : Fin k) (j : Fin s) :
    fhbvmBasisMatrix α k s i j = (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) := by rfl

/-- The `k × s` local fractional-integral collocation matrix `ℐ_s^α` with `(i, j)` entry
`I^α P_j(c_i)`. -/
def fhbvmIntegralMatrix (α : ℝ) (k s : ℕ) : Matrix (Fin k) (Fin s) ℝ :=
  Matrix.of fun (i : Fin k) (j : Fin s) ↦ localFracIntegral α j (fhbvmNode α k i)
/-- Definitional formula for `fhbvmIntegralMatrix`. -/
theorem fhbvmIntegralMatrix_def (α : ℝ) (k s : ℕ) :
    fhbvmIntegralMatrix α k s =
      Matrix.of fun (i : Fin k) (j : Fin s) ↦ localFracIntegral α j (fhbvmNode α k i) := by rfl
@[simp, grind =] theorem fhbvmIntegralMatrix_apply (α : ℝ) (k s : ℕ) (i : Fin k) (j : Fin s) :
    fhbvmIntegralMatrix α k s i j = localFracIntegral α j (fhbvmNode α k i) := by rfl

/-- The `k × k` diagonal quadrature weight matrix `Ω = diag(b_1, …, b_k)`. -/
def fhbvmOmegaMatrix (α : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fhbvmQuadWeight α k)
/-- Definitional formula for `fhbvmOmegaMatrix`. -/
theorem fhbvmOmegaMatrix_def (α : ℝ) (k : ℕ) :
    fhbvmOmegaMatrix α k = Matrix.diagonal (fhbvmQuadWeight α k) := by rfl
@[simp, grind =] theorem fhbvmOmegaMatrix_apply (α : ℝ) (k : ℕ) (i j : Fin k) :
    fhbvmOmegaMatrix α k i j = if i = j then fhbvmQuadWeight α k i else 0 :=
  Matrix.diagonal_apply (fhbvmQuadWeight α k) i j

/-- The `s × s` simplified-Newton / blended-iteration coefficient matrix
`X_s^α = 𝒫_sᵀ * Ω * ℐ_s^α`. -/
def fhbvmXMatrix (α : ℝ) (k s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k * fhbvmIntegralMatrix α k s
/-- Definitional formula for `fhbvmXMatrix`. -/
theorem fhbvmXMatrix_def (α : ℝ) (k s : ℕ) :
    fhbvmXMatrix α k s =
      (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k * fhbvmIntegralMatrix α k s := by
  rfl

/-- Entrywise quadrature sum expansion of `fhbvmXMatrix α k s`. -/
theorem fhbvmXMatrix_apply (α : ℝ) (k s : ℕ) (m n : Fin s) :
    fhbvmXMatrix α k s m n = ∑ i : Fin k, fhbvmQuadWeight α k i *
      (fhbvmJacobiPoly α m).eval (fhbvmNode α k i) * localFracIntegral α n (fhbvmNode α k i) := by
  rw [fhbvmXMatrix_def, Matrix.mul_apply]; refine sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
  simp only [fhbvmOmegaMatrix_apply, Matrix.transpose_apply, fhbvmBasisMatrix_apply,
    fhbvmIntegralMatrix_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; ring

/-- Matrix form of discrete polynomial orthonormality: `𝒫_sᵀ * Ω * 𝒫_s = I_s` for `0 < α, s ≤ k`. -/
theorem transpose_fhbvmBasisMatrix_mul_omega_mul_self {α : ℝ} (hα : 0 < α) {k s : ℕ}
    (hsk : s ≤ k) :
    (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k * fhbvmBasisMatrix α k s = 1 := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, show (∑ i : Fin k,
        ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k) j₁ i *
          fhbvmBasisMatrix α k s i j₂) =
      ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j₁).eval (fhbvmNode α k i) *
        (fhbvmJacobiPoly α j₂).eval (fhbvmNode α k i) by
    refine sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
    simp only [fhbvmOmegaMatrix_apply, Matrix.transpose_apply, fhbvmBasisMatrix_apply,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; ring,
    sum_fhbvmQuadWeight_mul_fhbvmJacobiPoly hα (by have := j₁.isLt; have := j₂.isLt; omega)]
  simp [Fin.ext_iff]

/-- Nonsingularity of the diagonal quadrature matrix `fhbvmOmegaMatrix α k` for `0 < α`. -/
theorem isUnit_fhbvmOmegaMatrix {α : ℝ} (hα : 0 < α) (k : ℕ) : IsUnit (fhbvmOmegaMatrix α k) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, fhbvmOmegaMatrix_def, Matrix.det_diagonal]
  exact (prod_pos fun i _ ↦ fhbvmQuadWeight_pos hα i).ne'

/-- Nonsingularity of the square basis evaluation matrix `fhbvmBasisMatrix α s s` for `0 < α`. -/
theorem isUnit_fhbvmBasisMatrix_self {α : ℝ} (hα : 0 < α) (s : ℕ) :
    IsUnit (fhbvmBasisMatrix α s s) := by
  have h1 := congrArg Matrix.det (transpose_fhbvmBasisMatrix_mul_omega_mul_self hα (le_refl s))
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at h1; exact h1)

private def fracIntegralScaledPoly (α : ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ r ∈ range (j + 1), Polynomial.C ((fhbvmJacobiPoly α j).coeff r *
    (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1))) * Polynomial.X ^ r

private lemma coeff_fracIntegralScaledPoly_self_ne_zero {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (fracIntegralScaledPoly α j).coeff j ≠ 0 := by
  rw [fracIntegralScaledPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp only [↓reduceIte, mul_one]
    have hlead : (fhbvmJacobiPoly α j).coeff j ≠ 0 := by
      nth_rw 2 [← natDegree_fhbvmJacobiPoly hα j]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fhbvmJacobiPoly_ne_zero hα j)
    exact mul_ne_zero hlead (div_pos
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]))).ne'
  · intro m _ hmj; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hmj.symm]
  · exact fun hmem ↦ absurd (mem_range.mpr (Nat.lt_succ_self j)) hmem

private lemma natDegree_fracIntegralScaledPoly {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (fracIntegralScaledPoly α j).natDegree = j :=
  le_antisymm
    (by rw [fracIntegralScaledPoly]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_X_pow_le r).trans (Nat.lt_succ_iff.mp (mem_range.mp hr))))
    (Polynomial.le_natDegree_of_ne_zero (coeff_fracIntegralScaledPoly_self_ne_zero hα j))

private lemma localFracIntegral_eq_rpow_mul_eval_scaledPoly {α : ℝ} (hα : 0 < α) (j : ℕ) {c : ℝ}
    (hc : 0 < c) : localFracIntegral α j c = c ^ α * (fracIntegralScaledPoly α j).eval c := by
  let P := fhbvmJacobiPoly α j
  have hint (r : ℕ) : IntervalIntegrable (fun τ : ℝ ↦ (c - τ) ^ (α - 1) * τ ^ r) volume 0 c := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 c :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (by simpa [sub_self, sub_zero] using (h0.comp_sub_left c).symm :
      IntervalIntegrable (fun τ : ℝ ↦ (c - τ) ^ (α - 1)) volume 0 c).mul_continuousOn
      (continuous_pow r).continuousOn
  rw [localFracIntegral_eq_intervalIntegral hc.le, show (fun τ : ℝ ↦ (c - τ) ^ (α - 1) * P.eval τ) =
      fun τ : ℝ ↦ ∑ r ∈ range (j + 1), P.coeff r * ((c - τ) ^ (α - 1) * τ ^ r) by
    ext τ; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (natDegree_fhbvmJacobiPoly hα j).le), mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum (fun r _ ↦ (hint r).const_mul _), mul_sum,
    fracIntegralScaledPoly, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
  have hrl : (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..c, (c - τ) ^ (α - 1) * τ ^ r =
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ (τ - 0) ^ (r : ℝ)) c := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hc.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [sub_zero, Real.rpow_natCast, smul_eq_mul]; ring
  rw [show (Real.Gamma α)⁻¹ * (P.coeff r * ∫ τ in (0 : ℝ)..c, (c - τ) ^ (α - 1) * τ ^ r) =
      P.coeff r * ((Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..c, (c - τ) ^ (α - 1) * τ ^ r) by ring,
    hrl, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [Nat.cast_nonneg (α := ℝ) r] : -1 < (r : ℝ)) hc,
    sub_zero, Real.rpow_add hc, Real.rpow_natCast]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, P]
  ring

/-- Nonsingularity of the square fractional-integral collocation matrix `fhbvmIntegralMatrix α s s`
for `0 < α`. -/
theorem isUnit_fhbvmIntegralMatrix_self {α : ℝ} (hα : 0 < α) (s : ℕ) :
    IsUnit (fhbvmIntegralMatrix α s s) := by
  let pMonic : Fin s → Polynomial ℝ := fun j ↦
    Polynomial.C ((fracIntegralScaledPoly α j).coeff j)⁻¹ * fracIntegralScaledPoly α j
  have hlead_ne : ∀ j : Fin s, (fracIntegralScaledPoly α j).coeff j ≠ 0 :=
    fun j ↦ coeff_fracIntegralScaledPoly_self_ne_zero hα j
  have hpMonic : ∀ j : Fin s, (pMonic j).Monic := fun j ↦ by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero (hlead_ne j)),
      natDegree_fracIntegralScaledPoly hα j, Polynomial.coeff_C_mul, inv_mul_cancel₀ (hlead_ne j)]
  have hpDeg : ∀ j : Fin s, (pMonic j).natDegree = j.val := fun j ↦ by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (hlead_ne j)),
      natDegree_fracIntegralScaledPoly hα j]
  have hfac : fhbvmIntegralMatrix α s s =
      Matrix.diagonal (fun i : Fin s ↦ (fhbvmNode α s i) ^ α) *
        Matrix.of (fun i j : Fin s ↦ (pMonic j).eval (fhbvmNode α s i)) *
        Matrix.diagonal (fun j : Fin s ↦ (fracIntegralScaledPoly α j).coeff j) := by
    ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte, Matrix.mul_apply, sum_ite_eq', fhbvmIntegralMatrix_apply, Matrix.of_apply,
      pMonic, Polynomial.eval_mul, Polynomial.eval_C]
    rw [localFracIntegral_eq_rpow_mul_eval_scaledPoly hα j (fhbvmNode_mem_Ioo hα i).1]
    field_simp [hlead_ne j]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hfac, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal,
    Polynomial.det_eval_monic_eq_vandermonde pMonic hpMonic hpDeg (fhbvmNode α s)]
  exact mul_ne_zero (mul_ne_zero
    (prod_pos fun i _ ↦ Real.rpow_pos_of_pos (fhbvmNode_mem_Ioo hα i).1 α).ne'
    (prod_pos fun i _ ↦ prod_pos fun j hj ↦
      sub_pos.mpr (strictMono_fhbvmNode hα s (mem_Ioi.mp hj))).ne')
    (prod_ne_zero_iff.mpr fun j _ ↦ hlead_ne j)

/-- **Nonsingularity of `X_s^α` (`fhbvmXMatrix α k s`)**: for every `0 < α` and `s ≤ k`, the
`s × s` matrix `X_s^α = 𝒫_sᵀ * Ω * ℐ_s^α` is nonsingular. -/
theorem isUnit_fhbvmXMatrix {α : ℝ} (hα : 0 < α) {k s : ℕ} (hsk : s ≤ k) :
    IsUnit (fhbvmXMatrix α k s) := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    suffices hker : ∀ v : Fin s → ℝ, (fhbvmXMatrix α k s).mulVec v = 0 → v = 0 by
      intro v₁ v₂ hv
      exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self]))
    intro v hv
    let Q : Polynomial ℝ := ∑ n : Fin s, Polynomial.C (v n) * fracIntegralScaledPoly α n
    have hQ_deg : Q.natDegree < s :=
      lt_of_le_of_lt
        (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun n _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((natDegree_fracIntegralScaledPoly hα n).le.trans (Nat.le_sub_one_of_lt n.isLt)))
        (Nat.sub_lt hs zero_lt_one)
    have hB : IsUnit (fhbvmBasisMatrix α s s) := isUnit_fhbvmBasisMatrix_self hα s
    let qVec : Fin s → ℝ := fun r ↦ Q.eval (fhbvmNode α s r)
    let u : Fin s → ℝ := ((fhbvmBasisMatrix α s s)⁻¹).mulVec qVec
    have hBu : (fhbvmBasisMatrix α s s).mulVec u = qVec := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), Matrix.one_mulVec]
    let Pu : Polynomial ℝ := ∑ m : Fin s, Polynomial.C (u m) * fhbvmJacobiPoly α m
    have hPu_deg : Pu.natDegree < s :=
      lt_of_le_of_lt
        (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun m _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((natDegree_fhbvmJacobiPoly hα m).le.trans (Nat.le_sub_one_of_lt m.isLt)))
        (Nat.sub_lt hs zero_lt_one)
    have hQ_eq_Pu : Q = Pu := sub_eq_zero.mp <|
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q - Pu) (fhbvmNode_injective hα s)
        (fun r ↦ by
          have hr := congrFun hBu r
          simp only [Matrix.mulVec, dotProduct, fhbvmBasisMatrix_apply, qVec] at hr
          simp only [Pu, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, ← hr, sub_eq_zero]
          exact sum_congr rfl fun m _ ↦ mul_comm _ _)
        (by simpa using (Polynomial.natDegree_sub_le Q Pu).trans_lt (max_lt hQ_deg hPu_deg))
    have hQ_eval : ∀ c : ℝ, 0 < c →
        ∑ n : Fin s, localFracIntegral α n c * v n = c ^ α * Q.eval c := fun c hc ↦ by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_sum]
      exact sum_congr rfl fun n _ ↦ by
        rw [localFracIntegral_eq_rpow_mul_eval_scaledPoly hα n hc]; ring
    have hquad_zero : ∑ i : Fin k,
        fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α * (Q.eval (fhbvmNode α k i)) ^ 2 = 0 := by
      have h0 : ∑ m : Fin s, u m * ((fhbvmXMatrix α k s).mulVec v) m = 0 := by simp [hv]
      rw [← h0]
      have hm : ∀ m : Fin s, u m * ((fhbvmXMatrix α k s).mulVec v) m =
          ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α *
            (u m * (fhbvmJacobiPoly α m).eval (fhbvmNode α k i)) *
            Q.eval (fhbvmNode α k i) := fun m ↦ by
        simp only [Matrix.mulVec, dotProduct, fhbvmXMatrix_apply]
        calc u m * ∑ n : Fin s, (∑ i : Fin k, fhbvmQuadWeight α k i *
                (fhbvmJacobiPoly α m).eval (fhbvmNode α k i) *
                localFracIntegral α n (fhbvmNode α k i)) * v n
            = u m * ∑ i : Fin k, fhbvmQuadWeight α k i *
                (fhbvmJacobiPoly α m).eval (fhbvmNode α k i) *
                ∑ n : Fin s, localFracIntegral α n (fhbvmNode α k i) * v n := by
              congr 1
              simp_rw [sum_mul]
              rw [sum_comm]
              exact sum_congr rfl fun i _ ↦ by
                rw [mul_sum]
                exact sum_congr rfl fun n _ ↦ by ring
          _ = ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α *
                (u m * (fhbvmJacobiPoly α m).eval (fhbvmNode α k i)) *
                Q.eval (fhbvmNode α k i) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [hQ_eval _ (fhbvmNode_mem_Ioo hα i).1]
              ring
      simp_rw [hm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have hPu_i : ∑ m : Fin s, u m * (fhbvmJacobiPoly α m).eval (fhbvmNode α k i) =
          Q.eval (fhbvmNode α k i) := by
        rw [hQ_eq_Pu]
        simp [Pu, Polynomial.eval_finsetSum]
      calc fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α * (Q.eval (fhbvmNode α k i)) ^ 2
          = fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α *
              (∑ m : Fin s, u m * (fhbvmJacobiPoly α m).eval (fhbvmNode α k i)) *
              Q.eval (fhbvmNode α k i) := by rw [hPu_i]; ring
        _ = ∑ m : Fin s, fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α *
              (u m * (fhbvmJacobiPoly α m).eval (fhbvmNode α k i)) *
              Q.eval (fhbvmNode α k i) := by
            rw [mul_sum, sum_mul]
    have hQ_roots : ∀ i : Fin k, Q.eval (fhbvmNode α k i) = 0 := fun i ↦ by
      have hi0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
        (mul_nonneg (fhbvmQuadWeight_pos hα j).le
          (Real.rpow_pos_of_pos (fhbvmNode_mem_Ioo hα j).1 α).le)
        (sq_nonneg _)).mp hquad_zero i (mem_univ i)
      have hwpos : 0 < fhbvmQuadWeight α k i * (fhbvmNode α k i) ^ α :=
        mul_pos (fhbvmQuadWeight_pos hα i)
          (Real.rpow_pos_of_pos (fhbvmNode_mem_Ioo hα i).1 α)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left hwpos.ne')
    have hQ0 : Q = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (fhbvmNode_injective hα k)
        hQ_roots (by simpa using hQ_deg.trans_le hsk)
    have hIv : (fhbvmIntegralMatrix α s s).mulVec v = (fhbvmIntegralMatrix α s s).mulVec 0 := by
      ext i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      simp only [Matrix.mulVec, dotProduct, fhbvmIntegralMatrix_apply]
      rw [hQ_eval _ (fhbvmNode_mem_Ioo hα i).1, hQ0, Polynomial.eval_zero, mul_zero]
    exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_fhbvmIntegralMatrix_self hα s)) hIv

/-- Nonsingularity of `fhbvmXMatrix α k 1` for `0 < α` and `1 ≤ k`. -/
theorem isUnit_fhbvmXMatrix_one {α : ℝ} {k : ℕ} (hα : 0 < α) (hk : 1 ≤ k) :
    IsUnit (fhbvmXMatrix α k 1) :=
  isUnit_fhbvmXMatrix hα hk

/-- Nonsingularity of the square `s × s` matrix `fhbvmXMatrix α s s` for `0 < α` and `s : ℕ`. -/
theorem isUnit_fhbvmXMatrix_self {α : ℝ} (hα : 0 < α) (s : ℕ) : IsUnit (fhbvmXMatrix α s s) :=
  isUnit_fhbvmXMatrix hα (le_refl s)

end Matrices

section Specializations

/-- Explicit closed form `fhbvmNode α 1 0 = 1 / (α + 1)` for `0 < α`. -/
theorem fhbvmNode_one {α : ℝ} (hα : 0 < α) : fhbvmNode α 1 0 = 1 / (α + 1) := by
  have hz : Polynomial.jacobiZero (α - 1) 0 1 0 = (1 - α) / (α + 1) := by
    have h1 := Polynomial.jacobiLargestZero_one (by linarith : -1 < α - 1) neg_one_lt_zero
    simp only [Polynomial.jacobiLargestZero_def, Nat.zero_lt_one, ↓reduceDIte] at h1
    change Polynomial.jacobiZero (α - 1) 0 1 0 = _ at h1; rw [h1]; congr 1 <;> ring
  rw [fhbvmNode_def, hz]; field_simp [(by linarith : α + 1 ≠ 0)]; ring

/-- Explicit closed form `fhbvmQuadWeight α 1 0 = 1` for `0 < α`. -/
theorem fhbvmQuadWeight_one {α : ℝ} (hα : 0 < α) : fhbvmQuadWeight α 1 0 = 1 := by
  simpa using sum_fhbvmQuadWeight hα Nat.zero_lt_one

/-- Explicit closed form `fhbvmXMatrix α 1 1 0 0 = (1 / (α + 1)) ^ α / Γ(α + 1)` for `0 < α`. -/
theorem fhbvmXMatrix_one_one_apply {α : ℝ} (hα : 0 < α) :
    fhbvmXMatrix α 1 1 0 0 = (1 / (α + 1)) ^ α / Real.Gamma (α + 1) := by
  rw [fhbvmXMatrix_apply, Fin.sum_univ_one]
  change fhbvmQuadWeight α 1 0 * (fhbvmJacobiPoly α 0).eval (fhbvmNode α 1 0) *
    localFracIntegral α 0 (fhbvmNode α 1 0) = _
  rw [fhbvmQuadWeight_one hα, one_mul, fhbvmJacobiPoly_zero hα, Polynomial.eval_one, one_mul,
    localFracIntegral_zero_index hα (fhbvmNode_mem_Ioo hα 0).1.le, fhbvmNode_one hα]

end Specializations

end Papers.arxiv_2403_04916
