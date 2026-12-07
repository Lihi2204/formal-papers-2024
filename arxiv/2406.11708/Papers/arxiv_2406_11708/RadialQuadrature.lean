module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreQuadrature
public import Papers.arxiv_2406_11708.PolarExpectations

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial Gauss–Jacobi and Generalized Gauss–Laguerre Quadrature for Fractional Laplacians

This module formalizes the 1D radial Gaussian quadrature schemes introduced in Sections 4.2–4.3 of
Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, and George Em Karniadakis, *Tackling the Curse of
Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks*
(`arXiv:2406.11708v1`), under standard Lean axioms:

1. **Improved MC-fPINN radial Gauss–Jacobi quadrature** (Section 4.2,
   Eqs. (20)–(23), lines 352–366): rescaled `(0, 1 - α)` Gauss–Jacobi nodes and weights on
   `(0, r₀)`, total mass `r₀^{2 - α} / (2 - α)`, polynomial exactness up to degree `2N - 1`,
   exactness on radial second-difference quotients of polynomials of degree `≤ 2N + 1`, and the
   combined interior-quadrature + support-diameter exterior estimator.
2. **Improved tfPINN radial generalized Gauss–Laguerre quadrature**
   (Section 4.3, Eqs. (26)–(28), lines 390–402): rate-`λ` generalized
   Gauss–Laguerre nodes and weights with parameter `1 - α`, total mass `Γ(2 - α) / λ^{2 - α}`,
   polynomial exactness up to degree `2N - 1`, and exactness on radial second-difference quotients
   of polynomials of degree `≤ 2N + 1`.

## Main declarations

* `Papers.arxiv_2406_11708.fracLaplacianQuadNode`,
  `Papers.arxiv_2406_11708.fracLaplacianQuadWeight`,
  `Papers.arxiv_2406_11708.fracLaplacianBallQuadApprox`,
  `Papers.arxiv_2406_11708.improvedMcFpinnApprox`,
  `Papers.arxiv_2406_11708.improvedMcFpinnSampledApprox`,
  `Papers.arxiv_2406_11708.fracLaplacianQuadNode_mem_Ioo`,
  `Papers.arxiv_2406_11708.fracLaplacianQuadWeight_pos`,
  `Papers.arxiv_2406_11708.sum_fracLaplacianQuadWeight`,
  `Papers.arxiv_2406_11708.integral_Ioo_rpow_one_sub_mul_poly_eq_sum_fracLaplacianQuad`,
  `Papers.arxiv_2406_11708.fracLaplacianBallQuadApprox_poly_eq`.
* `Papers.arxiv_2406_11708.temperedLaplacianQuadNode`,
  `Papers.arxiv_2406_11708.temperedLaplacianQuadWeight`,
  `Papers.arxiv_2406_11708.temperedLaplacianQuadApprox`,
  `Papers.arxiv_2406_11708.improvedMcTfpinnApprox`,
  `Papers.arxiv_2406_11708.improvedMcTfpinnSampledApprox`,
  `Papers.arxiv_2406_11708.temperedLaplacianQuadNode_pos`,
  `Papers.arxiv_2406_11708.temperedLaplacianQuadWeight_pos`,
  `Papers.arxiv_2406_11708.sum_temperedLaplacianQuadWeight`,
  `Papers.arxiv_2406_11708.integral_Ioi_rpow_one_sub_exp_mul_poly_eq_sum_temperedLaplacianQuad`,
  `Papers.arxiv_2406_11708.temperedLaplacianQuadApprox_poly_eq`.

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* Section 4.2, Eqs. (20)–(23) (lines 352–366):
  `fracLaplacianQuadNode`, `fracLaplacianQuadWeight`, `fracLaplacianBallQuadApprox`,
  `improvedMcFpinnApprox`, `improvedMcFpinnSampledApprox`, `fracLaplacianQuadNode_mem_Ioo`,
  `fracLaplacianQuadWeight_pos`, `sum_fracLaplacianQuadWeight`,
  `integral_Ioo_rpow_one_sub_mul_poly_eq_sum_fracLaplacianQuad`,
  `fracLaplacianBallQuadApprox_poly_eq`.
* Section 4.3, Eqs. (26)–(28) (lines 390–402):
  `temperedLaplacianQuadNode`, `temperedLaplacianQuadWeight`, `temperedLaplacianQuadApprox`,
  `improvedMcTfpinnApprox`, `improvedMcTfpinnSampledApprox`, `temperedLaplacianQuadNode_pos`,
  `temperedLaplacianQuadWeight_pos`, `sum_temperedLaplacianQuadWeight`,
  `integral_Ioi_rpow_one_sub_exp_mul_poly_eq_sum_temperedLaplacianQuad`,
  `temperedLaplacianQuadApprox_poly_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Symmetric Even Polynomial Factorization for Second-Difference Quotients -/

section SecondDiffPoly

private lemma coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, ihp, ihq, coeff_add, mul_add]
  | monomial n a =>
    have hnegX : (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow]
    rw [monomial_comp, hnegX, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private lemma coeff_X_sq_mul (Q : ℝ[X]) (k : ℕ) :
    (X ^ 2 * Q).coeff k = if 2 ≤ k then Q.coeff (k - 2) else 0 := by
  rcases k with _ | _ | k
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]

private lemma exists_poly_secondDiff_quotient {P : ℝ[X]} {N : ℕ}
    (hP : P.natDegree ≤ 2 * N + 1) :
    ∃ Q : ℝ[X], Q.degree < (2 * N : ℕ) ∧
      ∀ r : ℝ, r ≠ 0 → (2 * P.eval 0 - P.eval (-r) - P.eval r) / r ^ 2 = Q.eval r := by
  let R : ℝ[X] := C (2 * P.eval 0) - P.comp (-X) - P
  have hR_deg_le : R.natDegree ≤ 2 * N + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) hP)
    · simp only [natDegree_C, zero_le]
    · rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]; exact hP
  have hR0 : R.coeff 0 = 0 := by
    simp only [R, coeff_sub, coeff_C_zero, coeff_comp_neg_X]
    rw [← coeff_zero_eq_eval_zero]
    ring
  have hR1 : R.coeff 1 = 0 := by
    simp only [R, coeff_sub, coeff_C_of_ne_zero one_ne_zero, coeff_comp_neg_X]
    ring
  let Q : ℝ[X] := ∑ i ∈ Finset.range (2 * N), C (R.coeff (i + 2)) * X ^ i
  have hQ_deg : Q.degree < (2 * N : ℕ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [Q]
    · refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * N))).mpr fun i hi ↦ ?_
      have hi_lt : i < 2 * N := Finset.mem_range.mp hi
      refine (degree_mul_le_of_le degree_C_le (degree_X_pow_le i)).trans_lt ?_
      rw [zero_add]
      exact WithBot.coe_lt_coe.mpr hi_lt
  have hR_eq : R = X ^ 2 * Q := by
    ext k
    rw [coeff_X_sq_mul]
    by_cases hk2 : k < 2
    · have hnot : ¬ 2 ≤ k := by omega
      rw [ite_eq_right hnot]
      interval_cases k
      · exact hR0
      · exact hR1
    · have hge2 : 2 ≤ k := by omega
      rw [ite_eq_left hge2]
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hlt : k - 2 < 2 * N
      · rw [Finset.sum_eq_single (k - 2)]
        · simp [Nat.sub_add_cancel hge2]
        · intro i _ hik; exact ite_eq_right (Ne.symm hik)
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · have hk_gt : 2 * N + 1 < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hR_deg_le.trans_lt hk_gt)]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have hik : i ≠ k - 2 := by have := Finset.mem_range.mp hi; omega
        exact ite_eq_right (Ne.symm hik)
  refine ⟨Q, hQ_deg, fun r hr ↦ ?_⟩
  have hev := congrArg (eval r) hR_eq
  simp only [R, eval_sub, eval_C, eval_comp, eval_mul, eval_pow, eval_X] at hev
  simp only [eval_neg, eval_X] at hev
  rw [hev, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]

end SecondDiffPoly

/-! ### 2. Improved MC-fPINN Radial Gauss–Jacobi Quadrature (Eqs. (20)–(23)) -/

section RadialGaussJacobi

/-- Rescaled `N`-point Gauss–Jacobi radial quadrature node `r_i = r₀ (1 + z_i) / 2` on `(0, r₀)`
for the spatial fractional Laplacian weight `r^{1 - α}` (`jacobiZero 0 (1 - α) N i`). -/
def fracLaplacianQuadNode (r₀ α : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  r₀ * ((1 + jacobiZero 0 (1 - α) N i) / 2)

/-- Definitional expansion of `fracLaplacianQuadNode`. -/
theorem fracLaplacianQuadNode_def (r₀ α : ℝ) (N : ℕ) (i : Fin N) :
    fracLaplacianQuadNode r₀ α N i = r₀ * ((1 + jacobiZero 0 (1 - α) N i) / 2) := by
  unfold fracLaplacianQuadNode; rfl

/-- Rescaled `N`-point Gauss–Jacobi radial quadrature weight
`w_i = (r₀ / 2)^{2 - α} w_i^{GJ}(0, 1 - α)` for `∫_0^{r₀} g(r) r^{1 - α} dr`. -/
def fracLaplacianQuadWeight (r₀ α : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (r₀ / 2) ^ (2 - α) * gaussJacobiWeight 0 (1 - α) N i

/-- Definitional expansion of `fracLaplacianQuadWeight`. -/
theorem fracLaplacianQuadWeight_def (r₀ α : ℝ) (N : ℕ) (i : Fin N) :
    fracLaplacianQuadWeight r₀ α N i = (r₀ / 2) ^ (2 - α) * gaussJacobiWeight 0 (1 - α) N i := by
  unfold fracLaplacianQuadWeight; rfl

/-- `N`-point radial Gauss–Jacobi quadrature approximation of the directional radial integral
`∫_0^{r₀} ((2 u(x) - u(x - r ξ) - u(x + r ξ)) / r^2) r^{1 - α} dr` (Eqs. (21)–(22)). -/
def fracLaplacianBallQuadApprox {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) : ℝ :=
  ∑ i : Fin N,
    fracLaplacianQuadWeight r₀ α N i *
      (secondDiff u x ((fracLaplacianQuadNode r₀ α N i) • (ξ : E)) /
        (fracLaplacianQuadNode r₀ α N i) ^ 2)

/-- Definitional expansion of `fracLaplacianBallQuadApprox`. -/
theorem fracLaplacianBallQuadApprox_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) :
    fracLaplacianBallQuadApprox r₀ α N u x ξ =
      ∑ i : Fin N,
        fracLaplacianQuadWeight r₀ α N i *
          (secondDiff u x ((fracLaplacianQuadNode r₀ α N i) • (ξ : E)) /
            (fracLaplacianQuadNode r₀ α N i) ^ 2) := by
  unfold fracLaplacianBallQuadApprox; rfl

/-- Improved MC-fPINN single-direction estimator combining `N`-point radial Gauss–Jacobi quadrature
on `(0, r₀)` with the closed-form exterior support-diameter term `(r₀^{-α} / α) u(x)`
(Eqs. (22)–(23)). -/
def improvedMcFpinnApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) : ℝ :=
  fracLaplacianConst (Module.finrank ℝ E) α * (volume : Measure E).toSphere.real Set.univ *
    ((1 / 2 : ℝ) * fracLaplacianBallQuadApprox r₀ α N u x ξ + (r₀ ^ (-α) / α) * u x)

/-- Definitional expansion of `improvedMcFpinnApprox`. -/
theorem improvedMcFpinnApprox_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) :
    improvedMcFpinnApprox r₀ α N u x ξ =
      fracLaplacianConst (Module.finrank ℝ E) α * (volume : Measure E).toSphere.real Set.univ *
        ((1 / 2 : ℝ) * fracLaplacianBallQuadApprox r₀ α N u x ξ + (r₀ ^ (-α) / α) * u x) := by
  unfold improvedMcFpinnApprox; rfl

/-- Improved MC-fPINN multi-direction estimator with `N` independent unit-sphere directions
`ξ : Fin N → Metric.sphere (0 : E) 1`, one per radial Gauss–Jacobi node `r_i` (Eqs. (22)–(23)). -/
def improvedMcFpinnSampledApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Fin N → Metric.sphere (0 : E) 1) : ℝ :=
  fracLaplacianConst (Module.finrank ℝ E) α * (volume : Measure E).toSphere.real Set.univ *
    ((1 / 2 : ℝ) *
        (∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i *
          (secondDiff u x ((fracLaplacianQuadNode r₀ α N i) • (ξ i : E)) /
            (fracLaplacianQuadNode r₀ α N i) ^ 2)) +
      (r₀ ^ (-α) / α) * u x)

/-- Definitional expansion of `improvedMcFpinnSampledApprox`. -/
theorem improvedMcFpinnSampledApprox_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Fin N → Metric.sphere (0 : E) 1) :
    improvedMcFpinnSampledApprox r₀ α N u x ξ =
      fracLaplacianConst (Module.finrank ℝ E) α * (volume : Measure E).toSphere.real Set.univ *
        ((1 / 2 : ℝ) *
            (∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i *
              (secondDiff u x ((fracLaplacianQuadNode r₀ α N i) • (ξ i : E)) /
                (fracLaplacianQuadNode r₀ α N i) ^ 2)) +
          (r₀ ^ (-α) / α) * u x) := by
  unfold improvedMcFpinnSampledApprox; rfl

/-- When all `N` directions coincide with a common ray `ξ₀`, `improvedMcFpinnSampledApprox`
reduces to `improvedMcFpinnApprox`. -/
theorem improvedMcFpinnSampledApprox_const_dir {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r₀ α : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ₀ : Metric.sphere (0 : E) 1) :
    improvedMcFpinnSampledApprox r₀ α N u x (fun _ ↦ ξ₀) =
      improvedMcFpinnApprox r₀ α N u x ξ₀ := by
  rw [improvedMcFpinnSampledApprox_def, improvedMcFpinnApprox_def,
    fracLaplacianBallQuadApprox_def]

/-- Every radial Gauss–Jacobi node lies strictly inside `(0, r₀)` for `0 < r₀` and `α < 2`. -/
theorem fracLaplacianQuadNode_mem_Ioo {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα2 : α < 2)
    (N : ℕ) (i : Fin N) :
    fracLaplacianQuadNode r₀ α N i ∈ Ioo 0 r₀ := by
  have hz := jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 0) (by linarith : (-1 : ℝ) < 1 - α) N i
  rw [fracLaplacianQuadNode_def]
  exact ⟨mul_pos hr₀ (by linarith [hz.1]), by nlinarith [hz.2]⟩

/-- Strict positivity of every radial Gauss–Jacobi node for `0 < r₀` and `α < 2`. -/
theorem fracLaplacianQuadNode_pos {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα2 : α < 2)
    (N : ℕ) (i : Fin N) :
    0 < fracLaplacianQuadNode r₀ α N i :=
  (fracLaplacianQuadNode_mem_Ioo hr₀ hα2 N i).1

/-- Strict monotonicity of `fracLaplacianQuadNode r₀ α N` for `0 < r₀` and `α < 2`. -/
theorem strictMono_fracLaplacianQuadNode {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα2 : α < 2) (N : ℕ) :
    StrictMono (fracLaplacianQuadNode r₀ α N) := fun _ _ hij ↦ by
  have hz := strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0)
    (by linarith : (-1 : ℝ) < 1 - α) N hij
  rw [fracLaplacianQuadNode_def, fracLaplacianQuadNode_def]
  nlinarith

/-- Strict positivity of every radial Gauss–Jacobi weight for `0 < r₀` and `α < 2`. -/
theorem fracLaplacianQuadWeight_pos {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα2 : α < 2)
    (N : ℕ) (i : Fin N) :
    0 < fracLaplacianQuadWeight r₀ α N i :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (gaussJacobiWeight_pos (by norm_num) (by linarith) N i)

/-- For `0 < r₀`, `α < 2`, and `1 ≤ N`, the radial Gauss–Jacobi weights sum to the exact radial
kernel mass `∫_0^{r₀} r^{1 - α} dr = r₀^{2 - α} / (2 - α)`. -/
theorem sum_fracLaplacianQuadWeight {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα2 : α < 2)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i = r₀ ^ (2 - α) / (2 - α) := by
  have h2α : 0 < 2 - α := by linarith
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos h2α).ne'
  simp_rw [fracLaplacianQuadWeight_def, ← Finset.mul_sum]
  rw [sum_gaussJacobiWeight (by norm_num) (by linarith) (Nat.pos_of_ne_zero (by omega)),
    jacobiNormSq_zero_eq (by norm_num) (by linarith),
    show (0 : ℝ) + (1 - α) + 1 = 2 - α by ring, show (0 : ℝ) + 1 = 1 by ring,
    show 1 - α + 1 = 2 - α by ring, ProbabilityTheory.beta, Real.Gamma_one, one_mul,
    show (1 : ℝ) + (2 - α) = (2 - α) + 1 by ring, Real.Gamma_add_one h2α.ne',
    Real.div_rpow hr₀.le two_pos.le]
  field_simp [h2α.ne', hG]

/-- **Rescaled radial Gauss–Jacobi polynomial exactness**: for `0 < r₀`, `α < 2`, and any polynomial
`P : ℝ[X]` with `P.degree < 2 * N`,
`∫ r in Ioo 0 r₀, r ^ (1 - α) * P.eval r = ∑ i, w_i * P.eval r_i`. -/
theorem integral_Ioo_rpow_one_sub_mul_poly_eq_sum_fracLaplacianQuad {r₀ α : ℝ}
    (hr₀ : 0 < r₀) (hα2 : α < 2) (N : ℕ) {P : ℝ[X]} (hP : P.degree < (2 * N : ℕ)) :
    ∫ r in Ioo (0 : ℝ) r₀, r ^ (1 - α) * P.eval r =
      ∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i * P.eval (fracLaplacianQuadNode r₀ α N i) := by
  let L : ℝ[X] := C (r₀ / 2) * X + C (r₀ / 2)
  let Q : ℝ[X] := P.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hQ_deg : Q.degree < (2 * N : ℕ) := by
    by_cases hP0 : P = 0
    · simpa [Q, hP0] using hP
    · rw [degree_eq_natDegree hP0] at hP
      have hP_lt : P.natDegree < 2 * N := by exact_mod_cast hP
      refine degree_le_natDegree.trans_lt ?_
      rw [natDegree_comp]
      have hle : P.natDegree * L.natDegree ≤ P.natDegree :=
        (Nat.mul_le_mul_left _ hL_deg).trans_eq (Nat.mul_one _)
      exact_mod_cast hle.trans_lt hP_lt
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight (α := 0) (β := 1 - α)
    (by norm_num) (by linarith) N hQ_deg
  have hcov : ∫ r in Ioo (0 : ℝ) r₀, r ^ (1 - α) * P.eval r =
      (r₀ / 2) ^ (2 - α) * ∫ z in (-1 : ℝ)..1, jacobiWeight 0 (1 - α) z * Q.eval z := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀.le]
    have hcomp := intervalIntegral.integral_comp_mul_add (fun r ↦ r ^ (1 - α) * P.eval r)
      (a := (-1 : ℝ)) (b := 1) (by positivity : r₀ / 2 ≠ 0) (r₀ / 2)
    rw [show r₀ / 2 * (-1) + r₀ / 2 = 0 by ring,
      show r₀ / 2 * 1 + r₀ / 2 = r₀ by ring, smul_eq_mul] at hcomp
    have hcomp' : ∫ r in (0 : ℝ)..r₀, r ^ (1 - α) * P.eval r =
        (r₀ / 2) * ∫ z in (-1 : ℝ)..1,
          (r₀ / 2 * z + r₀ / 2) ^ (1 - α) * P.eval (r₀ / 2 * z + r₀ / 2) := by
      rw [hcomp, mul_inv_cancel_left₀ (by positivity : r₀ / 2 ≠ 0)]
    rw [hcomp', intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hpt : ∫ z in Ioo (-1 : ℝ) 1,
        (r₀ / 2 * z + r₀ / 2) ^ (1 - α) * P.eval (r₀ / 2 * z + r₀ / 2) =
        (r₀ / 2) ^ (1 - α) * ∫ z in Ioo (-1 : ℝ) 1, jacobiWeight 0 (1 - α) z * Q.eval z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hz1 : 0 < 1 + z := by linarith [hz.1]
      have hQev : Q.eval z = P.eval (r₀ / 2 * z + r₀ / 2) := by simp [Q, L, eval_comp]
      rw [hQev, show r₀ / 2 * z + r₀ / 2 = (r₀ / 2) * (1 + z) by ring,
        Real.mul_rpow (by positivity) hz1.le, jacobiWeight_def, Real.rpow_zero, one_mul, mul_assoc]
    rw [hpt, ← mul_assoc]; congr 1
    nth_rw 1 [← Real.rpow_one (r₀ / 2)]
    rw [← Real.rpow_add (by positivity : 0 < r₀ / 2), show (1 : ℝ) + (1 - α) = 2 - α by ring]
  rw [hcov, hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQnode : Q.eval (jacobiZero 0 (1 - α) N i) = P.eval (fracLaplacianQuadNode r₀ α N i) := by
    simp only [Q, L, eval_comp, eval_add, eval_mul, eval_C, eval_X, fracLaplacianQuadNode_def]
    congr 1; ring
  rw [hQnode, fracLaplacianQuadWeight_def, mul_assoc]

/-- **Exact radial Gauss–Jacobi quadrature on polynomial profiles**: whenever the line restriction
`r ↦ u (x + r • ξ)` agrees with a polynomial `P : ℝ[X]` of degree `≤ 2 * N + 1`, the `N`-point
Gauss–Jacobi quadrature `fracLaplacianBallQuadApprox` recovers the directional radial integral
`∫_0^{r₀} ((2u(x) - u(x - r ξ) - u(x + r ξ)) / r^2) r^{1 - α} dr` identically. -/
theorem fracLaplacianBallQuadApprox_poly_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {r₀ α : ℝ} {N : ℕ} {u : E → ℝ} {x : E} {ξ : Metric.sphere (0 : E) 1} {P : ℝ[X]}
    (hr₀ : 0 < r₀) (hα2 : α < 2) (hP : P.natDegree ≤ 2 * N + 1)
    (hu_line : ∀ r : ℝ, u (x + r • (ξ : E)) = P.eval r) :
    fracLaplacianBallQuadApprox r₀ α N u x ξ =
      ∫ r in Ioo (0 : ℝ) r₀,
        r ^ (1 - α) * (secondDiff u x (r • (ξ : E)) / r ^ 2) := by
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_secondDiff_quotient hP
  have hsd_eq : ∀ r : ℝ, r ≠ 0 → secondDiff u x (r • (ξ : E)) / r ^ 2 = Q.eval r := by
    intro r hr
    rw [secondDiff_def, sub_eq_add_neg x (r • (ξ : E)), ← neg_smul,
      show u x = P.eval 0 by simpa using hu_line 0, hu_line (-r), hu_line r]
    exact hQ_eq r hr
  rw [fracLaplacianBallQuadApprox_def]
  have hsum : ∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i *
        (secondDiff u x ((fracLaplacianQuadNode r₀ α N i) • (ξ : E)) /
          (fracLaplacianQuadNode r₀ α N i) ^ 2) =
      ∑ i : Fin N, fracLaplacianQuadWeight r₀ α N i * Q.eval (fracLaplacianQuadNode r₀ α N i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hsd_eq _ (fracLaplacianQuadNode_pos hr₀ hα2 N i).ne']
  have hint : ∫ r in Ioo (0 : ℝ) r₀, r ^ (1 - α) * (secondDiff u x (r • (ξ : E)) / r ^ 2) =
      ∫ r in Ioo (0 : ℝ) r₀, r ^ (1 - α) * Q.eval r :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hsd_eq r hr.1.ne']
  rw [hsum, hint, integral_Ioo_rpow_one_sub_mul_poly_eq_sum_fracLaplacianQuad hr₀ hα2 N hQ_deg]

end RadialGaussJacobi

/-! ### 3. Improved tfPINN Radial Generalized Gauss–Laguerre Quadrature (Eqs. (26)–(28)) -/

section RadialGaussLaguerre

open PaperLib.Polynomial

/-- Rate-`λ` generalized Gauss–Laguerre radial quadrature node
`r_i = genLaguerreRateZero (1 - α) lam N i` on `(0, ∞)` for the tempered radial weight
`r^{1 - α} exp(-λ r)`. -/
def temperedLaplacianQuadNode (α lam : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  genLaguerreRateZero (1 - α) lam N i

/-- Definitional expansion of `temperedLaplacianQuadNode`. -/
theorem temperedLaplacianQuadNode_def (α lam : ℝ) (N : ℕ) (i : Fin N) :
    temperedLaplacianQuadNode α lam N i = genLaguerreRateZero (1 - α) lam N i := by
  unfold temperedLaplacianQuadNode; rfl

/-- Rate-`λ` generalized Gauss–Laguerre radial quadrature weight
`w_i = gaussLaguerreRateWeight (1 - α) lam N i` for `∫_0^∞ g(r) r^{1 - α} exp(-λ r) dr`. -/
def temperedLaplacianQuadWeight (α lam : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  gaussLaguerreRateWeight (1 - α) lam N i

/-- Definitional expansion of `temperedLaplacianQuadWeight`. -/
theorem temperedLaplacianQuadWeight_def (α lam : ℝ) (N : ℕ) (i : Fin N) :
    temperedLaplacianQuadWeight α lam N i = gaussLaguerreRateWeight (1 - α) lam N i := by
  unfold temperedLaplacianQuadWeight; rfl

/-- `N`-point generalized Gauss–Laguerre quadrature approximation of the tempered directional
radial integral `∫_0^∞ ((2 u(x) - u(x - r ξ) - u(x + r ξ)) / r^2) exp(-λ r) r^{1 - α} dr`
(Eq. (28)). -/
def temperedLaplacianQuadApprox {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) : ℝ :=
  ∑ i : Fin N,
    temperedLaplacianQuadWeight α lam N i *
      (secondDiff u x ((temperedLaplacianQuadNode α lam N i) • (ξ : E)) /
        (temperedLaplacianQuadNode α lam N i) ^ 2)

/-- Definitional expansion of `temperedLaplacianQuadApprox`. -/
theorem temperedLaplacianQuadApprox_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) :
    temperedLaplacianQuadApprox α lam N u x ξ =
      ∑ i : Fin N,
        temperedLaplacianQuadWeight α lam N i *
          (secondDiff u x ((temperedLaplacianQuadNode α lam N i) • (ξ : E)) /
            (temperedLaplacianQuadNode α lam N i) ^ 2) := by
  unfold temperedLaplacianQuadApprox; rfl

/-- Improved tfPINN single-direction estimator using `N`-point generalized Gauss–Laguerre
quadrature along the ray `ξ` (Eq. (28)). -/
def improvedMcTfpinnApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) : ℝ :=
  (1 / 2 : ℝ) * temperedFracLaplacianConst (Module.finrank ℝ E) α *
    (volume : Measure E).toSphere.real Set.univ * temperedLaplacianQuadApprox α lam N u x ξ

/-- Definitional expansion of `improvedMcTfpinnApprox`. -/
theorem improvedMcTfpinnApprox_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Metric.sphere (0 : E) 1) :
    improvedMcTfpinnApprox α lam N u x ξ =
      (1 / 2 : ℝ) * temperedFracLaplacianConst (Module.finrank ℝ E) α *
        (volume : Measure E).toSphere.real Set.univ *
          temperedLaplacianQuadApprox α lam N u x ξ := by
  unfold improvedMcTfpinnApprox; rfl

/-- Improved tfPINN multi-direction estimator with `N` independent unit-sphere directions
`ξ : Fin N → Metric.sphere (0 : E) 1`, one per generalized Gauss–Laguerre node `r_i` (Eq. (28)). -/
def improvedMcTfpinnSampledApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Fin N → Metric.sphere (0 : E) 1) : ℝ :=
  (1 / 2 : ℝ) * temperedFracLaplacianConst (Module.finrank ℝ E) α *
    (volume : Measure E).toSphere.real Set.univ *
      ∑ i : Fin N, temperedLaplacianQuadWeight α lam N i *
        (secondDiff u x ((temperedLaplacianQuadNode α lam N i) • (ξ i : E)) /
          (temperedLaplacianQuadNode α lam N i) ^ 2)

/-- Definitional expansion of `improvedMcTfpinnSampledApprox`. -/
theorem improvedMcTfpinnSampledApprox_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ : Fin N → Metric.sphere (0 : E) 1) :
    improvedMcTfpinnSampledApprox α lam N u x ξ =
      (1 / 2 : ℝ) * temperedFracLaplacianConst (Module.finrank ℝ E) α *
        (volume : Measure E).toSphere.real Set.univ *
          ∑ i : Fin N, temperedLaplacianQuadWeight α lam N i *
            (secondDiff u x ((temperedLaplacianQuadNode α lam N i) • (ξ i : E)) /
              (temperedLaplacianQuadNode α lam N i) ^ 2) := by
  unfold improvedMcTfpinnSampledApprox; rfl

/-- When all `N` directions coincide with a common ray `ξ₀`, `improvedMcTfpinnSampledApprox`
reduces to `improvedMcTfpinnApprox`. -/
theorem improvedMcTfpinnSampledApprox_const_dir {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α lam : ℝ) (N : ℕ) (u : E → ℝ) (x : E) (ξ₀ : Metric.sphere (0 : E) 1) :
    improvedMcTfpinnSampledApprox α lam N u x (fun _ ↦ ξ₀) =
      improvedMcTfpinnApprox α lam N u x ξ₀ := by
  rw [improvedMcTfpinnSampledApprox_def, improvedMcTfpinnApprox_def,
    temperedLaplacianQuadApprox_def]

/-- Strict positivity of every rate-`λ` Gauss–Laguerre radial node for `α < 2` and `0 < λ`. -/
theorem temperedLaplacianQuadNode_pos {α lam : ℝ} (hα2 : α < 2) (hlam : 0 < lam)
    (N : ℕ) (i : Fin N) :
    0 < temperedLaplacianQuadNode α lam N i :=
  genLaguerreRateZero_pos (by linarith) hlam N i

/-- Strict monotonicity of `temperedLaplacianQuadNode α lam N` for `α < 2` and `0 < λ`. -/
theorem strictMono_temperedLaplacianQuadNode {α lam : ℝ} (hα2 : α < 2) (hlam : 0 < lam) (N : ℕ) :
    StrictMono (temperedLaplacianQuadNode α lam N) :=
  strictMono_genLaguerreRateZero (by linarith) hlam N

/-- Strict positivity of every rate-`λ` Gauss–Laguerre radial weight for `α < 2` and `0 < λ`. -/
theorem temperedLaplacianQuadWeight_pos {α lam : ℝ} (hα2 : α < 2) (hlam : 0 < lam)
    (N : ℕ) (i : Fin N) :
    0 < temperedLaplacianQuadWeight α lam N i :=
  gaussLaguerreRateWeight_pos (by linarith) hlam N i

/-- Total mass of the rate-`λ` Gauss–Laguerre radial weights for `1 ≤ N`, `α < 2`, and `0 < λ`:
`∑ i, temperedLaplacianQuadWeight α lam N i = Real.Gamma (2 - α) / lam ^ (2 - α)`. -/
theorem sum_temperedLaplacianQuadWeight {α lam : ℝ} (hα2 : α < 2) (hlam : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, temperedLaplacianQuadWeight α lam N i = Real.Gamma (2 - α) / lam ^ (2 - α) := by
  simpa only [temperedLaplacianQuadWeight_def, show 1 - α + 1 = 2 - α by ring] using
    sum_gaussLaguerreRateWeight (α := 1 - α) (by linarith) hlam hN

/-- **Tempered radial Gauss–Laguerre polynomial exactness**: for `α < 2`, `0 < λ`, and any
polynomial `P : ℝ[X]` with `P.degree < 2 * N`,
`∫ r in Ioi 0, r ^ (1 - α) * Real.exp (-λ * r) * P.eval r = ∑ i, w_i * P.eval r_i`. -/
theorem integral_Ioi_rpow_one_sub_exp_mul_poly_eq_sum_temperedLaplacianQuad {α lam : ℝ}
    (hα2 : α < 2) (hlam : 0 < lam) (N : ℕ) {P : ℝ[X]} (hP : P.degree < (2 * N : ℕ)) :
    ∫ r in Ioi (0 : ℝ), r ^ (1 - α) * Real.exp (-lam * r) * P.eval r =
      ∑ i : Fin N,
        temperedLaplacianQuadWeight α lam N i * P.eval (temperedLaplacianQuadNode α lam N i) :=
  integral_rpow_mul_exp_neg_mul_poly_eq_sum_gaussLaguerre (by linarith) hlam N hP

/-- **Exact radial Gauss–Laguerre quadrature on polynomial profiles**: whenever the line restriction
`r ↦ u (x + r • ξ)` agrees with a polynomial `P : ℝ[X]` of degree `≤ 2 * N + 1`, the `N`-point
generalized Gauss–Laguerre quadrature `temperedLaplacianQuadApprox` recovers the directional
tempered radial integral `∫_0^∞ r^{1 - α} exp(-λ r) ((2u(x) - u(x - r ξ) - u(x + r ξ)) / r^2) dr`
identically. -/
theorem temperedLaplacianQuadApprox_poly_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {α lam : ℝ} {N : ℕ} {u : E → ℝ} {x : E} {ξ : Metric.sphere (0 : E) 1} {P : ℝ[X]}
    (hα2 : α < 2) (hlam : 0 < lam) (hP : P.natDegree ≤ 2 * N + 1)
    (hu_line : ∀ r : ℝ, u (x + r • (ξ : E)) = P.eval r) :
    temperedLaplacianQuadApprox α lam N u x ξ =
      ∫ r in Ioi (0 : ℝ),
        r ^ (1 - α) * Real.exp (-lam * r) * (secondDiff u x (r • (ξ : E)) / r ^ 2) := by
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_secondDiff_quotient hP
  have hsd_eq : ∀ r : ℝ, r ≠ 0 → secondDiff u x (r • (ξ : E)) / r ^ 2 = Q.eval r := by
    intro r hr
    rw [secondDiff_def, sub_eq_add_neg x (r • (ξ : E)), ← neg_smul,
      show u x = P.eval 0 by simpa using hu_line 0, hu_line (-r), hu_line r]
    exact hQ_eq r hr
  rw [temperedLaplacianQuadApprox_def]
  have hsum : ∑ i : Fin N, temperedLaplacianQuadWeight α lam N i *
        (secondDiff u x ((temperedLaplacianQuadNode α lam N i) • (ξ : E)) /
          (temperedLaplacianQuadNode α lam N i) ^ 2) =
      ∑ i : Fin N,
        temperedLaplacianQuadWeight α lam N i * Q.eval (temperedLaplacianQuadNode α lam N i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hsd_eq _ (temperedLaplacianQuadNode_pos hα2 hlam N i).ne']
  have hint : ∫ r in Ioi (0 : ℝ),
        r ^ (1 - α) * Real.exp (-lam * r) * (secondDiff u x (r • (ξ : E)) / r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ (1 - α) * Real.exp (-lam * r) * Q.eval r :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hsd_eq r hr.ne']
  rw [hsum, hint,
    integral_Ioi_rpow_one_sub_exp_mul_poly_eq_sum_temperedLaplacianQuad hα2 hlam N hQ_deg]

end RadialGaussLaguerre

end Papers.arxiv_2406_11708
