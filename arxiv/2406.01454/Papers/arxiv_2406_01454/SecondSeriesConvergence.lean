module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.HypergeometricGenerating
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Multivariate Generating Functional, Differential Operators & Second Series Convergence

Formalization of the multivariate quartic generating functional, quadratic-action differential
operators, and convergence of the second (strong-coupling) series for the discretized Euclidean
path-integral kernel of Ariel Edery, *Two types of series expansions valid at strong coupling*
(`arXiv:2406.01454v1`), proven under standard Lean axioms:

1. The discretized path-integral prefactor `pathPrefactor`, quadratic action form
   `discreteQuadForm` (with `discreteQuadForm_nonneg`), and Euclidean transition kernel
   `discretizedEuclideanKernel`.
2. The multivariate quartic generating functional `generatingFunctional` (`Z[J]`), its
   factorization into one-dimensional generating integrals (`generatingFunctional_eq_prod`),
   evaluation and positivity at `J = 0` (`generatingFunctional_zero`,
   `generatingFunctional_zero_pos`), and monomial moment factorization
   (`monomial_expectation_eq_prod`).
3. Coordinate partial derivatives `partialCoord` and quadratic-action differential operators
   `opA`, `opB`, `opQ`, their action on polynomial-weighted exponential quartic integrals
   (`partialCoord_integral_exp_quartic`, `opQ_iter_generatingFunctional_zero`,
   `opA_iter_opB_iter_generatingFunctional_zero_eq_integral`), commutativity
   (`opA_opB_comm_integral_exp_quartic`), vanishing of odd `opB`-powers
   (`opA_iter_opB_iter_generatingFunctional_zero_odd`), and binomial/even-power expansions
   (`opQ_iter_generatingFunctional_zero_eq_binomial`,
   `opQ_iter_generatingFunctional_zero_eq_sum_even`).
4. The second (strong-coupling) series terms `secondSeriesTerm`, absolute convergence and exact
   convergence to `discretizedEuclideanKernel` (`summable_abs_secondSeriesTerm`,
   `hasSum_secondSeriesTerm`), and the alternating inverse-square-root coupling expansion with
   strictly positive `λ`-independent coefficients `secondSeriesCoeff`
   (`secondSeriesCoeff_pos`, `secondSeriesTerm_eq_alternating_inv_sqrt_pow`).
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory

/-! ### 1. Discretized Quadratic Action and Multivariate Generating Functional -/

/-- The discretized path-integral normalization prefactor `C = (m / (2 π ε ħ))^{N/2}`. -/
noncomputable def pathPrefactor (N : ℕ) (m ħ ε : ℝ) : ℝ :=
  (m / (2 * Real.pi * ε * ħ)) ^ ((N : ℝ) / 2)

/-- Unfolding lemma for `pathPrefactor`. -/
theorem pathPrefactor_def (N : ℕ) (m ħ ε : ℝ) :
    pathPrefactor N m ħ ε = (m / (2 * Real.pi * ε * ħ)) ^ ((N : ℝ) / 2) := by rfl

/-- The discretized quadratic action form on `N - 1` interior time slices with Dirichlet endpoints
`x_0 = x_N = 0`. -/
def discreteQuadForm (N : ℕ) (ω ε : ℝ) (x : Fin (N - 1) → ℝ) : ℝ :=
  (2 + ω ^ 2 * ε ^ 2) * (∑ i : Fin (N - 1), (x i) ^ 2) -
    2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩

/-- Unfolding lemma for `discreteQuadForm`. -/
theorem discreteQuadForm_def (N : ℕ) (ω ε : ℝ) (x : Fin (N - 1) → ℝ) :
    discreteQuadForm N ω ε x =
      (2 + ω ^ 2 * ε ^ 2) * (∑ i : Fin (N - 1), (x i) ^ 2) -
        2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ := by rfl

private lemma continuous_discreteQuadForm (N : ℕ) (ω ε : ℝ) :
    Continuous (discreteQuadForm N ω ε) := by
  have h : discreteQuadForm N ω ε = fun x ↦
      (2 + ω ^ 2 * ε ^ 2) * (∑ i : Fin (N - 1), (x i) ^ 2) -
        2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ :=
    funext (discreteQuadForm_def N ω ε)
  rw [h]
  fun_prop

private lemma sum_shift_eq_sub_zero {N : ℕ} (hN : 2 ≤ N) (f : Fin (N - 1) → ℝ) :
    (∑ i : Fin (N - 2), f ⟨i.val + 1, by omega⟩) + f ⟨0, by omega⟩ =
      ∑ i : Fin (N - 1), f i := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  rw [add_comm]
  exact (Fin.sum_univ_succ (n := k) (f := f)).symm

private lemma sum_cast_eq_sub_last {N : ℕ} (hN : 2 ≤ N) (f : Fin (N - 1) → ℝ) :
    (∑ i : Fin (N - 2), f ⟨i.val, by omega⟩) + f ⟨N - 2, by omega⟩ =
      ∑ i : Fin (N - 1), f i := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  exact (Fin.sum_univ_castSucc (n := k) (f := f)).symm

/-- Nonnegativity of the discretized quadratic action form `discreteQuadForm`. -/
theorem discreteQuadForm_nonneg (N : ℕ) (ω ε : ℝ) (x : Fin (N - 1) → ℝ) :
    0 ≤ discreteQuadForm N ω ε x := by
  by_cases hN : 2 ≤ N
  · have h1 := sum_shift_eq_sub_zero hN (fun i ↦ (x i) ^ 2)
    have h2 := sum_cast_eq_sub_last hN (fun i ↦ (x i) ^ 2)
    have hdiff : ∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ^ 2 =
        (∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩) ^ 2) +
          (∑ i : Fin (N - 2), (x ⟨i.val, by omega⟩) ^ 2) -
          2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ := by
      simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    have hrewrite : discreteQuadForm N ω ε x =
        (x ⟨0, by omega⟩) ^ 2 + (x ⟨N - 2, by omega⟩) ^ 2 +
          (∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ^ 2) +
          ω ^ 2 * ε ^ 2 * (∑ i : Fin (N - 1), (x i) ^ 2) := by
      rw [discreteQuadForm_def]
      linarith
    rw [hrewrite]
    have hs1 : 0 ≤ ∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ i : Fin (N - 1), (x i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  · rw [discreteQuadForm_def]
    have s1 : ∑ i : Fin (N - 1), (x i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := i.isLt
      omega
    have s2 : ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := i.isLt
      omega
    rw [s1, s2]
    norm_num

private lemma discreteQuadForm_le_mul_sum_sq (N : ℕ) (ω ε : ℝ) (x : Fin (N - 1) → ℝ) :
    discreteQuadForm N ω ε x ≤ (4 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2 := by
  by_cases hN : 2 ≤ N
  · have h1 := sum_shift_eq_sub_zero hN (fun i ↦ (x i) ^ 2)
    have h2 := sum_cast_eq_sub_last hN (fun i ↦ (x i) ^ 2)
    have hsum_add : 0 ≤ ∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩ + x ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩ + x ⟨i.val, by omega⟩) ^ 2 =
        (∑ i : Fin (N - 2), (x ⟨i.val + 1, by omega⟩) ^ 2) +
          (∑ i : Fin (N - 2), (x ⟨i.val, by omega⟩) ^ 2) +
          2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ := by
      simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [discreteQuadForm_def]
    nlinarith [sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨N - 2, by omega⟩)]
  · rw [discreteQuadForm_def]
    have s1 : ∑ i : Fin (N - 1), (x i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := i.isLt
      omega
    have s2 : ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := i.isLt
      omega
    rw [s1, s2]
    norm_num

private lemma discreteQuadForm_smul (N : ℕ) (ω ε s : ℝ) (x : Fin (N - 1) → ℝ) :
    discreteQuadForm N ω ε (s • x) = s ^ 2 * discreteQuadForm N ω ε x := by
  simp only [discreteQuadForm_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hcross : ∑ i : Fin (N - 2), s * x ⟨i.val + 1, by omega⟩ * (s * x ⟨i.val, by omega⟩) =
      s ^ 2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross]
  ring

/-- The discretized Euclidean path-integral transition kernel `K_E` with `N` steps and Dirichlet
endpoints `x_0 = x_N = 0`. -/
noncomputable def discretizedEuclideanKernel (N : ℕ) (m ω ħ ε lam : ℝ) : ℝ :=
  pathPrefactor N m ħ ε *
    ∫ x : Fin (N - 1) → ℝ,
      Real.exp (-(lam * ε / ħ) * (∑ i : Fin (N - 1), (x i) ^ 4) -
        (m / (2 * ε * ħ)) * discreteQuadForm N ω ε x)

/-- Unfolding lemma for `discretizedEuclideanKernel`. -/
theorem discretizedEuclideanKernel_def (N : ℕ) (m ω ħ ε lam : ℝ) :
    discretizedEuclideanKernel N m ω ħ ε lam =
      pathPrefactor N m ħ ε *
        ∫ x : Fin (N - 1) → ℝ,
          Real.exp (-(lam * ε / ħ) * (∑ i : Fin (N - 1), (x i) ^ 4) -
            (m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) := by rfl

/-- The multivariate quartic generating functional `Z[J]`. -/
noncomputable def generatingFunctional (N : ℕ) (α : ℝ) (J : Fin (N - 1) → ℝ) : ℝ :=
  ∫ x : Fin (N - 1) → ℝ,
    Real.exp (-α * (∑ i : Fin (N - 1), (x i) ^ 4) + ∑ i : Fin (N - 1), J i * x i)

/-- Unfolding lemma for `generatingFunctional`. -/
theorem generatingFunctional_def (N : ℕ) (α : ℝ) (J : Fin (N - 1) → ℝ) :
    generatingFunctional N α J =
      ∫ x : Fin (N - 1) → ℝ,
        Real.exp (-α * (∑ i : Fin (N - 1), (x i) ^ 4) + ∑ i : Fin (N - 1), J i * x i) := by rfl

/-- Factorization of the multivariate generating functional `Z[J]` into the product of
one-dimensional generating integrals `∏_i I[J_i]`. -/
theorem generatingFunctional_eq_prod (N : ℕ) (α : ℝ) (J : Fin (N - 1) → ℝ) :
    generatingFunctional N α J = ∏ i : Fin (N - 1), quarticGenIntegral α (J i) := by
  rw [generatingFunctional_def]
  have hfun : (fun x : Fin (N - 1) → ℝ ↦
      Real.exp (-α * (∑ i : Fin (N - 1), (x i) ^ 4) + ∑ i : Fin (N - 1), J i * x i)) =
      fun x : Fin (N - 1) → ℝ ↦ ∏ i : Fin (N - 1), Real.exp (-α * (x i) ^ 4 + J i * x i) := by
    ext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  rw [hfun, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin (N - 1) ↦ ℝ)
      (fun i t ↦ Real.exp (-α * t ^ 4 + J i * t))]
  simp_rw [quarticGenIntegral_def]

/-- Evaluation of `Z[0]` as `(2 Γ(5/4) α^{-1/4})^{N - 1}`. -/
theorem generatingFunctional_zero (N : ℕ) {α : ℝ} (hα : 0 < α) :
    generatingFunctional N α 0 = (2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ))) ^ (N - 1) := by
  rw [generatingFunctional_eq_prod]
  simp [quarticGenIntegral_zero hα]

/-- Strict positivity of `generatingFunctional N α 0` for `α > 0`. -/
theorem generatingFunctional_zero_pos (N : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < generatingFunctional N α 0 := by
  rw [generatingFunctional_zero N hα]
  have hg : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hr : 0 < α ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hα _
  positivity

/-! ### 2. Differential Operators `Â`, `B̂`, `Q̂` and Polynomial-Weighted Integrals -/

/-- Coordinate partial derivative with respect to the `i`-th source component `J_i`. -/
noncomputable def partialCoord {M : ℕ} (i : Fin M) (F : (Fin M → ℝ) → ℝ) : (Fin M → ℝ) → ℝ :=
  fun J ↦ deriv (fun t : ℝ ↦ F (Function.update J i t)) (J i)

/-- Pointwise evaluation of `partialCoord`. -/
@[simp]
theorem partialCoord_apply {M : ℕ} (i : Fin M) (F : (Fin M → ℝ) → ℝ) (J : Fin M → ℝ) :
    partialCoord i F J = deriv (fun t : ℝ ↦ F (Function.update J i t)) (J i) := by rfl

/-- The diagonal second-order differential operator `Â = (2 + ω² ε²) ∑_i (∂ / ∂J_i)²`. -/
noncomputable def opA (N : ℕ) (ω ε : ℝ) (F : (Fin (N - 1) → ℝ) → ℝ) : (Fin (N - 1) → ℝ) → ℝ :=
  fun J ↦ (2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), partialCoord i (partialCoord i F) J

/-- Pointwise evaluation of `opA`. -/
@[simp]
theorem opA_apply (N : ℕ) (ω ε : ℝ) (F : (Fin (N - 1) → ℝ) → ℝ) (J : Fin (N - 1) → ℝ) :
    opA N ω ε F J =
      (2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), partialCoord i (partialCoord i F) J := by rfl

/-- The nearest-neighbor cross-derivative operator `B̂ = -2 ∑_i ∂/∂J_{i+1} ∂/∂J_i`. -/
noncomputable def opB (N : ℕ) (F : (Fin (N - 1) → ℝ) → ℝ) : (Fin (N - 1) → ℝ) → ℝ :=
  fun J ↦ -2 * ∑ i : Fin (N - 2),
    partialCoord ⟨i.val + 1, by omega⟩ (partialCoord ⟨i.val, by omega⟩ F) J

/-- Pointwise evaluation of `opB`. -/
@[simp]
theorem opB_apply (N : ℕ) (F : (Fin (N - 1) → ℝ) → ℝ) (J : Fin (N - 1) → ℝ) :
    opB N F J = -2 * ∑ i : Fin (N - 2),
      partialCoord ⟨i.val + 1, by omega⟩ (partialCoord ⟨i.val, by omega⟩ F) J := by rfl

/-- The full quadratic-action differential operator `Q̂ = -(m / (2 ε ħ)) (Â + B̂)`. -/
noncomputable def opQ (N : ℕ) (m ω ħ ε : ℝ) (F : (Fin (N - 1) → ℝ) → ℝ) :
    (Fin (N - 1) → ℝ) → ℝ :=
  fun J ↦ -(m / (2 * ε * ħ)) * (opA N ω ε F J + opB N F J)

/-- Pointwise evaluation of `opQ`. -/
@[simp]
theorem opQ_apply (N : ℕ) (m ω ħ ε : ℝ) (F : (Fin (N - 1) → ℝ) → ℝ) (J : Fin (N - 1) → ℝ) :
    opQ N m ω ħ ε F J = -(m / (2 * ε * ħ)) * (opA N ω ε F J + opB N F J) := by rfl

private lemma polyBound_one {M : ℕ} :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin M → ℝ, |(1 : ℝ)| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d :=
  ⟨1, 0, fun _ ↦ by simp⟩

private lemma polyBound_coord {M : ℕ} (i : Fin M) :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin M → ℝ, |x i| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  refine ⟨1, 1, fun x ↦ ?_⟩
  simp only [one_mul, pow_one]
  have h1 : ∏ j ∈ ({i} : Finset (Fin M)), (1 + |x j|) ≤ ∏ j : Fin M, (1 + |x j|) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun j _ ↦ by positivity) (fun j _ _ ↦ by linarith [abs_nonneg (x j)])
  rw [Finset.prod_singleton] at h1
  linarith [abs_nonneg (x i)]

private lemma polyBound_mul {M : ℕ} {p q : (Fin M → ℝ) → ℝ}
    (hp : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d)
    (hq : ∃ (C : ℝ) (d : ℕ), ∀ x, |q x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d) :
    ∃ (C : ℝ) (d : ℕ), ∀ x, |p x * q x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  rcases hp with ⟨C₁, d₁, h₁⟩
  rcases hq with ⟨C₂, d₂, h₂⟩
  refine ⟨max C₁ 0 * max C₂ 0, d₁ + d₂, fun x ↦ ?_⟩
  have hp1 : |p x| ≤ max C₁ 0 * ∏ j : Fin M, (1 + |x j|) ^ d₁ :=
    (h₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun j _ ↦ by positivity))
  have hq1 : |q x| ≤ max C₂ 0 * ∏ j : Fin M, (1 + |x j|) ^ d₂ :=
    (h₂ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun j _ ↦ by positivity))
  rw [abs_mul]
  calc |p x| * |q x|
      ≤ (max C₁ 0 * ∏ j, (1 + |x j|) ^ d₁) * (max C₂ 0 * ∏ j, (1 + |x j|) ^ d₂) :=
        mul_le_mul hp1 hq1 (abs_nonneg _) (by positivity)
    _ = max C₁ 0 * max C₂ 0 * ∏ j, (1 + |x j|) ^ (d₁ + d₂) := by
        simp_rw [pow_add, Finset.prod_mul_distrib]; ring

private lemma polyBound_add {M : ℕ} {p q : (Fin M → ℝ) → ℝ}
    (hp : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d)
    (hq : ∃ (C : ℝ) (d : ℕ), ∀ x, |q x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d) :
    ∃ (C : ℝ) (d : ℕ), ∀ x, |p x + q x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  rcases hp with ⟨C₁, d₁, h₁⟩
  rcases hq with ⟨C₂, d₂, h₂⟩
  refine ⟨max C₁ 0 + max C₂ 0, max d₁ d₂, fun x ↦ ?_⟩
  have hle1 : ∏ j : Fin M, (1 + |x j|) ^ d₁ ≤ ∏ j : Fin M, (1 + |x j|) ^ max d₁ d₂ :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
      (fun j _ ↦ pow_le_pow_right₀ (by linarith [abs_nonneg (x j)]) (le_max_left d₁ d₂))
  have hle2 : ∏ j : Fin M, (1 + |x j|) ^ d₂ ≤ ∏ j : Fin M, (1 + |x j|) ^ max d₁ d₂ :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
      (fun j _ ↦ pow_le_pow_right₀ (by linarith [abs_nonneg (x j)]) (le_max_right d₁ d₂))
  have hp1 : |p x| ≤ max C₁ 0 * ∏ j : Fin M, (1 + |x j|) ^ max d₁ d₂ :=
    (h₁ x).trans <| (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)).trans
        (mul_le_mul_of_nonneg_left hle1 (le_max_right _ _))
  have hq1 : |q x| ≤ max C₂ 0 * ∏ j : Fin M, (1 + |x j|) ^ max d₁ d₂ :=
    (h₂ x).trans <| (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)).trans
        (mul_le_mul_of_nonneg_left hle2 (le_max_right _ _))
  calc |p x + q x| ≤ |p x| + |q x| := abs_add_le _ _
    _ ≤ (max C₁ 0 + max C₂ 0) * ∏ j : Fin M, (1 + |x j|) ^ max d₁ d₂ := by linarith

private lemma polyBound_const_mul {M : ℕ} (c : ℝ) {p : (Fin M → ℝ) → ℝ}
    (hp : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d) :
    ∃ (C : ℝ) (d : ℕ), ∀ x, |c * p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  rcases hp with ⟨C, d, h⟩
  refine ⟨|c| * max C 0, d, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.prod_nonneg fun j _ ↦ by positivity))) (abs_nonneg c)

private lemma polyBound_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin M → ℝ) → ℝ)
    (hf : ∀ a ∈ s, ∃ (C : ℝ) (d : ℕ), ∀ x, |f a x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d) :
    ∃ (C : ℝ) (d : ℕ), ∀ x, |∑ a ∈ s, f a x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ ↦ by simp⟩
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using polyBound_add h1 h2

private lemma polyBound_pow {M : ℕ} {p : (Fin M → ℝ) → ℝ}
    (hp : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d) (n : ℕ) :
    ∃ (C : ℝ) (d : ℕ), ∀ x, |(p x) ^ n| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  induction n with
  | zero => simpa using polyBound_one (M := M)
  | succ n ih =>
    simpa [pow_succ] using polyBound_mul ih hp

private lemma integrable_poly_mul_exp_quartic {M : ℕ} {α : ℝ} (hα : 0 < α)
    {p : (Fin M → ℝ) → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d)
    (J : Fin M → ℝ) :
    Integrable (fun x : Fin M → ℝ ↦
      p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, J j * x j)) := by
  rcases hp_bound with ⟨C, d, hbound⟩
  have hdom : Integrable (fun x : Fin M → ℝ ↦
      max C 0 * ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + 0 * (x j) ^ 2 + (|J j| + d) * |x j|)) :=
    (Integrable.fintype_prod (μ := fun _ : Fin M ↦ (volume : Measure ℝ)) fun j ↦
      integrable_exp_neg_quartic_add_quad_abs hα 0 (|J j| + d) (by positivity)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, J j * x j) =
      ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + J j * x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  rw [hexp]
  have hp1 : |p x| ≤ max C 0 * ∏ j : Fin M, (1 + |x j|) ^ d :=
    (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun j _ ↦ by positivity))
  calc |p x| * ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + J j * x j)
      ≤ (max C 0 * ∏ j : Fin M, (1 + |x j|) ^ d) *
          ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + J j * x j) :=
        mul_le_mul_of_nonneg_right hp1 (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
    _ = max C 0 * ∏ j : Fin M, ((1 + |x j|) ^ d * Real.exp (-α * (x j) ^ 4 + J j * x j)) := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
    _ ≤ max C 0 * ∏ j : Fin M,
          Real.exp (-α * (x j) ^ 4 + 0 * (x j) ^ 2 + (|J j| + d) * |x j|) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
          fun j _ ↦ ?_) (le_max_right _ _)
        have h1 : (1 + |x j|) ^ d ≤ Real.exp ((d : ℝ) * |x j|) := by
          calc (1 + |x j|) ^ d ≤ (Real.exp |x j|) ^ d :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |x j|]) d
            _ = Real.exp ((d : ℝ) * |x j|) := (Real.exp_nat_mul |x j| d).symm
        calc (1 + |x j|) ^ d * Real.exp (-α * (x j) ^ 4 + J j * x j)
            ≤ Real.exp ((d : ℝ) * |x j|) * Real.exp (-α * (x j) ^ 4 + J j * x j) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = Real.exp (-α * (x j) ^ 4 + J j * x j + (d : ℝ) * |x j|) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-α * (x j) ^ 4 + 0 * (x j) ^ 2 + (|J j| + d) * |x j|) := by
              apply Real.exp_le_exp.mpr
              linarith [le_abs_self (J j * x j), abs_mul (J j) (x j)]

/-- Differentiating an exponential quartic integral with respect to `J_i` multiplies the
integrand by `x_i`. -/
theorem partialCoord_integral_exp_quartic {M : ℕ} {α : ℝ} (hα : 0 < α)
    {p : (Fin M → ℝ) → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d)
    (i : Fin M) (J : Fin M → ℝ) :
    partialCoord i
      (fun K ↦ ∫ x : Fin M → ℝ,
        p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, K j * x j)) J =
    ∫ x : Fin M → ℝ,
      x i * p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, J j * x j) := by
  rw [partialCoord_apply]
  rcases polyBound_mul (polyBound_coord i) hp_bound with ⟨C, d, hbound⟩
  let bound : (Fin M → ℝ) → ℝ := fun x ↦
    max C 0 * ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + 0 * (x j) ^ 2 + (|J j| + 1 + d) * |x j|)
  have hbound_int : Integrable bound :=
    (Integrable.fintype_prod (μ := fun _ : Fin M ↦ (volume : Measure ℝ)) fun j ↦
      integrable_exp_neg_quartic_add_quad_abs hα 0 (|J j| + 1 + d) (by positivity)).const_mul _
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ ∫ x : Fin M → ℝ,
        p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) +
          ∑ j : Fin M, Function.update J i t j * x j))
      (∫ x : Fin M → ℝ,
        x i * p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) +
          ∑ j : Fin M, Function.update J i (J i) j * x j)) (J i) := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) +
        ∑ j : Fin M, Function.update J i t j * x j))
      (F' := fun t x ↦ x i * p x * Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) +
        ∑ j : Fin M, Function.update J i t j * x j))
      (bound := bound) (s := Metric.ball (J i) 1)
      (Metric.ball_mem_nhds (J i) zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (integrable_poly_mul_exp_quartic hα hp_cont hp_bound (Function.update J i (J i)))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x t ht ↦ ?_)
      hbound_int
      (Filter.Eventually.of_forall fun x t _ ↦ ?_)).2
    · rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_le : |t| ≤ |J i| + 1 := by linarith [abs_sub_abs_le_abs_sub t (J i)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) +
          ∑ j : Fin M, Function.update J i t j * x j) =
          ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
      rw [hexp]
      have hxp : |x i * p x| ≤ max C 0 * ∏ j : Fin M, (1 + |x j|) ^ d :=
        (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun j _ ↦ by positivity))
      calc |x i * p x| * ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j)
          ≤ (max C 0 * ∏ j : Fin M, (1 + |x j|) ^ d) *
              ∏ j : Fin M, Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j) :=
            mul_le_mul_of_nonneg_right hxp (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
        _ = max C 0 * ∏ j : Fin M, ((1 + |x j|) ^ d *
              Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j)) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
        _ ≤ bound x := by
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
              fun j _ ↦ ?_) (le_max_right _ _)
            have h1 : (1 + |x j|) ^ d ≤ Real.exp ((d : ℝ) * |x j|) := by
              calc (1 + |x j|) ^ d ≤ (Real.exp |x j|) ^ d :=
                    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |x j|]) d
                _ = Real.exp ((d : ℝ) * |x j|) := (Real.exp_nat_mul |x j| d).symm
            have hupd : |Function.update J i t j| ≤ |J j| + 1 := by
              by_cases hji : j = i
              · subst hji; simpa using ht_le
              · simp [Function.update_of_ne hji]
            calc (1 + |x j|) ^ d * Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j)
                ≤ Real.exp ((d : ℝ) * |x j|) *
                    Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
              _ = Real.exp (-α * (x j) ^ 4 + Function.update J i t j * x j +
                    (d : ℝ) * |x j|) := by
                  rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp (-α * (x j) ^ 4 + 0 * (x j) ^ 2 + (|J j| + 1 + d) * |x j|) := by
                  apply Real.exp_le_exp.mpr
                  have htx : Function.update J i t j * x j ≤ (|J j| + 1) * |x j| := by
                    calc Function.update J i t j * x j
                        ≤ |Function.update J i t j * x j| := le_abs_self _
                      _ = |Function.update J i t j| * |x j| := abs_mul _ _
                      _ ≤ (|J j| + 1) * |x j| :=
                        mul_le_mul_of_nonneg_right hupd (abs_nonneg _)
                  linarith
    · have hsum_upd : ∀ u : ℝ,
          ∑ j : Fin M, Function.update J i u j * x j =
            u * x i + ∑ j ∈ Finset.univ.erase i, J j * x j := fun u ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have harg : HasDerivAt (fun u : ℝ ↦
          -α * (∑ j : Fin M, (x j) ^ 4) +
            ∑ j : Fin M, Function.update J i u j * x j) (x i) t := by
        simp_rw [hsum_upd]
        have hlin : HasDerivAt (fun u : ℝ ↦ u * x i + ∑ j ∈ Finset.univ.erase i, J j * x j)
            (x i) t := by
          simpa using
            ((hasDerivAt_id t).mul_const (x i)).add_const (∑ j ∈ Finset.univ.erase i, J j * x j)
        exact hlin.const_add _
      have hexp := (harg.exp).const_mul (p x)
      convert hexp using 1
      ring
  simpa [Function.update_eq_self] using hderiv.deriv

private lemma opA_integral_exp_quartic (N : ℕ) {ω ε α : ℝ} (hα : 0 < α)
    {p : (Fin (N - 1) → ℝ) → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d)
    (J : Fin (N - 1) → ℝ) :
    opA N ω ε (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
      p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) J =
    ∫ x : Fin (N - 1) → ℝ,
      ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) * p x *
        Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
  rw [opA_apply]
  have hterm : ∀ i : Fin (N - 1),
      partialCoord i (partialCoord i (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) +
          ∑ j : Fin (N - 1), K j * x j))) J =
      ∫ x : Fin (N - 1) → ℝ,
        (x i) ^ 2 * p x *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
    intro i
    have h1 : partialCoord i (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) =
        fun K ↦ ∫ x : Fin (N - 1) → ℝ,
          (x i * p x) * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) +
            ∑ j : Fin (N - 1), K j * x j) :=
      funext fun K ↦ partialCoord_integral_exp_quartic hα hp_cont hp_bound i K
    rw [h1, partialCoord_integral_exp_quartic hα (by fun_prop)
      (polyBound_mul (polyBound_coord i) hp_bound) i J]
    congr 1; ext x; ring
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_poly_mul_exp_quartic hα (by fun_prop)
    (polyBound_mul (polyBound_pow (polyBound_coord i) 2) hp_bound) J), ← integral_const_mul]
  congr 1; ext x
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma opB_integral_exp_quartic (N : ℕ) {α : ℝ} (hα : 0 < α)
    {p : (Fin (N - 1) → ℝ) → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d)
    (J : Fin (N - 1) → ℝ) :
    opB N (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
      p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) J =
    ∫ x : Fin (N - 1) → ℝ,
      (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) * p x *
        Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
  rw [opB_apply]
  have hterm : ∀ i : Fin (N - 2),
      partialCoord ⟨i.val + 1, by omega⟩
        (partialCoord ⟨i.val, by omega⟩ (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
          p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) +
            ∑ j : Fin (N - 1), K j * x j))) J =
      ∫ x : Fin (N - 1) → ℝ,
        (x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) * p x *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
    intro i
    have h1 : partialCoord ⟨i.val, by omega⟩ (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) =
        fun K ↦ ∫ x : Fin (N - 1) → ℝ,
          (x ⟨i.val, by omega⟩ * p x) * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) +
            ∑ j : Fin (N - 1), K j * x j) :=
      funext fun K ↦ partialCoord_integral_exp_quartic hα hp_cont hp_bound ⟨i.val, by omega⟩ K
    rw [h1, partialCoord_integral_exp_quartic hα (by fun_prop)
      (polyBound_mul (polyBound_coord ⟨i.val, by omega⟩) hp_bound) ⟨i.val + 1, by omega⟩ J]
    congr 1; ext x; ring
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun (i : Fin (N - 2)) _ ↦ integrable_poly_mul_exp_quartic hα
    (by fun_prop)
    (polyBound_mul (polyBound_mul (polyBound_coord ⟨i.val + 1, by omega⟩)
      (polyBound_coord ⟨i.val, by omega⟩)) hp_bound) J), ← integral_const_mul]
  congr 1; ext x
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma polyBound_sum_sq (N : ℕ) :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin (N - 1) → ℝ,
      |∑ i : Fin (N - 1), (x i) ^ 2| ≤ C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d :=
  polyBound_sum Finset.univ (fun i x ↦ (x i) ^ 2) fun i _ ↦ polyBound_pow (polyBound_coord i) 2

private lemma polyBound_sum_cross (N : ℕ) :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin (N - 1) → ℝ,
      |∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩| ≤
        C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d :=
  polyBound_sum Finset.univ (fun (i : Fin (N - 2)) x ↦
      x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩)
    fun (i : Fin (N - 2)) _ ↦ polyBound_mul (polyBound_coord ⟨i.val + 1, by omega⟩)
      (polyBound_coord ⟨i.val, by omega⟩)

private lemma polyBound_discreteQuadForm (N : ℕ) (ω ε : ℝ) :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin (N - 1) → ℝ,
      |discreteQuadForm N ω ε x| ≤ C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d := by
  have h := polyBound_add (polyBound_const_mul (2 + ω ^ 2 * ε ^ 2) (polyBound_sum_sq N))
    (polyBound_const_mul (-2) (polyBound_sum_cross N))
  rcases h with ⟨C, d, hc⟩
  exact ⟨C, d, fun x ↦ by simpa [discreteQuadForm_def, sub_eq_add_neg, neg_mul] using hc x⟩

private lemma opQ_iter_generatingFunctional (N : ℕ) {m ω ħ ε α : ℝ} (hα : 0 < α) (n : ℕ) :
    (opQ N m ω ħ ε)^[n] (generatingFunctional N α) =
      fun J ↦ ∫ x : Fin (N - 1) → ℝ,
        (-(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) ^ n *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
  induction n with
  | zero =>
    ext J
    simp [generatingFunctional_def]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext J
    rw [opQ_apply]
    have hq_cont : Continuous (discreteQuadForm N ω ε) := continuous_discreteQuadForm N ω ε
    have hcont : Continuous (fun x : Fin (N - 1) → ℝ ↦
        (-(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) ^ n) := by fun_prop
    have hpb : ∃ (C : ℝ) (d : ℕ), ∀ x : Fin (N - 1) → ℝ,
        |(-(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) ^ n| ≤
          C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d :=
      polyBound_pow (polyBound_const_mul _ (polyBound_discreteQuadForm N ω ε)) n
    rw [opA_integral_exp_quartic N hα hcont hpb J, opB_integral_exp_quartic N hα hcont hpb J]
    have hintA : Integrable (fun x : Fin (N - 1) → ℝ ↦
        ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) *
          (-(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) ^ n *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j)) :=
      integrable_poly_mul_exp_quartic hα (by fun_prop)
        (polyBound_mul (polyBound_const_mul _ (polyBound_sum_sq N)) hpb) J
    have hintB : Integrable (fun x : Fin (N - 1) → ℝ ↦
        (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) *
          (-(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x) ^ n *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j)) :=
      integrable_poly_mul_exp_quartic hα (by fun_prop)
        (polyBound_mul (polyBound_const_mul _ (polyBound_sum_cross N)) hpb) J
    rw [← integral_add hintA hintB, ← integral_const_mul]
    congr 1; ext x
    rw [discreteQuadForm_def, pow_succ]
    ring

/-- Action of the `n`-th iterate of `opQ` on `generatingFunctional` evaluated at `J = 0`. -/
theorem opQ_iter_generatingFunctional_zero (N : ℕ) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) (n : ℕ) :
    (opQ N m ω ħ ε)^[n] (generatingFunctional N (lam * ε / ħ)) 0 =
      (-1 : ℝ) ^ n * (m / (2 * ε * ħ)) ^ n *
        ∫ x : Fin (N - 1) → ℝ,
          (discreteQuadForm N ω ε x) ^ n *
            Real.exp (-(lam * ε / ħ) * ∑ i : Fin (N - 1), (x i) ^ 4) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [congrFun (opQ_iter_generatingFunctional N hα n) 0]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← integral_const_mul]
  congr 1; ext x
  rw [show -(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x =
      (-1 : ℝ) * (m / (2 * ε * ħ)) * discreteQuadForm N ω ε x by ring, mul_pow, mul_pow]
  ring

/-- Factorization of a monomial quartic expectation into one-dimensional moments, vanishing
whenever any exponent is odd. -/
theorem monomial_expectation_eq_prod {M : ℕ} {α : ℝ} (hα : 0 < α) (e : Fin M → ℕ) :
    ∫ x : Fin M → ℝ, (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4) =
      ∏ i : Fin M, (if Even (e i) then quarticMoment α (e i / 2) else 0) := by
  have hfun : (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) =
      fun x : Fin M → ℝ ↦ ∏ i : Fin M, ((x i) ^ (e i) * Real.exp (-α * (x i) ^ 4)) := by
    ext x
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [hfun, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin M ↦ ℝ)
      (fun i t ↦ t ^ (e i) * Real.exp (-α * t ^ 4))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with he
  · rcases he with ⟨k, hk⟩
    have hdiv : e i / 2 = k := by omega
    rw [hdiv, show e i = 2 * k by omega, integral_pow_even_mul_exp_neg_quartic hα k,
      quarticMoment_def]
  · rw [Nat.not_even_iff_odd] at he
    rcases he with ⟨k, hk⟩
    rw [hk, integral_pow_odd_mul_exp_neg_quartic α k]

private lemma opB_iter_generatingFunctional (N : ℕ) {α : ℝ} (hα : 0 < α) (q : ℕ) :
    (opB N)^[q] (generatingFunctional N α) =
      fun J ↦ ∫ x : Fin (N - 1) → ℝ,
        (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ q *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
  induction q with
  | zero =>
    ext J; simp [generatingFunctional_def]
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih]
    ext J
    rw [opB_integral_exp_quartic N hα (by fun_prop)
      (polyBound_pow (polyBound_const_mul (-2) (polyBound_sum_cross N)) q) J]
    congr 1; ext x; rw [pow_succ]; ring

private lemma opA_iter_opB_iter_generatingFunctional (N : ℕ) {ω ε α : ℝ} (hα : 0 < α) (p q : ℕ) :
    (opA N ω ε)^[p] ((opB N)^[q] (generatingFunctional N α)) =
      fun J ↦ ∫ x : Fin (N - 1) → ℝ,
        ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) ^ p *
          (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ q *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), J j * x j) := by
  induction p with
  | zero =>
    simpa using opB_iter_generatingFunctional N hα q
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    ext J
    rw [opA_integral_exp_quartic N hα (by fun_prop)
      (polyBound_mul (polyBound_pow (polyBound_const_mul _ (polyBound_sum_sq N)) p)
        (polyBound_pow (polyBound_const_mul (-2) (polyBound_sum_cross N)) q)) J]
    congr 1; ext x; rw [pow_succ]; ring

/-- Integral representation of `Â^p B̂^q Z[J]` evaluated at `J = 0`. -/
theorem opA_iter_opB_iter_generatingFunctional_zero_eq_integral (N : ℕ) {ω ε α : ℝ} (hα : 0 < α)
    (p q : ℕ) :
    ((opA N ω ε)^[p] ((opB N)^[q] (generatingFunctional N α))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ p * (-2 : ℝ) ^ q *
        ∫ x : Fin (N - 1) → ℝ,
          (∑ i : Fin (N - 1), (x i) ^ 2) ^ p *
            (∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ q *
            Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) := by
  rw [congrFun (opA_iter_opB_iter_generatingFunctional N hα p q) 0]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← integral_const_mul]
  congr 1; ext x
  rw [mul_pow, mul_pow]
  ring

/-- The differential operators `opA` and `opB` commute on polynomial-weighted exponential quartic
integrals. -/
theorem opA_opB_comm_integral_exp_quartic (N : ℕ) {ω ε α : ℝ} (hα : 0 < α)
    {p : (Fin (N - 1) → ℝ) → ℝ} (hp_cont : Continuous p)
    (hp_bound : ∃ (C : ℝ) (d : ℕ), ∀ x, |p x| ≤ C * ∏ j : Fin (N - 1), (1 + |x j|) ^ d) :
    opA N ω ε (opB N (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j))) =
      opB N (opA N ω ε (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j))) := by
  have hB : opB N (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
      p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) =
      fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        ((-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) * p x) *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j) :=
    funext fun K ↦ opB_integral_exp_quartic N hα hp_cont hp_bound K
  have hA : opA N ω ε (fun K ↦ ∫ x : Fin (N - 1) → ℝ,
      p x * Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j)) =
      fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        (((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) * p x) *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j) :=
    funext fun K ↦ opA_integral_exp_quartic N hα hp_cont hp_bound K
  rw [hB, hA]
  ext K
  rw [opA_integral_exp_quartic N hα (by fun_prop)
      (polyBound_mul (polyBound_const_mul (-2) (polyBound_sum_cross N)) hp_bound) K,
    opB_integral_exp_quartic N hα (by fun_prop)
      (polyBound_mul (polyBound_const_mul _ (polyBound_sum_sq N)) hp_bound) K]
  congr 1; ext x; ring

/-- Odd powers of `opB` vanish when acting on `generatingFunctional` at `J = 0`, by alternating
sign-flip symmetry `x_i ↦ (-1)^i x_i`. -/
theorem opA_iter_opB_iter_generatingFunctional_zero_odd (N : ℕ) {ω ε α : ℝ} (hα : 0 < α)
    (p m : ℕ) :
    ((opA N ω ε)^[p] ((opB N)^[2 * m + 1] (generatingFunctional N α))) 0 = 0 := by
  rw [opA_iter_opB_iter_generatingFunctional_zero_eq_integral N hα p (2 * m + 1)]
  set f : (Fin (N - 1) → ℝ) → ℝ := fun x ↦
    (∑ i : Fin (N - 1), (x i) ^ 2) ^ p *
      (∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ (2 * m + 1) *
      Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4)
  let σ : (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) := fun x i ↦ (-1 : ℝ) ^ i.val * x i
  have hcoord : ∀ i : Fin (N - 1), MeasurePreserving (fun t : ℝ ↦ (-1 : ℝ) ^ i.val * t) := by
    intro i
    rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (fun t : ℝ ↦ (-1 : ℝ) ^ i.val * t) = id := by
        ext t; simp [hk, Even.neg_one_pow ⟨k, rfl⟩]
      rw [this]; exact MeasurePreserving.id volume
    · have : (fun t : ℝ ↦ (-1 : ℝ) ^ i.val * t) = Neg.neg := by
        ext t; simp [hk, Odd.neg_one_pow ⟨k, rfl⟩]
      rw [this]; exact ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hmp : MeasurePreserving σ := volume_preserving_pi hcoord
  have hσ_inv : Function.Involutive σ := fun x ↦ by
    ext i
    simp only [σ, ← mul_assoc, ← sq, ← pow_mul, show i.val * 2 = 2 * i.val by ring,
      Even.neg_one_pow (even_two_mul i.val), one_mul]
  let e : (Fin (N - 1) → ℝ) ≃ᵐ (Fin (N - 1) → ℝ) :=
    { toFun := σ
      invFun := σ
      left_inv := hσ_inv
      right_inv := hσ_inv
      measurable_toFun := hmp.measurable
      measurable_invFun := hmp.measurable }
  have hcomp : ∫ x, f (σ x) = ∫ x, f x := hmp.integral_comp' (f := e) f
  have hodd : ∀ x, f (σ x) = -f x := fun x ↦ by
    simp only [f, σ]
    have hsq : ∀ i : Fin (N - 1), ((-1 : ℝ) ^ i.val * x i) ^ 2 = (x i) ^ 2 := fun i ↦ by
      rw [mul_pow, ← pow_mul, show i.val * 2 = 2 * i.val by ring,
        Even.neg_one_pow (even_two_mul i.val), one_mul]
    have h4 : ∀ i : Fin (N - 1), ((-1 : ℝ) ^ i.val * x i) ^ 4 = (x i) ^ 4 := fun i ↦ by
      rw [mul_pow, ← pow_mul, show i.val * 4 = 2 * (2 * i.val) by ring,
        Even.neg_one_pow (even_two_mul (2 * i.val)), one_mul]
    have hcross : ∀ i : Fin (N - 2),
        ((-1 : ℝ) ^ (i.val + 1) * x ⟨i.val + 1, by omega⟩) *
          ((-1 : ℝ) ^ i.val * x ⟨i.val, by omega⟩) =
          -(x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) := fun i ↦ by
      calc ((-1 : ℝ) ^ (i.val + 1) * x ⟨i.val + 1, by omega⟩) *
              ((-1 : ℝ) ^ i.val * x ⟨i.val, by omega⟩)
          = (-1 : ℝ) ^ (2 * i.val + 1) *
              (x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) := by
            rw [show 2 * i.val + 1 = (i.val + 1) + i.val by omega, pow_add]; ring
        _ = -(x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) := by
            rw [Odd.neg_one_pow (odd_two_mul_add_one i.val)]; ring
    simp_rw [hsq, h4, hcross, Finset.sum_neg_distrib, Odd.neg_pow (odd_two_mul_add_one m)]
    ring
  simp_rw [hodd, integral_neg] at hcomp
  have hint0 : ∫ x, f x = 0 := by linarith
  rw [hint0, mul_zero]

/-- Binomial expansion of `Q̂^n Z[J]|_{J=0}` in terms of `Â^{n-k} B̂^k Z[J]|_{J=0}`. -/
theorem opQ_iter_generatingFunctional_zero_eq_binomial (N : ℕ) {m ω ħ ε α : ℝ} (hα : 0 < α)
    (n : ℕ) :
    (opQ N m ω ħ ε)^[n] (generatingFunctional N α) 0 =
      (-1 : ℝ) ^ n * (m / (2 * ε * ħ)) ^ n *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          ((opA N ω ε)^[n - k] ((opB N)^[k] (generatingFunctional N α))) 0 := by
  rw [congrFun (opQ_iter_generatingFunctional N hα n) 0]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((opA N ω ε)^[n - k] ((opB N)^[k] (generatingFunctional N α))) 0 =
        ∫ x : Fin (N - 1) → ℝ,
          (n.choose k : ℝ) *
            ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) ^ (n - k) *
            (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ k *
            Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) := fun k _ ↦ by
    rw [congrFun (opA_iter_opB_iter_generatingFunctional N hα (n - k) k) 0]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← integral_const_mul]
    congr 1; ext x; ring
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
  · rw [← integral_const_mul]
    congr 1; ext x
    have hbin : (discreteQuadForm N ω ε x) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) ^ (n - k) *
          (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ k := by
      have hq : discreteQuadForm N ω ε x =
          (-2 * ∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) +
            ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) := by
        rw [discreteQuadForm_def]; ring
      rw [hq, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [show -(m / (2 * ε * ħ)) * discreteQuadForm N ω ε x =
        (-1 : ℝ) * (m / (2 * ε * ħ)) * discreteQuadForm N ω ε x by ring,
      mul_pow, mul_pow, hbin, mul_assoc ((-1 : ℝ) ^ n * (m / (2 * ε * ħ)) ^ n),
      Finset.sum_mul]
  · intro k _
    simpa [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
      integrable_poly_mul_exp_quartic hα (by fun_prop)
        (polyBound_mul (polyBound_const_mul (n.choose k : ℝ)
          (polyBound_pow (polyBound_const_mul _ (polyBound_sum_sq N)) (n - k)))
          (polyBound_pow (polyBound_const_mul (-2) (polyBound_sum_cross N)) k)) 0

/-- Even-power reduction of `Q̂^n Z[J]|_{J=0}` retaining only even powers `B̂^{2j}`. -/
theorem opQ_iter_generatingFunctional_zero_eq_sum_even (N : ℕ) {m ω ħ ε α : ℝ} (hα : 0 < α)
    (n : ℕ) :
    (opQ N m ω ħ ε)^[n] (generatingFunctional N α) 0 =
      (-1 : ℝ) ^ n * (m / (2 * ε * ħ)) ^ n *
        ∑ j ∈ Finset.range (n / 2 + 1), (n.choose (2 * j) : ℝ) *
          ((opA N ω ε)^[n - 2 * j] ((opB N)^[2 * j] (generatingFunctional N α))) 0 := by
  rw [opQ_iter_generatingFunctional_zero_eq_binomial N hα n]
  congr 1
  set g : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) *
    ((opA N ω ε)^[n - k] ((opB N)^[k] (generatingFunctional N α))) 0
  have hodd : ∀ m : ℕ, g (2 * m + 1) = 0 := fun m ↦ by
    dsimp only [g]
    rw [opA_iter_opB_iter_generatingFunctional_zero_odd N hα (n - (2 * m + 1)) m, mul_zero]
  have hfilt : ∑ k ∈ Finset.range (n + 1), g k =
      ∑ k ∈ (Finset.range (n + 1)).filter Even, g k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · rw [Nat.not_even_iff_odd] at hk
      rcases hk with ⟨m, rfl⟩
      exact hodd m
  rw [hfilt]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, even_two_mul j⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk.2 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### 3. Convergence and Strong-Coupling Structure of the Second Series -/

/-- The `n`-th term of the second (strong-coupling) series for the discretized Euclidean path
integral: `C (n!)⁻¹ Q̂^n Z[J]|_{J=0}`. -/
noncomputable def secondSeriesTerm (N : ℕ) (m ω ħ ε lam : ℝ) (n : ℕ) : ℝ :=
  pathPrefactor N m ħ ε *
    ((n.factorial : ℝ)⁻¹ * (opQ N m ω ħ ε)^[n] (generatingFunctional N (lam * ε / ħ)) 0)

/-- Unfolding lemma for `secondSeriesTerm`. -/
theorem secondSeriesTerm_def (N : ℕ) (m ω ħ ε lam : ℝ) (n : ℕ) :
    secondSeriesTerm N m ω ħ ε lam n =
      pathPrefactor N m ħ ε *
        ((n.factorial : ℝ)⁻¹ * (opQ N m ω ħ ε)^[n] (generatingFunctional N (lam * ε / ħ)) 0) := by
  rfl

private lemma integrable_exp_quad_sub_quartic (N : ℕ) {ω ε α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    Integrable (fun x : Fin (N - 1) → ℝ ↦
      Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4)) := by
  have hdom : Integrable (fun x : Fin (N - 1) → ℝ ↦
      ∏ i : Fin (N - 1),
        Real.exp (-α * (x i) ^ 4 + (β * (4 + ω ^ 2 * ε ^ 2)) * (x i) ^ 2 + 0 * |x i|)) :=
    Integrable.fintype_prod (μ := fun _ : Fin (N - 1) ↦ (volume : Measure ℝ)) fun _ ↦
      integrable_exp_neg_quartic_add_quad_abs hα (β * (4 + ω ^ 2 * ε ^ 2)) 0 le_rfl
  have hq_cont : Continuous (discreteQuadForm N ω ε) := continuous_discreteQuadForm N ω ε
  have hcont : Continuous (fun x : Fin (N - 1) → ℝ ↦
      Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4)) := by fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hq := discreteQuadForm_le_mul_sum_sq N ω ε x
  have hsum : ∑ i : Fin (N - 1),
      (-α * (x i) ^ 4 + (β * (4 + ω ^ 2 * ε ^ 2)) * (x i) ^ 2 + 0 * |x i|) =
      β * ((4 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x i) ^ 2) -
        α * ∑ i : Fin (N - 1), (x i) ^ 4 := by
    simp only [zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  nlinarith

/-- Absolute convergence of the second series for any positive coupling `λ > 0`. -/
theorem summable_abs_secondSeriesTerm (N : ℕ) {m ω ħ ε lam : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    Summable (fun n : ℕ ↦ |secondSeriesTerm N m ω ħ ε lam n|) := by
  set α : ℝ := lam * ε / ħ
  set β : ℝ := m / (2 * ε * ħ)
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hC : 0 < pathPrefactor N m ħ ε := by
    rw [pathPrefactor_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hq_cont : Continuous (discreteQuadForm N ω ε) := continuous_discreteQuadForm N ω ε
  let bound : ℕ → (Fin (N - 1) → ℝ) → ℝ := fun n x ↦
    (β * discreteQuadForm N ω ε x) ^ n / (n.factorial : ℝ) *
      Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4)
  have hbound_nonneg : ∀ n x, 0 ≤ bound n x := fun n x ↦ by
    have hq := discreteQuadForm_nonneg N ω ε x
    positivity
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ x : Fin (N - 1) → ℝ, bound n x)
      (∫ x : Fin (N - 1) → ℝ,
        Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4)) := by
    refine hasSum_integral_of_dominated_convergence (bound := bound)
      (fun n ↦ Continuous.aestronglyMeasurable (by dsimp only [bound]; fun_prop))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hbound_nonneg n x)])
      (Filter.Eventually.of_forall fun x ↦
        ((NormedSpace.expSeries_div_hasSum_exp (β * discreteQuadForm N ω ε x)).mul_right
          (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))).summable)
      ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · have htsum : (fun x : Fin (N - 1) → ℝ ↦ ∑' n : ℕ, bound n x) =
          fun x : Fin (N - 1) → ℝ ↦
            Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4) := by
        ext x
        rw [((NormedSpace.expSeries_div_hasSum_exp (β * discreteQuadForm N ω ε x)).mul_right
          (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))).tsum_eq,
          ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
        ring_nf
      rw [htsum]
      exact integrable_exp_quad_sub_quartic N hα hβ.le
    · have hs := (NormedSpace.expSeries_div_hasSum_exp (β * discreteQuadForm N ω ε x)).mul_right
        (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hs
      simpa [bound, sub_eq_add_neg] using hs
  have hsum_abs : HasSum (fun n : ℕ ↦ |secondSeriesTerm N m ω ħ ε lam n|)
      (pathPrefactor N m ħ ε * ∫ x : Fin (N - 1) → ℝ,
        Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4)) := by
    refine (hsum_int.mul_left (pathPrefactor N m ħ ε)).congr_fun fun n ↦ ?_
    rw [secondSeriesTerm_def, opQ_iter_generatingFunctional_zero N hħ hε hlam n]
    have hint_nonneg : 0 ≤ ∫ x : Fin (N - 1) → ℝ,
        (discreteQuadForm N ω ε x) ^ n * Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) :=
      integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (discreteQuadForm_nonneg N ω ε x) n)
        (Real.exp_nonneg _)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hC,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n.factorial)),
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hβ n),
      abs_of_nonneg hint_nonneg]
    congr 1
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext x
    simp only [bound, mul_pow]
    ring
  exact hsum_abs.summable

/-- The second series converges to the exact discretized Euclidean path-integral kernel `K_E`. -/
theorem hasSum_secondSeriesTerm (N : ℕ) {m ω ħ ε lam : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    HasSum (secondSeriesTerm N m ω ħ ε lam) (discretizedEuclideanKernel N m ω ħ ε lam) := by
  set α : ℝ := lam * ε / ħ
  set β : ℝ := m / (2 * ε * ħ)
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hq_cont : Continuous (discreteQuadForm N ω ε) := continuous_discreteQuadForm N ω ε
  let bound : ℕ → (Fin (N - 1) → ℝ) → ℝ := fun n x ↦
    (β * discreteQuadForm N ω ε x) ^ n / (n.factorial : ℝ) *
      Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4)
  let F : ℕ → (Fin (N - 1) → ℝ) → ℝ := fun n x ↦
    (-(β * discreteQuadForm N ω ε x)) ^ n / (n.factorial : ℝ) *
      Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4)
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ x : Fin (N - 1) → ℝ, F n x)
      (∫ x : Fin (N - 1) → ℝ,
        Real.exp (-α * (∑ i : Fin (N - 1), (x i) ^ 4) - β * discreteQuadForm N ω ε x)) := by
    refine hasSum_integral_of_dominated_convergence (bound := bound)
      (fun n ↦ Continuous.aestronglyMeasurable (by dsimp only [F]; fun_prop))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦
        ((NormedSpace.expSeries_div_hasSum_exp (β * discreteQuadForm N ω ε x)).mul_right
          (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))).summable)
      ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hq := discreteQuadForm_nonneg N ω ε x
      simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_nonneg (mul_nonneg hβ.le hq),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
        abs_of_pos (Real.exp_pos _), le_refl]
    · have htsum : (fun x : Fin (N - 1) → ℝ ↦ ∑' n : ℕ, bound n x) =
          fun x : Fin (N - 1) → ℝ ↦
            Real.exp (β * discreteQuadForm N ω ε x - α * ∑ i : Fin (N - 1), (x i) ^ 4) := by
        ext x
        rw [((NormedSpace.expSeries_div_hasSum_exp (β * discreteQuadForm N ω ε x)).mul_right
          (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))).tsum_eq,
          ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
        ring_nf
      rw [htsum]
      exact integrable_exp_quad_sub_quartic N hα hβ.le
    · have hs := (NormedSpace.expSeries_div_hasSum_exp
        (-(β * discreteQuadForm N ω ε x))).mul_right
        (Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hs
      simpa [F, sub_eq_add_neg, add_comm] using hs
  rw [discretizedEuclideanKernel_def]
  refine (hsum_int.mul_left (pathPrefactor N m ħ ε)).congr_fun fun n ↦ ?_
  rw [secondSeriesTerm_def, opQ_iter_generatingFunctional_zero N hħ hε hlam n]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; ext x
  simp only [F, show -(β * discreteQuadForm N ω ε x) =
      (-1 : ℝ) * β * discreteQuadForm N ω ε x by ring, mul_pow, α, β]
  ring

/-- The positive `λ`-independent coefficient `b_n` in the strong-coupling expansion
`K_E = C Z[0] ∑_{n=0}^∞ (-1)^n b_n / λ^{n/2}`. -/
noncomputable def secondSeriesCoeff (N : ℕ) (m ω ħ ε : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹ * (m / (2 * ε * ħ)) ^ n *
    ∫ y : Fin (N - 1) → ℝ,
      (discreteQuadForm N ω ε y) ^ n * Real.exp (-(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4)) /
    generatingFunctional N (ε / ħ) 0

/-- Unfolding lemma for `secondSeriesCoeff`. -/
theorem secondSeriesCoeff_def (N : ℕ) (m ω ħ ε : ℝ) (n : ℕ) :
    secondSeriesCoeff N m ω ħ ε n =
      ((n.factorial : ℝ)⁻¹ * (m / (2 * ε * ħ)) ^ n *
        ∫ y : Fin (N - 1) → ℝ,
          (discreteQuadForm N ω ε y) ^ n * Real.exp (-(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4)) /
        generatingFunctional N (ε / ħ) 0 := by rfl

/-- Strict positivity of `secondSeriesCoeff` for `N ≥ 2` and positive physical parameters. -/
theorem secondSeriesCoeff_pos (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hε : 0 < ε) (n : ℕ) :
    0 < secondSeriesCoeff N m ω ħ ε n := by
  rw [secondSeriesCoeff_def]
  have hα : 0 < ε / ħ := by positivity
  have hZ : 0 < generatingFunctional N (ε / ħ) 0 := generatingFunctional_zero_pos N hα
  have hfac : 0 < (n.factorial : ℝ)⁻¹ := by positivity
  have hpow : 0 < (m / (2 * ε * ħ)) ^ n := by positivity
  have hq_cont : Continuous (discreteQuadForm N ω ε) := continuous_discreteQuadForm N ω ε
  set f : (Fin (N - 1) → ℝ) → ℝ := fun y ↦
    (discreteQuadForm N ω ε y) ^ n * Real.exp (-(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_nonneg : 0 ≤ f := fun y ↦
    mul_nonneg (pow_nonneg (discreteQuadForm_nonneg N ω ε y) n) (Real.exp_nonneg _)
  have hf_int : Integrable f := by
    simpa [f, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
      integrable_poly_mul_exp_quartic hα (by fun_prop)
        (polyBound_pow (polyBound_discreteQuadForm N ω ε) n) 0
  have hones : 0 < f (fun _ ↦ 1) := by
    have hq_one : discreteQuadForm N ω ε (fun _ ↦ 1) =
        2 + ((N - 1 : ℕ) : ℝ) * (ω ^ 2 * ε ^ 2) := by
      rw [discreteQuadForm_def]
      simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcast : ((N - 2 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - 1 := by
        have h : N - 2 + 1 = N - 1 := by omega
        have h' : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      rw [hcast]
      ring
    have hq_pos : 0 < discreteQuadForm N ω ε (fun _ ↦ 1) := by
      rw [hq_one]; positivity
    exact mul_pos (pow_pos hq_pos n) (Real.exp_pos _)
  have hopen : IsOpen (Function.support f) :=
    isOpen_ne_fun hf_cont continuous_const
  have hne : (Function.support f).Nonempty := ⟨fun _ ↦ 1, hones.ne'⟩
  have hint_pos : 0 < ∫ y, f y :=
    (integral_pos_iff_support_of_nonneg hf_nonneg hf_int).mpr (hopen.measure_pos volume hne)
  positivity

/-- The second series is an alternating expansion in inverse powers of `λ^{1/2}` with strictly
positive `λ`-independent coefficients `secondSeriesCoeff`. -/
theorem secondSeriesTerm_eq_alternating_inv_sqrt_pow (N : ℕ) (hN : 2 ≤ N)
    {m ω ħ ε lam : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) (n : ℕ) :
    0 < secondSeriesCoeff N m ω ħ ε n ∧
      secondSeriesTerm N m ω ħ ε lam n =
        pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
          ((-1 : ℝ) ^ n * secondSeriesCoeff N m ω ħ ε n / lam ^ ((n : ℝ) / 2)) := by
  refine ⟨secondSeriesCoeff_pos N hN hm hħ hε n, ?_⟩
  rw [secondSeriesTerm_def, opQ_iter_generatingFunctional_zero N hħ hε hlam n,
    secondSeriesCoeff_def]
  set s : ℝ := lam ^ (-(1 / 4 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hlam _
  have hs4 : s ^ 4 = lam⁻¹ := by
    rw [show (s ^ 4 : ℝ) = s ^ ((4 : ℕ) : ℝ) from (Real.rpow_natCast s 4).symm,
      ← Real.rpow_mul hlam.le]
    norm_num
    exact Real.rpow_neg_one lam
  have hs2n : s ^ (2 * n) = (lam ^ ((n : ℝ) / 2))⁻¹ := by
    rw [show (s ^ (2 * n) : ℝ) = s ^ (((2 * n : ℕ) : ℝ)) from (Real.rpow_natCast s (2 * n)).symm,
      ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le]
    congr 1
    push_cast
    ring
  have hscale_Z : generatingFunctional N (lam * ε / ħ) 0 =
      s ^ (N - 1) * generatingFunctional N (ε / ħ) 0 := by
    have hα1 : 0 < lam * ε / ħ := by positivity
    have hα2 : 0 < ε / ħ := by positivity
    rw [generatingFunctional_zero N hα1, generatingFunctional_zero N hα2, ← mul_pow]
    congr 1
    rw [show lam * ε / ħ = lam * (ε / ħ) by ring, Real.mul_rpow hlam.le hα2.le]
    ring
  have hscale_int :
      ∫ x : Fin (N - 1) → ℝ,
        (discreteQuadForm N ω ε x) ^ n *
          Real.exp (-(lam * ε / ħ) * ∑ i : Fin (N - 1), (x i) ^ 4) =
      s ^ (N - 1) * s ^ (2 * n) *
        ∫ y : Fin (N - 1) → ℝ,
          (discreteQuadForm N ω ε y) ^ n *
            Real.exp (-(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4) := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin (N - 1) → ℝ))
      (fun x : Fin (N - 1) → ℝ ↦
        (discreteQuadForm N ω ε x) ^ n *
          Real.exp (-(lam * ε / ħ) * ∑ i : Fin (N - 1), (x i) ^ 4)) s
    rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hs (N - 1))),
      smul_eq_mul] at hcomp
    have hlhs : ∫ y : Fin (N - 1) → ℝ,
        (discreteQuadForm N ω ε (s • y)) ^ n *
          Real.exp (-(lam * ε / ħ) * ∑ i : Fin (N - 1), ((s • y) i) ^ 4) =
        s ^ (2 * n) * ∫ y : Fin (N - 1) → ℝ,
          (discreteQuadForm N ω ε y) ^ n *
            Real.exp (-(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4) := by
      rw [← integral_const_mul]
      congr 1; ext y
      rw [discreteQuadForm_smul, mul_pow, ← pow_mul]
      have hsum4 : ∑ i : Fin (N - 1), ((s • y) i) ^ 4 =
          lam⁻¹ * ∑ i : Fin (N - 1), (y i) ^ 4 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hs4]
      rw [hsum4]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      have hexp : -(lam * ε / ħ) * (lam⁻¹ * ∑ i : Fin (N - 1), (y i) ^ 4) =
          -(ε / ħ) * ∑ i : Fin (N - 1), (y i) ^ 4 := by
        field_simp
      rw [hexp]
      ring
    rw [hlhs] at hcomp
    have hspow_ne : s ^ (N - 1) ≠ 0 := (pow_pos hs (N - 1)).ne'
    have hmul := congrArg (fun t ↦ s ^ (N - 1) * t) hcomp
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hspow_ne, one_mul] at hmul
    exact hmul.symm
  have hZ0_ne : generatingFunctional N (ε / ħ) 0 ≠ 0 :=
    (generatingFunctional_zero_pos N (by positivity)).ne'
  have hlam_pow_ne : lam ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  rw [hscale_int, hscale_Z, hs2n]
  field_simp

end Papers.arxiv_2406_01454
