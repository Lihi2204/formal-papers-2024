module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.HermitianWeylIntegration
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2405_05056.BarrettFuzzyDirac

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Pi

/-!
# GUE Bridge, Fiber Regularization, and Bosonic Quartic `(0, 1)`-Fuzzy Action

This module formalizes the Gaussian Unitary Ensemble bridge, fiber non-injectivity and Gaussian
regularization of `(0, 1)`-fuzzy Dirac operators, unitary conjugation intertwining, exact
commutator eigenvalue bases and power-trace identities, and the bosonic quartic `(0, 1)`-fuzzy
action expansion from Section 2.2 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of
fuzzy geometries coupled to fermions* (`arXiv:2405.05056`). All results are proved under standard
Lean axioms.

## Source correspondence

* Section 2.2 (`subsec:quartic_assoc_matrix_model`, lines 222–276): GUE normalization, fiber
  kernel of `H ↦ [H, ·]`, fiber Gaussian normalization, and bosonic quartic `(0, 1)`-fuzzy action.
-/

public section
noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate ContinuousLinearMap ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

section BosonicQuarticEnsemble

/-- Unnormalized Gaussian Unitary Ensemble weight `exp(-Re Tr(H^2))` on `N × N` matrices. -/
def gueUnnormalizedWeight (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.exp (-(H * H).trace.re)
/-- Unapplied definitional equation for `gueUnnormalizedWeight`. -/
theorem gueUnnormalizedWeight_def :
    gueUnnormalizedWeight = fun (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) ↦
      Real.exp (-(H * H).trace.re) := by rfl
/-- Evaluation formula for `gueUnnormalizedWeight`. -/
@[simp] theorem gueUnnormalizedWeight_apply (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    gueUnnormalizedWeight N H = Real.exp (-(H * H).trace.re) := by rfl

/-- Gaussian Unitary Ensemble partition function on `ℝ^{N^2}` via `gueMat`. -/
def guePartition (N : ℕ) : ℝ :=
  ∫ g : Fin N × Fin N → ℝ, gueUnnormalizedWeight N (ProbabilityTheory.gueMat g)
/-- Definitional expansion of `guePartition`. -/
theorem guePartition_def (N : ℕ) :
    guePartition N =
      ∫ g : Fin N × Fin N → ℝ, gueUnnormalizedWeight N (ProbabilityTheory.gueMat g) := by rfl

/-- Normalized Gaussian Unitary Ensemble density `(guePartition N)⁻¹ * exp(-Tr(H^2))`. -/
def gueDensity (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (guePartition N)⁻¹ * gueUnnormalizedWeight N H
/-- Definitional expansion of `gueDensity`. -/
theorem gueDensity_def (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    gueDensity N H = (guePartition N)⁻¹ * gueUnnormalizedWeight N H := by rfl
/-- Evaluation formula for `gueDensity`. -/
@[simp] theorem gueDensity_apply (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    gueDensity N H = (guePartition N)⁻¹ * Real.exp (-(H * H).trace.re) := by rfl

private theorem sum_eigenvalues_eq_sum_eigenvalues₀ {N : ℕ} {α : Type*} [AddCommMonoid α]
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (f : ℝ → α) :
    ∑ i : Fin N, f (hH.eigenvalues i) =
      ∑ k : Fin (Fintype.card (Fin N)), f (hH.eigenvalues₀ k) :=
  Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl

/-- For `H = gueMat g` (`hermitianMatrixLinearEquiv N g`), `Re Tr(H^2)` equals `∑ i, λ_i^2` and
`∑ p, g p ^ 2`. -/
theorem trace_mul_self_gueMat_eq_sum_sq_eigenvalues {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (((ProbabilityTheory.hermitianMatrixLinearEquiv N g :
        selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) =
      ProbabilityTheory.gueMat g) ∧
    (ProbabilityTheory.gueMat g * ProbabilityTheory.gueMat g).trace.re =
      ∑ i : Fin N, (ProbabilityTheory.isHermitian_gueMat g).eigenvalues i ^ 2 ∧
    (ProbabilityTheory.gueMat g * ProbabilityTheory.gueMat g).trace.re =
      ∑ p : Fin N × Fin N, g p ^ 2 := by
  refine ⟨ProbabilityTheory.coe_hermitianMatrixLinearEquiv_apply N g, ?_, ?_⟩
  · rw [sum_eigenvalues_eq_sum_eigenvalues₀ (ProbabilityTheory.isHermitian_gueMat g) (· ^ 2),
      ProbabilityTheory.sum_sq_eigenvalues₀_eq_trace_re]
  · rw [← ProbabilityTheory.sum_sq_eigenvalues₀_eq_trace_re
        (ProbabilityTheory.isHermitian_gueMat g),
      ProbabilityTheory.sum_sq_eigenvalues₀_eq_frobSq, ProbabilityTheory.frobNormSq_gueMat]

/-- Exact evaluation `guePartition N = (√π)^(N^2)` of the GUE normalization constant. -/
theorem guePartition_eq (N : ℕ) : guePartition N = (Real.sqrt Real.pi) ^ (N ^ 2) := by
  rw [guePartition_def]
  have heq : (fun g : Fin N × Fin N → ℝ ↦ gueUnnormalizedWeight N (ProbabilityTheory.gueMat g)) =
      fun g : Fin N × Fin N → ℝ ↦ ∏ p : Fin N × Fin N, Real.exp (-(1 : ℝ) * g p ^ 2) := by
    ext g
    rw [gueUnnormalizedWeight_apply, (trace_mul_self_gueMat_eq_sum_sq_eigenvalues g).2.2,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin N × Fin N) (x : ℝ) ↦ Real.exp (-(1 : ℝ) * x ^ 2))]
  simp only [integral_gaussian (1 : ℝ), div_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ← sq]

/-- Positivity of the GUE normalization constant `guePartition N`. -/
theorem guePartition_pos (N : ℕ) : 0 < guePartition N := by
  rw [guePartition_eq]; exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _

/-- Total integral of the normalized GUE density `gueDensity N` over `ℝ^{N^2}` equals `1`. -/
theorem integral_gueDensity_eq_one (N : ℕ) :
    ∫ g : Fin N × Fin N → ℝ, gueDensity N (ProbabilityTheory.gueMat g) = 1 := by
  simp only [gueDensity_def, integral_const_mul, ← guePartition_def]
  exact inv_mul_cancel₀ (guePartition_pos N).ne'

/-- Scalar shifts `H + c • 1` leave the `(0, 1)`-fuzzy Dirac operator `[H, ·]` unchanged. -/
@[simp] theorem fuzzyDiracOp_add_scalar {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    fuzzyDiracOp (H + c • (1 : Matrix (Fin N) (Fin N) ℂ)) = fuzzyDiracOp H :=
  (fuzzyDiracOp_eq_iff _ _).mpr ⟨c, by abel⟩

/-- Kernel characterization of `H ↦ fuzzyDiracOp H`: two matrices induce the same commutator Dirac
operator if and only if they differ by a complex scalar multiple of `1`. -/
theorem fuzzyDiracOp_eq_iff_sub_scalar {N : ℕ} (_hN : 1 ≤ N)
    (H₁ H₂ : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H₁ = fuzzyDiracOp H₂ ↔
      ∃ c : ℂ, H₁ - H₂ = c • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  fuzzyDiracOp_eq_iff H₁ H₂

/-- For Hermitian matrices `H₁, H₂`, equality `fuzzyDiracOp H₁ = fuzzyDiracOp H₂` holds if and
only if `H₁ = H₂ + (t : ℂ) • 1` for a real scalar `t : ℝ`. -/
theorem fuzzyDiracOp_eq_iff_hermitian_add_real_scalar {N : ℕ}
    {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    fuzzyDiracOp H₁ = fuzzyDiracOp H₂ ↔
      ∃ t : ℝ, H₁ = H₂ + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [fuzzyDiracOp_eq_iff]
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨(t : ℂ), by rw [ht]; abel⟩⟩
  rintro ⟨c, hc⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let i₀ : Fin N := ⟨0, hN⟩
    have hconj : star c = c := by
      have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i₀ i₀) (hH₁.sub hH₂).eq
      rw [hc] at h0; simpa [Matrix.conjTranspose_apply, i₀] using h0
    have hc_re : (c.re : ℂ) = c := by
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      exact Complex.ext rfl (by simp; linarith)
    exact ⟨c.re, by rw [hc_re, add_comm]; exact eq_add_of_sub_eq hc⟩

/-- Normalization `∫ u, √(a / π) * exp(-a u^2) du = 1` of the trace Gaussian density for `0 < a`.
-/
theorem integral_gaussian_trace_var {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, Real.sqrt (a / Real.pi) * Real.exp (-a * u ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian a, ← Real.sqrt_mul (div_nonneg ha.le Real.pi_pos.le),
    show a / Real.pi * (Real.pi / a) = 1 by field_simp [ha.ne', Real.pi_pos.ne'], Real.sqrt_one]

/-- Fiber Gaussian integral along `t ↦ H₀ + t • 1` for traceless `H₀`, `0 < a`, and `1 ≤ N`:
`∫ t, √(a / π) * exp(-a (Re Tr(H₀ + t I))^2) dt = N⁻¹`. -/
theorem integral_fiber_gaussian_eq_inv_nat {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a)
    {H₀ : Matrix (Fin N) (Fin N) ℂ} (hH₀ : H₀.trace = 0) :
    ∫ t : ℝ, Real.sqrt (a / Real.pi) *
        Real.exp (-a * (H₀ + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).trace.re ^ 2) =
      (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hexp : ∀ t : ℝ, -a * (H₀ + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).trace.re ^ 2 =
      -(a * (N : ℝ) ^ 2) * t ^ 2 := fun t ↦ by
    have htr : (H₀ + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).trace.re = (N : ℝ) * t := by
      rw [Matrix.trace_add, hH₀, zero_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [mul_comm]
    rw [htr]; ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_gaussian (a * (N : ℝ) ^ 2),
    show Real.pi / (a * (N : ℝ) ^ 2) = (Real.pi / a) * ((N : ℝ)⁻¹) ^ 2 by
      field_simp [ha.ne', hN_pos.ne'],
    Real.sqrt_mul (div_nonneg Real.pi_pos.le ha.le), Real.sqrt_sq (inv_nonneg.mpr hN_pos.le),
    ← mul_assoc, ← Real.sqrt_mul (div_nonneg ha.le Real.pi_pos.le),
    show a / Real.pi * (Real.pi / a) = 1 by field_simp [ha.ne', Real.pi_pos.ne'],
    Real.sqrt_one, one_mul]

/-- Jacobian-normalized fiber Gaussian integral along `t ↦ H₀ + t • 1`:
`∫ t, N * √(a / π) * exp(-a (Re Tr(H₀ + t I))^2) dt = 1`. -/
theorem integral_fiber_gaussian_jacobian_eq_one {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a)
    {H₀ : Matrix (Fin N) (Fin N) ℂ} (hH₀ : H₀.trace = 0) :
    ∫ t : ℝ, (N : ℝ) * Real.sqrt (a / Real.pi) *
      Real.exp (-a * (H₀ + (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).trace.re ^ 2) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [mul_assoc (N : ℝ)]
  rw [integral_const_mul, integral_fiber_gaussian_eq_inv_nat hN ha hH₀, mul_inv_cancel₀ hN0]

/-- Cancellation `(L_A * R_B) * (L_B * R_A) = 1` whenever `A * B = 1`. -/
theorem matLeftRight_mul_cancel {N : ℕ} (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {A B : Matrix (Fin N) (Fin N) ℂ} (hAB : A * B = 1) :
    (matLeftMulCLM N V A * matRightMulCLM N V B) *
      (matLeftMulCLM N V B * matRightMulCLM N V A) = 1 := by
  calc
    (matLeftMulCLM N V A * matRightMulCLM N V B) *
        (matLeftMulCLM N V B * matRightMulCLM N V A) =
      (matLeftMulCLM N V A * matLeftMulCLM N V B) *
        (matRightMulCLM N V B * matRightMulCLM N V A) := by
          rw [mul_assoc, ← mul_assoc (matRightMulCLM N V B),
            (commute_matLeftMulCLM_matRightMulCLM N V B B).symm.eq, mul_assoc, mul_assoc]
    _ = 1 := by
          rw [← matLeftMulCLM_mul, ← matRightMulCLM_mul, hAB, matLeftMulCLM_one,
            matRightMulCLM_one, one_mul]

/-- Unitary conjugation `X ↦ U X Uᴴ` on `Matrix (Fin N) (Fin N) V` as a linear equivalence. -/
def matUnitaryConjLinearEquiv {N : ℕ} (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) V ≃ₗ[ℂ] Matrix (Fin N) (Fin N) V :=
  have h1 : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have h2 : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  LinearEquiv.ofLinearMap
    ((matLeftMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ) *
      matRightMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).toLinearMap)
    ((matLeftMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      matRightMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)).toLinearMap)
    (LinearMap.ext fun X ↦ congrArg (· X) (matLeftRight_mul_cancel V h1))
    (LinearMap.ext fun X ↦ congrArg (· X) (matLeftRight_mul_cancel V h2))

/-- Evaluation of `matUnitaryConjLinearEquiv` in terms of `matLeftMulCLM` and `matRightMulCLM`. -/
theorem matUnitaryConjLinearEquiv_apply {N : ℕ} (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) V) :
    matUnitaryConjLinearEquiv V U X =
      (matLeftMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ) *
        matRightMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) X := by rfl

/-- Action of `matUnitaryConjLinearEquiv` on `matTensor M v`. -/
@[simp] theorem matUnitaryConjLinearEquiv_matTensor {N : ℕ} (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U : Matrix.unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matUnitaryConjLinearEquiv V U (matTensor M v) =
      matTensor ((U : Matrix (Fin N) (Fin N) ℂ) * M * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) v := by
  change (matLeftMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ) *
    matRightMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (matTensor M v) = _
  simp [mul_apply_eq_comp, Matrix.mul_assoc]
/-- Action of `(matUnitaryConjLinearEquiv V U).symm` on `matTensor M v`. -/
@[simp] theorem matUnitaryConjLinearEquiv_symm_matTensor {N : ℕ} (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : Matrix.unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    (matUnitaryConjLinearEquiv V U).symm (matTensor M v) =
      matTensor ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M * (U : Matrix (Fin N) (Fin N) ℂ)) v := by
  change (matLeftMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
    matRightMulCLM N V (U : Matrix (Fin N) (Fin N) ℂ)) (matTensor M v) = _
  simp [mul_apply_eq_comp, Matrix.mul_assoc]

/-- Action of `matUnitaryConjLinearEquiv ℂ U` on complex matrices `M`. -/
theorem matUnitaryConjLinearEquiv_complex_apply {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    matUnitaryConjLinearEquiv ℂ U M =
      (U : Matrix (Fin N) (Fin N) ℂ) * M * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have h1 : ∀ A : Matrix (Fin N) (Fin N) ℂ, matTensor A (1 : ℂ) = A := fun A ↦ by ext i j; simp
  conv_lhs => rw [← h1 M]
  rw [matUnitaryConjLinearEquiv_matTensor, h1]

/-- Action of `(matUnitaryConjLinearEquiv ℂ U).symm` on complex matrices `M`. -/
theorem matUnitaryConjLinearEquiv_complex_symm_apply {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (matUnitaryConjLinearEquiv ℂ U).symm M =
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M * (U : Matrix (Fin N) (Fin N) ℂ) := by
  have h1 : ∀ A : Matrix (Fin N) (Fin N) ℂ, matTensor A (1 : ℂ) = A := fun A ↦ by ext i j; simp
  conv_lhs => rw [← h1 M]
  rw [matUnitaryConjLinearEquiv_symm_matTensor, h1]

/-- Intertwining identity `fuzzyDiracOp (U H Uᴴ) = (matUnitaryConj ℂ U).conj (fuzzyDiracOp H)`. -/
theorem fuzzyDiracOp_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin N) ℂ) :
    (fuzzyDiracOp ((U : Matrix (Fin N) (Fin N) ℂ) * H *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)).toLinearMap =
      (matUnitaryConjLinearEquiv ℂ U).conj (fuzzyDiracOp H).toLinearMap := by
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  refine LinearMap.ext fun X ↦ ?_
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, matUnitaryConjLinearEquiv_complex_symm_apply,
    matUnitaryConjLinearEquiv_complex_apply, fuzzyDiracOp_apply, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc _ = (U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X *
        ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
          rw [hUU, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · calc _ = ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) * X *
        ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
          rw [hUU, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Spectral decomposition `H = U * diagReal(λ) * Uᴴ` for Hermitian `H`. -/
theorem spectral_eq_conj_diagReal {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        ProbabilityTheory.diagReal hH.eigenvalues *
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  have hdiag : ProbabilityTheory.diagReal hH.eigenvalues =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j; simp [ProbabilityTheory.diagReal_apply, Matrix.diagonal_apply]
  rw [hdiag]; exact hspec

/-- Entrywise action `(D_{diag(lam)} X) i j = (lam i - lam j) * X i j`. -/
@[simp] theorem fuzzyDiracOp_diagReal_apply {N : ℕ} (lam : Fin N → ℝ)
    (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    fuzzyDiracOp (ProbabilityTheory.diagReal lam) X i j =
      ((lam i - lam j : ℝ) : ℂ) * X i j := by
  have hdiag : ProbabilityTheory.diagReal lam = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
    ext r c; rw [ProbabilityTheory.diagReal_apply, Matrix.diagonal_apply]
  rw [fuzzyDiracOp_apply, hdiag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast; ring

/-- Action of `fuzzyDiracOp (diagReal lam)` on standard matrix units `Matrix.stdBasis`. -/
theorem fuzzyDiracOp_diagReal_stdBasis {N : ℕ} (lam : Fin N → ℝ) (p : Fin N × Fin N) :
    fuzzyDiracOp (ProbabilityTheory.diagReal lam) (Matrix.stdBasis ℂ (Fin N) (Fin N) p) =
      ((lam p.1 - lam p.2 : ℝ) : ℂ) • Matrix.stdBasis ℂ (Fin N) (Fin N) p := by
  ext i j
  rw [fuzzyDiracOp_diagReal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.stdBasis_eq_single,
    Matrix.single_apply]
  by_cases hp : p.1 = i ∧ p.2 = j
  · rcases hp with ⟨rfl, rfl⟩; simp
  · simp [hp]

/-- Explicit `ℂ`-basis of `M_N(ℂ)` diagonalizing `fuzzyDiracOp H` via `hH.eigenvectorUnitary`. -/
def fuzzyEigenbasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.stdBasis ℂ (Fin N) (Fin N)).map (matUnitaryConjLinearEquiv ℂ hH.eigenvectorUnitary)

/-- Evaluation of `fuzzyEigenbasis hH` at index `p`. -/
@[simp] theorem fuzzyEigenbasis_apply {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (p : Fin N × Fin N) :
    fuzzyEigenbasis hH p =
      matUnitaryConjLinearEquiv ℂ hH.eigenvectorUnitary (Matrix.stdBasis ℂ (Fin N) (Fin N) p) := by
  simp [fuzzyEigenbasis]

/-- Each `fuzzyEigenbasis hH p` is an eigenvector of `fuzzyDiracOp H` with eigenvalue
`λ_{p.1} - λ_{p.2}`. -/
theorem fuzzyDiracOp_fuzzyEigenbasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (p : Fin N × Fin N) :
    fuzzyDiracOp H (fuzzyEigenbasis hH p) =
      ((hH.eigenvalues p.1 - hH.eigenvalues p.2 : ℝ) : ℂ) • fuzzyEigenbasis hH p := by
  dsimp [fuzzyEigenbasis]
  have hconj := congrArg (fun L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ ↦
    L (matUnitaryConjLinearEquiv ℂ hH.eigenvectorUnitary
      (Matrix.stdBasis ℂ (Fin N) (Fin N) p)))
    (fuzzyDiracOp_conj_unitary hH.eigenvectorUnitary (ProbabilityTheory.diagReal hH.eigenvalues))
  rw [← spectral_eq_conj_diagReal hH, ContinuousLinearMap.coe_coe, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe] at hconj
  rw [hconj, fuzzyDiracOp_diagReal_stdBasis, map_smul]; rfl

/-- Power action `(f ^ k) v = μ ^ k • v` on an eigenvector `f v = μ • v`. -/
theorem linearMap_pow_apply_of_eigen {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (f : M →ₗ[R] M) {v : M} {μ : R} (hv : f v = μ • v) (k : ℕ) :
    (f ^ k) v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]

/-- Trace of a diagonalizable linear endomorphism in an eigenbasis `b`. -/
theorem trace_of_diagonal_basis {ι R M : Type*} [Fintype ι] [CommSemiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (f : M →ₗ[R] M) (μ : ι → R)
    (hμ : ∀ i, f (b i) = μ i • b i) : LinearMap.trace R M f = ∑ i : ι, μ i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R b f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hμ i, map_smul, b.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]

/-- Determinant of a diagonalizable linear endomorphism in an eigenbasis `b`. -/
theorem det_of_diagonal_basis {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M)
    (f : M →ₗ[R] M) (μ : ι → R) (hμ : ∀ i, f (b i) = μ i • b i) :
    LinearMap.det f = ∏ i : ι, μ i := by
  classical
  rw [← LinearMap.det_toMatrix b f]
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hμ j, map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hmat, Matrix.det_diagonal]

/-- Power-trace formula `Tr(D_{diag(lam)}^k) = ∑ i, ∑ j, (lam i - lam j)^k`. -/
theorem trace_fuzzyDiracOp_diagReal_pow {N : ℕ} (lam : Fin N → ℝ) (k : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
        ((fuzzyDiracOp (ProbabilityTheory.diagReal lam)).toLinearMap ^ k) =
      ∑ i : Fin N, ∑ j : Fin N, (((lam i - lam j) ^ k : ℝ) : ℂ) := by
  rw [trace_of_diagonal_basis (Matrix.stdBasis ℂ (Fin N) (Fin N)) _
    (fun p : Fin N × Fin N ↦ (((lam p.1 - lam p.2) ^ k : ℝ) : ℂ)) fun p ↦ by
      simpa [Complex.ofReal_pow] using linearMap_pow_apply_of_eigen
        (fuzzyDiracOp (ProbabilityTheory.diagReal lam)).toLinearMap
        (fuzzyDiracOp_diagReal_stdBasis lam p) k]
  exact Fintype.sum_prod_type _

/-- Power-trace formula `Tr(D_H^k) = ∑ i, ∑ j, (λ_i - λ_j)^k` for Hermitian `H`. -/
theorem trace_fuzzyDiracOp_pow {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (k : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ k) =
      ∑ i : Fin N, ∑ j : Fin N, (((hH.eigenvalues i - hH.eigenvalues j) ^ k : ℝ) : ℂ) := by
  rw [trace_of_diagonal_basis (fuzzyEigenbasis hH) _
    (fun p : Fin N × Fin N ↦ (((hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ k : ℝ) : ℂ))
    fun p ↦ by
      simpa [Complex.ofReal_pow] using linearMap_pow_apply_of_eigen
        (fuzzyDiracOp H).toLinearMap (fuzzyDiracOp_fuzzyEigenbasis hH p) k]
  exact Fintype.sum_prod_type _

/-- Bosonic quartic `(0, 1)`-fuzzy action `Re Tr(g4 D_H^4 + g2 D_H^2) + a (Re Tr(H))^2`. -/
def bosonicQuarticFuzzyAction (g4 g2 a : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
    ((g4 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 4 +
      (g2 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 2)).re + a * H.trace.re ^ 2
/-- Unapplied definitional equation for `bosonicQuarticFuzzyAction`. -/
theorem bosonicQuarticFuzzyAction_def :
    bosonicQuarticFuzzyAction = fun (g4 g2 a : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) ↦
      (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
        ((g4 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 4 +
          (g2 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 2)).re + a * H.trace.re ^ 2 := by rfl
/-- Evaluation formula for `bosonicQuarticFuzzyAction`. -/
@[simp] theorem bosonicQuarticFuzzyAction_apply (g4 g2 a : ℝ) (N : ℕ)
    (H : Matrix (Fin N) (Fin N) ℂ) :
    bosonicQuarticFuzzyAction g4 g2 a N H =
      (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
        ((g4 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 4 +
          (g2 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 2)).re + a * H.trace.re ^ 2 := by rfl

/-- Unnormalized weight `exp(-S(H))` of the bosonic quartic `(0, 1)`-fuzzy Dirac ensemble. -/
def bosonicQuarticFuzzyWeight (g4 g2 a : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.exp (-bosonicQuarticFuzzyAction g4 g2 a N H)
/-- Unapplied definitional equation for `bosonicQuarticFuzzyWeight`. -/
theorem bosonicQuarticFuzzyWeight_def :
    bosonicQuarticFuzzyWeight = fun (g4 g2 a : ℝ) (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) ↦
      Real.exp (-bosonicQuarticFuzzyAction g4 g2 a N H) := by rfl
/-- Evaluation formula for `bosonicQuarticFuzzyWeight`. -/
@[simp] theorem bosonicQuarticFuzzyWeight_apply (g4 g2 a : ℝ) (N : ℕ)
    (H : Matrix (Fin N) (Fin N) ℂ) :
    bosonicQuarticFuzzyWeight g4 g2 a N H =
      Real.exp (-bosonicQuarticFuzzyAction g4 g2 a N H) := by rfl

/-- Partition function `Z_H ∈ ℝ≥0∞` of the bosonic quartic `(0, 1)`-fuzzy Dirac ensemble. -/
def bosonicQuarticFuzzyPartition (g4 g2 a : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ g : Fin N × Fin N → ℝ,
    ENNReal.ofReal (bosonicQuarticFuzzyWeight g4 g2 a N (ProbabilityTheory.gueMat g))
/-- Definitional expansion of `bosonicQuarticFuzzyPartition`. -/
theorem bosonicQuarticFuzzyPartition_def (g4 g2 a : ℝ) (N : ℕ) :
    bosonicQuarticFuzzyPartition g4 g2 a N =
      ∫⁻ g : Fin N × Fin N → ℝ,
        ENNReal.ofReal (bosonicQuarticFuzzyWeight g4 g2 a N (ProbabilityTheory.gueMat g)) := by
  rfl

/-- Exact eigenvalue expansion of `bosonicQuarticFuzzyAction` for Hermitian `H`. -/
theorem bosonicQuarticFuzzyAction_eq_sum_eigenvalues (g4 g2 a : ℝ) {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    bosonicQuarticFuzzyAction g4 g2 a N H =
      ∑ i : Fin N, ∑ j : Fin N,
        (g4 * (hH.eigenvalues i - hH.eigenvalues j) ^ 4 +
          g2 * (hH.eigenvalues i - hH.eigenvalues j) ^ 2) +
        a * (∑ i : Fin N, hH.eigenvalues i) ^ 2 := by
  rw [bosonicQuarticFuzzyAction_apply, map_add, map_smul, map_smul, trace_fuzzyDiracOp_pow hH 4,
    trace_fuzzyDiracOp_pow hH 2, hH.trace_eq_sum_eigenvalues]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

end BosonicQuarticEnsemble

end Papers.arxiv_2405_05056
end
