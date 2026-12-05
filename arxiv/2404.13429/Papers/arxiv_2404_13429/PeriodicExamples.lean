module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.PeriodicCovariance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Hopf Limit-Cycle Example and Corollary 2.16 Counterexamples

First analytical limit-cycle example from Section 2.2 and Corollary 2.16 counterexamples from
Section 2.1.2 of Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`) under standard Lean axioms:

1. **Example 1 (Hopf normal form limit cycle)**: exact fundamental matrix, monodromy eigenvalues,
   `HyperbolicPeriodicOrbit 2` witness, transversal stability, adjoint solution $\lambda(t)$,
   projection matrix $Q(t)$, integral $\mathcal{I}(t)$, stationary and periodic covariance
   matrices, explicit radial eigenvalue `(eq:eigenvalue)`, and `MultiWienerSpace (Fin 1)`
   instantiation of `rescaledCov_ouTransversalProcess`.
2. **Corollary 2.16 erratum counterexamples**: demonstration on `hopfHyperbolicOrbit` that the
   literal RHS of `(531)` without the period factor $T = 2\pi$ fails to recover
   $C_{\mathrm{per}}(0)$ (while `borderedLyapunovMat_inv_mulVec_periodicCov` holds), together with
   the dimension mismatch $n^2 \neq 2n$ for $n \notin \{0, 2\}$ in `(535)`.

## Main declarations

* `Papers.«arxiv-2404.13429».hopfPeriodicOrbit`,
  `Papers.«arxiv-2404.13429».hopfHyperbolicOrbit`,
  `Papers.«arxiv-2404.13429».isTransversallyStable_hopfHyperbolicOrbit`,
  `Papers.«arxiv-2404.13429».periodicCov_hopfHyperbolicOrbit`,
  `Papers.«arxiv-2404.13429».rescaledCov_hopf_wiener`: Example 1 (Hopf normal form).
* `Papers.«arxiv-2404.13429».hopf_corollary_2_16_missing_T_counterexample`,
  `Papers.«arxiv-2404.13429».corollary_2_16_identity_dim_mismatch`: Corollary 2.16 errata.

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.1.2 Corollary 2.16 (lines 527–538) and Section 2.2 Example 1
  (lines 540–615 of `AhsanDankowiczKuehn.tex`): `\label{eq:hopf_init_sol}`,
  `\label{eq: hopf normal form}`, `(554)–(587)`, `\label{eq:eigenvalue}`.

## Formalization notes

- **Section 2.1.2, Corollary 2.16, lines 531 and 535 (`arXiv:2404.13429v1`)**: Verified on
  `hopfHyperbolicOrbit` (`hopf_corollary_2_16_missing_T_counterexample`) and for general dimension
  (`corollary_2_16_identity_dim_mismatch`). All analytical formulas in Section 2.2 Example 1 are
  verified exact as written.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator Kronecker RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2404_13429

section Helpers

/-- First standard basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def e2₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def e2₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- First coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def p2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Second coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def p2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
private noncomputable def E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
private noncomputable def E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
private noncomputable def E₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

private noncomputable def matrixPiCLE' (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLM' (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLE' a b).toContinuousLinearMap

private theorem continuous_matrix_iff' {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} : Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLM' a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLE' a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem intervalIntegral_matrix_apply' {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLM' a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

private theorem hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_cos (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_sin (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_exp (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_matrix_of_entries {M M' : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h00 : HasDerivAt (fun s ↦ M s 0 0) (M' t 0 0) t)
    (h01 : HasDerivAt (fun s ↦ M s 0 1) (M' t 0 1) t)
    (h10 : HasDerivAt (fun s ↦ M s 1 0) (M' t 1 0) t)
    (h11 : HasDerivAt (fun s ↦ M s 1 1) (M' t 1 1) t) : HasDerivAt M (M' t) t := by
  have hM : M = fun s ↦ M s 0 0 • E₀₀ + M s 0 1 • E₀₁ + M s 1 0 • E₁₀ + M s 1 1 • E₁₁ := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp [E₀₀, E₀₁, E₁₀, E₁₁]
  have hM' : M' t = M' t 0 0 • E₀₀ + M' t 0 1 • E₀₁ + M' t 1 0 • E₁₀ + M' t 1 1 • E₁₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀, E₀₁, E₁₀, E₁₁]
  rw [hM, hM']
  exact (((h00.smul_const E₀₀).add (h01.smul_const E₀₁)).add (h10.smul_const E₁₀)).add
    (h11.smul_const E₁₁)

private theorem linfty_opNorm_fin2_le {M : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h0 : |M 0 0| + |M 0 1| ≤ B) (h1 : |M 1 0| + |M 1 1| ≤ B) : ‖M‖ ≤ B := by
  have hnn : ‖M‖₊ ≤ ⟨B, hB⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact Subtype.mk_le_mk.mpr (by simpa [coe_nnNorm, Real.norm_eq_abs] using h0)
    · exact Subtype.mk_le_mk.mpr (by simpa [coe_nnNorm, Real.norm_eq_abs] using h1)
  exact NNReal.coe_le_coe.mpr hnn

end Helpers

/-! ### Part 1: Example 1 — Hopf Normal Form Limit Cycle -/

section HopfExample

/-- Hopf normal form vector field `(eq: hopf normal form)` (line 550):
$f(x_1, x_2) = (x_1 - x_2 - x_1(x_1^2 + x_2^2),\, x_1 + x_2 - x_2(x_1^2 + x_2^2))$. -/
noncomputable def hopfVecField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (p2₀ x - p2₁ x - p2₀ x * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₀ +
    (p2₀ x + p2₁ x - p2₁ x * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₁

/-- Explicit definition of `hopfVecField`. -/
theorem hopfVecField_def (x : EuclideanSpace ℝ (Fin 2)) :
    hopfVecField x =
      (p2₀ x - p2₁ x - p2₀ x * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₀ +
        (p2₀ x + p2₁ x - p2₁ x * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₁ := by rfl

/-- Hopf unit-circle `1`-periodic solution `(eq:hopf_init_sol)` (line 545):
$\gamma(t) = (\cos 2\pi t, \sin 2\pi t)$. -/
noncomputable def hopfGamma (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos (2 * Real.pi * t) • e2₀ + Real.sin (2 * Real.pi * t) • e2₁

/-- Explicit definition of `hopfGamma`. -/
theorem hopfGamma_def (t : ℝ) :
    hopfGamma t = Real.cos (2 * Real.pi * t) • e2₀ + Real.sin (2 * Real.pi * t) • e2₁ := by rfl

/-- Evaluation `(554)`: $f(\gamma(t)) = (-\sin 2\pi t, \cos 2\pi t)$. -/
theorem hopfVecField_hopfGamma (t : ℝ) :
    hopfVecField (hopfGamma t) =
      (-Real.sin (2 * Real.pi * t)) • e2₀ + Real.cos (2 * Real.pi * t) • e2₁ := by
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hopfVecField_def, hopfGamma_def, e2₀, e2₁, p2₀, p2₁,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-Real.cos (2 * Real.pi * t)) * hcs
  · simp only [Fin.mk_one, Fin.isValue, hopfVecField_def, hopfGamma_def, e2₀, e2₁, p2₀, p2₁,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-Real.sin (2 * Real.pi * t)) * hcs

/-- Hopf normal form limit cycle as a `PeriodicOrbit 2` with period $T = 2\pi$. -/
noncomputable def hopfPeriodicOrbit : PeriodicOrbit 2 where
  f := hopfVecField
  T := 2 * Real.pi
  γ := hopfGamma
  hT := by positivity
  hf := by unfold hopfVecField; fun_prop
  hγ_per t := by
    rw [hopfGamma_def, hopfGamma_def,
      show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  hγ_ode t := by
    refine (((hasDerivAt_cos_mul (2 * Real.pi) t).smul_const e2₀).add
      ((hasDerivAt_sin_mul (2 * Real.pi) t).smul_const e2₁)).congr_deriv ?_
    rw [hopfVecField_hopfGamma t]
    ext i; fin_cases i <;>
      simp [e2₀, e2₁, smul_eq_mul]
  hf_ne h0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp [hopfVecField_hopfGamma, e2₀, e2₁] at h1

/-- Explicit underlying period $T = 2\pi$ of `hopfPeriodicOrbit`. -/
@[simp] theorem hopfPeriodicOrbit_T : hopfPeriodicOrbit.T = 2 * Real.pi := by rfl

/-- Explicit underlying vector field of `hopfPeriodicOrbit`. -/
@[simp] theorem hopfPeriodicOrbit_f : hopfPeriodicOrbit.f = hopfVecField := by rfl

/-- Explicit underlying trajectory of `hopfPeriodicOrbit`. -/
@[simp] theorem hopfPeriodicOrbit_γ : hopfPeriodicOrbit.γ = hopfGamma := by rfl

/-- Exact fundamental matrix `(558)` for the Hopf limit cycle. -/
noncomputable def hopfFundMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.exp (-4 * Real.pi * t) * Real.cos (2 * Real.pi * t),
      -Real.sin (2 * Real.pi * t)],
    ![Real.exp (-4 * Real.pi * t) * Real.sin (2 * Real.pi * t),
      Real.cos (2 * Real.pi * t)]]

/-- Explicit definition of `hopfFundMat`. -/
theorem hopfFundMat_def (t : ℝ) :
    hopfFundMat t = Matrix.of ![![Real.exp (-4 * Real.pi * t) * Real.cos (2 * Real.pi * t),
        -Real.sin (2 * Real.pi * t)],
      ![Real.exp (-4 * Real.pi * t) * Real.sin (2 * Real.pi * t),
        Real.cos (2 * Real.pi * t)]] := by rfl

/-- Exact inverse fundamental matrix $X^{-1}(t)$ for the Hopf limit cycle. -/
noncomputable def hopfFundMatInv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.exp (4 * Real.pi * t) * Real.cos (2 * Real.pi * t),
      Real.exp (4 * Real.pi * t) * Real.sin (2 * Real.pi * t)],
    ![-Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t)]]

/-- Explicit definition of `hopfFundMatInv`. -/
theorem hopfFundMatInv_def (t : ℝ) :
    hopfFundMatInv t = Matrix.of ![![Real.exp (4 * Real.pi * t) * Real.cos (2 * Real.pi * t),
        Real.exp (4 * Real.pi * t) * Real.sin (2 * Real.pi * t)],
      ![-Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t)]] := by rfl

private theorem varCoeff_hopfPeriodicOrbit (t : ℝ) :
    hopfPeriodicOrbit.varCoeff t =
      Matrix.of ![![-4 * Real.pi * Real.cos (2 * Real.pi * t) ^ 2,
          -2 * Real.pi * (1 + 2 * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t))],
        ![2 * Real.pi * (1 - 2 * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)),
          -4 * Real.pi * Real.sin (2 * Real.pi * t) ^ 2]] := by
  have hr2 : ∀ x, HasFDerivAt (fun z ↦ p2₀ z * p2₀ z + p2₁ z * p2₁ z)
      ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) x := fun x ↦
    (p2₀.hasFDerivAt.mul p2₀.hasFDerivAt).add (p2₁.hasFDerivAt.mul p2₁.hasFDerivAt)
  have hdf : ∀ x, HasFDerivAt hopfVecField
      (((p2₀ - p2₁) - (p2₀ x • ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) +
        (p2₀ x * p2₀ x + p2₁ x * p2₁ x) • p2₀)).smulRight e2₀ +
      ((p2₀ + p2₁) - (p2₁ x • ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) +
        (p2₀ x * p2₀ x + p2₁ x * p2₁ x) • p2₁)).smulRight e2₁) x := fun x ↦
    (((p2₀.hasFDerivAt.sub p2₁.hasFDerivAt).sub (p2₀.hasFDerivAt.mul (hr2 x))).smul_const e2₀).add
      (((p2₀.hasFDerivAt.add p2₁.hasFDerivAt).sub (p2₁.hasFDerivAt.mul (hr2 x))).smul_const e2₁)
  refine eq_of_toEuclideanCLM fun h ↦ ?_
  rw [hopfPeriodicOrbit.toEuclideanCLM_varCoeff, hopfPeriodicOrbit_T, hopfPeriodicOrbit_f,
    hopfPeriodicOrbit_γ, (hdf (hopfGamma t)).fderiv]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, hopfGamma_def, e2₀, e2₁, p2₀, p2₁, PiLp.proj_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-2 * Real.pi * h.ofLp 0) * hcs
  · simp only [Fin.mk_one, Fin.isValue, smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, hopfGamma_def, e2₀, e2₁, p2₀, p2₁, PiLp.proj_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-2 * Real.pi * h.ofLp 1) * hcs

/-- Exact formula `(558)`: `hopfPeriodicOrbit.fundMat t = hopfFundMat t`. -/
theorem fundMat_hopfPeriodicOrbit (t : ℝ) : hopfPeriodicOrbit.fundMat t = hopfFundMat t := by
  have hY : ∀ s, HasDerivAt hopfFundMat
      (hopfPeriodicOrbit.varCoeff s * hopfFundMat s) s := fun s ↦ by
    have he := hasDerivAt_exp_mul (-4 * Real.pi) s
    have hc := hasDerivAt_cos_mul (2 * Real.pi) s
    have hs := hasDerivAt_sin_mul (2 * Real.pi) s
    refine hasDerivAt_matrix_of_entries (M := hopfFundMat)
      (M' := fun u ↦ hopfPeriodicOrbit.varCoeff u * hopfFundMat u) ?_ ?_ ?_ ?_
    · refine (he.mul hc).congr_deriv ?_
      rw [varCoeff_hopfPeriodicOrbit s]
      simp only [hopfFundMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (4 * Real.pi * Real.exp (-4 * Real.pi * s) * Real.cos (2 * Real.pi * s))
        * Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    · refine hs.neg.congr_deriv ?_
      rw [varCoeff_hopfPeriodicOrbit s]
      simp only [hopfFundMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine (he.mul hs).congr_deriv ?_
      rw [varCoeff_hopfPeriodicOrbit s]
      simp only [hopfFundMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (4 * Real.pi * Real.exp (-4 * Real.pi * s) * Real.sin (2 * Real.pi * s))
        * Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    · refine hc.congr_deriv ?_
      rw [varCoeff_hopfPeriodicOrbit s]
      simp only [hopfFundMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h0 : hopfFundMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hopfFundMat_def]
  have hEq := TauCeti.eq_dysonSeriesLeft_mul hopfPeriodicOrbit.continuous_varCoeff hY t
  rw [h0, mul_one, ← hopfPeriodicOrbit.fundMat_def] at hEq
  exact hEq.symm

/-- Exact inverse fundamental matrix `hopfPeriodicOrbit.fundMatInv t = hopfFundMatInv t`. -/
theorem fundMatInv_hopfPeriodicOrbit (t : ℝ) :
    hopfPeriodicOrbit.fundMatInv t = hopfFundMatInv t := by
  have hmul : hopfFundMatInv t * hopfFundMat t = 1 := by
    have hexp : Real.exp (4 * Real.pi * t) * Real.exp (-4 * Real.pi * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hopfFundMatInv_def, hopfFundMat_def,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true]
    · calc Real.exp (4 * Real.pi * t) * Real.cos (2 * Real.pi * t) *
            (Real.exp (-4 * Real.pi * t) * Real.cos (2 * Real.pi * t)) +
            Real.exp (4 * Real.pi * t) * Real.sin (2 * Real.pi * t) *
            (Real.exp (-4 * Real.pi * t) * Real.sin (2 * Real.pi * t))
          = (Real.exp (4 * Real.pi * t) * Real.exp (-4 * Real.pi * t)) *
              (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
        _ = 1 := by rw [hexp, hcs, mul_one]
    · ring
    · ring
    · linear_combination hcs
  calc hopfPeriodicOrbit.fundMatInv t
      = 1 * hopfPeriodicOrbit.fundMatInv t := (one_mul _).symm
    _ = (hopfFundMatInv t * hopfPeriodicOrbit.fundMat t) * hopfPeriodicOrbit.fundMatInv t := by
        rw [fundMat_hopfPeriodicOrbit, hmul]
    _ = hopfFundMatInv t := by rw [mul_assoc, hopfPeriodicOrbit.fundMat_mul_inv, mul_one]

/-- Monodromy matrix $X(1) = \mathrm{diag}(e^{-4\pi}, 1)$ of the Hopf limit cycle. -/
theorem fundMat_one_hopfPeriodicOrbit :
    hopfPeriodicOrbit.fundMat 1 = Matrix.of ![![Real.exp (-4 * Real.pi), 0], ![0, 1]] := by
  rw [fundMat_hopfPeriodicOrbit]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hopfFundMat_def, Real.cos_two_pi, Real.sin_two_pi]

/-- Tangential eigenvector $f(\gamma(0)) = (0, 1)^{\mathsf{T}}$ for eigenvalue $1$ of $X(1)$. -/
theorem hopfMonodromy_mulVec_tangent :
    hopfPeriodicOrbit.fundMat 1 *ᵥ (hopfPeriodicOrbit.f (hopfPeriodicOrbit.γ 0)).ofLp =
      (1 : ℝ) • (hopfPeriodicOrbit.f (hopfPeriodicOrbit.γ 0)).ofLp := by
  rw [one_smul]; exact hopfPeriodicOrbit.monodromy_mulVec_f

/-- Radial eigenvector $(1, 0)^{\mathsf{T}}$ for eigenvalue $e^{-4\pi}$ of $X(1)$. -/
theorem hopfMonodromy_mulVec_radial :
    hopfPeriodicOrbit.fundMat 1 *ᵥ e2₀.ofLp = Real.exp (-4 * Real.pi) • e2₀.ofLp := by
  rw [fundMat_one_hopfPeriodicOrbit]
  ext i; fin_cases i <;> simp [e2₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Left projection covector $w = (0, 1)^{\mathsf{T}}$ for the Hopf limit cycle (line 560). -/
noncomputable def hopfW : EuclideanSpace ℝ (Fin 2) := e2₁

/-- Explicit definition of `hopfW`. -/
theorem hopfW_def : hopfW = WithLp.toLp 2 ![0, 1] := by rfl

/-- Hopf normal form limit cycle as a `HyperbolicPeriodicOrbit 2`. -/
noncomputable def hopfHyperbolicOrbit : HyperbolicPeriodicOrbit 2 where
  toPeriodicOrbit := hopfPeriodicOrbit
  w := hopfW
  proj0_idemp := by
    have hf0 : (hopfPeriodicOrbit.f (hopfPeriodicOrbit.γ 0)).ofLp = ![0, 1] := by
      ext i; fin_cases i <;> simp [hopfVecField_hopfGamma, e2₀, e2₁]
    rw [hf0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hopfW_def, Matrix.mul_apply, Fin.sum_univ_two]
  proj_periodic t := by
    have hP0 : (1 - Matrix.vecMulVec (hopfPeriodicOrbit.f (hopfPeriodicOrbit.γ 0)).ofLp
        hopfW.ofLp) = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hopfVecField_hopfGamma, hopfW_def, e2₀, e2₁]
    have hQt (s : ℝ) : hopfPeriodicOrbit.fundMat s * Matrix.of ![![1, 0], ![0, 0]] *
        hopfPeriodicOrbit.fundMatInv s =
        Matrix.of ![![Real.cos (2 * Real.pi * s) ^ 2,
            Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)],
          ![Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s),
            Real.sin (2 * Real.pi * s) ^ 2]] := by
      have hexp : Real.exp (-4 * Real.pi * s) * Real.exp (4 * Real.pi * s) = 1 := by
        rw [← Real.exp_add]; simp
      rw [fundMat_hopfPeriodicOrbit, fundMatInv_hopfPeriodicOrbit]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hopfFundMat_def, hopfFundMatInv_def,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · calc (Real.exp (-4 * Real.pi * s) * Real.cos (2 * Real.pi * s) * 1 +
              -Real.sin (2 * Real.pi * s) * 0) *
              (Real.exp (4 * Real.pi * s) * Real.cos (2 * Real.pi * s)) +
            (Real.exp (-4 * Real.pi * s) * Real.cos (2 * Real.pi * s) * 0 +
              -Real.sin (2 * Real.pi * s) * 0) * -Real.sin (2 * Real.pi * s)
            = (Real.exp (-4 * Real.pi * s) * Real.exp (4 * Real.pi * s)) *
                Real.cos (2 * Real.pi * s) ^ 2 := by ring
          _ = Real.cos (2 * Real.pi * s) ^ 2 := by rw [hexp, one_mul]
      · calc (Real.exp (-4 * Real.pi * s) * Real.cos (2 * Real.pi * s) * 1 +
              -Real.sin (2 * Real.pi * s) * 0) *
              (Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s)) +
            (Real.exp (-4 * Real.pi * s) * Real.cos (2 * Real.pi * s) * 0 +
              -Real.sin (2 * Real.pi * s) * 0) * Real.cos (2 * Real.pi * s)
            = (Real.exp (-4 * Real.pi * s) * Real.exp (4 * Real.pi * s)) *
                (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) := by ring
          _ = Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) := by rw [hexp, one_mul]
      · calc (Real.exp (-4 * Real.pi * s) * Real.sin (2 * Real.pi * s) * 1 +
              Real.cos (2 * Real.pi * s) * 0) *
              (Real.exp (4 * Real.pi * s) * Real.cos (2 * Real.pi * s)) +
            (Real.exp (-4 * Real.pi * s) * Real.sin (2 * Real.pi * s) * 0 +
              Real.cos (2 * Real.pi * s) * 0) * -Real.sin (2 * Real.pi * s)
            = (Real.exp (-4 * Real.pi * s) * Real.exp (4 * Real.pi * s)) *
                (Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) := by ring
          _ = Real.cos (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) := by rw [hexp, one_mul]
      · calc (Real.exp (-4 * Real.pi * s) * Real.sin (2 * Real.pi * s) * 1 +
              Real.cos (2 * Real.pi * s) * 0) *
              (Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s)) +
            (Real.exp (-4 * Real.pi * s) * Real.sin (2 * Real.pi * s) * 0 +
              Real.cos (2 * Real.pi * s) * 0) * Real.cos (2 * Real.pi * s)
            = (Real.exp (-4 * Real.pi * s) * Real.exp (4 * Real.pi * s)) *
                Real.sin (2 * Real.pi * s) ^ 2 := by ring
          _ = Real.sin (2 * Real.pi * s) ^ 2 := by rw [hexp, one_mul]
    dsimp only
    rw [hP0, hQt (t + 1), hQt t,
      show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  gammaOp_bijOn_range := by
    have hP0 : (1 - Matrix.vecMulVec (hopfPeriodicOrbit.f (hopfPeriodicOrbit.γ 0)).ofLp
        hopfW.ofLp) = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hopfVecField_hopfGamma, hopfW_def, e2₀, e2₁]
    have hΓ0 : hopfPeriodicOrbit.gammaOp 0 =
        Matrix.of ![![Real.exp (-4 * Real.pi) - 1, 0], ![0, 0]] := by
      rw [hopfPeriodicOrbit.gammaOp_zero, fundMat_one_hopfPeriodicOrbit]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hne : Real.exp (-4 * Real.pi) - 1 ≠ 0 := by
      have hlt : Real.exp (-4 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
      linarith
    rw [hP0, hΓ0]
    have hmem : ∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.of ![![1, 0], ![0, 0]])).toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) ↔
          v.ofLp 1 = 0 := fun v ↦ by
      constructor
      · rintro ⟨x, rfl⟩
        change (Matrix.of ![![1, 0], ![0, 0]] *ᵥ x.ofLp) 1 = 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro hv1; refine ⟨v, ?_⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
    refine ⟨?_, ?_, ?_⟩
    · intro v _; rw [hmem]
      change (Matrix.of ![![Real.exp (-4 * Real.pi) - 1, 0], ![0, 0]] *ᵥ v.ofLp) 1 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro x hx y hy hxy
      rw [hmem] at hx hy
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hxy
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h0
      ext i; fin_cases i
      · exact mul_left_cancel₀ hne h0
      · exact hx.trans hy.symm
    · intro y hy; rw [hmem] at hy
      refine ⟨(Real.exp (-4 * Real.pi) - 1)⁻¹ • y, ?_, ?_⟩
      · rw [hmem]; simp [hy]
      · ext i; fin_cases i
        · have hne' : Real.exp (-(4 * Real.pi)) - 1 ≠ 0 := by simpa [neg_mul] using hne
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc,
            inv_mul_cancel₀ hne']
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy]

/-- Underlying `PeriodicOrbit` of `hopfHyperbolicOrbit`. -/
@[simp] theorem toPeriodicOrbit_hopfHyperbolicOrbit :
    hopfHyperbolicOrbit.toPeriodicOrbit = hopfPeriodicOrbit := by rfl

/-- Initial projection $Q(0) = \mathrm{diag}(1, 0)$ of `hopfHyperbolicOrbit`. -/
theorem proj0_hopfHyperbolicOrbit :
    hopfHyperbolicOrbit.proj0 = Matrix.of ![![1, 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [HyperbolicPeriodicOrbit.proj0_def, hopfHyperbolicOrbit, hopfVecField_hopfGamma,
      hopfW_def, e2₀, e2₁]

/-- Adjoint solution `(562)`: $\lambda(t) = (-\sin 2\pi t, \cos 2\pi t)$. -/
theorem adjointSol_hopfHyperbolicOrbit (t : ℝ) :
    hopfHyperbolicOrbit.adjointSol t =
      (-Real.sin (2 * Real.pi * t)) • e2₀ + Real.cos (2 * Real.pi * t) • e2₁ := by
  rw [HyperbolicPeriodicOrbit.adjointSol_def, toPeriodicOrbit_hopfHyperbolicOrbit,
    fundMatInv_hopfPeriodicOrbit]
  ext i; fin_cases i <;>
    simp [hopfFundMatInv_def, hopfHyperbolicOrbit, hopfW_def, e2₀, e2₁,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Projection matrix `(566)`:
$Q(t) = \begin{pmatrix}\cos^2 2\pi t & \cos 2\pi t \sin 2\pi t \\
\cos 2\pi t \sin 2\pi t & \sin^2 2\pi t\end{pmatrix}$. -/
theorem proj_hopfHyperbolicOrbit (t : ℝ) :
    hopfHyperbolicOrbit.proj t =
      Matrix.of ![![Real.cos (2 * Real.pi * t) ^ 2,
          Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)],
        ![Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t),
          Real.sin (2 * Real.pi * t) ^ 2]] := by
  rw [hopfHyperbolicOrbit.proj_eq_sub_outer t, toPeriodicOrbit_hopfHyperbolicOrbit,
    hopfPeriodicOrbit_f, hopfPeriodicOrbit_γ, hopfVecField_hopfGamma,
    adjointSol_hopfHyperbolicOrbit]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.vecMulVec_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, e2₀, e2₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination -hcs
  · ring
  · ring
  · linear_combination -hcs

/-- Transversal exponential stability of `hopfHyperbolicOrbit`. -/
theorem isTransversallyStable_hopfHyperbolicOrbit :
    hopfHyperbolicOrbit.IsTransversallyStable := by
  rw [hopfHyperbolicOrbit.isTransversallyStable_def]
  refine ⟨1, zero_lt_one, (4 * Real.pi)⁻¹, inv_pos.mpr (by positivity), fun k ↦ ?_⟩
  have hXk : hopfHyperbolicOrbit.fundMat k =
      Matrix.of ![![Real.exp (-4 * Real.pi * k), 0], ![0, 1]] := by
    rw [toPeriodicOrbit_hopfHyperbolicOrbit, fundMat_hopfPeriodicOrbit]
    have hc : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi k
    have hs : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hopfFundMat_def, hc, hs]
  have hdiff : hopfHyperbolicOrbit.fundMat k -
      Matrix.vecMulVec (hopfHyperbolicOrbit.f (hopfHyperbolicOrbit.γ 0)).ofLp
        hopfHyperbolicOrbit.w.ofLp =
      Matrix.of ![![Real.exp (-4 * Real.pi * k), 0], ![0, 0]] := by
    rw [hXk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hopfHyperbolicOrbit, hopfVecField_hopfGamma, hopfW_def, e2₀, e2₁]
  rw [hdiff, one_mul, div_inv_eq_mul, show -(k : ℝ) * (4 * Real.pi) = -4 * Real.pi * k by ring]
  refine linfty_opNorm_fin2_le (Real.exp_pos _).le ?_ ?_
  · simp [abs_of_pos (Real.exp_pos _)]
  · simp [(Real.exp_pos _).le]

/-- Noise matrix `(583)` for Example 1: $F(x) = (x_1 x_2, x_2^2)^{\mathsf{T}}$. -/
noncomputable def hopfNoiseF (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![p2₀ x * p2₁ x], ![p2₁ x * p2₁ x]]

/-- Explicit definition of `hopfNoiseF`. -/
theorem hopfNoiseF_def (x : EuclideanSpace ℝ (Fin 2)) :
    hopfNoiseF x = Matrix.of ![![p2₀ x * p2₁ x], ![p2₁ x * p2₁ x]] := by rfl

/-- Continuity of `hopfNoiseF`. -/
theorem continuous_hopfNoiseF : Continuous hopfNoiseF := by
  rw [continuous_matrix_iff']
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [hopfNoiseF_def, Matrix.of_apply] <;> fun_prop

/-- Explicit back-propagated diffusion $G(s) = X^{-1}(s) F(\gamma(s)) =
(e^{4\pi s} \sin 2\pi s, 0)^{\mathsf{T}}$ for `hopfNoiseF`. -/
theorem noiseG_hopfNoiseF (s : ℝ) :
    hopfPeriodicOrbit.noiseG hopfNoiseF s =
      Matrix.of ![![Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s)], ![0]] := by
  rw [PeriodicOrbit.noiseG_def, fundMatInv_hopfPeriodicOrbit, hopfPeriodicOrbit_γ]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hopfFundMatInv_def, hopfNoiseF_def,
      hopfGamma_def, e2₀, e2₁, p2₀, p2₁, PiLp.proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s)) * hcs
  · ring

/-- Explicit scalar integral `(587)`:
$\mathcal{I}(t) = \frac{e^{8\pi t}(5 - 4\cos 4\pi t - 2\sin 4\pi t) - 1}{40}$. -/
noncomputable def hopfIntegralCalI (t : ℝ) : ℝ :=
  (Real.exp (8 * Real.pi * t) *
    (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) - 1) / 40

/-- Explicit definition of `hopfIntegralCalI`. -/
theorem hopfIntegralCalI_def (t : ℝ) :
    hopfIntegralCalI t =
      (Real.exp (8 * Real.pi * t) *
        (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) - 1) / 40 := by rfl

/-- Initial value $\mathcal{I}(0) = 0$. -/
@[simp] theorem hopfIntegralCalI_zero : hopfIntegralCalI 0 = 0 := by
  simp [hopfIntegralCalI_def]; ring

/-- Single-period value $\mathcal{I}(1) = (e^{8\pi} - 1) / 40$. -/
theorem hopfIntegralCalI_one : hopfIntegralCalI 1 = (Real.exp (8 * Real.pi) - 1) / 40 := by
  have hc : Real.cos (4 * Real.pi) = 1 := by
    simpa [show (4 : ℝ) * Real.pi = (2 : ℕ) * (2 * Real.pi) by ring] using
      Real.cos_nat_mul_two_pi 2
  have hs : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  simp [hopfIntegralCalI_def, hc, hs]; ring

private theorem hasDerivAt_hopfIntegralCalI (t : ℝ) :
    HasDerivAt hopfIntegralCalI (2 * Real.pi * Real.exp (8 * Real.pi * t) *
      Real.sin (2 * Real.pi * t) ^ 2) t := by
  have he := hasDerivAt_exp_mul (8 * Real.pi) t
  have hc := hasDerivAt_cos_mul (4 * Real.pi) t
  have hs := hasDerivAt_sin_mul (4 * Real.pi) t
  have hf : HasDerivAt (fun s ↦ 5 - 4 * Real.cos (4 * Real.pi * s) -
      2 * Real.sin (4 * Real.pi * s))
      (16 * Real.pi * Real.sin (4 * Real.pi * t) - 8 * Real.pi * Real.cos (4 * Real.pi * t)) t := by
    refine (((hasDerivAt_const t (5 : ℝ)).sub (hc.const_mul 4)).sub (hs.const_mul 2)).congr_deriv ?_
    ring
  rw [show hopfIntegralCalI = fun s ↦ (Real.exp (8 * Real.pi * s) *
      (5 - 4 * Real.cos (4 * Real.pi * s) - 2 * Real.sin (4 * Real.pi * s)) - 1) / 40 from
    funext hopfIntegralCalI_def]
  refine (((he.mul hf).sub_const 1).div_const 40).congr_deriv ?_
  have hcos4 : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
    rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [hcos4]; ring

/-- Projected Gramian identity `(570)` with explicit `(587)` for `hopfNoiseF`:
$T Q(0)\left(\int_0^t G(s) G^{\mathsf{T}}(s)\,\mathrm{d}s\right) Q^{\mathsf{T}}(0) =
\mathrm{diag}(\mathcal{I}(t), 0)$. -/
theorem hopf_projected_gram_hopfNoiseF (t : ℝ) :
    hopfHyperbolicOrbit.T • (hopfHyperbolicOrbit.proj0 *
      (∫ s in (0 : ℝ)..t, hopfHyperbolicOrbit.noiseG hopfNoiseF s *
        (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) * hopfHyperbolicOrbit.proj0ᵀ) =
      Matrix.of ![![hopfIntegralCalI t, 0], ![0, 0]] := by
  have hg_eq : (fun s ↦ hopfHyperbolicOrbit.noiseG hopfNoiseF s *
      (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) =
      fun s ↦ Matrix.of ![![Real.exp (8 * Real.pi * s) * Real.sin (2 * Real.pi * s) ^ 2, 0],
        ![0, 0]] := by
    ext s i j
    rw [toPeriodicOrbit_hopfHyperbolicOrbit, noiseG_hopfNoiseF s]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · calc (Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s)) *
            (Real.exp (4 * Real.pi * s) * Real.sin (2 * Real.pi * s))
          = (Real.exp (4 * Real.pi * s) * Real.exp (4 * Real.pi * s)) *
              Real.sin (2 * Real.pi * s) ^ 2 := by ring
        _ = Real.exp (8 * Real.pi * s) * Real.sin (2 * Real.pi * s) ^ 2 := by
            rw [← Real.exp_add]; congr 2; ring
    · ring
    · ring
    · ring
  have hg_cont : Continuous (fun s ↦ hopfHyperbolicOrbit.noiseG hopfNoiseF s *
      (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) := by
    rw [hg_eq, continuous_matrix_iff']
    intro i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  have hint00 : (2 * Real.pi) * (∫ s in (0 : ℝ)..t,
      Real.exp (8 * Real.pi * s) * Real.sin (2 * Real.pi * s) ^ 2) = hopfIntegralCalI t := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_hopfIntegralCalI s)
      ((by fun_prop : Continuous fun s ↦ 2 * Real.pi * Real.exp (8 * Real.pi * s) *
        Real.sin (2 * Real.pi * s) ^ 2).intervalIntegrable 0 t)
    rw [hopfIntegralCalI_zero, sub_zero] at hftc
    exact (intervalIntegral.integral_congr fun s _ ↦ by ring).trans hftc
  have hint_mat : (∫ s in (0 : ℝ)..t, hopfHyperbolicOrbit.noiseG hopfNoiseF s *
      (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) 0 0 =
      ∫ s in (0 : ℝ)..t, Real.exp (8 * Real.pi * s) * Real.sin (2 * Real.pi * s) ^ 2 := by
    rw [intervalIntegral_matrix_apply' hg_cont 0 t 0 0]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hs00 := congrFun (congrFun (congrFun hg_eq s) 0) 0
    simpa using hs00
  have hT_eq : hopfHyperbolicOrbit.T = 2 * Real.pi := rfl
  rw [proj0_hopfHyperbolicOrbit, hT_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero]
    rw [hint_mat]
    exact hint00
  · ring
  · ring
  · ring

/-- Explicit single-period Gramian of `hopfNoiseF`:
$2\pi\,\mathcal{I}_{\mathrm{Gram}} = \mathrm{diag}(\mathcal{I}(1), 0)$. -/
theorem periodNoiseGram_hopfNoiseF :
    hopfHyperbolicOrbit.T • (hopfHyperbolicOrbit.proj0 *
      hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF * hopfHyperbolicOrbit.proj0ᵀ) =
      Matrix.of ![![hopfIntegralCalI 1, 0], ![0, 0]] := by
  simpa [PeriodicOrbit.periodNoiseGram_def] using hopf_projected_gram_hopfNoiseF 1

/-- Nonzero radial eigenvalue `(eq:eigenvalue)` (line 592) of the Hopf periodic covariance:
$\mu_{\mathrm{rad}}(t) = (5 - 4\cos 4\pi t - 2\sin 4\pi t) / 40$. -/
noncomputable def hopfEigenvalue (t : ℝ) : ℝ :=
  (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) / 40

/-- Explicit definition of `hopfEigenvalue`. -/
theorem hopfEigenvalue_def (t : ℝ) :
    hopfEigenvalue t = (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) / 40 :=
  by rfl

/-- Strict positivity of `hopfEigenvalue t` for all $t \in \mathbb{R}$. -/
theorem hopfEigenvalue_pos (t : ℝ) : 0 < hopfEigenvalue t := by
  rw [hopfEigenvalue_def]
  have hsq : (4 * Real.cos (4 * Real.pi * t) + 2 * Real.sin (4 * Real.pi * t)) ^ 2 ≤ 20 := by
    have hcs := Real.cos_sq_add_sin_sq (4 * Real.pi * t)
    nlinarith [sq_nonneg (2 * Real.cos (4 * Real.pi * t) - 4 * Real.sin (4 * Real.pi * t))]
  have hlt : 4 * Real.cos (4 * Real.pi * t) + 2 * Real.sin (4 * Real.pi * t) < 5 := by
    nlinarith
  linarith

/-- Explicit stationary initial covariance `stationaryInitCov hopfNoiseF b` for Example 1:
$C(0) = \mathrm{diag}\bigl(\mathcal{I}(1)/(e^{8\pi} - 1),\, b\bigr) = \mathrm{diag}(1/40, b)$. -/
theorem stationaryInitCov_hopfHyperbolicOrbit (b : ℝ) :
    hopfHyperbolicOrbit.stationaryInitCov hopfNoiseF b =
      Matrix.of ![![hopfIntegralCalI 1 / (Real.exp (8 * Real.pi) - 1), 0], ![0, b]] := by
  have hpos : 0 < Real.exp (8 * Real.pi) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 8 * Real.pi by positivity)]
  have hterm (k : ℕ) :
      hopfHyperbolicOrbit.T • (hopfHyperbolicOrbit.proj0 *
        hopfHyperbolicOrbit.fundMat (k + 1 : ℕ) * hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
        (hopfHyperbolicOrbit.fundMat (k + 1 : ℕ))ᵀ * hopfHyperbolicOrbit.proj0ᵀ) =
        (Real.exp (-8 * Real.pi) * Real.exp (-8 * Real.pi) ^ k) •
          Matrix.of ![![hopfIntegralCalI 1, 0], ![0, 0]] := by
    have hXk : hopfHyperbolicOrbit.fundMat (k + 1 : ℕ) =
        Matrix.of ![![Real.exp (-4 * Real.pi * (k + 1 : ℕ)), 0], ![0, 1]] := by
      rw [toPeriodicOrbit_hopfHyperbolicOrbit, fundMat_hopfPeriodicOrbit]
      have hc : Real.cos (2 * Real.pi * ((k : ℝ) + 1)) = 1 := by
        have h1 := Real.cos_nat_mul_two_pi (k + 1)
        simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h1
      have hs : Real.sin (2 * Real.pi * ((k : ℝ) + 1)) = 0 := by
        rw [show 2 * Real.pi * ((k : ℝ) + 1) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * (k + 1))
      ext i j; fin_cases i <;> fin_cases j <;> simp [hopfFundMat_def, hc, hs]
    have hcomm : hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat (k + 1 : ℕ) =
        Real.exp (-4 * Real.pi * (k + 1 : ℕ)) • hopfHyperbolicOrbit.proj0 := by
      rw [proj0_hopfHyperbolicOrbit, hXk]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hcommT : (hopfHyperbolicOrbit.fundMat (k + 1 : ℕ))ᵀ * hopfHyperbolicOrbit.proj0ᵀ =
        Real.exp (-4 * Real.pi * (k + 1 : ℕ)) • hopfHyperbolicOrbit.proj0ᵀ := by
      rw [← Matrix.transpose_mul, hcomm, Matrix.transpose_smul]
    have hexp : Real.exp (-4 * Real.pi * (k + 1 : ℕ)) * Real.exp (-4 * Real.pi * (k + 1 : ℕ)) =
        Real.exp (-8 * Real.pi) * Real.exp (-8 * Real.pi) ^ k := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc hopfHyperbolicOrbit.T • (hopfHyperbolicOrbit.proj0 *
            hopfHyperbolicOrbit.fundMat (k + 1 : ℕ) *
            hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
            (hopfHyperbolicOrbit.fundMat (k + 1 : ℕ))ᵀ * hopfHyperbolicOrbit.proj0ᵀ)
        = hopfHyperbolicOrbit.T • ((hopfHyperbolicOrbit.proj0 *
            hopfHyperbolicOrbit.fundMat (k + 1 : ℕ)) *
            hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
            ((hopfHyperbolicOrbit.fundMat (k + 1 : ℕ))ᵀ * hopfHyperbolicOrbit.proj0ᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = (Real.exp (-4 * Real.pi * (k + 1 : ℕ)) * Real.exp (-4 * Real.pi * (k + 1 : ℕ))) •
            (hopfHyperbolicOrbit.T • (hopfHyperbolicOrbit.proj0 *
              hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF * hopfHyperbolicOrbit.proj0ᵀ)) := by
          rw [hcomm, hcommT]
          ext i j
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = _ := by rw [hexp, periodNoiseGram_hopfNoiseF]
  have hgeom : (∑' k : ℕ, Real.exp (-8 * Real.pi) * Real.exp (-8 * Real.pi) ^ k) =
      (Real.exp (8 * Real.pi) - 1)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))]
    have hmul : Real.exp (8 * Real.pi) * Real.exp (-(8 * Real.pi)) = 1 := by
      rw [← Real.exp_add]; simp
    have hne1 : 1 - Real.exp (-(8 * Real.pi)) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (show -(8 * Real.pi) < 0 by linarith [Real.pi_pos])]
    rw [show (-8 * Real.pi : ℝ) = -(8 * Real.pi) by ring]
    field_simp [hne1, hpos.ne']
    linear_combination hmul
  have hsum : hopfHyperbolicOrbit.T • ∑' k : ℕ,
      (hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat (k + 1 : ℕ) *
        hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
        (hopfHyperbolicOrbit.fundMat (k + 1 : ℕ))ᵀ * hopfHyperbolicOrbit.proj0ᵀ) =
      Matrix.of ![![hopfIntegralCalI 1 / (Real.exp (8 * Real.pi) - 1), 0], ![0, 0]] := by
    rw [← (hopfHyperbolicOrbit.summable_stationarySeries
      isTransversallyStable_hopfHyperbolicOrbit hopfNoiseF).tsum_const_smul
      hopfHyperbolicOrbit.T]
    simp_rw [hterm]
    rw [((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _).tsum_smul_const, hgeom]
    ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]
  rw [HyperbolicPeriodicOrbit.stationaryInitCov_def, hsum]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hopfHyperbolicOrbit, hopfVecField_hopfGamma, e2₀, e2₁]

/-- Explicit periodic covariance family `(573)–(576)` for Example 1:
$C(t) = e^{-8\pi t}\left(\mathcal{I}(t) + \frac{\mathcal{I}(1)}{e^{8\pi} - 1}\right) Q(t) +
b\,f(\gamma(t)) f(\gamma(t))^{\mathsf{T}}$. -/
theorem covEvol_stationaryInitCov_hopfHyperbolicOrbit (b t : ℝ) :
    hopfHyperbolicOrbit.covEvol hopfNoiseF (hopfHyperbolicOrbit.stationaryInitCov hopfNoiseF b) t =
      (Real.exp (-8 * Real.pi * t) *
        (hopfIntegralCalI t + hopfIntegralCalI 1 / (Real.exp (8 * Real.pi) - 1))) •
          hopfHyperbolicOrbit.proj t +
        b • Matrix.of ![![Real.sin (2 * Real.pi * t) ^ 2,
            -(Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))],
          ![-(Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)),
            Real.cos (2 * Real.pi * t) ^ 2]] := by
  have hQX : hopfHyperbolicOrbit.proj t * hopfHyperbolicOrbit.fundMat t =
      hopfHyperbolicOrbit.fundMat t * hopfHyperbolicOrbit.proj0 :=
    (hopfHyperbolicOrbit.fundMat_mul_proj0 t).symm
  have hQXt : (hopfHyperbolicOrbit.fundMat t)ᵀ * (hopfHyperbolicOrbit.proj t)ᵀ =
      hopfHyperbolicOrbit.proj0ᵀ * (hopfHyperbolicOrbit.fundMat t)ᵀ := by
    rw [← Matrix.transpose_mul, hQX, Matrix.transpose_mul]
  have hcov : hopfHyperbolicOrbit.covEvol hopfNoiseF
      (hopfHyperbolicOrbit.stationaryInitCov hopfNoiseF b) t =
      hopfHyperbolicOrbit.fundMat t *
        (hopfHyperbolicOrbit.stationaryInitCov hopfNoiseF b +
          Matrix.of ![![hopfIntegralCalI t, 0], ![0, 0]]) *
        (hopfHyperbolicOrbit.fundMat t)ᵀ := by
    rw [HyperbolicPeriodicOrbit.covEvol_def, ← hopf_projected_gram_hopfNoiseF t,
      show hopfHyperbolicOrbit.proj t * hopfHyperbolicOrbit.fundMat t *
          (∫ s in (0 : ℝ)..t, hopfHyperbolicOrbit.noiseG hopfNoiseF s *
            (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) *
          (hopfHyperbolicOrbit.fundMat t)ᵀ * (hopfHyperbolicOrbit.proj t)ᵀ =
        hopfHyperbolicOrbit.fundMat t * (hopfHyperbolicOrbit.proj0 *
          (∫ s in (0 : ℝ)..t, hopfHyperbolicOrbit.noiseG hopfNoiseF s *
            (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) * hopfHyperbolicOrbit.proj0ᵀ) *
          (hopfHyperbolicOrbit.fundMat t)ᵀ by
      calc _ = (hopfHyperbolicOrbit.proj t * hopfHyperbolicOrbit.fundMat t) *
              (∫ s in (0 : ℝ)..t, hopfHyperbolicOrbit.noiseG hopfNoiseF s *
                (hopfHyperbolicOrbit.noiseG hopfNoiseF s)ᵀ) *
              ((hopfHyperbolicOrbit.fundMat t)ᵀ * (hopfHyperbolicOrbit.proj t)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQX, hQXt]; simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcov, stationaryInitCov_hopfHyperbolicOrbit, toPeriodicOrbit_hopfHyperbolicOrbit,
    fundMat_hopfPeriodicOrbit, proj_hopfHyperbolicOrbit]
  have hexp : Real.exp (-4 * Real.pi * t) * Real.exp (-4 * Real.pi * t) =
      Real.exp (-8 * Real.pi * t) := by
    rw [← Real.exp_add]; congr 1; ring
  set C_rad := hopfIntegralCalI t + hopfIntegralCalI 1 / (Real.exp (8 * Real.pi) - 1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hopfFundMat_def, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
  · linear_combination (C_rad * Real.cos (2 * Real.pi * t) ^ 2) * hexp
  · linear_combination (C_rad * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)) * hexp
  · linear_combination (C_rad * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)) * hexp
  · linear_combination (C_rad * Real.sin (2 * Real.pi * t) ^ 2) * hexp

/-- Exact periodic covariance `(eq:eigenvalue)` for Example 1:
$C_{\mathrm{per}}(t) = \frac{5 - 4\cos 4\pi t - 2\sin 4\pi t}{40}\, Q(t)$. -/
theorem periodicCov_hopfHyperbolicOrbit (t : ℝ) :
    hopfHyperbolicOrbit.periodicCov hopfNoiseF t =
      hopfEigenvalue t • hopfHyperbolicOrbit.proj t := by
  rw [HyperbolicPeriodicOrbit.periodicCov_def, covEvol_stationaryInitCov_hopfHyperbolicOrbit,
    zero_smul, add_zero]
  congr 1
  have hpos : 0 < Real.exp (8 * Real.pi) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 8 * Real.pi by positivity)]
  have hexp : Real.exp (-8 * Real.pi * t) * Real.exp (8 * Real.pi * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hopfIntegralCalI_def, hopfIntegralCalI_one, hopfEigenvalue_def]
  have hfrac : (Real.exp (8 * Real.pi) - 1) / 40 / (Real.exp (8 * Real.pi) - 1) = 1 / 40 := by
    field_simp [hpos.ne']
  rw [hfrac]
  calc Real.exp (-8 * Real.pi * t) *
        ((Real.exp (8 * Real.pi * t) *
          (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) - 1) / 40 + 1 / 40)
      = (Real.exp (-8 * Real.pi * t) * Real.exp (8 * Real.pi * t)) *
          ((5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) / 40) := by ring
    _ = (5 - 4 * Real.cos (4 * Real.pi * t) - 2 * Real.sin (4 * Real.pi * t)) / 40 := by
        rw [hexp, one_mul]

/-- Radial eigenvector identity `(581)` & `(eq:eigenvalue)`:
$C_{\mathrm{per}}(t) (\cos 2\pi t, \sin 2\pi t)^{\mathsf{T}} =
\mu_{\mathrm{rad}}(t) (\cos 2\pi t, \sin 2\pi t)^{\mathsf{T}}$. -/
theorem periodicCov_hopf_mulVec_radial (t : ℝ) :
    hopfHyperbolicOrbit.periodicCov hopfNoiseF t *ᵥ (hopfGamma t).ofLp =
      hopfEigenvalue t • (hopfGamma t).ofLp := by
  rw [periodicCov_hopfHyperbolicOrbit, Matrix.smul_mulVec]
  congr 1
  rw [proj_hopfHyperbolicOrbit]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hopfGamma_def, e2₀, e2₁,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination Real.cos (2 * Real.pi * t) * hcs
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hopfGamma_def, e2₀, e2₁,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination Real.sin (2 * Real.pi * t) * hcs

/-- Tangential null-eigenvector identity `(581)`:
$C_{\mathrm{per}}(t) (-\sin 2\pi t, \cos 2\pi t)^{\mathsf{T}} = 0$. -/
theorem periodicCov_hopf_mulVec_tangent (t : ℝ) :
    hopfHyperbolicOrbit.periodicCov hopfNoiseF t *ᵥ
      (hopfHyperbolicOrbit.adjointSol t).ofLp = 0 := by
  rw [periodicCov_hopfHyperbolicOrbit, Matrix.smul_mulVec, proj_hopfHyperbolicOrbit,
    adjointSol_hopfHyperbolicOrbit]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, e2₀, e2₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply] <;>
    ring

/-- Instantiation of `rescaledCov_ouTransversalProcess` on the canonical `1`-dimensional Wiener
space `MultiWienerSpace (Fin 1)` for Example 1: initializing the transversal OU process at
$x_0 \equiv (\sigma / \sqrt{40})\,(1, 0)^{\mathsf{T}}$ produces exact rescaled covariance
`hopfEigenvalue τ • hopfHyperbolicOrbit.proj τ`. -/
theorem rescaledCov_hopf_wiener {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ≥0) :
    (1 / σ ^ 2) • (∫ ω : MultiWienerSpace (Fin 1),
      Matrix.vecMulVec
        (hopfHyperbolicOrbit.ouTransversalProcess
          (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)) hopfNoiseF σ
          (fun _ ↦ (σ / Real.sqrt 40) • e2₀) τ ω).ofLp
        (hopfHyperbolicOrbit.ouTransversalProcess
          (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)) hopfNoiseF σ
          (fun _ ↦ (σ / Real.sqrt 40) • e2₀) τ ω).ofLp ∂(piGluedWienerMeasure (Fin 1))) =
      hopfEigenvalue τ • hopfHyperbolicOrbit.proj τ := by
  have hc : ∀ j : Fin 1, ∀ᵐ ω ∂(piGluedWienerMeasure (Fin 1)),
      Continuous (fun t ↦ piGluedWienerProcess (Fin 1) j t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 1)).ae_continuous
  have hres := hopfHyperbolicOrbit.rescaledCov_ouTransversalProcess
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)) hc continuous_hopfNoiseF hσ
    stronglyMeasurable_const (memLp_const ((σ / Real.sqrt 40) • e2₀)) τ
  rw [hres, ← periodicCov_hopfHyperbolicOrbit τ, HyperbolicPeriodicOrbit.periodicCov_def]
  congr 1
  rw [MeasureTheory.integral_const, probReal_univ, one_smul,
    stationaryInitCov_hopfHyperbolicOrbit 0, hopfIntegralCalI_one]
  have hpos : 0 < Real.exp (8 * Real.pi) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 8 * Real.pi by positivity)]
  have hfrac : (Real.exp (8 * Real.pi) - 1) / 40 / (Real.exp (8 * Real.pi) - 1) = 1 / 40 := by
    field_simp [hpos.ne']
  have hsq40 : Real.sqrt 40 ^ 2 = 40 := Real.sq_sqrt (by norm_num)
  rw [hfrac]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e2₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · calc (1 / σ ^ 2) * (σ / Real.sqrt 40 * 1 * (σ / Real.sqrt 40 * 1))
        = (σ ^ 2 / σ ^ 2) / Real.sqrt 40 ^ 2 := by ring
      _ = 1 / 40 := by rw [div_self (pow_ne_zero 2 hσ), hsq40]
  · ring
  · ring
  · ring

end HopfExample

/-! ### Part 2: Corollary 2.16 Erratum Counterexamples -/

section Corollary216Errata

/-- Repaired Corollary 2.16 holds on `hopfHyperbolicOrbit` with period factor $T = 2\pi$. -/
theorem hopf_borderedLyapunovMat_inv_mulVec_periodicCov :
    hopfHyperbolicOrbit.borderedLyapunovMat⁻¹ *ᵥ
      Sum.elim (vecMat (hopfHyperbolicOrbit.T •
        (hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat 1 *
          hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
          (hopfHyperbolicOrbit.fundMat 1)ᵀ * hopfHyperbolicOrbit.proj0ᵀ))) 0 =
      Sum.elim (vecMat (hopfHyperbolicOrbit.periodicCov hopfNoiseF 0)) 0 :=
  hopfHyperbolicOrbit.borderedLyapunovMat_inv_mulVec_periodicCov
    isTransversallyStable_hopfHyperbolicOrbit continuous_hopfNoiseF

/-- **Corollary 2.16 `(531)` erratum counterexample**: on `hopfHyperbolicOrbit` with `hopfNoiseF`,
omitting the period factor $T = 2\pi$ from the RHS of `(531)` fails to recover
$C_{\mathrm{per}}(0)$, both in the unbordered Kronecker equation and under multiplication by
`borderedLyapunovMat⁻¹`. -/
theorem hopf_corollary_2_16_missing_T_counterexample :
    (1 - hopfHyperbolicOrbit.fundMat 1 ⊗ₖ hopfHyperbolicOrbit.fundMat 1) *ᵥ
        vecMat (hopfHyperbolicOrbit.periodicCov hopfNoiseF 0) ≠
      vecMat (hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat 1 *
        hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
        (hopfHyperbolicOrbit.fundMat 1)ᵀ * hopfHyperbolicOrbit.proj0ᵀ) ∧
    hopfHyperbolicOrbit.borderedLyapunovMat⁻¹ *ᵥ
      Sum.elim (vecMat (hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat 1 *
        hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
        (hopfHyperbolicOrbit.fundMat 1)ᵀ * hopfHyperbolicOrbit.proj0ᵀ)) 0 ≠
      Sum.elim (vecMat (hopfHyperbolicOrbit.periodicCov hopfNoiseF 0)) 0 := by
  set B := hopfHyperbolicOrbit.proj0 * hopfHyperbolicOrbit.fundMat 1 *
    hopfHyperbolicOrbit.periodNoiseGram hopfNoiseF *
    (hopfHyperbolicOrbit.fundMat 1)ᵀ * hopfHyperbolicOrbit.proj0ᵀ
  have hC0_00 : hopfHyperbolicOrbit.periodicCov hopfNoiseF 0 0 0 = 1 / 40 := by
    rw [periodicCov_hopfHyperbolicOrbit 0, hopfEigenvalue_def, proj_hopfHyperbolicOrbit 0]
    simp; ring
  have hT_ne_one : hopfHyperbolicOrbit.T ≠ 1 := by
    change 2 * Real.pi ≠ 1
    linarith [Real.two_le_pi]
  have hfixed : hopfHyperbolicOrbit.periodicCov hopfNoiseF 0 -
      hopfHyperbolicOrbit.fundMat 1 * hopfHyperbolicOrbit.periodicCov hopfNoiseF 0 *
        (hopfHyperbolicOrbit.fundMat 1)ᵀ = hopfHyperbolicOrbit.T • B := by
    have h1 := hopfHyperbolicOrbit.covEvol_natCast_succ continuous_hopfNoiseF
      (hopfHyperbolicOrbit.stationaryInitCov hopfNoiseF 0) 0
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero,
      HyperbolicPeriodicOrbit.covEvol_zero] at h1
    rw [hopfHyperbolicOrbit.covEvol_stationaryInitCov_one
      isTransversallyStable_hopfHyperbolicOrbit continuous_hopfNoiseF 0] at h1
    rw [HyperbolicPeriodicOrbit.periodicCov_def, HyperbolicPeriodicOrbit.covEvol_zero]
    nth_rw 1 [h1]; exact add_sub_cancel_left _ _
  have hB00_ne : B 0 0 ≠ 0 := by
    have h00 := congrFun (congrFun hfixed 0) 0
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, toPeriodicOrbit_hopfHyperbolicOrbit,
      fundMat_one_hopfPeriodicOrbit] at h00
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, hC0_00] at h00
    intro hB0; rw [hB0, mul_zero] at h00
    have hexp_lt : Real.exp (-4 * Real.pi) ^ 2 < 1 := by
      nlinarith [Real.exp_pos (-4 * Real.pi),
        Real.exp_lt_one_iff.mpr (show -4 * Real.pi < 0 by linarith [Real.pi_pos])]
    nlinarith
  have h1 : (1 - hopfHyperbolicOrbit.fundMat 1 ⊗ₖ hopfHyperbolicOrbit.fundMat 1) *ᵥ
      vecMat (hopfHyperbolicOrbit.periodicCov hopfNoiseF 0) ≠ vecMat B := by
    intro heq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, kronecker_mulVec_vecMat] at heq
    have h00 := congrFun heq (0, 0)
    simp only [Pi.sub_apply, vecMat_def] at h00
    have hTB : (hopfHyperbolicOrbit.T • B) 0 0 = B 0 0 := by
      rw [← hfixed, Matrix.sub_apply]; exact h00
    rw [Matrix.smul_apply, smul_eq_mul] at hTB
    exact hT_ne_one (mul_right_cancel₀ hB00_ne (hTB.trans (one_mul _).symm))
  have h2 : hopfHyperbolicOrbit.borderedLyapunovMat⁻¹ *ᵥ Sum.elim (vecMat B) 0 ≠
      Sum.elim (vecMat (hopfHyperbolicOrbit.periodicCov hopfNoiseF 0)) 0 := by
    intro heq
    have hrep := hopf_borderedLyapunovMat_inv_mulVec_periodicCov
    have hTB_vec : Sum.elim (vecMat (hopfHyperbolicOrbit.T • B)) (0 : Unit → ℝ) =
        hopfHyperbolicOrbit.T • Sum.elim (vecMat B) (0 : Unit → ℝ) := by
      ext x; rcases x with ⟨i, j⟩ | ⟨⟩ <;> simp [vecMat_def]
    rw [hTB_vec, Matrix.mulVec_smul, heq] at hrep
    have h00 := congrFun hrep (Sum.inl (0, 0))
    simp only [Pi.smul_apply, Sum.elim_inl, vecMat_def, smul_eq_mul, hC0_00] at h00
    exact hT_ne_one
      (mul_right_cancel₀ (by norm_num : (1 / 40 : ℝ) ≠ 0) (h00.trans (one_mul _).symm))
  exact ⟨h1, h2⟩

/-- **Corollary 2.16 `(535)` dimension mismatch**: the identity block written as $I_{2n}$ in
`(535)` coincides with the true Kronecker block size $I_{n^2}$ if and only if $n \in \{0, 2\}$;
in particular, it fails for $n = 3$ ($3^2 = 9 \neq 6 = 2 \cdot 3$) and every $n \ge 3$. -/
theorem corollary_2_16_identity_dim_mismatch :
    (∀ n : ℕ, n ^ 2 = 2 * n ↔ n = 0 ∨ n = 2) ∧ (3 : ℕ) ^ 2 ≠ 2 * 3 := by
  refine ⟨fun n ↦ ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩, by norm_num⟩
  have hmul : n * n = n * 2 := by simpa [sq, mul_comm] using h
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr (mul_left_cancel₀ hn hmul)

end Corollary216Errata

end Papers.arxiv_2404_13429
