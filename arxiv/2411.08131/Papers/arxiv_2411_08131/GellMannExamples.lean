module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "On some states
   minimizing uncertainty relations: A new look at these relations", arXiv:2411.08131 (v6),
   https://arxiv.org/abs/2411.08131v6, DOI: https://doi.org/10.1142/S0217732326501063. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2411_08131.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger

/-!
# Section 3: Gell–Mann Matrix Examples on Qutrit Space $\mathbb{C}^3$

This module formalizes Section 3 of Krzysztof Urbanowski's *"On some states minimizing
uncertainty relations: A new look at these relations"* (`arXiv:2411.08131v6`), working on
the qutrit Hilbert space `EuclideanSpace ℂ (Fin 3)` with the Gell–Mann operators $\lambda_3$,
$\lambda_4$, and $\lambda_5$:

1. The Gell–Mann matrices `gellMann3Mat`, `gellMann4Mat`, `gellMann5Mat` and linear operators
   `gellMann3Op`, `gellMann4Op`, `gellMann5Op`, verifying symmetry and the commutation
   relation $[\lambda_3, \lambda_4] = -i \lambda_5 \ne 0$.
2. Example 1 (`phi1State a b`): the continuous two-parameter family of normalized states
   $|\phi_1\rangle = N^{-1}(a, b, 0)^{\mathsf{T}}$ ($a \ne 0$, $b \ne 0$) with non-vanishing
   standard deviations $\Delta_{\phi_1}\lambda_3 > 0$, $\Delta_{\phi_1}\lambda_4 > 0$, yet
   orthogonal fluctuations and vanishing complex correlation
   $\mathcal{C}_{\phi_1}(\lambda_3, \lambda_4) = 0$, placing
   $|\phi_1\rangle \in S_{\lambda_3\lambda_4}$.
3. Example 2 (`phi2State`): the normalized state $|\phi_2\rangle = 3^{-1/2}(1, 1, 1)^{\mathsf{T}}$
   for which the commutator expectation
   $\langle \phi_2 | [\lambda_3, \lambda_4] | \phi_2 \rangle = 0$
   vanishes (the Heisenberg–Robertson lower bound is $0$), while
   $\mathcal{C}_{\phi_2}(\lambda_3, \lambda_4) = \frac{1}{3} \ne 0$, giving
   $|\phi_2\rangle \in S_{[\lambda_3, \lambda_4]} \setminus S_{\lambda_3\lambda_4}$.

## Main declarations

- `Papers.arxiv_2411_08131.gellMann3Mat`, `Papers.arxiv_2411_08131.gellMann4Mat`,
  `Papers.arxiv_2411_08131.gellMann5Mat`: $3 \times 3$ complex Gell–Mann matrices.
- `Papers.arxiv_2411_08131.gellMann3Op`, `Papers.arxiv_2411_08131.gellMann4Op`,
  `Papers.arxiv_2411_08131.gellMann5Op`: corresponding symmetric operators on $\mathbb{C}^3$.
- `Papers.arxiv_2411_08131.commutatorOp_gellMann3Op_gellMann4Op`:
  $[\lambda_3, \lambda_4] = -i \lambda_5$.
- `Papers.arxiv_2411_08131.phi1State`: normalized qutrit family $|\phi_1\rangle$ of Example 1.
- `Papers.arxiv_2411_08131.phi1State_mem_zeroCorrelationStates`:
  $|\phi_1\rangle \in S_{\lambda_3\lambda_4}$ for all $a \ne 0$, $b \ne 0$.
- `Papers.arxiv_2411_08131.phi2State`: normalized qutrit state $|\phi_2\rangle$ of Example 2.
- `Papers.arxiv_2411_08131.complexCovariance_gellMann3Op_gellMann4Op_phi2State`:
  $\mathcal{C}_{\phi_2}(\lambda_3, \lambda_4) = \frac{1}{3}$.
- `Papers.arxiv_2411_08131.phi2State_mem_classicalCorrelationStates`,
  `Papers.arxiv_2411_08131.phi2State_not_mem_zeroCorrelationStates`: separation of
  $S_{[\lambda_3, \lambda_4]}$ from $S_{\lambda_3\lambda_4}$.

## Source correspondence

- `ku-09-2024-arx-6b-mpla-a-1a-rev1.tex` (`arXiv:2411.08131v6`,
  Section 3):
  - Eq. (18), lines 270–296: `gellMann3Mat`, `gellMann4Mat`, `gellMann5Mat`, `gellMann3Op`,
    `gellMann4Op`, `gellMann5Op`, `isSymmetric_gellMann3Op`, `isSymmetric_gellMann4Op`,
    `isSymmetric_gellMann5Op`, `commutatorOp_gellMann3Op_gellMann4Op`,
    `commutatorOp_gellMann3Op_gellMann4Op_ne_zero`
  - `\label{phi-l}`–`\label{R2-la}`: `phi1State`, `isNormalizedState_phi1State`,
    `deviationOp_gellMann3Op_phi1State`, `deviationOp_gellMann4Op_phi1State`,
    `complexCovariance_gellMann3Op_gellMann4Op_phi1State`,
    `phi1State_mem_zeroCorrelationStates`, `stdDev_mul_ge_zero_phi1State`
  - `\label{phi-2-lambda}`–`\label{dl-dl-2}`: `phi2State`, `isNormalizedState_phi2State`,
    `complexExpectation_gellMann5Op_phi2State`,
    `inner_commutatorOp_gellMann3Op_gellMann4Op_phi2State`,
    `variance_gellMann3Op_phi2State`, `variance_gellMann4Op_phi2State`,
    `complexCovariance_gellMann3Op_gellMann4Op_phi2State`,
    `complexExpectation_gellMann3Op_comp_gellMann4Op_phi2State`,
    `quantumPearsonCoeff_gellMann3Op_gellMann4Op_phi2State_pos`,
    `stdDev_mul_ge_one_third_phi2State`, `phi2State_mem_classicalCorrelationStates`,
    `phi2State_not_mem_zeroCorrelationStates`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

open QuantumInformation

namespace Papers.arxiv_2411_08131

section GellMannMatrices

/-- The Gell–Mann matrix $\lambda_3 = \mathrm{diag}(1, -1, 0)$. -/
def gellMann3Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- The Gell–Mann matrix $\lambda_4$ with $(0,2)$ and $(2,0)$ entries equal to $1$. -/
def gellMann4Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 2 => 1
    | 2, 0 => 1
    | _, _ => 0

/-- The $3 \times 3$ Hermitian matrix $\lambda_5$ with $(0,2)$ entry $i$ and $(2,0)$ entry $-i$,
satisfying $[\lambda_3, \lambda_4] = -i\lambda_5$. -/
noncomputable def gellMann5Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 2 => Complex.I
    | 2, 0 => -Complex.I
    | _, _ => 0

/-- Definitional entry formula for `gellMann3Mat`. -/
lemma gellMann3Mat_def :
    gellMann3Mat = Matrix.of fun
      | (0 : Fin 3), (0 : Fin 3) => (1 : ℂ)
      | 1, 1 => -1
      | _, _ => 0 := by
  rfl

/-- Definitional entry formula for `gellMann4Mat`. -/
lemma gellMann4Mat_def :
    gellMann4Mat = Matrix.of fun
      | (0 : Fin 3), (2 : Fin 3) => (1 : ℂ)
      | 2, 0 => 1
      | _, _ => 0 := by
  rfl

/-- Definitional entry formula for `gellMann5Mat`. -/
lemma gellMann5Mat_def :
    gellMann5Mat = Matrix.of fun
      | (0 : Fin 3), (2 : Fin 3) => Complex.I
      | 2, 0 => -Complex.I
      | _, _ => 0 := by
  rfl

/-- The linear operator $\lambda_3$ on
$\mathbb{C}^3 = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,3)$. -/
noncomputable def gellMann3Op :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanLin gellMann3Mat

/-- The linear operator $\lambda_4$ on
$\mathbb{C}^3 = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,3)$. -/
noncomputable def gellMann4Op :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanLin gellMann4Mat

/-- The linear operator $\lambda_5$ on
$\mathbb{C}^3 = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,3)$. -/
noncomputable def gellMann5Op :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanLin gellMann5Mat

/-- Coordinate action of `gellMann3Op` on $\psi \in \mathbb{C}^3$. -/
@[simp, grind =]
lemma gellMann3Op_apply (ψ : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (gellMann3Op ψ).ofLp i = match i with | 0 => ψ.ofLp 0 | 1 => -ψ.ofLp 1 | 2 => 0 := by
  fin_cases i <;>
    simp [gellMann3Op, gellMann3Mat_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Coordinate action of `gellMann4Op` on $\psi \in \mathbb{C}^3$. -/
@[simp, grind =]
lemma gellMann4Op_apply (ψ : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (gellMann4Op ψ).ofLp i = match i with | 0 => ψ.ofLp 2 | 1 => 0 | 2 => ψ.ofLp 0 := by
  fin_cases i <;>
    simp [gellMann4Op, gellMann4Mat_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Coordinate action of `gellMann5Op` on $\psi \in \mathbb{C}^3$. -/
@[simp, grind =]
lemma gellMann5Op_apply (ψ : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (gellMann5Op ψ).ofLp i =
      match i with | 0 => Complex.I * ψ.ofLp 2 | 1 => 0 | 2 => -Complex.I * ψ.ofLp 0 := by
  fin_cases i <;>
    simp [gellMann5Op, gellMann5Mat_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- The Gell–Mann matrix $\lambda_3$ is Hermitian ($\lambda_3^\dagger = \lambda_3$). -/
lemma isHermitian_gellMann3Mat : gellMann3Mat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gellMann3Mat_def]

/-- The Gell–Mann matrix $\lambda_4$ is Hermitian ($\lambda_4^\dagger = \lambda_4$). -/
lemma isHermitian_gellMann4Mat : gellMann4Mat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gellMann4Mat_def]

/-- The Gell–Mann matrix $\lambda_5$ is Hermitian ($\lambda_5^\dagger = \lambda_5$). -/
lemma isHermitian_gellMann5Mat : gellMann5Mat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gellMann5Mat_def]

/-- The Gell–Mann operator $\lambda_3$ is symmetric (Hermitian). -/
lemma isSymmetric_gellMann3Op : gellMann3Op.IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, gellMann3Op_apply, RCLike.inner_apply]
  simp only [map_neg, map_zero, zero_mul, mul_zero]
  ring

/-- The Gell–Mann operator $\lambda_4$ is symmetric (Hermitian). -/
lemma isSymmetric_gellMann4Op : gellMann4Op.IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, gellMann4Op_apply, RCLike.inner_apply]
  simp only [map_zero, zero_mul, mul_zero]
  ring

/-- The Gell–Mann operator $\lambda_5$ is symmetric (Hermitian). -/
lemma isSymmetric_gellMann5Op : gellMann5Op.IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, gellMann5Op_apply, RCLike.inner_apply]
  simp only [map_mul, map_neg, map_zero, Complex.conj_I, zero_mul, mul_zero]
  ring

/-- Commutation relation $[\lambda_3, \lambda_4] = -i \lambda_5$. -/
theorem commutatorOp_gellMann3Op_gellMann4Op :
    commutatorOp gellMann3Op gellMann4Op = (-Complex.I) • gellMann5Op := by
  ext ψ i
  fin_cases i
  · simp [commutatorOp_apply]
    ring_nf
    simp
  · simp [commutatorOp_apply]
  · simp [commutatorOp_apply]
    ring_nf
    simp

/-- The Gell–Mann operators $\lambda_3$ and $\lambda_4$ do not commute:
$[\lambda_3, \lambda_4] \ne 0$. -/
theorem commutatorOp_gellMann3Op_gellMann4Op_ne_zero :
    commutatorOp gellMann3Op gellMann4Op ≠ 0 := by
  intro h
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have hval := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) ↦
    (T e2).ofLp 0) h
  simp [e2, commutatorOp_apply] at hval

/-- Heisenberg–Robertson inequality for the Gell–Mann operators $\lambda_3$ and $\lambda_4$
in any state $\psi \in \mathbb{C}^3$:
$\frac{1}{2}|\langle \psi | [\lambda_3, \lambda_4] | \psi \rangle| =
\frac{1}{2}|\langle \lambda_5 \rangle_\psi| \le
\Delta_\psi \lambda_3 \cdot \Delta_\psi \lambda_4$. -/
theorem heisenberg_robertson_gellMann3Op_gellMann4Op (ψ : EuclideanSpace ℂ (Fin 3)) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp gellMann3Op gellMann4Op ψ⟫_ℂ‖ =
        (1 / 2 : ℝ) * |expectationValue gellMann5Op ψ| ∧
      (1 / 2 : ℝ) * |expectationValue gellMann5Op ψ| ≤
        stdDev gellMann3Op ψ * stdDev gellMann4Op ψ := by
  have heq : (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp gellMann3Op gellMann4Op ψ⟫_ℂ‖ =
      (1 / 2 : ℝ) * |expectationValue gellMann5Op ψ| := by
    rw [commutatorOp_gellMann3Op_gellMann4Op, LinearMap.smul_apply, inner_smul_right,
      ← coe_expectationValue_of_isSymmetric isSymmetric_gellMann5Op ψ, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨heq, ?_⟩
  have h := heisenberg_stdDev_uncertainty (ψ := ψ)
    isSymmetric_gellMann3Op isSymmetric_gellMann4Op
  rwa [heq] at h

end GellMannMatrices

section ExamplePhi1

/-- The Euclidean normalization factor $N = \sqrt{|a|^2 + |b|^2}$ for the state $|\phi_1\rangle$. -/
noncomputable def phi1Norm (a b : ℂ) : ℝ :=
  Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- Definitional expansion of `phi1Norm`. -/
lemma phi1Norm_def (a b : ℂ) :
    phi1Norm a b = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rfl

/-- Evaluation lemma for `phi1Norm`. -/
@[simp, grind =]
lemma phi1Norm_apply (a b : ℂ) :
    phi1Norm a b = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rfl

/-- The normalization factor $N$ is strictly positive whenever $a \ne 0$ or $b \ne 0$. -/
lemma phi1Norm_pos {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < phi1Norm a b := by
  rw [phi1Norm_def, Real.sqrt_pos]
  rcases hab with ha | hb
  · have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    linarith [sq_nonneg ‖b‖]
  · have hb2 : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    linarith [sq_nonneg ‖a‖]

/-- Squared normalization factor: $N^2 = |a|^2 + |b|^2$. -/
lemma phi1Norm_sq (a b : ℂ) : phi1Norm a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [phi1Norm_def, Real.sq_sqrt]
  positivity

/-- The qutrit state $|\phi_1\rangle = N^{-1}(a, b, 0)^{\mathsf{T}} \in \mathbb{C}^3$. -/
noncomputable def phi1State (a b : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  ((phi1Norm a b : ℂ)⁻¹) • WithLp.toLp 2 (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => 0)

/-- Coordinate evaluation of `phi1State a b`. -/
@[simp, grind =]
lemma phi1State_apply (a b : ℂ) (i : Fin 3) :
    (phi1State a b).ofLp i =
      ((phi1Norm a b : ℂ)⁻¹) * (match i with | 0 => a | 1 => b | 2 => 0) := by
  fin_cases i <;> simp [phi1State]

private lemma norm_sq_vec_ab (a b : ℂ) :
    ‖WithLp.toLp (p := 2) (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => 0)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- For $a \ne 0$ or $b \ne 0$, $|\phi_1\rangle$ is a normalized state vector. -/
theorem isNormalizedState_phi1State {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsNormalizedState (phi1State a b) := by
  have hpos : 0 < phi1Norm a b := phi1Norm_pos hab
  rw [isNormalizedState_iff, phi1State, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos]
  have hnorm :
      ‖WithLp.toLp (p := 2) (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => 0)‖ =
        phi1Norm a b := by
    rw [phi1Norm_def, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec_ab]
  rw [hnorm, inv_mul_cancel₀ hpos.ne']

/-- Expectation value of $\lambda_3$ in $|\phi_1\rangle$:
$\langle \lambda_3 \rangle_{\phi_1} = (|a|^2 - |b|^2)/N^2$. -/
lemma expectationValue_gellMann3Op_phi1State (a b : ℂ) :
    expectationValue gellMann3Op (phi1State a b) =
      (‖a‖ ^ 2 - ‖b‖ ^ 2) / phi1Norm a b ^ 2 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [gellMann3Op_apply, phi1State_apply, RCLike.inner_apply, map_mul, map_inv₀,
    Complex.conj_ofReal, mul_zero, zero_mul, add_zero]
  have hn : ∀ z : ℂ,
      (((phi1Norm a b : ℂ)⁻¹) * z * (((phi1Norm a b : ℂ)⁻¹) * starRingEnd ℂ z)).re =
        (phi1Norm a b ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    intro z
    have heq : ((phi1Norm a b : ℂ)⁻¹) * z * (((phi1Norm a b : ℂ)⁻¹) * starRingEnd ℂ z) =
        (((phi1Norm a b ^ 2)⁻¹ : ℝ) : ℂ) * (z * starRingEnd ℂ z) := by
      push_cast
      ring
    rw [heq, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hneg : ∀ w : ℂ,
      (-(((phi1Norm a b : ℂ)⁻¹) * w) * (((phi1Norm a b : ℂ)⁻¹) * starRingEnd ℂ w)).re =
        -((phi1Norm a b ^ 2)⁻¹ * ‖w‖ ^ 2) := by
    intro w
    rw [neg_mul, Complex.neg_re, hn w]
  rw [Complex.add_re, hn a, hneg b]
  ring

/-- Expectation value of $\lambda_4$ in $|\phi_1\rangle$ vanishes. -/
lemma expectationValue_gellMann4Op_phi1State (a b : ℂ) :
    expectationValue gellMann4Op (phi1State a b) = 0 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Coordinate formula for $\delta_{\phi_1}\lambda_3|\phi_1\rangle$ when $a \ne 0$ or $b \ne 0$:
$N^{-3}(2|b|^2 a, -2|a|^2 b, 0)^{\mathsf{T}}$. -/
theorem deviationOp_gellMann3Op_phi1State {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (i : Fin 3) :
    (deviationOp gellMann3Op (phi1State a b) (phi1State a b)).ofLp i =
      (((phi1Norm a b : ℂ) ^ 3)⁻¹) *
        (match i with
        | 0 => 2 * (‖b‖ ^ 2 : ℂ) * a
        | 1 => -2 * (‖a‖ ^ 2 : ℂ) * b
        | 2 => 0) := by
  have hN : (phi1Norm a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phi1Norm_pos hab).ne'
  have hsq : (phi1Norm a b : ℂ) ^ 2 = (‖a‖ ^ 2 : ℂ) + (‖b‖ ^ 2 : ℂ) := by
    exact_mod_cast phi1Norm_sq a b
  simp only [deviationOp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gellMann3Op_apply,
    phi1State_apply, expectationValue_gellMann3Op_phi1State]
  fin_cases i
  · simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
    field_simp [hN]
    rw [hsq]
    ring
  · simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
    field_simp [hN]
    rw [hsq]
    ring
  · simp

/-- Coordinate formula for $\delta_{\phi_1}\lambda_4|\phi_1\rangle$:
$N^{-1}(0, 0, a)^{\mathsf{T}}$. -/
theorem deviationOp_gellMann4Op_phi1State (a b : ℂ) (i : Fin 3) :
    (deviationOp gellMann4Op (phi1State a b) (phi1State a b)).ofLp i =
      ((phi1Norm a b : ℂ)⁻¹) * (match i with | 0 => 0 | 1 => 0 | 2 => a) := by
  rw [deviationOp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gellMann4Op_apply,
    phi1State_apply, expectationValue_gellMann4Op_phi1State]
  fin_cases i <;> simp

/-- For $a \ne 0$ and $b \ne 0$, the standard deviation of $\lambda_3$ in $|\phi_1\rangle$ is
strictly positive: $0 < \Delta_{\phi_1}\lambda_3$. -/
theorem stdDev_gellMann3Op_phi1State_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < stdDev gellMann3Op (phi1State a b) := by
  rw [stdDev_apply, norm_pos_iff]
  intro h0
  have hc := congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) ↦ ψ.ofLp 0) h0
  rw [deviationOp_gellMann3Op_phi1State (Or.inl ha) 0] at hc
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at hc
  have hN : (phi1Norm a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phi1Norm_pos (Or.inl ha)).ne'
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hb2 : (‖b‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hb)).ne'
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 hN)) (mul_ne_zero (mul_ne_zero h2 hb2) ha) hc

/-- For $a \ne 0$, the standard deviation of $\lambda_4$ in $|\phi_1\rangle$ is strictly
positive: $0 < \Delta_{\phi_1}\lambda_4$. -/
theorem stdDev_gellMann4Op_phi1State_pos {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    0 < stdDev gellMann4Op (phi1State a b) := by
  rw [stdDev_apply, norm_pos_iff]
  intro h0
  have hc := congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) ↦ ψ.ofLp 2) h0
  rw [deviationOp_gellMann4Op_phi1State a b 2] at hc
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at hc
  have hN : (phi1Norm a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phi1Norm_pos (Or.inl ha)).ne'
  exact mul_ne_zero (inv_ne_zero hN) ha hc

/-- In the state $|\phi_1\rangle$ (for $a \ne 0$ or $b \ne 0$), the complex correlation
function vanishes: $\mathcal{C}_{\phi_1}(\lambda_3, \lambda_4) = 0$. -/
theorem complexCovariance_gellMann3Op_gellMann4Op_phi1State {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    complexCovariance gellMann3Op gellMann4Op (phi1State a b) = 0 := by
  rw [complexCovariance_eq_inner_deviationOp isSymmetric_gellMann3Op, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, deviationOp_gellMann3Op_phi1State hab,
    deviationOp_gellMann4Op_phi1State, mul_zero, zero_mul, map_zero, add_zero]

/-- For every $a \ne 0$ and $b \ne 0$, $|\phi_1\rangle \in S_{\lambda_3\lambda_4}$. -/
theorem phi1State_mem_zeroCorrelationStates {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phi1State a b ∈ zeroCorrelationStates gellMann3Op gellMann4Op := by
  refine (mem_zeroCorrelationStates_iff _ _ _).mpr ⟨isNormalizedState_phi1State (Or.inl ha),
    stdDev_gellMann3Op_phi1State_pos ha hb, stdDev_gellMann4Op_phi1State_pos ha b, ?_⟩
  rw [quantumPearsonCoeff_apply, complexCovariance_gellMann3Op_gellMann4Op_phi1State (Or.inl ha),
    norm_zero, zero_div]

/-- For $|\phi_1\rangle$ with $a \ne 0$ and $b \ne 0$, the uncertainty product satisfies
$0 \le \Delta_{\phi_1}\lambda_3 \cdot \Delta_{\phi_1}\lambda_4$ with both factors strictly
positive. -/
theorem stdDev_mul_ge_zero_phi1State {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ stdDev gellMann3Op (phi1State a b) * stdDev gellMann4Op (phi1State a b) ∧
      0 < stdDev gellMann3Op (phi1State a b) ∧ 0 < stdDev gellMann4Op (phi1State a b) :=
  ⟨mul_nonneg (stdDev_nonneg _ _) (stdDev_nonneg _ _),
    stdDev_gellMann3Op_phi1State_pos ha hb, stdDev_gellMann4Op_phi1State_pos ha b⟩

/-- For every $a \ne 0$ and $b \ne 0$, $|\phi_1\rangle \in S_{\{\lambda_3, \lambda_4\}}$, witnessing
non-emptiness of $S_{\{\lambda_3, \lambda_4\}}$. -/
theorem phi1State_mem_zeroRealCovarianceStates {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phi1State a b ∈ zeroRealCovarianceStates gellMann3Op gellMann4Op := by
  refine (mem_zeroRealCovarianceStates_iff _ _ _).mpr ⟨isNormalizedState_phi1State (Or.inl ha),
    stdDev_gellMann3Op_phi1State_pos ha hb, stdDev_gellMann4Op_phi1State_pos ha b, ?_⟩
  rw [complexCovariance_gellMann3Op_gellMann4Op_phi1State (Or.inl ha), Complex.zero_re]

/-- There are infinitely many normalized qutrit states with strictly positive standard deviations
for $\lambda_3$ and $\lambda_4$ in which $\lambda_3$ and $\lambda_4$ are uncorrelated
($\mathfrak{r}_\phi(\lambda_3, \lambda_4) = 0$). -/
theorem infinite_zeroCorrelationStates_gellMann :
    (zeroCorrelationStates gellMann3Op gellMann4Op).Infinite := by
  let f : ℝ → EuclideanSpace ℂ (Fin 3) := fun t ↦ phi1State 1 (t : ℂ)
  have hmaps : Set.MapsTo f (Set.Ioi (0 : ℝ)) (zeroCorrelationStates gellMann3Op gellMann4Op) := by
    intro t ht
    exact phi1State_mem_zeroCorrelationStates one_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
    intro t₁ _ t₂ _ heq
    have h0 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) ↦ ψ.ofLp 0) heq
    have h1 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) ↦ ψ.ofLp 1) heq
    simp only [f, phi1State_apply, mul_one] at h0 h1
    have hinv_ne : ((phi1Norm 1 (t₁ : ℂ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (phi1Norm_pos (Or.inl one_ne_zero)).ne')
    rw [← h0] at h1
    exact Complex.ofReal_injective (mul_left_cancel₀ hinv_ne h1)
  exact ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono (Set.image_subset_iff.mpr hmaps)

end ExamplePhi1

section ExamplePhi2

/-- The qutrit state $|\phi_2\rangle = \frac{1}{\sqrt{3}}(1, 1, 1)^{\mathsf{T}} \in \mathbb{C}^3$.
-/
noncomputable def phi2State : EuclideanSpace ℂ (Fin 3) :=
  ((Real.sqrt 3 : ℂ)⁻¹) • WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℂ))

/-- Coordinate evaluation of `phi2State`. -/
@[simp, grind =]
lemma phi2State_apply (i : Fin 3) :
    phi2State.ofLp i = ((Real.sqrt 3 : ℂ)⁻¹) := by
  simp [phi2State]

/-- The state $|\phi_2\rangle$ is normalized ($\||\phi_2\rangle\| = 1$). -/
theorem isNormalizedState_phi2State : IsNormalizedState phi2State := by
  have hsq : ‖phi2State‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, phi2State_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [isNormalizedState_iff]
  nlinarith [norm_nonneg phi2State]

/-- In $|\phi_2\rangle$, the expectation value of $\lambda_5$ vanishes:
$\langle \phi_2 | \lambda_5 | \phi_2 \rangle = 0$. -/
theorem complexExpectation_gellMann5Op_phi2State :
    complexExpectation gellMann5Op phi2State = 0 := by
  rw [complexExpectation_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [gellMann5Op_apply, phi2State_apply, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
  ring

/-- In $|\phi_2\rangle$, the commutator expectation vanishes:
$\langle \phi_2 | [\lambda_3, \lambda_4] | \phi_2 \rangle = 0$. -/
theorem inner_commutatorOp_gellMann3Op_gellMann4Op_phi2State :
    ⟪phi2State, commutatorOp gellMann3Op gellMann4Op phi2State⟫_ℂ = 0 := by
  rw [commutatorOp_gellMann3Op_gellMann4Op, LinearMap.smul_apply, inner_smul_right,
    ← complexExpectation_apply, complexExpectation_gellMann5Op_phi2State, mul_zero]

/-- Expectation value of $\lambda_3$ in $|\phi_2\rangle$ equals $0$. -/
lemma expectationValue_gellMann3Op_phi2State :
    expectationValue gellMann3Op phi2State = 0 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [gellMann3Op_apply, phi2State_apply, RCLike.inner_apply, map_inv₀,
    Complex.conj_ofReal]
  rw [show ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) +
      (-((Real.sqrt 3 : ℂ)⁻¹)) * ((Real.sqrt 3 : ℂ)⁻¹) +
      0 * ((Real.sqrt 3 : ℂ)⁻¹) = (0 : ℂ) by ring, Complex.zero_re]

/-- Expectation value of $\lambda_4$ in $|\phi_2\rangle$ equals $2/3$. -/
lemma expectationValue_gellMann4Op_phi2State :
    expectationValue gellMann4Op phi2State = 2 / 3 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [gellMann4Op_apply, phi2State_apply, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
  have h1 : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = ((3⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv]
  rw [h1]
  simp only [Complex.add_re, Complex.ofReal_re]
  norm_num

/-- Variance of $\lambda_3$ in $|\phi_2\rangle$ equals $2/3$. -/
lemma variance_gellMann3Op_phi2State :
    variance gellMann3Op phi2State = 2 / 3 := by
  rw [variance_apply, EuclideanSpace.norm_sq_eq]
  have hsq3 : (Real.sqrt 3)⁻¹ ^ 2 = (1 / 3 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [deviationOp_apply, expectationValue_gellMann3Op_phi2State, Complex.ofReal_zero,
    zero_smul, sub_zero, Fin.sum_univ_three, gellMann3Op_apply, phi2State_apply, norm_neg,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_inv,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)), hsq3]
  norm_num

/-- Variance of $\lambda_4$ in $|\phi_2\rangle$ equals $2/9$. -/
lemma variance_gellMann4Op_phi2State :
    variance gellMann4Op phi2State = 2 / 9 := by
  rw [isNormalizedState_phi2State.variance_eq_expectationValue_comp_self_sub_sq
    isSymmetric_gellMann4Op, expectationValue_gellMann4Op_phi2State]
  have hcomp : expectationValue (gellMann4Op ∘ₗ gellMann4Op) phi2State = 2 / 3 := by
    rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [LinearMap.comp_apply, gellMann4Op_apply, phi2State_apply, RCLike.inner_apply,
      map_inv₀, Complex.conj_ofReal]
    have h1 : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = ((3⁻¹ : ℝ) : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv]
    rw [h1]
    simp only [Complex.add_re, Complex.ofReal_re]
    norm_num
  rw [hcomp]
  norm_num

/-- Standard deviation of $\lambda_3$ in $|\phi_2\rangle$ is strictly positive. -/
theorem stdDev_gellMann3Op_phi2State_pos : 0 < stdDev gellMann3Op phi2State := by
  rw [← sqrt_variance, variance_gellMann3Op_phi2State, Real.sqrt_pos]
  norm_num

/-- Standard deviation of $\lambda_4$ in $|\phi_2\rangle$ is strictly positive. -/
theorem stdDev_gellMann4Op_phi2State_pos : 0 < stdDev gellMann4Op phi2State := by
  rw [← sqrt_variance, variance_gellMann4Op_phi2State, Real.sqrt_pos]
  norm_num

/-- In $|\phi_2\rangle$, the complex covariance of $\lambda_3$ and $\lambda_4$ equals
$\frac{1}{3}$. -/
theorem complexCovariance_gellMann3Op_gellMann4Op_phi2State :
    complexCovariance gellMann3Op gellMann4Op phi2State = (1 / 3 : ℂ) := by
  rw [complexCovariance_apply, LinearMap.comp_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [deviationOp_apply, expectationValue_gellMann3Op_phi2State,
    expectationValue_gellMann4Op_phi2State, Complex.ofReal_zero, zero_smul, sub_zero,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gellMann3Op_apply, gellMann4Op_apply,
    phi2State_apply, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
  have hs2 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ring_nf
  rw [hs2]

/-- In $|\phi_2\rangle$, the uncertainty product satisfies
$\frac{1}{3} \le \Delta_{\phi_2}\lambda_3 \cdot \Delta_{\phi_2}\lambda_4$. -/
theorem stdDev_mul_ge_one_third_phi2State :
    (1 / 3 : ℝ) ≤ stdDev gellMann3Op phi2State * stdDev gellMann4Op phi2State := by
  have hnorm : ‖complexCovariance gellMann3Op gellMann4Op phi2State‖ ≤
      stdDev gellMann3Op phi2State * stdDev gellMann4Op phi2State := by
    rw [complexCovariance_eq_inner_deviationOp isSymmetric_gellMann3Op, stdDev_apply, stdDev_apply]
    exact norm_inner_le_norm _ _
  rw [complexCovariance_gellMann3Op_gellMann4Op_phi2State] at hnorm
  simpa using hnorm

/-- The state $|\phi_2\rangle$ belongs to $S_{[\lambda_3, \lambda_4]}$. -/
theorem phi2State_mem_classicalCorrelationStates :
    phi2State ∈ classicalCorrelationStates gellMann3Op gellMann4Op := by
  refine (mem_classicalCorrelationStates_iff _ _ _).mpr ⟨isNormalizedState_phi2State,
    stdDev_gellMann3Op_phi2State_pos, stdDev_gellMann4Op_phi2State_pos, ?_⟩
  rw [complexCovariance_gellMann3Op_gellMann4Op_phi2State]
  norm_num

/-- The state $|\phi_2\rangle$ does not belong to $S_{\lambda_3\lambda_4}$. -/
theorem phi2State_not_mem_zeroCorrelationStates :
    phi2State ∉ zeroCorrelationStates gellMann3Op gellMann4Op := by
  intro hmem
  rw [mem_zeroCorrelationStates_iff] at hmem
  rcases hmem with ⟨_, hpos3, hpos4, hpear⟩
  rw [quantumPearsonCoeff_apply, complexCovariance_gellMann3Op_gellMann4Op_phi2State] at hpear
  have hne : ‖(1 / 3 : ℂ)‖ / (stdDev gellMann3Op phi2State * stdDev gellMann4Op phi2State) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_pos hpos3 hpos4).ne'
  exact hne hpear

/-- The state $|\phi_2\rangle$ does not belong to $S_{\{\lambda_3, \lambda_4\}}$ since
$\mathrm{Re}[\mathcal{C}_{\phi_2}(\lambda_3, \lambda_4)] = \frac{1}{3} \ne 0$. -/
theorem phi2State_not_mem_zeroRealCovarianceStates :
    phi2State ∉ zeroRealCovarianceStates gellMann3Op gellMann4Op := by
  intro hmem
  rw [mem_zeroRealCovarianceStates_iff,
    complexCovariance_gellMann3Op_gellMann4Op_phi2State] at hmem
  rcases hmem with ⟨_, _, _, hre⟩
  norm_num at hre

/-- The state $|\phi_2\rangle$ is not an eigenvector of either $\lambda_3$ or $\lambda_4$. -/
theorem phi2State_not_eigenvector :
    (¬ ∃ μ : ℂ, gellMann3Op phi2State = μ • phi2State) ∧
      (¬ ∃ μ : ℂ, gellMann4Op phi2State = μ • phi2State) := by
  refine ⟨?_, ?_⟩
  · rw [← isNormalizedState_phi2State.variance_eq_zero_iff_exists_smul isSymmetric_gellMann3Op,
      variance_gellMann3Op_phi2State]
    norm_num
  · rw [← isNormalizedState_phi2State.variance_eq_zero_iff_exists_smul isSymmetric_gellMann4Op,
      variance_gellMann4Op_phi2State]
    norm_num

/-- In $|\phi_2\rangle$, the product expectation equals
$\langle \phi_2 | \lambda_3 \lambda_4 | \phi_2 \rangle = \frac{1}{3}$. -/
theorem complexExpectation_gellMann3Op_comp_gellMann4Op_phi2State :
    complexExpectation (gellMann3Op ∘ₗ gellMann4Op) phi2State = (1 / 3 : ℂ) := by
  have hcov := complexCovariance_gellMann3Op_gellMann4Op_phi2State
  rw [complexCovariance_apply, LinearMap.comp_apply, deviationOp_apply,
    expectationValue_gellMann3Op_phi2State, Complex.ofReal_zero, zero_smul, sub_zero,
    deviationOp_apply, map_sub, map_smul, inner_sub_right, inner_smul_right,
    ← coe_expectationValue_of_isSymmetric isSymmetric_gellMann3Op,
    expectationValue_gellMann3Op_phi2State, Complex.ofReal_zero, mul_zero, sub_zero] at hcov
  simpa [complexExpectation_apply, LinearMap.comp_apply] using hcov

/-- In $|\phi_2\rangle$, the quantum Pearson correlation coefficient of $\lambda_3$ and $\lambda_4$
is strictly positive: $0 < \mathfrak{r}_{\phi_2}(\lambda_3, \lambda_4)$. -/
theorem quantumPearsonCoeff_gellMann3Op_gellMann4Op_phi2State_pos :
    0 < quantumPearsonCoeff gellMann3Op gellMann4Op phi2State := by
  rw [quantumPearsonCoeff_apply, complexCovariance_gellMann3Op_gellMann4Op_phi2State]
  exact div_pos (by norm_num)
    (mul_pos stdDev_gellMann3Op_phi2State_pos stdDev_gellMann4Op_phi2State_pos)

/-- For the same non-commuting Gell–Mann observables $\lambda_3$ and $\lambda_4$, there exist
distinct normalized states $\psi_1 \ne \psi_2$ with strictly positive standard deviations in
both states such that $\mathfrak{r}_{\psi_1}(\lambda_3, \lambda_4) = 0$ while
$0 < \mathfrak{r}_{\psi_2}(\lambda_3, \lambda_4)$. -/
theorem exists_uncorrelated_and_correlated_states_gellMann :
    ∃ ψ₁ ψ₂ : EuclideanSpace ℂ (Fin 3),
      ψ₁ ≠ ψ₂ ∧ IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧
        0 < stdDev gellMann3Op ψ₁ ∧ 0 < stdDev gellMann4Op ψ₁ ∧
        0 < stdDev gellMann3Op ψ₂ ∧ 0 < stdDev gellMann4Op ψ₂ ∧
        quantumPearsonCoeff gellMann3Op gellMann4Op ψ₁ = 0 ∧
        0 < quantumPearsonCoeff gellMann3Op gellMann4Op ψ₂ := by
  refine ⟨phi1State 1 1, phi2State, ?_,
    isNormalizedState_phi1State (Or.inl one_ne_zero),
    isNormalizedState_phi2State,
    stdDev_gellMann3Op_phi1State_pos one_ne_zero one_ne_zero,
    stdDev_gellMann4Op_phi1State_pos one_ne_zero 1,
    stdDev_gellMann3Op_phi2State_pos,
    stdDev_gellMann4Op_phi2State_pos, ?_,
    quantumPearsonCoeff_gellMann3Op_gellMann4Op_phi2State_pos⟩
  · intro heq
    have h2 := congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) ↦ ψ.ofLp 2) heq
    simp only [phi1State_apply, mul_zero, phi2State_apply] at h2
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne') h2.symm
  · exact ((mem_zeroCorrelationStates_iff _ _ _).mp
      (phi1State_mem_zeroCorrelationStates one_ne_zero one_ne_zero)).2.2.2

end ExamplePhi2

end Papers.arxiv_2411_08131
