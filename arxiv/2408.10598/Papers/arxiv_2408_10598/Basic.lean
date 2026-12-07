module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v3), https://arxiv.org/abs/2408.10598v3, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Foundations for the Curved-Spacetime Dirac System with Quantum-Corrected Potential

This module formalizes the geometric, algebraic, and spinorial carriers from Section 2 and the
opening potential definition of Section 3 of:
M. Baradaran, L. M. Nieto, and S. Zarrinkamar,
*Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational Field*,
`arXiv:2408.10598v3` (Ann. Phys. 478, 170033 (2025)).

## Main declarations

* `pauli1`, `pauli2`, `pauli3`: the three $2 \times 2$ complex Pauli matrices realized via
  `TauCeti.pauli`, together with squares, Hermitian symmetry, and product relations.
* `spinorRotation`: the $SU(2)$ transformation $U'(\eta) = \exp(i \eta \sigma_2)$ via
  `NormedSpace.exp`, together with explicit trigonometric entries, unitarity, and conjugation
  actions on $\sigma_3$, $\sigma_1$, and $i \sigma_2$.
* `curvedSpacetimeMetricMatrix`, `curvedSpacetimeNegMetric`, `curvedSpacetimeNegMetric_apply`:
  the diagonal curved-spacetime metric
  $g_{\mu\nu} = \mathrm{diag}(e^{2f(r)}, -e^{2g(r)}, -r^2, -r^2 \sin^2\theta)$, realized as a
  smooth `TauCeti.Manifold.ContMDiffNondegenerateMetric` on
  `(radialDomain × ℝ) × (polarDomain × ℝ)` whose sign-flipped $(-,+,+,+)$ form evaluates to
  $-g_{\mu\nu}$ in coordinates and satisfies `TauCeti.Manifold.IsLorentzianMetric 3`.
* `spinorHarmonic`, `separableSpinorWavefunction`: the spinor spherical harmonics
  $\mathcal{Y}_l^{j = l \pm 1/2, m}(\theta, \phi)$ built from `SphericalHarmonic.sphericalHarmonic`
  and the separable radial-angular $4$-spinor ansatz $\Psi_c(r, \theta, \phi)$.
* `quantumCorrectedPotential`: the inverse-power gravitational potential
  $z(r) = u / r + v / r^2 + w / r^3$.

## Source correspondence

* `main.tex` (`arXiv:2408.10598v3`):
  - Section `\label{sec2}`: Eqs. (2.2)–(2.4), (2.6)–(2.7), and $R_1, R_2$ radial substitutions.
  - Section `\label{sect:BAEZhang}`: Eq. `\label{zr}` (`quantumCorrectedPotential`).

## Formalization Notes

None in the definitions formalized in this module. (Eq. (2.3) prints $|m|$ where half-integer
magnetic quantum numbers $m = m_{\mathrm{shift}} - 1/2$ enter Eq. (2.4).)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Bundle Complex Matrix Real Set TopologicalSpace
open scoped ContDiff Manifold

/-! ### 1. Pauli Matrices and the Spinor Rotation $U' = \exp(i\eta\sigma_2)$ -/

/-- First Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ via
`TauCeti.pauli`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ via
`TauCeti.pauli`. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ via
`TauCeti.pauli`. -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem pauli1_def : pauli1 = TauCeti.pauli ![1, 0, 0] := rfl
theorem pauli2_def : pauli2 = TauCeti.pauli ![0, 1, 0] := rfl
theorem pauli3_def : pauli3 = TauCeti.pauli ![0, 0, 1] := rfl

@[simp]
theorem pauli1_apply (i j : Fin 2) :
    pauli1 i j = match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli1_def, TauCeti.pauli_apply]

@[simp]
theorem pauli2_apply (i j : Fin 2) :
    pauli2 i j = match i, j with | 0, 1 => -Complex.I | 1, 0 => Complex.I | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli2_def, TauCeti.pauli_apply]

@[simp]
theorem pauli3_apply (i j : Fin 2) :
    pauli3 i j = match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli3_def, TauCeti.pauli_apply]

/-- The Pauli matrix $\sigma_1$ is Hermitian. -/
theorem pauli1_isHermitian : pauli1.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- The Pauli matrix $\sigma_2$ is Hermitian. -/
theorem pauli2_isHermitian : pauli2.IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- The Pauli matrix $\sigma_3$ is Hermitian. -/
theorem pauli3_isHermitian : pauli3.IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem pauli1_sq : pauli1 * pauli1 = 1 := by
  rw [pauli1_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
theorem pauli2_sq : pauli2 * pauli2 = 1 := by
  rw [pauli2_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
theorem pauli3_sq : pauli3 * pauli3 = 1 := by
  rw [pauli3_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- Pauli product $\sigma_1 \sigma_2 = i \sigma_3$. -/
theorem pauli1_mul_pauli2 : pauli1 * pauli2 = Complex.I • pauli3 := by
  rw [pauli1_def, pauli2_def, pauli3_def, TauCeti.pauli_mul_pauli]
  have hdot : (![(1 : ℝ), 0, 0] ⬝ᵥ ![0, 1, 0]) = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hcross : (![(1 : ℝ), 0, 0] ⨯₃ ![0, 1, 0]) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hdot, hcross, Complex.ofReal_zero, zero_smul, zero_add]

/-- Pauli product $\sigma_2 \sigma_3 = i \sigma_1$. -/
theorem pauli2_mul_pauli3 : pauli2 * pauli3 = Complex.I • pauli1 := by
  rw [pauli2_def, pauli3_def, pauli1_def, TauCeti.pauli_mul_pauli]
  have hdot : (![(0 : ℝ), 1, 0] ⬝ᵥ ![0, 0, 1]) = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hcross : (![(0 : ℝ), 1, 0] ⨯₃ ![0, 0, 1]) = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hdot, hcross, Complex.ofReal_zero, zero_smul, zero_add]

/-- Pauli product $\sigma_3 \sigma_1 = i \sigma_2$. -/
theorem pauli3_mul_pauli1 : pauli3 * pauli1 = Complex.I • pauli2 := by
  rw [pauli3_def, pauli1_def, pauli2_def, TauCeti.pauli_mul_pauli]
  have hdot : (![(0 : ℝ), 0, 1] ⬝ᵥ ![1, 0, 0]) = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hcross : (![(0 : ℝ), 0, 1] ⨯₃ ![1, 0, 0]) = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hdot, hcross, Complex.ofReal_zero, zero_smul, zero_add]

/-- The $2 \times 2$ unitary spinor transformation $U'(\eta) = \exp(i \eta \sigma_2)$ from
Section 2 (Eq. 2.6). -/
def spinorRotation (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (η : ℂ)) • pauli2)

theorem spinorRotation_def (η : ℝ) :
    spinorRotation η = NormedSpace.exp ((Complex.I * (η : ℂ)) • pauli2) := rfl

private def pauli2DiagBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => Complex.I
    | 1, 1 => -Complex.I

private def pauli2DiagBasisInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (1 / 2 : ℂ)
    | 0, 1 => -(Complex.I / 2)
    | 1, 0 => (1 / 2 : ℂ)
    | 1, 1 => Complex.I / 2

private lemma pauli2DiagBasis_mul_inv : pauli2DiagBasis * pauli2DiagBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    norm_num
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring_nf; norm_num [Complex.I_sq]

private lemma pauli2DiagBasisInv_mul : pauli2DiagBasisInv * pauli2DiagBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring_nf; norm_num [Complex.I_sq]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring_nf; norm_num [Complex.I_sq]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring_nf; norm_num [Complex.I_sq]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.of_apply]
    ring_nf; norm_num [Complex.I_sq]

private lemma pauli2DiagBasis_conj_diag :
    pauli2DiagBasis * Matrix.diagonal ![1, -1] * pauli2DiagBasisInv = pauli2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli2DiagBasis, pauli2DiagBasisInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf

/-- Explicit matrix representation of $U'(\eta) = \exp(i\eta\sigma_2)$:
$U'(\eta) = \begin{pmatrix} \cos\eta & \sin\eta \\ -\sin\eta & \cos\eta \end{pmatrix}$. -/
theorem spinorRotation_eq_matrix (η : ℝ) :
    spinorRotation η = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (Real.cos η : ℂ)
      | 0, 1 => (Real.sin η : ℂ)
      | 1, 0 => -(Real.sin η : ℂ)
      | 1, 1 => (Real.cos η : ℂ) := by
  let Punit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨pauli2DiagBasis, pauli2DiagBasisInv, pauli2DiagBasis_mul_inv, pauli2DiagBasisInv_mul⟩
  have hdiag : (Complex.I * (η : ℂ)) • pauli2 =
      (Punit : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal ![Complex.I * (η : ℂ), -(Complex.I * (η : ℂ))] *
        ((Punit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc (Complex.I * (η : ℂ)) • pauli2
        = (Complex.I * (η : ℂ)) •
            (pauli2DiagBasis * Matrix.diagonal ![1, -1] * pauli2DiagBasisInv) := by
          rw [pauli2DiagBasis_conj_diag]
      _ = pauli2DiagBasis * ((Complex.I * (η : ℂ)) • Matrix.diagonal ![1, -1]) *
            pauli2DiagBasisInv := by
          simp
      _ = pauli2DiagBasis * Matrix.diagonal ![Complex.I * (η : ℂ), -(Complex.I * (η : ℂ))] *
            pauli2DiagBasisInv := by
          congr 2; ext i j
          fin_cases i <;> fin_cases j <;> simp
  rw [spinorRotation_def, hdiag, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hcomp0 : NormedSpace.exp (Complex.I * (η : ℂ)) =
      (Real.cos η : ℂ) + (Real.sin η : ℂ) * Complex.I := by
    rw [← Complex.exp_eq_exp_ℂ, mul_comm, Complex.exp_mul_I]
    simp
  have hcomp1 : NormedSpace.exp (-(Complex.I * (η : ℂ))) =
      (Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I := by
    rw [← Complex.exp_eq_exp_ℂ, show -(Complex.I * (η : ℂ)) = ((-η : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have hdiagExp :
      NormedSpace.exp ![Complex.I * (η : ℂ), -(Complex.I * (η : ℂ))] =
        ![(Real.cos η : ℂ) + (Real.sin η : ℂ) * Complex.I,
          (Real.cos η : ℂ) - (Real.sin η : ℂ) * Complex.I] := by
    rw [Pi.exp_def]
    funext k
    fin_cases k
    · exact hcomp0
    · exact hcomp1
  rw [hdiagExp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Punit, pauli2DiagBasis, pauli2DiagBasisInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

@[simp]
theorem spinorRotation_apply (η : ℝ) (i j : Fin 2) :
    spinorRotation η i j = match i, j with
      | 0, 0 => (Real.cos η : ℂ)
      | 0, 1 => (Real.sin η : ℂ)
      | 1, 0 => -(Real.sin η : ℂ)
      | 1, 1 => (Real.cos η : ℂ) := by
  rw [spinorRotation_eq_matrix]; rfl

/-- The spinor rotation $U'(\eta)$ has conjugate transpose $U'(-\eta)$. -/
theorem spinorRotation_conjTranspose (η : ℝ) :
    (spinorRotation η)ᴴ = spinorRotation (-η) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Left inverse identity $U'(-\eta) U'(\eta) = 1$. -/
@[simp]
theorem spinorRotation_neg_mul (η : ℝ) : spinorRotation (-η) * spinorRotation η = 1 := by
  have hcs : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq η
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, spinorRotation_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination hcs
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, spinorRotation_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Fin.isValue, spinorRotation_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    simp only [Fin.isValue, spinorRotation_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination hcs

/-- Right inverse identity $U'(\eta) U'(-\eta) = 1$. -/
@[simp]
theorem spinorRotation_mul_neg (η : ℝ) : spinorRotation η * spinorRotation (-η) = 1 := by
  simpa using spinorRotation_neg_mul (-η)

/-- Unitarity of $U'(\eta)$: $(U'(\eta))^* U'(\eta) = 1$. -/
theorem spinorRotation_unitary (η : ℝ) :
    (spinorRotation η)ᴴ * spinorRotation η = 1 := by
  rw [spinorRotation_conjTranspose, spinorRotation_neg_mul]

/-- Conjugation of $\sigma_3$: $U'(\eta) \sigma_3 U'(-\eta) = \cos(2\eta)\sigma_3 -
\sin(2\eta)\sigma_1$. -/
theorem spinorRotation_conj_pauli3 (η : ℝ) :
    spinorRotation η * pauli3 * spinorRotation (-η) =
      (Real.cos (2 * η) : ℂ) • pauli3 - (Real.sin (2 * η) : ℂ) • pauli1 := by
  have hcs : Complex.cos (η : ℂ) ^ 2 + Complex.sin (η : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (η : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul]
  · linear_combination -hcs
  · ring
  · ring
  · linear_combination hcs

/-- Conjugation of $\sigma_1$: $U'(\eta) \sigma_1 U'(-\eta) = \sin(2\eta)\sigma_3 +
\cos(2\eta)\sigma_1$. -/
theorem spinorRotation_conj_pauli1 (η : ℝ) :
    spinorRotation η * pauli1 * spinorRotation (-η) =
      (Real.sin (2 * η) : ℂ) • pauli3 + (Real.cos (2 * η) : ℂ) • pauli1 := by
  have hcs : Complex.cos (η : ℂ) ^ 2 + Complex.sin (η : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (η : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul]
  · ring
  · linear_combination -hcs
  · linear_combination -hcs
  · ring

/-- Conjugation of $i\sigma_2$: $U'(\eta) (i\sigma_2) U'(-\eta) = i\sigma_2$. -/
theorem spinorRotation_conj_pauli2 (η : ℝ) :
    spinorRotation η * pauli2 * spinorRotation (-η) = pauli2 := by
  have hcs : Complex.cos (η : ℂ) ^ 2 + Complex.sin (η : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (η : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -Complex.I * hcs
  · linear_combination Complex.I * hcs
  · ring

/-- Component action of $U'(\eta)$ on a real radial pair $(u, v)$ (Eq. 2.7):
$(\rho_1, \rho_2)^T = U'(\eta) (u, v)^T$. -/
def rotatedSpinorComponents (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) : ℝ × ℝ :=
  (Real.cos η * u r + Real.sin η * v r, -Real.sin η * u r + Real.cos η * v r)

theorem rotatedSpinorComponents_def (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    rotatedSpinorComponents η u v r =
      (Real.cos η * u r + Real.sin η * v r, -Real.sin η * u r + Real.cos η * v r) := rfl

@[simp]
theorem rotatedSpinorComponents_fst (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    (rotatedSpinorComponents η u v r).1 = Real.cos η * u r + Real.sin η * v r := rfl

@[simp]
theorem rotatedSpinorComponents_snd (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    (rotatedSpinorComponents η u v r).2 = -Real.sin η * u r + Real.cos η * v r := rfl

/-- Complex agreement between `rotatedSpinorComponents` and the matrix-vector product
`spinorRotation η *ᵥ ![u r, v r]`. -/
theorem rotatedSpinorComponents_eq_mulVec (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    ![((rotatedSpinorComponents η u v r).1 : ℂ), ((rotatedSpinorComponents η u v r).2 : ℂ)] =
      (spinorRotation η).mulVec ![(u r : ℂ), (v r : ℂ)] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 2. Diagonal Curved-Spacetime Metric (Eq. 2.2) -/

/-- Coordinate matrix of the curved-spacetime metric (Eq. 2.2):
$g_{\mu\nu}(r,\theta) = \mathrm{diag}(e^{2f(r)}, -e^{2g(r)}, -r^2, -r^2 \sin^2\theta)$. -/
def curvedSpacetimeMetricMatrix (f g : ℝ → ℝ) (r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i : Fin 4 ↦ match i with
    | 0 => Real.exp (2 * f r)
    | 1 => -Real.exp (2 * g r)
    | 2 => -(r ^ 2)
    | 3 => -(r ^ 2 * Real.sin θ ^ 2)

@[simp]
theorem curvedSpacetimeMetricMatrix_apply_diag (f g : ℝ → ℝ) (r θ : ℝ) (i : Fin 4) :
    curvedSpacetimeMetricMatrix f g r θ i i = match i with
      | 0 => Real.exp (2 * f r)
      | 1 => -Real.exp (2 * g r)
      | 2 => -(r ^ 2)
      | 3 => -(r ^ 2 * Real.sin θ ^ 2) := by
  simp [curvedSpacetimeMetricMatrix]

/-- Determinant of the metric tensor (Eq. 2.2):
$\det g_{\mu\nu} = -e^{2(f(r)+g(r))} r^4 \sin^2\theta$. -/
theorem det_curvedSpacetimeMetricMatrix (f g : ℝ → ℝ) (r θ : ℝ) :
    (curvedSpacetimeMetricMatrix f g r θ).det =
      -Real.exp (2 * (f r + g r)) * r ^ 4 * Real.sin θ ^ 2 := by
  rw [curvedSpacetimeMetricMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  rw [mul_add, Real.exp_add]
  change (Real.exp (2 * f r) * (-Real.exp (2 * g r)) * -(r ^ 2) * -(r ^ 2 * Real.sin θ ^ 2)) =
    -(Real.exp (2 * f r) * Real.exp (2 * g r)) * r ^ 4 * Real.sin θ ^ 2
  ring

private def unitLineMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
  TauCeti.Manifold.constNondegenerateMetric (ContinuousLinearMap.mul ℝ ℝ)
    ⟨fun x y ↦ by simp [mul_comm]⟩
    ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩

private lemma quadraticMap_nondegenerate_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hsymm : B.IsSymm) (hpd : B.toQuadraticMap.PosDef) :
    B.toQuadraticMap.Nondegenerate := by
  have hbnd : B.Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · by_contra hx0
      exact (hpd x hx0).ne' (hx x)
    · by_contra hy0
      exact (hpd y hy0).ne' (hy y)
  exact hbnd.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hsymm)

private lemma signature_unitLineMetric (x : ℝ) : unitLineMetric.signature x = (1, 0) := by
  have hpos : (unitLineMetric x).toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ by
    let v' : ℝ := v
    change 0 < v' * v'
    exact mul_self_pos.mpr hv
  have hnd : (unitLineMetric x).toBilinForm.toQuadraticMap.Nondegenerate :=
    quadraticMap_nondegenerate_of_posDef (unitLineMetric.symm x) hpos
  have hs0 : _root_.sigNeg (unitLineMetric x).toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos |>.1
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (unitLineMetric x).toBilinForm.toQuadraticMap hnd
  have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) = 1 := Module.finrank_self ℝ
  rw [hs0, add_zero, hfr] at hsum
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]; exact hsum
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]; exact hs0

private def scaledLineMetric (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hpos : ∀ r, 0 < h r) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ) where
  toContMDiffSection :=
    { toFun := fun r : ℝ ↦
        ((h r • ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :
          TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <| by
        have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∞
            (fun r : ℝ ↦ h r • ContinuousLinearMap.mul ℝ ℝ) x₀ :=
          ((hh.contMDiff x₀).smul contMDiffAt_const)
        apply hs.congr_of_eventuallyEq
        filter_upwards with x
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        let b : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ :=
          h x • ContinuousLinearMap.mul ℝ ℝ
        change ((trivializationAt (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ) x₀)
          ⟨x, b⟩).2 v w = ((h x • ContinuousLinearMap.mul ℝ ℝ) v) w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hsymm (u : ℝ) :
            (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀).symm x u = u := by
          have h1 := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀).symm_apply_apply_mk
            (by simp : x ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀).baseSet)
            (u : TangentSpace 𝓘(ℝ, ℝ) x)
          rwa [trivializationAt_model_space_apply] at h1
        rw [hsymm v, hsymm w]; rfl }
  symm r := ⟨fun v w ↦ by
    let v' : ℝ := v
    let w' : ℝ := w
    change h r * (v' * w') = h r * (w' * v')
    ring⟩
  nondegenerate r := by
    have hr : h r ≠ 0 := (hpos r).ne'
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · let v' : ℝ := v
      have h1 : h r * (v' * 1) = 0 := hv (1 : ℝ)
      have hv0 := (mul_eq_zero.mp h1).resolve_left hr
      change v' = 0
      simpa using hv0
    · let w' : ℝ := w
      have h1 : h r * (1 * w') = 0 := hw (1 : ℝ)
      have hw0 := (mul_eq_zero.mp h1).resolve_left hr
      change w' = 0
      simpa using hw0

private lemma signature_scaledLineMetric (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hpos : ∀ r, 0 < h r)
    (x : ℝ) : (scaledLineMetric h hh hpos).signature x = (1, 0) := by
  have hpd : ((scaledLineMetric h hh hpos) x).toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ by
    let v' : ℝ := v
    change 0 < h x * (v' * v')
    exact mul_pos (hpos x) (mul_self_pos.mpr hv)
  have hnd : ((scaledLineMetric h hh hpos) x).toBilinForm.toQuadraticMap.Nondegenerate :=
    quadraticMap_nondegenerate_of_posDef ((scaledLineMetric h hh hpos).symm x) hpd
  have hs0 : _root_.sigNeg ((scaledLineMetric h hh hpos) x).toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd |>.1
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    ((scaledLineMetric h hh hpos) x).toBilinForm.toQuadraticMap hnd
  have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) = 1 := Module.finrank_self ℝ
  rw [hs0, add_zero, hfr] at hsum
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]; exact hsum
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]; exact hs0

/-- Open radial half-line $(0, \infty)$ as a manifold open set. -/
def radialDomain : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- Open polar interval $(0, \pi)$ as a manifold open set. -/
def polarDomain : Opens ℝ := ⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩

/-- Smooth $(-,+,+,+)$ Lorentzian metric associated with the negated curved-spacetime metric
(Eq. 2.2) on the spherical coordinate product manifold
`(radialDomain × ℝ) × (polarDomain × ℝ)`, realizing
$-ds^2 = e^{2g(r)} dr^2 - e^{2f(r)} dt^2 + r^2 (d\theta^2 + \sin^2\theta\, d\phi^2)$. -/
@[no_expose]
def curvedSpacetimeNegMetric (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (M := (radialDomain × ℝ) × (polarDomain × ℝ)) :=
  let g_r := (scaledLineMetric (fun r ↦ Real.exp (2 * g r))
    ((contDiff_const.mul hg).exp) (fun _ ↦ Real.exp_pos _)).restrictOpenTangentSpace
    radialDomain
  let g_t := TauCeti.Manifold.negNondegenerateMetric unitLineMetric
  let wf_f : radialDomain → ℝ := fun r ↦ Real.exp (f r.1)
  have hwf_f : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ wf_f :=
    Real.contDiff_exp.contMDiff.comp (hf.contMDiff.comp contMDiff_subtype_val)
  let g_tr := TauCeti.Manifold.warpedNondegenerateMetric g_r wf_f hwf_f
    (fun _ ↦ (Real.exp_pos _).ne') g_t
  let g_theta := unitLineMetric.restrictOpenTangentSpace polarDomain
  let wf_sin : polarDomain → ℝ := fun θ ↦ Real.sin θ.1
  have hwf_sin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ wf_sin :=
    Real.contDiff_sin.contMDiff.comp contMDiff_subtype_val
  let g_ang := TauCeti.Manifold.warpedNondegenerateMetric g_theta wf_sin hwf_sin
    (fun θ ↦ (Real.sin_pos_of_mem_Ioo θ.2).ne') unitLineMetric
  let wf_r : radialDomain × ℝ → ℝ := fun p ↦ p.1.1
  have hwf_r : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ wf_r :=
    contMDiff_subtype_val.comp contMDiff_fst
  TauCeti.Manifold.warpedNondegenerateMetric g_tr wf_r hwf_r (fun p ↦ p.1.2.ne') g_ang

/-- The sign-flipped curved-spacetime metric (Eq. 2.2) is a genuine $4$-dimensional Lorentzian
metric of signature `(3, 1)` (`TauCeti.Manifold.IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_curvedSpacetimeNegMetric (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    TauCeti.Manifold.IsLorentzianMetric 3 (curvedSpacetimeNegMetric f g hf hg) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  rintro ⟨⟨r, t⟩, ⟨θ, φ⟩⟩
  dsimp only [curvedSpacetimeNegMetric]
  rw [TauCeti.Manifold.signature_warpedNondegenerateMetric,
    TauCeti.Manifold.signature_warpedNondegenerateMetric,
    TauCeti.Manifold.signature_warpedNondegenerateMetric]
  have hr : ((scaledLineMetric (fun r ↦ Real.exp (2 * g r))
      ((contDiff_const.mul hg).exp) (fun _ ↦ Real.exp_pos _)).restrictOpenTangentSpace
      radialDomain).signature r = (1, 0) := by
    rw [TauCeti.Manifold.signature_eq_of_isLocalIsometry
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.isLocalIsometry_subtype_val _ radialDomain)]
    exact signature_scaledLineMetric _ _ _ r.1
  have hθ : (unitLineMetric.restrictOpenTangentSpace polarDomain).signature θ = (1, 0) := by
    rw [TauCeti.Manifold.signature_eq_of_isLocalIsometry
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.isLocalIsometry_subtype_val _ polarDomain)]
    exact signature_unitLineMetric θ.1
  have ht : (TauCeti.Manifold.negNondegenerateMetric unitLineMetric).signature t = (0, 1) := by
    rw [TauCeti.Manifold.signature_negNondegenerateMetric, signature_unitLineMetric]
  have hφ : unitLineMetric.signature φ = (1, 0) := signature_unitLineMetric φ
  rw [hr, ht, hθ, hφ]
  norm_num

/-- Pointwise coordinate evaluation of `curvedSpacetimeNegMetric`: at every point
`((r, t), (θ, φ))` and tangent vectors `v, w`, the $(-,+,+,+)$ metric pairs components
according to `-curvedSpacetimeMetricMatrix f g r.1 θ.1` (Eq. 2.2). -/
theorem curvedSpacetimeNegMetric_apply (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (r : radialDomain) (t : ℝ) (θ : polarDomain) (φ : ℝ)
    (v w : TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      ((r, t), (θ, φ))) :
    curvedSpacetimeNegMetric f g hf hg ((r, t), (θ, φ)) v w =
      let v1 := TauCeti.Manifold.tangentSpaceProdEquiv ((r, t), (θ, φ)) v
      let w1 := TauCeti.Manifold.tangentSpaceProdEquiv ((r, t), (θ, φ)) w
      let vrt := TauCeti.Manifold.tangentSpaceProdEquiv (r, t) v1.1
      let wrt := TauCeti.Manifold.tangentSpaceProdEquiv (r, t) w1.1
      let vθφ := TauCeti.Manifold.tangentSpaceProdEquiv (θ, φ) v1.2
      let wθφ := TauCeti.Manifold.tangentSpaceProdEquiv (θ, φ) w1.2
      let vr : ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv r vrt.1
      let wr : ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv r wrt.1
      let vt : ℝ := vrt.2
      let wt : ℝ := wrt.2
      let vθ : ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv θ vθφ.1
      let wθ : ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv θ wθφ.1
      let vφ : ℝ := vθφ.2
      let wφ : ℝ := wθφ.2;
      -(curvedSpacetimeMetricMatrix f g r.1 θ.1 0 0 * (vt * wt) +
        curvedSpacetimeMetricMatrix f g r.1 θ.1 1 1 * (vr * wr) +
        curvedSpacetimeMetricMatrix f g r.1 θ.1 2 2 * (vθ * wθ) +
        curvedSpacetimeMetricMatrix f g r.1 θ.1 3 3 * (vφ * wφ)) := by
  dsimp only [curvedSpacetimeNegMetric]
  rw [TauCeti.Manifold.warpedNondegenerateMetric_apply,
    TauCeti.Manifold.warpedNondegenerateMetric_apply,
    TauCeti.Manifold.warpedNondegenerateMetric_apply]
  simp only [TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    TauCeti.Manifold.negNondegenerateMetric_apply, curvedSpacetimeMetricMatrix_apply_diag]
  have hr : ∀ x y : TangentSpace 𝓘(ℝ, ℝ) (r : ℝ),
      scaledLineMetric (fun r ↦ Real.exp (2 * g r)) ((contDiff_const.mul hg).exp)
        (fun _ ↦ Real.exp_pos _) (r : ℝ) x y =
        let x' : ℝ := x; let y' : ℝ := y; Real.exp (2 * g r.1) * (x' * y') := fun _ _ ↦ rfl
  have hu : ∀ z (x y : TangentSpace 𝓘(ℝ, ℝ) z),
      unitLineMetric z x y = let x' : ℝ := x; let y' : ℝ := y; x' * y' := fun _ _ _ ↦ rfl
  rw [hr, hu, hu, hu]
  have h2f : Real.exp (f r.1) ^ 2 = Real.exp (2 * f r.1) := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [h2f]
  dsimp only
  ring

/-! ### 3. Spinor Spherical Harmonics (Eq. 2.4), Spinor Ansatz (Eq. 2.3), and Potential (Eq. 3.1) -/

/-- Spinor spherical harmonics $\mathcal{Y}_l^{j = l \pm 1/2, m}(\theta, \phi)$ from Eq. (2.4),
built on canonical `SphericalHarmonic.sphericalHarmonic`.
Here `plus = true` selects $j = l + 1/2$ and `plus = false` selects $j = l - 1/2$, while the
half-integer magnetic quantum number is parameterized by `mShift : ℤ` via
$m = m_{\mathrm{shift}} - 1/2$ so that $m - 1/2 = m_{\mathrm{shift}} - 1$ and
$m + 1/2 = m_{\mathrm{shift}}$ are integers. Note the angular argument order `(φ, θ)` in
`SphericalHarmonic.sphericalHarmonic`. -/
def spinorHarmonic (plus : Bool) (l : ℕ) (mShift : ℤ) (θ φ : ℝ) : Fin 2 → ℂ :=
  let invDen : ℂ := ((Real.sqrt (2 * (l : ℝ) + 1))⁻¹ : ℝ)
  let cTop : ℂ := if plus then
      (Real.sqrt ((l : ℝ) + (mShift : ℝ)) : ℝ)
    else
      -(Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ)
  let cBot : ℂ := if plus then
      (Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ)
    else
      (Real.sqrt ((l : ℝ) + (mShift : ℝ)) : ℝ)
  fun i ↦ match i with
    | 0 => invDen * cTop * SphericalHarmonic.sphericalHarmonic l (mShift - 1) φ θ
    | 1 => invDen * cBot * SphericalHarmonic.sphericalHarmonic l mShift φ θ

theorem spinorHarmonic_def (plus : Bool) (l : ℕ) (mShift : ℤ) (θ φ : ℝ) :
    spinorHarmonic plus l mShift θ φ =
      let invDen : ℂ := ((Real.sqrt (2 * (l : ℝ) + 1))⁻¹ : ℝ)
      let cTop : ℂ := if plus then
          (Real.sqrt ((l : ℝ) + (mShift : ℝ)) : ℝ)
        else
          -(Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ)
      let cBot : ℂ := if plus then
          (Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ)
        else
          (Real.sqrt ((l : ℝ) + (mShift : ℝ)) : ℝ)
      fun i ↦ match i with
        | 0 => invDen * cTop * SphericalHarmonic.sphericalHarmonic l (mShift - 1) φ θ
        | 1 => invDen * cBot * SphericalHarmonic.sphericalHarmonic l mShift φ θ := rfl

@[simp]
theorem spinorHarmonic_zero (plus : Bool) (l : ℕ) (mShift : ℤ) (θ φ : ℝ) :
    spinorHarmonic plus l mShift θ φ 0 =
      ((Real.sqrt (2 * (l : ℝ) + 1))⁻¹ : ℝ) *
        ((if plus then Real.sqrt ((l : ℝ) + (mShift : ℝ))
          else -Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ) : ℂ) *
        SphericalHarmonic.sphericalHarmonic l (mShift - 1) φ θ := by
  dsimp only [spinorHarmonic]
  split_ifs <;> simp

@[simp]
theorem spinorHarmonic_one (plus : Bool) (l : ℕ) (mShift : ℤ) (θ φ : ℝ) :
    spinorHarmonic plus l mShift θ φ 1 =
      ((Real.sqrt (2 * (l : ℝ) + 1))⁻¹ : ℝ) *
        (if plus then (Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) : ℝ)
         else (Real.sqrt ((l : ℝ) + (mShift : ℝ)) : ℝ)) *
        SphericalHarmonic.sphericalHarmonic l mShift φ θ := by
  dsimp only [spinorHarmonic]
  split_ifs <;> rfl

/-- Squared Clebsch--Gordan weights in Eq. (2.4) sum to $1$ for all valid magnetic indices
$-l \le m_{\mathrm{shift}} \le l + 1$. -/
theorem normSq_spinorHarmonic_coeffs_eq_one {l : ℕ} {mShift : ℤ}
    (hlo : -(l : ℤ) ≤ mShift) (hhi : mShift ≤ (l : ℤ) + 1) :
    (Real.sqrt ((l : ℝ) + (mShift : ℝ)) ^ 2 +
      Real.sqrt ((l : ℝ) - (mShift : ℝ) + 1) ^ 2) / (2 * (l : ℝ) + 1) = 1 := by
  have h1 : 0 ≤ (l : ℝ) + (mShift : ℝ) := by
    have : -(l : ℝ) ≤ (mShift : ℝ) := by exact_mod_cast hlo
    linarith
  have h2 : 0 ≤ (l : ℝ) - (mShift : ℝ) + 1 := by
    have : (mShift : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hhi
    linarith
  have hden : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
  field_simp [hden]
  ring

/-- Separable radial-angular Dirac $4$-spinor ansatz (Eq. 2.3) with radial substitutions
$R_1(r) = \frac{u(r)}{r} e^{-f(r)/2}$ and $R_2(r) = \frac{v(r)}{r} e^{-f(r)/2}$. -/
def separableSpinorWavefunction (normConst : ℂ) (f u v : ℝ → ℝ) (jMinusHalf : ℕ)
    (mShift : ℤ) (r θ φ : ℝ) : Fin 4 → ℂ :=
  let R₁ : ℂ := ((u r / r * Real.exp (-f r / 2) : ℝ) : ℂ)
  let R₂ : ℂ := ((v r / r * Real.exp (-f r / 2) : ℝ) : ℂ)
  let upper := spinorHarmonic false (jMinusHalf + 1) mShift θ φ
  let lower := spinorHarmonic true jMinusHalf mShift θ φ
  fun i ↦ match i with
    | 0 => normConst * R₁ * upper 0
    | 1 => normConst * R₁ * upper 1
    | 2 => normConst * Complex.I * R₂ * lower 0
    | 3 => normConst * Complex.I * R₂ * lower 1

theorem separableSpinorWavefunction_def (normConst : ℂ) (f u v : ℝ → ℝ) (jMinusHalf : ℕ)
    (mShift : ℤ) (r θ φ : ℝ) :
    separableSpinorWavefunction normConst f u v jMinusHalf mShift r θ φ =
      let R₁ : ℂ := ((u r / r * Real.exp (-f r / 2) : ℝ) : ℂ)
      let R₂ : ℂ := ((v r / r * Real.exp (-f r / 2) : ℝ) : ℂ)
      let upper := spinorHarmonic false (jMinusHalf + 1) mShift θ φ
      let lower := spinorHarmonic true jMinusHalf mShift θ φ
      fun i ↦ match i with
        | 0 => normConst * R₁ * upper 0
        | 1 => normConst * R₁ * upper 1
        | 2 => normConst * Complex.I * R₂ * lower 0
        | 3 => normConst * Complex.I * R₂ * lower 1 := rfl

/-- The generalized quantum-corrected gravitational potential (Eq. 3.1):
$z(r) = \frac{u}{r} + \frac{v}{r^2} + \frac{w}{r^3}$. -/
def quantumCorrectedPotential (u v w r : ℝ) : ℝ :=
  u / r + v / r ^ 2 + w / r ^ 3

theorem quantumCorrectedPotential_def (u v w r : ℝ) :
    quantumCorrectedPotential u v w r = u / r + v / r ^ 2 + w / r ^ 3 := rfl

@[simp]
theorem quantumCorrectedPotential_apply (u v w r : ℝ) :
    quantumCorrectedPotential u v w r = u / r + v / r ^ 2 + w / r ^ 3 := rfl

/-- Explicit derivative of $z(r) = u/r + v/r^2 + w/r^3$ for $r \neq 0$. -/
theorem hasDerivAt_quantumCorrectedPotential (u v w : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (quantumCorrectedPotential u v w)
      (-u / r ^ 2 - 2 * v / r ^ 3 - 3 * w / r ^ 4) r := by
  have h1 := (hasDerivAt_inv hr).const_mul u
  have h2 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul v
  have h3 := ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul w
  have hsum := (h1.add h2).add h3
  have hfn : quantumCorrectedPotential u v w =
      ((fun x : ℝ ↦ u * x⁻¹) + fun x : ℝ ↦ v * (x ^ 2)⁻¹) + fun x : ℝ ↦ w * (x ^ 3)⁻¹ := by
    funext x
    simp [quantumCorrectedPotential, div_eq_mul_inv]
  rw [hfn]
  refine hsum.congr_deriv ?_
  norm_num
  field_simp [hr]
  ring

/-- `deriv` evaluation for $z(r)$ at $r \neq 0$. -/
theorem deriv_quantumCorrectedPotential (u v w : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (quantumCorrectedPotential u v w) r =
      -u / r ^ 2 - 2 * v / r ^ 3 - 3 * w / r ^ 4 :=
  (hasDerivAt_quantumCorrectedPotential u v w hr).deriv

end Papers.arxiv_2408_10598
