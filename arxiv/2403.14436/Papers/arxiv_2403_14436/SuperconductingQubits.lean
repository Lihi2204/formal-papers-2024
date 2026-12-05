module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Superconducting Qubit Hamiltonians, Harmonic QFT Basis, and Control Sets

Formalizes the Quantum Fourier Transform (QFT) frequency-space motivation and the transmon and
fluxonium superconducting qubit phase-basis models in `main.tex`
(`arXiv:2403.14436v1`, Section 5, Subsections 5.1–5.3) under standard Lean axioms:

1. **Two-qubit QFT & harmonic basis**: `twoQubitUniformState`, unitary `qft2Mat`, compression onto
   $|00\rangle$, orthonormal harmonic basis `qft2HarmonicBasis` containing `twoQubitUniformState`
   at index $0$, and `twoQubitQubitSpaceEquiv`.
2. **Transmon phase-basis model**: `transmonChargingEnergy`, `transmonChargeOp`,
   `transmonMomentumOp`, `transmonJosephsonOp`, `transmonHamiltonianOp`, canonical commutation
   relations, $2\pi$-periodicity, plane waves, `IsTransmonPhaseSchrodingerSol` with eigenmode
   `transmonFreeEigenmode`, and convex control sets `transmonJosephsonControlSet` and
   `transmonDualControlSet` spanning $[E_{J,\min}/E_{C,\max}, E_{J,\max}/E_{C,\min}]$.
3. **Fluxonium phase-basis model**: `fluxoniumInductiveOp`, `fluxoniumHamiltonianOp`,
   non-periodicity for $E_L \ne 0$, `IsFluxoniumPhaseSchrodingerSol` reducing to transmon at
   $E_L = 0, \varphi_{\mathrm{ext}} = 0$, and `fluxoniumTripleControlSet`.

## Main declarations

- `Papers.arxiv_2403_14436.twoQubitUniformState`, `Papers.arxiv_2403_14436.qft2Mat`,
  `Papers.arxiv_2403_14436.qft2HarmonicBasis`, `Papers.arxiv_2403_14436.twoQubitQubitSpaceEquiv`
- `Papers.arxiv_2403_14436.transmonHamiltonianOp`,
  `Papers.arxiv_2403_14436.IsTransmonPhaseSchrodingerSol`,
  `Papers.arxiv_2403_14436.transmonDualControlSet`,
  `Papers.arxiv_2403_14436.image_div_transmonDualControlSet`
- `Papers.arxiv_2403_14436.fluxoniumHamiltonianOp`,
  `Papers.arxiv_2403_14436.IsFluxoniumPhaseSchrodingerSol`,
  `Papers.arxiv_2403_14436.isTransmonPhaseSchrodingerSol_iff_fluxonium_zero`,
  `Papers.arxiv_2403_14436.fluxoniumTripleControlSet`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`, Section 5):
  - Subsection 5.1: `twoQubitUniformState`, `qft2Mat`, `qft2_mulVec_twoQubitUniform`,
    `qft2HarmonicBasis`, `orthonormal_qft2HarmonicBasis`, `twoQubitQubitSpaceEquiv`
  - Subsection 5.2: `transmonChargingEnergy`, `transmonChargeOp`,
    `transmonMomentumOp`, `transmonJosephsonOp`, `transmonHamiltonianOp`,
    `canonical_commutation_charge_phase`, `canonical_commutation_scaled_charge_phase`,
    `IsTransmonPhaseSchrodingerSol`, `isTransmonPhaseSchrodingerSol_transmonFreeEigenmode`,
    `transmonJosephsonControlSet`, `transmonDualControlSet`, `image_div_transmonDualControlSet`
  - Subsection 5.3: `fluxoniumInductiveOp`, `fluxoniumHamiltonianOp`,
    `fluxonium_inductive_not_periodic`, `IsFluxoniumPhaseSchrodingerSol`,
    `isTransmonPhaseSchrodingerSol_iff_fluxonium_zero`, `fluxoniumTripleControlSet`

## Formalization Notes

In `main.tex` (`arXiv:2403.14436v1`, Section 5.2, p. 8), the prose
states $[\widehat{n}, \widehat{\varphi}] = \hbar i$ alongside $\widehat{n} = -i \partial_\varphi$
in `\label{schrodinger_transmon}`. For $(\widehat{n}\psi)(\varphi) = -i \partial_\varphi \psi$ and
$(\widehat{\varphi}\psi)(\varphi) = \varphi \psi(\varphi)$, one has
$[\widehat{n}, \widehat{\varphi}]\psi = -i \psi$ and
$[\hbar \widehat{n}, \widehat{\varphi}]\psi = -i \hbar \psi$, whereas $+i \hbar \psi$ equals
$[\widehat{\varphi}, \hbar \widehat{n}]\psi$ (`canonical_commutation_scaled_charge_phase`,
`canonical_commutation_phase_scaled_charge`, `canonical_commutation_scaled_charge_phase_ne_pos`).
-/

public section

namespace Papers.arxiv_2403_14436

open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### Two-Qubit Quantum Fourier Transform and Frequency-Space Harmonic Basis -/

section TwoQubitQFT

/-- The uniform two-qubit superposition state
$\frac{1}{2}(|00\rangle + |01\rangle + |10\rangle + |11\rangle) \in \mathbb{C}^4$. -/
noncomputable def twoQubitUniformState : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 2 : ℂ))

lemma twoQubitUniformState_def :
    twoQubitUniformState = WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 2 : ℂ)) := by rfl

@[simp, grind =]
lemma twoQubitUniformState_apply (j : Fin 4) : twoQubitUniformState.ofLp j = 1 / 2 := by rfl

/-- Expansion of `twoQubitUniformState` in the computational basis of $\mathbb{C}^4$. -/
theorem twoQubitUniformState_eq_sum_single :
    twoQubitUniformState =
      (1 / 2 : ℂ) • (EuclideanSpace.single (0 : Fin 4) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 4) (1 : ℂ) + EuclideanSpace.single (2 : Fin 4) (1 : ℂ) +
        EuclideanSpace.single (3 : Fin 4) (1 : ℂ)) := by
  ext j; fin_cases j <;> simp

/-- The uniform two-qubit superposition state is a normalized quantum state. -/
theorem isNormalizedState_twoQubitUniform :
    QuantumInformation.IsNormalizedState twoQubitUniformState := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num

/-- The $4 \times 4$ two-qubit Quantum Fourier Transform matrix
$(F_2)_{j,k} = \frac{1}{2} i^{jk}$. -/
noncomputable def qft2Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • Matrix.of fun j k : Fin 4 ↦ Complex.I ^ ((j : ℕ) * (k : ℕ))

lemma qft2Mat_def :
    qft2Mat = (1 / 2 : ℂ) • Matrix.of fun j k : Fin 4 ↦ Complex.I ^ ((j : ℕ) * (k : ℕ)) := by rfl

@[simp, grind =]
lemma qft2Mat_apply (j k : Fin 4) :
    qft2Mat j k = (1 / 2 : ℂ) * Complex.I ^ ((j : ℕ) * (k : ℕ)) := by rfl

/-- Entrywise conjugate-transpose formula for `qft2Mat`. -/
lemma qft2Mat_conjTranspose_apply (j k : Fin 4) :
    qft2Matᴴ j k = (1 / 2 : ℂ) * (-Complex.I) ^ ((j : ℕ) * (k : ℕ)) := by
  rw [Matrix.conjTranspose_apply, qft2Mat_apply, star_mul']
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [hhalf, star_pow, Complex.star_def, Complex.conj_I, mul_comm (k : ℕ) (j : ℕ)]

/-- Unitary orthogonality identity $F_2 F_2^\dagger = I_4$. -/
theorem qft2Mat_mul_conjTranspose : qft2Mat * qft2Matᴴ = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The two-qubit Quantum Fourier Transform matrix $F_2$ belongs to $\mathrm{U}(4)$. -/
theorem qft2Mat_mem_unitaryGroup : qft2Mat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qft2Mat_mul_conjTranspose]

/-- Applying $F_2$ to `twoQubitUniformState` compresses it onto $|00\rangle$. -/
theorem qft2_mulVec_twoQubitUniform :
    Matrix.toEuclideanLin qft2Mat twoQubitUniformState =
      EuclideanSpace.single (0 : Fin 4) (1 : ℂ) := by
  ext j
  fin_cases j <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  norm_num

/-- The $k$-th frequency-space harmonic basis vector $F_2^\dagger |k\rangle \in \mathbb{C}^4$. -/
noncomputable def qft2HarmonicBasis (k : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  Matrix.toEuclideanLin qft2Matᴴ (EuclideanSpace.single k (1 : ℂ))

lemma qft2HarmonicBasis_def (k : Fin 4) :
    qft2HarmonicBasis k = Matrix.toEuclideanLin qft2Matᴴ (EuclideanSpace.single k (1 : ℂ)) := by
  rfl

@[simp, grind =]
lemma qft2HarmonicBasis_apply (k j : Fin 4) :
    (qft2HarmonicBasis k).ofLp j = (1 / 2 : ℂ) * (-Complex.I) ^ ((j : ℕ) * (k : ℕ)) := by
  rw [qft2HarmonicBasis_def]
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The $0$-th frequency-space harmonic vector coincides with `twoQubitUniformState`. -/
@[simp]
theorem qft2HarmonicBasis_zero : qft2HarmonicBasis 0 = twoQubitUniformState := by ext j; simp

/-- The four frequency-space harmonic vectors `qft2HarmonicBasis` are orthonormal in
$\mathbb{C}^4$. -/
theorem orthonormal_qft2HarmonicBasis : Orthonormal ℂ qft2HarmonicBasis := by
  rw [orthonormal_iff_ite]
  intro i k
  rw [PiLp.inner_apply]
  have hsum :
      (∑ j : Fin 4, inner ℂ ((qft2HarmonicBasis i).ofLp j) ((qft2HarmonicBasis k).ofLp j)) =
        (qft2Mat * qft2Matᴴ) i k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, ← Complex.star_def, qft2HarmonicBasis_apply, qft2HarmonicBasis_apply,
      ← qft2Mat_conjTranspose_apply, ← qft2Mat_conjTranspose_apply]
    have hstar : star (qft2Matᴴ j i) = qft2Mat i j := by rw [Matrix.conjTranspose_apply, star_star]
    rw [hstar, mul_comm]
  rw [hsum, qft2Mat_mul_conjTranspose, Matrix.one_apply]

/-- Applying $F_2$ to the $k$-th harmonic basis vector recovers the $k$-th canonical basis
vector. -/
theorem qft2_mulVec_qft2HarmonicBasis (k : Fin 4) :
    Matrix.toEuclideanLin qft2Mat (qft2HarmonicBasis k) = EuclideanSpace.single k (1 : ℂ) := by
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The harmonic vectors `qft2HarmonicBasis` span $\mathbb{C}^4$. -/
theorem span_qft2HarmonicBasis : Submodule.span ℂ (Set.range qft2HarmonicBasis) = ⊤ :=
  orthonormal_qft2HarmonicBasis.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)

/-- Binary index equivalence between two-qubit bitstrings `Fin 2 → Bool` and `Fin 4`. -/
def twoQubitIndexEquiv : (Fin 2 → Bool) ≃ Fin 4 where
  toFun x :=
    ⟨(if x 0 then 2 else 0) + (if x 1 then 1 else 0), by cases x 0 <;> cases x 1 <;> decide⟩
  invFun k := ![decide (2 ≤ (k : ℕ)), decide ((k : ℕ) % 2 = 1)]
  left_inv x := by ext i; fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  right_inv k := by fin_cases k <;> rfl

@[simp, grind =]
lemma twoQubitIndexEquiv_apply (x : Fin 2 → Bool) :
    (twoQubitIndexEquiv x : ℕ) = (if x 0 then 2 else 0) + (if x 1 then 1 else 0) := by rfl

@[simp, grind =]
lemma twoQubitIndexEquiv_symm_apply (k : Fin 4) :
    twoQubitIndexEquiv.symm k = ![decide (2 ≤ (k : ℕ)), decide ((k : ℕ) % 2 = 1)] := by rfl

/-- Canonical $\mathbb{C}$-linear isometric equivalence bridging `QuantumInformation.QubitSpace 2`
to $\mathbb{C}^4$. -/
noncomputable def twoQubitQubitSpaceEquiv :
    QuantumInformation.QubitSpace 2 ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitIndexEquiv

lemma twoQubitQubitSpaceEquiv_def :
    twoQubitQubitSpaceEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitIndexEquiv := by rfl

@[simp, grind =]
lemma twoQubitQubitSpaceEquiv_apply (ψ : QuantumInformation.QubitSpace 2) (k : Fin 4) :
    (twoQubitQubitSpaceEquiv ψ).ofLp k = ψ.ofLp (twoQubitIndexEquiv.symm k) := by rfl

@[simp, grind =]
lemma twoQubitQubitSpaceEquiv_symm_apply (ψ : EuclideanSpace ℂ (Fin 4)) (x : Fin 2 → Bool) :
    (twoQubitQubitSpaceEquiv.symm ψ).ofLp x = ψ.ofLp (twoQubitIndexEquiv x) := by
  rw [twoQubitQubitSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- `twoQubitQubitSpaceEquiv` sends computational basis kets $|x\rangle$ to standard basis
vectors. -/
lemma twoQubitQubitSpaceEquiv_ket (x : Fin 2 → Bool) :
    twoQubitQubitSpaceEquiv (QuantumInformation.ket x) =
      EuclideanSpace.single (twoQubitIndexEquiv x) (1 : ℂ) := by
  ext k
  simp only [twoQubitQubitSpaceEquiv_apply, QuantumInformation.ket_apply,
    twoQubitIndexEquiv.symm_apply_eq]
  simp

/-- `twoQubitQubitSpaceEquiv.symm` sends `EuclideanSpace.single 0 1` to $|00\rangle$. -/
lemma twoQubitQubitSpaceEquiv_symm_single_zero :
    twoQubitQubitSpaceEquiv.symm (EuclideanSpace.single (0 : Fin 4) (1 : ℂ)) =
      QuantumInformation.ket (fun _ : Fin 2 ↦ false) := by
  apply twoQubitQubitSpaceEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply, twoQubitQubitSpaceEquiv_ket]; rfl

/-- Under `twoQubitQubitSpaceEquiv.symm`, `twoQubitUniformState` is the equal ket superposition. -/
theorem twoQubitQubitSpaceEquiv_symm_twoQubitUniformState :
    twoQubitQubitSpaceEquiv.symm twoQubitUniformState =
      (1 / 2 : ℂ) • ∑ x : Fin 2 → Bool, QuantumInformation.ket x := by
  ext x
  rw [twoQubitQubitSpaceEquiv_symm_apply, twoQubitUniformState_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply]; simp

/-- `twoQubitQubitSpaceEquiv.symm twoQubitUniformState` is a normalized quantum state. -/
theorem isNormalizedState_twoQubitQubitSpaceEquiv_symm :
    QuantumInformation.IsNormalizedState (twoQubitQubitSpaceEquiv.symm twoQubitUniformState) := by
  rw [QuantumInformation.isNormalizedState_iff, LinearIsometryEquiv.norm_map]
  exact (QuantumInformation.isNormalizedState_iff _).mp isNormalizedState_twoQubitUniform

end TwoQubitQFT

/-! ### Transmon Qubit Hamiltonian, Phase-Basis Schrödinger Equation, and Control Sets -/

section TransmonPhaseBasis

/-- The transmon charging energy $E_C = \frac{e^2}{2 C_\Sigma}$. -/
noncomputable def transmonChargingEnergy (e C_Sigma : ℝ) : ℝ := e ^ 2 / (2 * C_Sigma)

lemma transmonChargingEnergy_def (e C_Sigma : ℝ) :
    transmonChargingEnergy e C_Sigma = e ^ 2 / (2 * C_Sigma) := by rfl

/-- Under $0 < C_\Sigma$, the charging energy $E_C$ is nonnegative. -/
lemma transmonChargingEnergy_nonneg {e C_Sigma : ℝ} (hC : 0 < C_Sigma) :
    0 ≤ transmonChargingEnergy e C_Sigma := by rw [transmonChargingEnergy_def]; positivity

/-- Under $e \ne 0$ and $0 < C_\Sigma$, the charging energy $E_C$ is strictly positive. -/
lemma transmonChargingEnergy_pos {e C_Sigma : ℝ} (he : e ≠ 0) (hC : 0 < C_Sigma) :
    0 < transmonChargingEnergy e C_Sigma := by rw [transmonChargingEnergy_def]; positivity

/-- The phase-basis Cooper-pair charge operator
$(\widehat{n}\psi)(\varphi) = -i \partial_\varphi \psi(\varphi)$. -/
noncomputable def transmonChargeOp (ψ : ℝ → ℂ) (φ : ℝ) : ℂ := -Complex.I * deriv ψ φ

lemma transmonChargeOp_def (ψ : ℝ → ℂ) (φ : ℝ) :
    transmonChargeOp ψ φ = -Complex.I * deriv ψ φ := by rfl

/-- Subtractivity of `transmonChargeOp` at points of differentiability. -/
lemma transmonChargeOp_sub {ψ₁ ψ₂ : ℝ → ℂ} {φ : ℝ}
    (h₁ : DifferentiableAt ℝ ψ₁ φ) (h₂ : DifferentiableAt ℝ ψ₂ φ) :
    transmonChargeOp (fun θ ↦ ψ₁ θ - ψ₂ θ) φ =
      transmonChargeOp ψ₁ φ - transmonChargeOp ψ₂ φ := by
  rw [transmonChargeOp_def, transmonChargeOp_def, transmonChargeOp_def]
  change -Complex.I * deriv (ψ₁ - ψ₂) φ = -Complex.I * deriv ψ₁ φ - -Complex.I * deriv ψ₂ φ
  rw [deriv_sub h₁ h₂, mul_sub]

/-- Complex scalar homogeneity of `transmonChargeOp` at points of differentiability. -/
lemma transmonChargeOp_const_mul (c : ℂ) {ψ : ℝ → ℂ} {φ : ℝ} (hψ : DifferentiableAt ℝ ψ φ) :
    transmonChargeOp (fun θ ↦ c * ψ θ) φ = c * transmonChargeOp ψ φ := by
  rw [transmonChargeOp_def, transmonChargeOp_def, deriv_const_mul c hψ]; ring

/-- Translation equivariance of `transmonChargeOp`. -/
lemma transmonChargeOp_comp_sub_const (ψ : ℝ → ℂ) (a φ : ℝ) :
    transmonChargeOp (fun θ ↦ ψ (θ - a)) φ = transmonChargeOp ψ (φ - a) := by
  rw [transmonChargeOp_def, transmonChargeOp_def, deriv_comp_sub_const]

/-- The transmon charging momentum operator $P(\widehat{n}) = 4 E_C (\widehat{n} - n_g)^2$. -/
noncomputable def transmonMomentumOp (E_C n_g : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  ((4 * E_C : ℝ) : ℂ) *
    (transmonChargeOp (fun θ ↦ transmonChargeOp ψ θ - (n_g : ℂ) * ψ θ) φ -
      (n_g : ℂ) * (transmonChargeOp ψ φ - (n_g : ℂ) * ψ φ))

lemma transmonMomentumOp_def (E_C n_g : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    transmonMomentumOp E_C n_g ψ φ =
      ((4 * E_C : ℝ) : ℂ) *
        (transmonChargeOp (fun θ ↦ transmonChargeOp ψ θ - (n_g : ℂ) * ψ θ) φ -
          (n_g : ℂ) * (transmonChargeOp ψ φ - (n_g : ℂ) * ψ φ)) := by rfl

/-- Translation equivariance of `transmonMomentumOp`. -/
lemma transmonMomentumOp_comp_sub_const (E_C n_g : ℝ) (ψ : ℝ → ℂ) (a φ : ℝ) :
    transmonMomentumOp E_C n_g (fun θ ↦ ψ (θ - a)) φ =
      transmonMomentumOp E_C n_g ψ (φ - a) := by
  rw [transmonMomentumOp_def, transmonMomentumOp_def]
  have hinner :
      (fun θ ↦ transmonChargeOp (fun ξ ↦ ψ (ξ - a)) θ - (n_g : ℂ) * ψ (θ - a)) =
        fun θ ↦ (fun ξ ↦ transmonChargeOp ψ ξ - (n_g : ℂ) * ψ ξ) (θ - a) := by
    ext θ; rw [transmonChargeOp_comp_sub_const]
  rw [hinner,
    transmonChargeOp_comp_sub_const (fun ξ ↦ transmonChargeOp ψ ξ - (n_g : ℂ) * ψ ξ) a φ,
    transmonChargeOp_comp_sub_const]

/-- The transmon Josephson potential operator
$(Q(\widehat{\varphi})\psi)(\varphi) = -E_J \cos(\varphi)\psi(\varphi)$. -/
noncomputable def transmonJosephsonOp (E_J : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  -((E_J * Real.cos φ : ℝ) : ℂ) * ψ φ

lemma transmonJosephsonOp_def (E_J : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    transmonJosephsonOp E_J ψ φ = -((E_J * Real.cos φ : ℝ) : ℂ) * ψ φ := by rfl

/-- The phase-basis transmon Hamiltonian $H\psi = P(\widehat{n})\psi + Q(\widehat{\varphi})\psi$. -/
noncomputable def transmonHamiltonianOp (E_C E_J n_g : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  transmonMomentumOp E_C n_g ψ φ + transmonJosephsonOp E_J ψ φ

lemma transmonHamiltonianOp_def (E_C E_J n_g : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    transmonHamiltonianOp E_C E_J n_g ψ φ =
      transmonMomentumOp E_C n_g ψ φ + transmonJosephsonOp E_J ψ φ := by rfl

private lemma deriv_ofReal_apply (φ : ℝ) : deriv (fun θ : ℝ ↦ (θ : ℂ)) φ = 1 :=
  Complex.ofRealCLM.hasDerivAt.deriv

/-- Second-order differential-operator expansion of `transmonHamiltonianOp` on $C^2$
wavefunctions. -/
theorem transmonHamiltonianOp_eq_iterated_charge (E_C E_J n_g : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (φ : ℝ) :
    transmonHamiltonianOp E_C E_J n_g ψ φ =
      -((4 * E_C : ℝ) : ℂ) * iteratedDeriv 2 ψ φ +
        8 * Complex.I * (E_C : ℂ) * (n_g : ℂ) * deriv ψ φ +
        ((4 * E_C * n_g ^ 2 - E_J * Real.cos φ : ℝ) : ℂ) * ψ φ := by
  have hd0 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv ψ) := by
    simpa only [iteratedDeriv_one] using hψ.differentiable_iteratedDeriv' 1
  have hcharge_diff : DifferentiableAt ℝ (transmonChargeOp ψ) φ := by
    change DifferentiableAt ℝ (fun θ ↦ -Complex.I * deriv ψ θ) φ
    exact (hd1 φ).const_mul (-Complex.I)
  have hsub :
      transmonChargeOp (fun θ ↦ transmonChargeOp ψ θ - (n_g : ℂ) * ψ θ) φ =
        -Complex.I * deriv (transmonChargeOp ψ) φ - (n_g : ℂ) * (-Complex.I * deriv ψ φ) := by
    rw [transmonChargeOp_sub hcharge_diff ((hd0 φ).const_mul (n_g : ℂ)),
      transmonChargeOp_const_mul (n_g : ℂ) (hd0 φ)]; rfl
  have hderiv_charge : deriv (transmonChargeOp ψ) φ = -Complex.I * deriv (deriv ψ) φ := by
    change deriv (fun θ ↦ -Complex.I * deriv ψ θ) φ = -Complex.I * deriv (deriv ψ) φ
    exact deriv_const_mul (-Complex.I) (hd1 φ)
  have hiter2 : iteratedDeriv 2 ψ φ = deriv (deriv ψ) φ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [transmonHamiltonianOp_def, transmonMomentumOp_def, transmonJosephsonOp_def,
    hsub, hderiv_charge, ← hiter2, transmonChargeOp_def]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Canonical commutation relation $[\widehat{n}, \widehat{\varphi}]\psi(\varphi) =
-i \psi(\varphi)$ for $C^1$ wavefunctions in the phase basis $\widehat{n} = -i \partial_\varphi$. -/
theorem canonical_commutation_charge_phase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (φ : ℝ) :
    transmonChargeOp (fun θ ↦ (θ : ℂ) * ψ θ) φ - (φ : ℂ) * transmonChargeOp ψ φ =
      -Complex.I * ψ φ := by
  have hdψ : DifferentiableAt ℝ ψ φ := hψ.differentiable (by norm_num) φ
  have hd_ofReal : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ : ℂ)) φ :=
    Complex.ofRealCLM.differentiableAt
  have hmul : (fun θ : ℝ ↦ (θ : ℂ) * ψ θ) = (fun θ : ℝ ↦ (θ : ℂ)) * ψ := rfl
  rw [transmonChargeOp_def, transmonChargeOp_def, hmul, deriv_mul hd_ofReal hdψ,
    deriv_ofReal_apply, one_mul]; ring

/-- Scaled canonical commutation relation $[\hbar \widehat{n}, \widehat{\varphi}]\psi(\varphi) =
-i \hbar \psi(\varphi)$ in the phase basis $\widehat{n} = -i \partial_\varphi$. -/
theorem canonical_commutation_scaled_charge_phase (hbar : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (φ : ℝ) :
    (hbar : ℂ) * transmonChargeOp (fun θ ↦ (θ : ℂ) * ψ θ) φ -
      (φ : ℂ) * ((hbar : ℂ) * transmonChargeOp ψ φ) = -Complex.I * (hbar : ℂ) * ψ φ := by
  linear_combination (hbar : ℂ) * canonical_commutation_charge_phase hψ φ

/-- Reversed-order scaled commutation relation
$[\widehat{\varphi}, \hbar \widehat{n}]\psi(\varphi) = i \hbar \psi(\varphi)$ in the phase basis. -/
theorem canonical_commutation_phase_scaled_charge (hbar : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (φ : ℝ) :
    (φ : ℂ) * ((hbar : ℂ) * transmonChargeOp ψ φ) -
      (hbar : ℂ) * transmonChargeOp (fun θ ↦ (θ : ℂ) * ψ θ) φ = Complex.I * (hbar : ℂ) * ψ φ := by
  linear_combination -canonical_commutation_scaled_charge_phase hbar hψ φ

/-- Sign-convention witness on $\psi \equiv 1$ for $\hbar \ne 0$:
$([\hbar \widehat{n}, \widehat{\varphi}] 1)(0) = -i \hbar \ne i \hbar$, and for $\hbar > 0$,
$([\widehat{n}, \widehat{\varphi}] 1)(0) = -i \ne \hbar i$. -/
theorem canonical_commutation_scaled_charge_phase_ne_pos {hbar : ℝ} (hhbar : 0 < hbar) :
    ((hbar : ℂ) * transmonChargeOp (fun θ ↦ (θ : ℂ) * (1 : ℂ)) 0 -
        ((0 : ℝ) : ℂ) * ((hbar : ℂ) * transmonChargeOp (fun _ ↦ (1 : ℂ)) 0) ≠
          Complex.I * (hbar : ℂ)) ∧
      (transmonChargeOp (fun θ ↦ (θ : ℂ) * (1 : ℂ)) 0 -
        ((0 : ℝ) : ℂ) * transmonChargeOp (fun _ ↦ (1 : ℂ)) 0 ≠
          (hbar : ℂ) * Complex.I) := by
  refine ⟨?_, ?_⟩
  · rw [canonical_commutation_scaled_charge_phase hbar (ψ := fun _ ↦ (1 : ℂ)) contDiff_const 0]
    simp only [mul_one]
    intro heq
    have him := congrArg Complex.im heq
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_re, one_mul, Complex.ofReal_im] at him
    linarith
  · rw [canonical_commutation_charge_phase (ψ := fun _ ↦ (1 : ℂ)) contDiff_const 0]
    simp only [mul_one]
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.ofReal_re, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
    linarith

private lemma periodic_deriv {f : ℝ → ℂ} {T : ℝ} (hf : ∀ x : ℝ, f (x + T) = f x) (x : ℝ) :
    deriv f (x + T) = deriv f x := by
  rw [← deriv_comp_add_const f T x, funext hf]

/-- Periodicity of `transmonHamiltonianOp` under $2\pi$-periodic boundary conditions. -/
theorem transmonHamiltonianOp_periodic (E_C E_J n_g : ℝ) {ψ : ℝ → ℂ}
    (hper : ∀ φ : ℝ, ψ (φ + 2 * Real.pi) = ψ φ) :
    ∀ k : ℤ, ∀ φ : ℝ,
      transmonHamiltonianOp E_C E_J n_g ψ (φ + 2 * (k : ℝ) * Real.pi) =
        transmonHamiltonianOp E_C E_J n_g ψ φ := by
  have hcharge : ∀ φ : ℝ, transmonChargeOp ψ (φ + 2 * Real.pi) = transmonChargeOp ψ φ := fun φ ↦ by
    rw [transmonChargeOp_def, transmonChargeOp_def, periodic_deriv hper]
  have hshift : ∀ φ : ℝ,
      (transmonChargeOp ψ (φ + 2 * Real.pi) - (n_g : ℂ) * ψ (φ + 2 * Real.pi)) =
        transmonChargeOp ψ φ - (n_g : ℂ) * ψ φ := fun φ ↦ by rw [hcharge, hper]
  have hcharge2 : ∀ φ : ℝ,
      transmonChargeOp (fun θ ↦ transmonChargeOp ψ θ - (n_g : ℂ) * ψ θ) (φ + 2 * Real.pi) =
        transmonChargeOp (fun θ ↦ transmonChargeOp ψ θ - (n_g : ℂ) * ψ θ) φ := fun φ ↦ by
    rw [transmonChargeOp_def, transmonChargeOp_def, periodic_deriv hshift]
  have hH : Function.Periodic (transmonHamiltonianOp E_C E_J n_g ψ) (2 * Real.pi) := fun φ ↦ by
    simp only [transmonHamiltonianOp_def, transmonMomentumOp_def, transmonJosephsonOp_def,
      hcharge2, hcharge, hper, Real.cos_add_two_pi]
  intro k φ
  have hk := hH.int_mul k φ
  rwa [show (k : ℝ) * (2 * Real.pi) = 2 * (k : ℝ) * Real.pi by ring] at hk

private lemma hasDerivAt_planeWave (k : ℤ) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) φ := by
  have h_lin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (k : ℂ) * (θ : ℂ)) (Complex.I * (k : ℂ)) φ := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (k : ℂ))
  simpa [mul_comm] using h_lin.cexp

private lemma transmonChargeOp_planeWave (k : ℤ) (φ : ℝ) :
    transmonChargeOp (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) φ =
      (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by
  rw [transmonChargeOp_def, (hasDerivAt_planeWave k φ).deriv]
  calc
    -Complex.I * (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)))
        = (-Complex.I * Complex.I) * (k : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by ring
    _ = (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by simp

/-- Action of `transmonHamiltonianOp` on the charge-basis plane wave
$\varphi \mapsto e^{i k \varphi}$. -/
theorem transmonHamiltonianOp_planeWave (E_C E_J n_g : ℝ) (k : ℤ) (φ : ℝ) :
    transmonHamiltonianOp E_C E_J n_g
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) φ =
      ((4 * E_C * ((k : ℝ) - n_g) ^ 2 - E_J * Real.cos φ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by
  let e_k : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have h1 : (fun θ ↦ transmonChargeOp e_k θ - (n_g : ℂ) * e_k θ) =
      fun θ ↦ ((k : ℂ) - (n_g : ℂ)) * e_k θ := by ext θ; rw [transmonChargeOp_planeWave k θ]; ring
  rw [transmonHamiltonianOp_def, transmonMomentumOp_def, transmonJosephsonOp_def, h1,
    transmonChargeOp_const_mul ((k : ℂ) - (n_g : ℂ)) (hasDerivAt_planeWave k φ).differentiableAt,
    transmonChargeOp_planeWave k φ]
  push_cast; ring

/-- Charge-basis diagonalization at $E_J = 0, n_g = 0$ matching
`QuantumInformation.transmonHamiltonian`. -/
theorem transmonHamiltonianOp_planeWave_zero_josephson (E_C : ℝ) (N : ℕ) (k : Fin N) (φ : ℝ) :
    transmonHamiltonianOp E_C 0 0
      (fun θ : ℝ ↦ Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))) φ =
      QuantumInformation.transmonHamiltonian N (4 * E_C) (-8 * E_C) k k *
        Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (φ : ℂ)) := by
  have hk := transmonHamiltonianOp_planeWave E_C 0 0 (k : ℕ) φ
  rw [QuantumInformation.transmonHamiltonian_apply]
  simp only [↓reduceIte, Int.cast_natCast, sub_zero, zero_mul] at hk ⊢
  rw [hk]; congr 1; push_cast; ring

/-- Classical $C^2$-in-phase, time-differentiable solution predicate for the time-dependent
phase-basis transmon Schrödinger equation $H(E_C(t), E_J(t), n_g)\psi = i\hbar\partial_t\psi$
with $2\pi$-periodic spatial boundary conditions $\psi(\varphi + 2 k \pi, t) = \psi(\varphi, t)$. -/
def IsTransmonPhaseSchrodingerSol (hbar : ℝ) (E_C E_J : ℝ → ℝ) (n_g : ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun φ : ℝ ↦ ψ φ t)) ∧
    (∀ φ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ψ φ s) t) ∧
    (∀ k : ℤ, ∀ φ t : ℝ, ψ (φ + 2 * (k : ℝ) * Real.pi) t = ψ φ t) ∧
    ∀ φ t : ℝ,
      transmonHamiltonianOp (E_C t) (E_J t) n_g (fun θ : ℝ ↦ ψ θ t) φ =
        Complex.I * (hbar : ℂ) * deriv (fun s : ℝ ↦ ψ φ s) t

@[simp, grind =]
lemma isTransmonPhaseSchrodingerSol_iff (hbar : ℝ) (E_C E_J : ℝ → ℝ) (n_g : ℝ)
    (ψ : ℝ → ℝ → ℂ) :
    IsTransmonPhaseSchrodingerSol hbar E_C E_J n_g ψ ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun φ : ℝ ↦ ψ φ t)) ∧
        (∀ φ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ψ φ s) t) ∧
        (∀ k : ℤ, ∀ φ t : ℝ, ψ (φ + 2 * (k : ℝ) * Real.pi) t = ψ φ t) ∧
        ∀ φ t : ℝ,
          transmonHamiltonianOp (E_C t) (E_J t) n_g (fun θ : ℝ ↦ ψ θ t) φ =
            Complex.I * (hbar : ℂ) * deriv (fun s : ℝ ↦ ψ φ s) t := by rfl

/-- Charge-eigenmode wavefunction
$\psi_k(\varphi, t) = \exp(i k \varphi - i (4 E_C (k - n_g)^2 / \hbar) t)$ at $E_J = 0$. -/
noncomputable def transmonFreeEigenmode (hbar E_C n_g : ℝ) (k : ℤ) (φ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ) -
    Complex.I * ((4 * E_C * ((k : ℝ) - n_g) ^ 2 / hbar : ℝ) : ℂ) * (t : ℂ))

lemma transmonFreeEigenmode_def (hbar E_C n_g : ℝ) (k : ℤ) (φ t : ℝ) :
    transmonFreeEigenmode hbar E_C n_g k φ t =
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ) -
        Complex.I * ((4 * E_C * ((k : ℝ) - n_g) ^ 2 / hbar : ℝ) : ℂ) * (t : ℂ)) := by rfl

/-- `transmonFreeEigenmode` is everywhere nonzero. -/
theorem transmonFreeEigenmode_ne_zero (hbar E_C n_g : ℝ) (k : ℤ) (φ t : ℝ) :
    transmonFreeEigenmode hbar E_C n_g k φ t ≠ 0 :=
  Complex.exp_ne_zero _

/-- For $\hbar > 0$, `transmonFreeEigenmode hbar E_C n_g k` solves `IsTransmonPhaseSchrodingerSol`
at constant charging energy $E_C$ and zero Josephson energy $E_J = 0$. -/
theorem isTransmonPhaseSchrodingerSol_transmonFreeEigenmode
    {hbar : ℝ} (hhbar : 0 < hbar) (E_C n_g : ℝ) (k : ℤ) :
    IsTransmonPhaseSchrodingerSol hbar (fun _ ↦ E_C) (fun _ ↦ 0) n_g
      (transmonFreeEigenmode hbar E_C n_g k) := by
  let ω : ℝ := 4 * E_C * ((k : ℝ) - n_g) ^ 2 / hbar
  have hdt : ∀ φ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ transmonFreeEigenmode hbar E_C n_g k φ s)
        (-Complex.I * (ω : ℂ) * transmonFreeEigenmode hbar E_C n_g k φ t) t := fun φ t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
    have hsub := hs.const_sub (Complex.I * (k : ℂ) * (φ : ℂ))
    exact hsub.cexp.congr_deriv (by simp only [transmonFreeEigenmode_def, ω]; ring)
  refine ⟨fun _ ↦ ((contDiff_const.mul Complex.ofRealCLM.contDiff).sub contDiff_const).cexp,
    fun φ t ↦ (hdt φ t).differentiableAt, fun m φ t ↦ ?_, fun φ t ↦ ?_⟩
  · simp only [transmonFreeEigenmode_def]
    have hexp :
        Complex.I * (k : ℂ) * ((φ + 2 * (m : ℝ) * Real.pi : ℝ) : ℂ) -
            Complex.I * (ω : ℂ) * (t : ℂ) =
          (Complex.I * (k : ℂ) * (φ : ℂ) - Complex.I * (ω : ℂ) * (t : ℂ)) +
            ((m * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · let c : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
    let e_k : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    have hfac : ∀ θ : ℝ, transmonFreeEigenmode hbar E_C n_g k θ t = c * e_k θ := fun θ ↦ by
      rw [transmonFreeEigenmode_def, ← Complex.exp_add]; congr 1; ring
    have heq_fn : (fun θ ↦ transmonFreeEigenmode hbar E_C n_g k θ t) = fun θ ↦ c * e_k θ :=
      funext hfac
    have h1 : (fun θ ↦ transmonChargeOp (fun ξ ↦ transmonFreeEigenmode hbar E_C n_g k ξ t) θ -
        (n_g : ℂ) * transmonFreeEigenmode hbar E_C n_g k θ t) =
        fun θ ↦ (c * ((k : ℂ) - (n_g : ℂ))) * e_k θ := by
      ext θ
      rw [heq_fn, hfac θ, transmonChargeOp_const_mul c (hasDerivAt_planeWave k θ).differentiableAt,
        transmonChargeOp_planeWave k θ]
      change c * ((k : ℂ) * e_k θ) - (n_g : ℂ) * (c * e_k θ) = (c * ((k : ℂ) - (n_g : ℂ))) * e_k θ
      ring
    have hω : (hbar : ℂ) * (ω : ℂ) = ((4 * E_C * ((k : ℝ) - n_g) ^ 2 : ℝ) : ℂ) := by
      simp only [ω, Complex.ofReal_div]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hhbar.ne')
    rw [transmonHamiltonianOp_def, transmonMomentumOp_def, transmonJosephsonOp_def, h1, heq_fn,
      transmonChargeOp_const_mul (c * ((k : ℂ) - (n_g : ℂ)))
        (hasDerivAt_planeWave k φ).differentiableAt,
      transmonChargeOp_const_mul c (hasDerivAt_planeWave k φ).differentiableAt,
      transmonChargeOp_planeWave k φ, (hdt φ t).deriv, hfac φ]
    have hrhs : Complex.I * (hbar : ℂ) * (-Complex.I * (ω : ℂ) * (c * e_k φ)) =
        ((hbar : ℂ) * (ω : ℂ)) * (c * e_k φ) := by ring_nf; rw [Complex.I_sq]; ring
    rw [hrhs, hω]; dsimp only [e_k]; push_cast; ring

/-- Single-parameter admissible Josephson energy control interval $[E_{J,\min}, E_{J,\max}]$. -/
def transmonJosephsonControlSet (E_J_min E_J_max : ℝ) : Set ℝ := Set.Icc E_J_min E_J_max

lemma transmonJosephsonControlSet_def (E_J_min E_J_max : ℝ) :
    transmonJosephsonControlSet E_J_min E_J_max = Set.Icc E_J_min E_J_max := by rfl

@[simp, grind =]
lemma mem_transmonJosephsonControlSet_iff {E_J_min E_J_max E_J : ℝ} :
    E_J ∈ transmonJosephsonControlSet E_J_min E_J_max ↔ E_J_min ≤ E_J ∧ E_J ≤ E_J_max := by rfl

/-- Convexity of `transmonJosephsonControlSet`. -/
theorem convex_transmonJosephsonControlSet (E_J_min E_J_max : ℝ) :
    Convex ℝ (transmonJosephsonControlSet E_J_min E_J_max) :=
  convex_Icc E_J_min E_J_max

/-- Two-parameter admissible transmon control box
$[E_{J,\min}, E_{J,\max}] \times [E_{C,\min}, E_{C,\max}]$ for $\theta = (E_J, E_C)$. -/
def transmonDualControlSet (E_J_min E_J_max E_C_min E_C_max : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc E_J_min E_J_max ×ˢ Set.Icc E_C_min E_C_max

lemma transmonDualControlSet_def (E_J_min E_J_max E_C_min E_C_max : ℝ) :
    transmonDualControlSet E_J_min E_J_max E_C_min E_C_max =
      Set.Icc E_J_min E_J_max ×ˢ Set.Icc E_C_min E_C_max := by rfl

@[simp, grind =]
lemma mem_transmonDualControlSet_iff {E_J_min E_J_max E_C_min E_C_max : ℝ} {p : ℝ × ℝ} :
    p ∈ transmonDualControlSet E_J_min E_J_max E_C_min E_C_max ↔
      (E_J_min ≤ p.1 ∧ p.1 ≤ E_J_max) ∧ E_C_min ≤ p.2 ∧ p.2 ≤ E_C_max := by rfl

/-- Convexity of `transmonDualControlSet`. -/
theorem convex_transmonDualControlSet (E_J_min E_J_max E_C_min E_C_max : ℝ) :
    Convex ℝ (transmonDualControlSet E_J_min E_J_max E_C_min E_C_max) :=
  (convex_Icc E_J_min E_J_max).prod (convex_Icc E_C_min E_C_max)

/-- Under $0 \le E_{J,\min} \le E_{J,\max}$ and $0 < E_{C,\min} \le E_{C,\max}$, the ratio
$(E_J, E_C) \mapsto E_J / E_C$ over `transmonDualControlSet` spans
$[E_{J,\min} / E_{C,\max}, E_{J,\max} / E_{C,\min}]$. -/
theorem image_div_transmonDualControlSet
    {E_J_min E_J_max E_C_min E_C_max : ℝ}
    (hJ_nonneg : 0 ≤ E_J_min) (hJ : E_J_min ≤ E_J_max)
    (hC_pos : 0 < E_C_min) (hC : E_C_min ≤ E_C_max) :
    (fun p : ℝ × ℝ ↦ p.1 / p.2) ''
      transmonDualControlSet E_J_min E_J_max E_C_min E_C_max =
      Set.Icc (E_J_min / E_C_max) (E_J_max / E_C_min) := by
  have hC_max_pos : 0 < E_C_max := hC_pos.trans_le hC
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    have hy_pos : 0 < y := hC_pos.trans_le hy1
    exact ⟨(div_le_div_of_nonneg_left hJ_nonneg hy_pos hy2).trans
        (div_le_div_of_nonneg_right hx1 hy_pos.le),
      (div_le_div_of_nonneg_right hx2 hy_pos.le).trans
        (div_le_div_of_nonneg_left (hJ_nonneg.trans hJ) hC_pos hy1)⟩
  · rintro ⟨hr_lo, hr_hi⟩
    by_cases hr_mid : r ≤ E_J_min / E_C_min
    · rcases hJ_nonneg.eq_or_lt with hJ0 | hJ_pos
      · subst hJ0
        simp only [zero_div] at hr_lo hr_mid
        have hr0 : r = 0 := le_antisymm hr_mid hr_lo
        subst hr0
        exact ⟨(0, E_C_max), ⟨⟨le_rfl, hJ⟩, ⟨hC, le_rfl⟩⟩, zero_div E_C_max⟩
      · have hr_pos : 0 < r := (div_pos hJ_pos hC_max_pos).trans_le hr_lo
        refine ⟨(E_J_min, E_J_min / r), ⟨⟨le_rfl, hJ⟩, ⟨?_, ?_⟩⟩, div_div_cancel₀ hJ_pos.ne'⟩
        · rwa [le_div_iff₀ hr_pos, mul_comm, ← le_div_iff₀ hC_pos]
        · rwa [div_le_iff₀ hr_pos, mul_comm, ← div_le_iff₀ hC_max_pos]
    · push Not at hr_mid
      exact ⟨(r * E_C_min, E_C_min),
        ⟨⟨(div_le_iff₀ hC_pos).mp hr_mid.le, (le_div_iff₀ hC_pos).mp hr_hi⟩, ⟨le_rfl, hC⟩⟩,
        mul_div_cancel_right₀ r hC_pos.ne'⟩

end TransmonPhaseBasis

/-! ### Fluxonium Qubit Hamiltonian, Phase-Basis Schrödinger Equation, and Control Sets -/

section FluxoniumPhaseBasis

/-- The fluxonium inductive potential operator
$(H_L \psi)(\varphi) = \frac{1}{2} E_L \varphi^2 \psi(\varphi)$. -/
noncomputable def fluxoniumInductiveOp (E_L : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  ((E_L / 2 : ℝ) : ℂ) * ((φ ^ 2 : ℝ) : ℂ) * ψ φ

lemma fluxoniumInductiveOp_def (E_L : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    fluxoniumInductiveOp E_L ψ φ = ((E_L / 2 : ℝ) : ℂ) * ((φ ^ 2 : ℝ) : ℂ) * ψ φ := by rfl

/-- The phase-basis fluxonium Hamiltonian operator
$4 E_C (-i\partial_\varphi - n_g)^2 \psi - E_J \cos(\varphi + \varphi_{\mathrm{ext}})\psi +
\frac{1}{2} E_L \varphi^2 \psi$. -/
noncomputable def fluxoniumHamiltonianOp (E_C E_J E_L n_g φ_ext : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) : ℂ :=
  transmonMomentumOp E_C n_g ψ φ -
    ((E_J * Real.cos (φ + φ_ext) : ℝ) : ℂ) * ψ φ + fluxoniumInductiveOp E_L ψ φ

lemma fluxoniumHamiltonianOp_def (E_C E_J E_L n_g φ_ext : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    fluxoniumHamiltonianOp E_C E_J E_L n_g φ_ext ψ φ =
      transmonMomentumOp E_C n_g ψ φ -
        ((E_J * Real.cos (φ + φ_ext) : ℝ) : ℂ) * ψ φ + fluxoniumInductiveOp E_L ψ φ := by rfl

/-- Decomposition of `fluxoniumHamiltonianOp` into a flux-shifted transmon Hamiltonian plus
`fluxoniumInductiveOp`. -/
theorem fluxoniumHamiltonianOp_eq_shifted_transmon_add_inductive
    (E_C E_J E_L n_g φ_ext : ℝ) (ψ : ℝ → ℂ) (φ : ℝ) :
    fluxoniumHamiltonianOp E_C E_J E_L n_g φ_ext ψ φ =
      transmonHamiltonianOp E_C E_J n_g (fun θ ↦ ψ (θ - φ_ext)) (φ + φ_ext) +
        fluxoniumInductiveOp E_L ψ φ := by
  rw [fluxoniumHamiltonianOp_def, transmonHamiltonianOp_def, transmonMomentumOp_comp_sub_const,
    transmonJosephsonOp_def, add_sub_cancel_right]; ring

/-- Second-order differential-operator expansion of `fluxoniumHamiltonianOp` on $C^2$
wavefunctions. -/
theorem fluxoniumHamiltonianOp_eq_iterated_charge
    (E_C E_J E_L n_g φ_ext : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (φ : ℝ) :
    fluxoniumHamiltonianOp E_C E_J E_L n_g φ_ext ψ φ =
      -((4 * E_C : ℝ) : ℂ) * iteratedDeriv 2 ψ φ +
        8 * Complex.I * (E_C : ℂ) * (n_g : ℂ) * deriv ψ φ +
        ((4 * E_C * n_g ^ 2 - E_J * Real.cos (φ + φ_ext) + (E_L / 2) * φ ^ 2 : ℝ) : ℂ) * ψ φ := by
  have htr := transmonHamiltonianOp_eq_iterated_charge E_C 0 n_g hψ φ
  rw [transmonHamiltonianOp_def, transmonJosephsonOp_def, zero_mul, Complex.ofReal_zero, neg_zero,
    zero_mul, add_zero, sub_zero] at htr
  rw [fluxoniumHamiltonianOp_def, htr, fluxoniumInductiveOp_def]; push_cast; ring

/-- When $E_L \ne 0$, the fluxonium inductive potential $\varphi \mapsto \frac{1}{2} E_L \varphi^2$
is not $2\pi$-periodic. -/
theorem fluxonium_inductive_not_periodic {E_L : ℝ} (hE : E_L ≠ 0) :
    ¬ Function.Periodic (fun φ : ℝ ↦ (E_L / 2) * φ ^ 2) (2 * Real.pi) := by
  intro hper
  have h0 := hper 0
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
  exact mul_ne_zero (div_ne_zero hE two_ne_zero)
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)) h0

/-- Operator-level $2\pi$-periodicity failure witness for `fluxoniumInductiveOp` when
$E_L \ne 0$. -/
theorem fluxoniumInductiveOp_not_periodic {E_L : ℝ} (hE : E_L ≠ 0) :
    fluxoniumInductiveOp E_L (fun _ ↦ 1) (0 + 2 * Real.pi) ≠
      fluxoniumInductiveOp E_L (fun _ ↦ 1) 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [fluxoniumInductiveOp_def, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hre
  exact mul_ne_zero (div_ne_zero hE two_ne_zero)
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hre

/-- Classical $C^2$-in-phase, time-differentiable solution predicate for the time-dependent
phase-basis fluxonium Schrödinger equation
$H_{\mathrm{flux}}(E_C(t), E_J(t), E_L, n_g, \varphi_{\mathrm{ext}}(t))\psi =
i\hbar\partial_t\psi$. -/
def IsFluxoniumPhaseSchrodingerSol (hbar : ℝ) (E_C E_J : ℝ → ℝ) (E_L n_g : ℝ)
    (φ_ext : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun φ : ℝ ↦ ψ φ t)) ∧
    (∀ φ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ψ φ s) t) ∧
    ∀ φ t : ℝ,
      fluxoniumHamiltonianOp (E_C t) (E_J t) E_L n_g (φ_ext t) (fun θ : ℝ ↦ ψ θ t) φ =
        Complex.I * (hbar : ℂ) * deriv (fun s : ℝ ↦ ψ φ s) t

@[simp, grind =]
lemma isFluxoniumPhaseSchrodingerSol_iff (hbar : ℝ) (E_C E_J : ℝ → ℝ) (E_L n_g : ℝ)
    (φ_ext : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsFluxoniumPhaseSchrodingerSol hbar E_C E_J E_L n_g φ_ext ψ ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun φ : ℝ ↦ ψ φ t)) ∧
        (∀ φ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ψ φ s) t) ∧
        ∀ φ t : ℝ,
          fluxoniumHamiltonianOp (E_C t) (E_J t) E_L n_g (φ_ext t) (fun θ : ℝ ↦ ψ θ t) φ =
            Complex.I * (hbar : ℂ) * deriv (fun s : ℝ ↦ ψ φ s) t := by rfl

/-- At $E_L = 0$ and $\varphi_{\mathrm{ext}} = 0$, `IsTransmonPhaseSchrodingerSol` is equivalent to
`IsFluxoniumPhaseSchrodingerSol` together with $2\pi$-periodic spatial boundary conditions. -/
theorem isTransmonPhaseSchrodingerSol_iff_fluxonium_zero
    (hbar : ℝ) (E_C E_J : ℝ → ℝ) (n_g : ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsTransmonPhaseSchrodingerSol hbar E_C E_J n_g ψ ↔
      IsFluxoniumPhaseSchrodingerSol hbar E_C E_J 0 n_g (fun _ ↦ 0) ψ ∧
        ∀ k : ℤ, ∀ φ t : ℝ, ψ (φ + 2 * (k : ℝ) * Real.pi) t = ψ φ t := by
  have hham : ∀ φ t : ℝ,
      fluxoniumHamiltonianOp (E_C t) (E_J t) 0 n_g 0 (fun θ : ℝ ↦ ψ θ t) φ =
        transmonHamiltonianOp (E_C t) (E_J t) n_g (fun θ : ℝ ↦ ψ θ t) φ := fun φ t ↦ by
    rw [fluxoniumHamiltonianOp_eq_shifted_transmon_add_inductive, fluxoniumInductiveOp_def]; simp
  simp only [isTransmonPhaseSchrodingerSol_iff, isFluxoniumPhaseSchrodingerSol_iff, hham]; tauto

/-- Three-parameter admissible fluxonium control box
$[E_{J,\min}, E_{J,\max}] \times [E_{C,\min}, E_{C,\max}] \times
[\varphi_{\mathrm{ext},\min}, \varphi_{\mathrm{ext},\max}]$. -/
def fluxoniumTripleControlSet
    (E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc E_J_min E_J_max ×ˢ (Set.Icc E_C_min E_C_max ×ˢ Set.Icc φ_ext_min φ_ext_max)

lemma fluxoniumTripleControlSet_def
    (E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max : ℝ) :
    fluxoniumTripleControlSet E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max =
      Set.Icc E_J_min E_J_max ×ˢ (Set.Icc E_C_min E_C_max ×ˢ Set.Icc φ_ext_min φ_ext_max) := by
  rfl

@[simp, grind =]
lemma mem_fluxoniumTripleControlSet_iff
    {E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ fluxoniumTripleControlSet E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max ↔
      (E_J_min ≤ p.1 ∧ p.1 ≤ E_J_max) ∧ (E_C_min ≤ p.2.1 ∧ p.2.1 ≤ E_C_max) ∧
        φ_ext_min ≤ p.2.2 ∧ p.2.2 ≤ φ_ext_max := by rfl

/-- Convexity of `fluxoniumTripleControlSet`. -/
theorem convex_fluxoniumTripleControlSet
    (E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max : ℝ) :
    Convex ℝ (fluxoniumTripleControlSet E_J_min E_J_max E_C_min E_C_max φ_ext_min φ_ext_max) :=
  (convex_Icc E_J_min E_J_max).prod
    ((convex_Icc E_C_min E_C_max).prod (convex_Icc φ_ext_min φ_ext_max))

/-- Harmonic-oscillator Gaussian ground-state wavefunction
$\psi(\varphi, t) = \exp(-\mathrm{i}\,\omega t)\,\exp(-\alpha \varphi^2)$ with
$\alpha = \frac{1}{4}\sqrt{E_L / (2 E_C)}$ and $\omega = 8 E_C \alpha / \hbar$ for the purely
inductive ($E_J = 0, n_g = 0$) fluxonium Hamiltonian at positive inductive energy $E_L > 0$. -/
noncomputable def fluxoniumGaussianGroundState (hbar E_C E_L φ t : ℝ) : ℂ :=
  let α : ℝ := Real.sqrt (E_L / (2 * E_C)) / 4
  let ω : ℝ := 8 * E_C * α / hbar
  Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (Real.exp (-α * φ ^ 2) : ℂ)

/-- Non-trivial positive-inductive-energy ($E_L > 0$) witness for `IsFluxoniumPhaseSchrodingerSol`
with $E_C > 0$, $\hbar > 0$, $E_J = 0$, $n_g = 0$, and arbitrary external flux trajectory
$\varphi_{\mathrm{ext}}$. -/
theorem isFluxoniumPhaseSchrodingerSol_fluxoniumGaussianGroundState
    {hbar E_C E_L : ℝ} (hhbar : 0 < hbar) (hEC : 0 < E_C) (hEL : 0 < E_L)
    (φ_ext : ℝ → ℝ) :
    IsFluxoniumPhaseSchrodingerSol hbar (fun _ ↦ E_C) (fun _ ↦ 0) E_L 0 φ_ext
      (fluxoniumGaussianGroundState hbar E_C E_L) ∧
      fluxoniumGaussianGroundState hbar E_C E_L 0 0 ≠ 0 := by
  let α : ℝ := Real.sqrt (E_L / (2 * E_C)) / 4
  let ω : ℝ := 8 * E_C * α / hbar
  have hdt : ∀ φ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ fluxoniumGaussianGroundState hbar E_C E_L φ s)
        (-Complex.I * (ω : ℂ) * fluxoniumGaussianGroundState hbar E_C E_L φ t) t := fun φ t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ -Complex.I * (ω : ℂ) * (s : ℂ)) (-Complex.I * (ω : ℂ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (ω : ℂ))
    exact (hs.cexp.mul_const ((Real.exp (-α * φ ^ 2) : ℝ) : ℂ)).congr_deriv
      (by simp only [fluxoniumGaussianGroundState, α, ω]; ring)
  have hc2 : ∀ t : ℝ, ContDiff ℝ 2 (fun φ : ℝ ↦ fluxoniumGaussianGroundState hbar E_C E_L φ t) :=
    fun t ↦ by
      dsimp [fluxoniumGaussianGroundState]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (by fun_prop : ContDiff ℝ 2 fun φ : ℝ ↦ Real.exp (-α * φ ^ 2)))
  refine ⟨⟨hc2, fun φ t ↦ (hdt φ t).differentiableAt, fun φ t ↦ ?_⟩,
    by simp [fluxoniumGaussianGroundState]⟩
  rw [fluxoniumHamiltonianOp_eq_iterated_charge E_C 0 E_L 0 (φ_ext t) (hc2 t) φ, (hdt φ t).deriv]
  let c : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have hd1 : ∀ θ : ℝ, HasDerivAt (fun ξ : ℝ ↦ Real.exp (-α * ξ ^ 2))
      ((-2 * α * θ) * Real.exp (-α * θ ^ 2)) θ := fun θ ↦ by
    have hsq_d : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (2 * θ) θ := by
      have hm := ((hasDerivAt_id' θ).mul (hasDerivAt_id' θ)).congr_deriv
        (by ring : 1 * θ + θ * 1 = 2 * θ)
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ sq ξ)
    have hp : HasDerivAt (fun ξ : ℝ ↦ -α * ξ ^ 2) (-2 * α * θ) θ := by
      convert hsq_d.const_mul (-α) using 1; ring
    convert hp.exp using 1; ring
  have hd1_c : deriv (fun ξ : ℝ ↦ fluxoniumGaussianGroundState hbar E_C E_L ξ t) =
      fun θ : ℝ ↦ c * (((-2 * α * θ) * Real.exp (-α * θ ^ 2) : ℝ) : ℂ) :=
    funext fun θ ↦ ((hd1 θ).ofReal_comp.const_mul c).deriv
  have hd2_r : HasDerivAt (fun θ : ℝ ↦ (-2 * α * θ) * Real.exp (-α * θ ^ 2))
      ((-2 * α + 4 * α ^ 2 * φ ^ 2) * Real.exp (-α * φ ^ 2)) φ :=
    (((hasDerivAt_id' φ).const_mul (-2 * α)).mul (hd1 φ)).congr_deriv (by ring)
  have hd2_c : iteratedDeriv 2 (fun ξ : ℝ ↦ fluxoniumGaussianGroundState hbar E_C E_L ξ t) φ =
      c * (((-2 * α + 4 * α ^ 2 * φ ^ 2) * Real.exp (-α * φ ^ 2) : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_c]
    exact (hd2_r.ofReal_comp.const_mul c).deriv
  have hsq : 16 * E_C * α ^ 2 = E_L / 2 := by
    have hsq_rt : Real.sqrt (E_L / (2 * E_C)) ^ 2 = E_L / (2 * E_C) :=
      Real.sq_sqrt (by positivity)
    calc 16 * E_C * α ^ 2 = E_C * Real.sqrt (E_L / (2 * E_C)) ^ 2 := by dsimp [α]; ring
      _ = E_C * (E_L / (2 * E_C)) := by rw [hsq_rt]
      _ = E_L / 2 := by field_simp [hEC.ne']
  have hω : (hbar : ℂ) * (ω : ℂ) = ((8 * E_C * α : ℝ) : ℂ) := by
    simp only [ω, Complex.ofReal_div]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hhbar.ne')
  have hfg : fluxoniumGaussianGroundState hbar E_C E_L φ t =
      c * ((Real.exp (-α * φ ^ 2) : ℝ) : ℂ) := rfl
  rw [hd2_c]
  have hrhs : Complex.I * (hbar : ℂ) *
      (-Complex.I * (ω : ℂ) * fluxoniumGaussianGroundState hbar E_C E_L φ t) =
      ((hbar : ℂ) * (ω : ℂ)) * (c * ((Real.exp (-α * φ ^ 2) : ℝ) : ℂ)) := by
    rw [hfg]; ring_nf; rw [Complex.I_sq]; ring
  rw [hrhs, hω, hfg]
  have halg : -4 * E_C * (-2 * α + 4 * α ^ 2 * φ ^ 2) + E_L / 2 * φ ^ 2 = 8 * E_C * α := by
    linarith [mul_comm (16 * E_C * α ^ 2) (φ ^ 2), congrArg (· * φ ^ 2) hsq]
  rw [← halg]
  push_cast; ring

end FluxoniumPhaseBasis

end Papers.arxiv_2403_14436
