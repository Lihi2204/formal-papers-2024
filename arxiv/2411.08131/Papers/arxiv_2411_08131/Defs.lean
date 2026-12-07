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

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger

/-!
# Core Definitions for Uncertainty Minimizing States and Quantum Correlation

This module defines the paper-specific quantum uncertainty and correlation quantities for
Krzysztof Urbanowski's *"On some states minimizing uncertainty relations: A new look at these
relations"* (`arXiv:2411.08131v6`), built directly on the canonical carriers in
`PaperLib.LinearAlgebra.QuantumInformation`:

1. Orthogonal fluctuation state vectors `orthFluctuation` ($|\phi_F^\perp\rangle$) satisfying
   $\delta_\phi F |\phi\rangle = \Delta_\phi F |\phi_F^\perp\rangle$.
2. Complex quantum correlation function (complex covariance) `complexCovariance`
   ($\mathcal{C}_\phi(A, B) = \langle \phi | \delta_\phi A \, \delta_\phi B | \phi \rangle$).
3. Quantum Pearson correlation coefficient `quantumPearsonCoeff`
   ($\mathfrak{r}_\phi(A, B) = |\mathcal{C}_\phi(A, B)| / (\Delta_\phi A \cdot \Delta_\phi B)$).
4. Intelligent states `IsIntelligentState`
   ($\delta_\phi A |\phi\rangle = z \, \delta_\phi B |\phi\rangle$).
5. State sets `zeroCorrelationStates` ($S_{AB}$), `classicalCorrelationStates` ($S_{[A,B]}$),
   and `zeroRealCovarianceStates` ($S_{\{A,B\}}$).

## Main declarations

- `Papers.arxiv_2411_08131.orthFluctuation`: normalized orthogonal fluctuation vector
  $|\phi_F^\perp\rangle = (\Delta_\phi F)^{-1} \delta_\phi F |\phi\rangle$.
- `Papers.arxiv_2411_08131.complexCovariance`: complex quantum covariance
  $\mathcal{C}_\phi(A, B) = \langle \phi, (\delta_\phi A \circ \delta_\phi B)\phi \rangle$.
- `Papers.arxiv_2411_08131.quantumPearsonCoeff`: quantum Pearson correlation coefficient
  $\mathfrak{r}_\phi(A, B) = \|\mathcal{C}_\phi(A, B)\| / (\Delta_\phi A \cdot \Delta_\phi B)$.
- `Papers.arxiv_2411_08131.IsIntelligentState`: intelligent state relation
  $\exists z \in \mathbb{C},\ \delta_\phi A |\phi\rangle = z \cdot \delta_\phi B |\phi\rangle$.
- `Papers.arxiv_2411_08131.zeroCorrelationStates`,
  `Papers.arxiv_2411_08131.classicalCorrelationStates`,
  `Papers.arxiv_2411_08131.zeroRealCovarianceStates`: the state sets $S_{AB}$, $S_{[A,B]}$,
  and $S_{\{A,B\}}$.

## Source correspondence

- `ku-09-2024-arx-6b-mpla-a-1a-rev1.tex` (`arXiv:2411.08131v6`):
  - `\label{DA+DB}`: `orthFluctuation`, `stdDev_smul_orthFluctuation`, `norm_orthFluctuation`
  - `\label{co1}`: `complexCovariance`
  - `\label{r1}`–`\label{r01}`: `quantumPearsonCoeff`,
    `quantumPearsonCoeff_eq_norm_inner_orthFluctuation`
  - `\label{i1}`: `IsIntelligentState`
  - Section 5 (`S_{AB}`, `S_{[A,B]}`, `S_{\{A,B\}}`): `zeroCorrelationStates`,
    `classicalCorrelationStates`, `zeroRealCovarianceStates`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

open QuantumInformation

namespace Papers.arxiv_2411_08131

section CoreDefinitions

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The orthogonal fluctuation vector $|\phi_F^\perp\rangle = (\Delta_\phi F)^{-1}
\delta_\phi F |\phi\rangle$ associated with an observable $F$ and a state $\phi$, which is
normalized whenever $\Delta_\phi F > 0$ and satisfies
$\delta_\phi F |\phi\rangle = \Delta_\phi F |\phi_F^\perp\rangle$. -/
noncomputable def orthFluctuation (F : H →ₗ[ℂ] H) (ψ : H) : H :=
  ((stdDev F ψ : ℂ)⁻¹) • deviationOp F ψ ψ

/-- Definitional expansion of `orthFluctuation`. -/
lemma orthFluctuation_def (F : H →ₗ[ℂ] H) (ψ : H) :
    orthFluctuation F ψ = ((stdDev F ψ : ℂ)⁻¹) • deviationOp F ψ ψ := by
  rfl

/-- Evaluation lemma for `orthFluctuation`. -/
@[simp, grind =]
lemma orthFluctuation_apply (F : H →ₗ[ℂ] H) (ψ : H) :
    orthFluctuation F ψ = ((stdDev F ψ : ℂ)⁻¹) • deviationOp F ψ ψ := by
  rfl

/-- When the standard deviation vanishes, `orthFluctuation F ψ` equals $0$. -/
lemma orthFluctuation_eq_zero_of_stdDev_eq_zero {F : H →ₗ[ℂ] H} {ψ : H}
    (h : stdDev F ψ = 0) : orthFluctuation F ψ = 0 := by
  rw [orthFluctuation_def, h, Complex.ofReal_zero, inv_zero, zero_smul]

/-- The orthogonal fluctuation vector has norm $1$ whenever $\Delta_\psi F > 0$. -/
lemma norm_orthFluctuation {F : H →ₗ[ℂ] H} {ψ : H} (hpos : 0 < stdDev F ψ) :
    ‖orthFluctuation F ψ‖ = 1 := by
  rw [orthFluctuation_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    ← stdDev_apply, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- When $\Delta_\psi F > 0$, `orthFluctuation F ψ` is a normalized state. -/
lemma isNormalizedState_orthFluctuation {F : H →ₗ[ℂ] H} {ψ : H} (hpos : 0 < stdDev F ψ) :
    IsNormalizedState (orthFluctuation F ψ) :=
  (isNormalizedState_iff _).mpr (norm_orthFluctuation hpos)

/-- For a symmetric operator $F$ and a normalized state $\psi$, the state $\psi$ is orthogonal
to the shifted deviation vector $\delta_\psi F \psi$. -/
lemma inner_self_deviationOp_eq_zero {F : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hF : F.IsSymmetric) :
    ⟪ψ, deviationOp F ψ ψ⟫_ℂ = 0 := by
  rw [deviationOp_apply, inner_sub_right, inner_smul_right, hψ.inner_self_eq_one, mul_one,
    coe_expectationValue_of_isSymmetric hF ψ, sub_self]

/-- For a symmetric operator $F$ and a normalized state $\psi$, $\psi$ is orthogonal to
`orthFluctuation F ψ`. -/
lemma inner_orthFluctuation_self_left {F : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hF : F.IsSymmetric) :
    ⟪ψ, orthFluctuation F ψ⟫_ℂ = 0 := by
  rw [orthFluctuation_def, inner_smul_right, inner_self_deviationOp_eq_zero hψ hF, mul_zero]

/-- The complex quantum correlation function (complex covariance)
$\mathcal{C}_\phi(A, B) = \langle \phi | \delta_\phi A \, \delta_\phi B | \phi \rangle$. -/
noncomputable def complexCovariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℂ :=
  ⟪ψ, (deviationOp A ψ ∘ₗ deviationOp B ψ) ψ⟫_ℂ

/-- Definitional expansion of `complexCovariance`. -/
lemma complexCovariance_def (A B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A B ψ = ⟪ψ, (deviationOp A ψ ∘ₗ deviationOp B ψ) ψ⟫_ℂ := by
  rfl

/-- Evaluation lemma for `complexCovariance`. -/
@[simp, grind =]
lemma complexCovariance_apply (A B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A B ψ = ⟪ψ, (deviationOp A ψ ∘ₗ deviationOp B ψ) ψ⟫_ℂ := by
  rfl

/-- When $A$ is symmetric, $\mathcal{C}_\psi(A, B)$ equals the inner product of the shifted
deviation vectors $\langle \delta_\psi A \psi, \delta_\psi B \psi \rangle_{\mathbb{C}}$. -/
lemma complexCovariance_eq_inner_deviationOp {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A B ψ = ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ := by
  rw [complexCovariance_apply, LinearMap.comp_apply,
    ← isSymmetric_deviationOp hA ψ ψ (deviationOp B ψ ψ)]

/-- Complex covariance with the zero operator on the left vanishes. -/
lemma complexCovariance_zero_left (B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance (0 : H →ₗ[ℂ] H) B ψ = 0 := by
  simp [complexCovariance_apply]

/-- Complex covariance with the zero operator on the right vanishes. -/
lemma complexCovariance_zero_right (A : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp [complexCovariance_apply]

/-- Complex covariance in the zero vector vanishes. -/
lemma complexCovariance_zero_state (A B : H →ₗ[ℂ] H) :
    complexCovariance A B (0 : H) = 0 := by
  simp [complexCovariance_apply]

/-- The quantum Pearson correlation coefficient
$\mathfrak{r}_\phi(A, B) = |\mathcal{C}_\phi(A, B)| / (\Delta_\phi A \cdot \Delta_\phi B)$
for observables $A$ and $B$ in a state $\phi$. -/
noncomputable def quantumPearsonCoeff (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ)

/-- Definitional expansion of `quantumPearsonCoeff`. -/
lemma quantumPearsonCoeff_def (A B : H →ₗ[ℂ] H) (ψ : H) :
    quantumPearsonCoeff A B ψ = ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ) := by
  rfl

/-- Evaluation lemma for `quantumPearsonCoeff`. -/
@[simp, grind =]
lemma quantumPearsonCoeff_apply (A B : H →ₗ[ℂ] H) (ψ : H) :
    quantumPearsonCoeff A B ψ = ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ) := by
  rfl

/-- The quantum Pearson correlation coefficient is always non-negative. -/
lemma quantumPearsonCoeff_nonneg (A B : H →ₗ[ℂ] H) (ψ : H) :
    0 ≤ quantumPearsonCoeff A B ψ := by
  rw [quantumPearsonCoeff_def]
  exact div_nonneg (norm_nonneg _) (mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ))

/-- When $A$ is symmetric and $\Delta_\psi A, \Delta_\psi B > 0$, the quantum Pearson
correlation coefficient equals the modulus of the inner product of the normalized orthogonal
fluctuation vectors $|\langle \phi_A^\perp | \phi_B^\perp \rangle|$. -/
lemma quantumPearsonCoeff_eq_norm_inner_orthFluctuation {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    quantumPearsonCoeff A B ψ = ‖⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ‖ := by
  rw [quantumPearsonCoeff_def, complexCovariance_eq_inner_deviationOp hA,
    orthFluctuation_def, orthFluctuation_def, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_ofReal, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hA_pos, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hB_pos]
  field_simp [hA_pos.ne', hB_pos.ne']

/-- A state vector $\phi$ is an intelligent state for observables $A$ and $B$ if there exists
a complex scalar $z \in \mathbb{C}$ such that
$\delta_\phi A |\phi\rangle = z \, \delta_\phi B |\phi\rangle$. -/
def IsIntelligentState (A B : H →ₗ[ℂ] H) (ψ : H) : Prop :=
  ∃ z : ℂ, deviationOp A ψ ψ = z • deviationOp B ψ ψ

/-- Unfolding characterization of `IsIntelligentState`. -/
@[simp, grind =]
lemma isIntelligentState_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    IsIntelligentState A B ψ ↔ ∃ z : ℂ, deviationOp A ψ ψ = z • deviationOp B ψ ψ := by
  rfl

/-- The set $S_{AB}$ of normalized states with non-vanishing standard deviations
$\Delta_\phi A > 0$ and $\Delta_\phi B > 0$ in which $A$ and $B$ have zero quantum Pearson
correlation $\mathfrak{r}_\phi(A, B) = 0$. -/
def zeroCorrelationStates (A B : H →ₗ[ℂ] H) : Set H :=
  {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
    quantumPearsonCoeff A B ψ = 0}

/-- Definitional expansion of `zeroCorrelationStates`. -/
lemma zeroCorrelationStates_def (A B : H →ₗ[ℂ] H) :
    zeroCorrelationStates A B =
      {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        quantumPearsonCoeff A B ψ = 0} := by
  rfl

/-- Membership characterization for `zeroCorrelationStates`. -/
@[simp, grind =]
lemma mem_zeroCorrelationStates_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    ψ ∈ zeroCorrelationStates A B ↔
      IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧ quantumPearsonCoeff A B ψ = 0 := by
  rfl

/-- The set $S_{[A,B]}$ of normalized states with $\Delta_\phi A > 0$ and $\Delta_\phi B > 0$
in which the complex correlation function is real,
$\mathcal{C}_\phi(A, B) = [\mathcal{C}_\phi(A, B)]^\ast$ (equivalently
$\langle \phi | [A, B] | \phi \rangle = 0$ for symmetric observables). -/
def classicalCorrelationStates (A B : H →ₗ[ℂ] H) : Set H :=
  {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
    complexCovariance A B ψ = star (complexCovariance A B ψ)}

/-- Definitional expansion of `classicalCorrelationStates`. -/
lemma classicalCorrelationStates_def (A B : H →ₗ[ℂ] H) :
    classicalCorrelationStates A B =
      {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        complexCovariance A B ψ = star (complexCovariance A B ψ)} := by
  rfl

/-- Membership characterization for `classicalCorrelationStates`. -/
@[simp, grind =]
lemma mem_classicalCorrelationStates_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    ψ ∈ classicalCorrelationStates A B ↔
      IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        complexCovariance A B ψ = star (complexCovariance A B ψ) := by
  rfl

/-- The set $S_{\{A,B\}}$ of normalized states with $\Delta_\phi A > 0$ and $\Delta_\phi B > 0$
in which the real part of the complex correlation function vanishes,
$\mathrm{Re}[\mathcal{C}_\phi(A, B)] = 0$. -/
def zeroRealCovarianceStates (A B : H →ₗ[ℂ] H) : Set H :=
  {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
    (complexCovariance A B ψ).re = 0}

/-- Definitional expansion of `zeroRealCovarianceStates`. -/
lemma zeroRealCovarianceStates_def (A B : H →ₗ[ℂ] H) :
    zeroRealCovarianceStates A B =
      {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        (complexCovariance A B ψ).re = 0} := by
  rfl

/-- Membership characterization for `zeroRealCovarianceStates`. -/
@[simp, grind =]
lemma mem_zeroRealCovarianceStates_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    ψ ∈ zeroRealCovarianceStates A B ↔
      IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        (complexCovariance A B ψ).re = 0 := by
  rfl

end CoreDefinitions

section NormedFluctuation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a normed complex inner product space,
$\delta_\psi F \psi = \Delta_\psi F |\psi_F^\perp\rangle$ holds unconditionally for every
observable $F$ and vector $\psi$. -/
lemma stdDev_smul_orthFluctuation (F : H →ₗ[ℂ] H) (ψ : H) :
    (stdDev F ψ : ℂ) • orthFluctuation F ψ = deviationOp F ψ ψ := by
  by_cases h : stdDev F ψ = 0
  · have hdev : deviationOp F ψ ψ = 0 := by
      rw [← norm_eq_zero, ← stdDev_apply]
      exact h
    rw [h, Complex.ofReal_zero, zero_smul, hdev]
  · rw [orthFluctuation_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul]

end NormedFluctuation

end Papers.arxiv_2411_08131
