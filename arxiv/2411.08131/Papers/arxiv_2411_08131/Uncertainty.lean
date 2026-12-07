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
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Sections 1–2: Uncertainty Relations, Correlations, and Orthogonal Fluctuations

This module formalizes Sections 1 and 2 of Krzysztof Urbanowski's *"On some states minimizing
uncertainty relations: A new look at these relations"* (`arXiv:2411.08131v6`):

1. Section 1 derivation: square-root variance formula (\ref{dF}), Cauchy–Schwarz on shifted
   deviation vectors (\ref{S}, \ref{dAdB}), decomposition of $|\mathcal{C}_\phi(A, B)|^2$ into
   anticommutator and commutator parts (\ref{R1a}, \ref{Sch-1}, \ref{R1+1}), Schrödinger
   (\ref{Sch-2}, \ref{Sch-3}) and Heisenberg–Robertson (\ref{R1}) inequalities.
2. Section 2 eigenvector collapse: when $|\phi\rangle$ is an eigenstate of $A$ or $B$, the
   deviation, commutator expectation, covariance, and standard deviation vanish.
3. Orthogonal fluctuation geometry (\ref{DA+DB}): `orthFluctuation` produces a 3-element
   orthonormal family $\{|\phi\rangle, |\phi_A^\perp\rangle, |\phi_B^\perp\rangle\}$ when
   $\Delta_\phi A > 0$, $\Delta_\phi B > 0$, and $\delta_\phi A |\phi\rangle \perp
   \delta_\phi B |\phi\rangle$; impossibility when $\dim \mathcal{H} < 3$ and constructive
   existence of non-commuting observables with a zero-correlation state whenever
   $\dim \mathcal{H} \ge 3$.
4. Complex correlation function $\mathcal{C}_\phi(A, B)$ (\ref{co1}–\ref{cov3}), quantum Pearson
   coefficient $\mathfrak{r}_\phi(A, B)$ (\ref{r1}–\ref{r-2}), qubit witness with
   $\mathrm{cov} = 0$ yet $\mathrm{Im}\,\mathcal{C} \ne 0$, intelligent states (\ref{i1},
   \ref{|z|}), and the asymmetry between $\langle [A, B] \rangle_\phi = 0$ and
   $\mathcal{C}_\phi(A, B) = 0$.

## Main declarations

- `Papers.arxiv_2411_08131.stdDev_eq_sqrt_expectationValue_comp_sub_sq`: Eq. (\ref{dF}).
- `Papers.arxiv_2411_08131.norm_complexCovariance_le_stdDev_mul`: Eq. (\ref{gen-ur}).
- `Papers.arxiv_2411_08131.robertson_schrodinger_deviationOp`,
  `Papers.arxiv_2411_08131.robertson_schrodinger_anticommutator`: Eqs. (\ref{Sch-2}, \ref{Sch-3}).
- `Papers.arxiv_2411_08131.orthonormal_state_orthFluctuation`,
  `Papers.arxiv_2411_08131.not_exists_zeroCorrelationState_of_rank_lt_three`,
  `Papers.arxiv_2411_08131.exists_noncommuting_zeroCorrelationState_of_three_le_rank`:
  3-dimensional obstruction and existence for orthogonal fluctuation pairs.
- `Papers.arxiv_2411_08131.quantumPearsonCoeff_le_one`,
  `Papers.arxiv_2411_08131.norm_sq_inner_orthFluctuation_eq_re_sq_add_im_sq`:
  Eqs. (\ref{r1}, \ref{p2}).
- `Papers.arxiv_2411_08131.isIntelligentState_iff_quantumPearsonCoeff_eq_one`,
  `Papers.arxiv_2411_08131.norm_eq_stdDev_div_of_deviationOp_eq_smul`: Eqs. (\ref{i1}, \ref{|z|}).
- `Papers.arxiv_2411_08131.inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero`:
  characterization of vanishing commutator expectation via $\mathrm{Im}\,\mathcal{C}_\phi(A, B)$.

## Source correspondence

- `ku-09-2024-arx-6b-mpla-a-1a-rev1.tex` (`arXiv:2411.08131v6`,
  Sections 1 and 2):
  - `\label{dF}`, `\label{R1a}`–`\label{R1}`: Section 1 lemmas
  - Lines 128–135: `eigenstate_right_vanishing`, `eigenstate_left_vanishing`
  - Lines 136–149, `\label{DA+DB}`: `orthonormal_state_orthFluctuation`,
    `three_le_rank_of_orthogonal_deviations`, `not_exists_zeroCorrelationState_of_rank_lt_three`,
    `exists_noncommuting_zeroCorrelationState_of_three_le_rank`
  - `\label{co1}`–`\label{cov3}`, `\label{r1}`–`\label{r-2}`, lines 215–217: correlation &
    Pearson theorems, `exists_zero_covariance_ne_zero_pearson`
  - `\label{i1}`, lines 251–259: intelligent state and commutator theorems

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

open QuantumInformation

namespace Papers.arxiv_2411_08131

section Section1Derivation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Standard deviation square-root formula
$\Delta_\psi F = \sqrt{\langle F^2 \rangle_\psi - \langle F \rangle_\psi^2}$ for a symmetric
observable $F$ in a normalized state $\psi$, together with non-negativity of the radicand. -/
theorem stdDev_eq_sqrt_expectationValue_comp_sub_sq {F : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hF : F.IsSymmetric) :
    stdDev F ψ = Real.sqrt (expectationValue (F ∘ₗ F) ψ - expectationValue F ψ ^ 2) ∧
      expectationValue F ψ ^ 2 ≤ expectationValue (F ∘ₗ F) ψ := by
  have hvar := hψ.variance_eq_expectationValue_comp_self_sub_sq hF
  refine ⟨?_, ?_⟩
  · rw [← hvar, sqrt_variance]
  · linarith [variance_nonneg F ψ]

/-- Cauchy–Schwarz inequality on the shifted deviation vectors $\delta_\psi A \psi$ and
$\delta_\psi B \psi$ and the resulting squared complex-covariance bound for symmetric $A$. -/
theorem cauchy_schwarz_deviationOp {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    ‖⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ‖ ≤ stdDev A ψ * stdDev B ψ ∧
      ‖complexCovariance A B ψ‖ ^ 2 ≤ stdDev A ψ ^ 2 * stdDev B ψ ^ 2 := by
  have hcs : ‖⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ‖ ≤ stdDev A ψ * stdDev B ψ := by
    rw [stdDev_apply, stdDev_apply]
    exact norm_inner_le_norm _ _
  refine ⟨hcs, ?_⟩
  rw [complexCovariance_eq_inner_deviationOp hA, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Decomposition of $|\mathcal{C}_\psi(A, B)|^2$ into real anticommutator and imaginary
commutator parts, together with the commutator lower bound, for symmetric $A, B$ in a normalized
state $\psi$. -/
theorem norm_sq_complexCovariance_eq_anticommutator_add_commutator {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ‖complexCovariance A B ψ‖ ^ 2 =
      (1 / 4 : ℝ) *
          expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ∧
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤ ‖complexCovariance A B ψ‖ ^ 2 := by
  have hcov :
      expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ =
        2 * covariance A B ψ := by
    have hsum := congrArg Complex.re (inner_deviationOp_add_swap hA hB ψ)
    rw [Complex.add_re, ← inner_conj_symm (deviationOp B ψ ψ), Complex.conj_re,
      re_inner_deviationOp_eq_covariance hψ hA hB, ← expectationValue_apply] at hsum
    linarith
  have hsq : ‖complexCovariance A B ψ‖ ^ 2 =
      covariance A B ψ ^ 2 + (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 := by
    rw [complexCovariance_eq_inner_deviationOp hA, norm_sq_inner_deviationOp_eq hψ hA hB]
  have heq : ‖complexCovariance A B ψ‖ ^ 2 =
      (1 / 4 : ℝ) *
          expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 := by
    rw [hsq, hcov]
    ring
  refine ⟨heq, ?_⟩
  have hnonneg : 0 ≤ covariance A B ψ ^ 2 := sq_nonneg _
  linarith

/-- Schrödinger uncertainty relation written with deviation operators for symmetric $A, B$ in a
normalized state $\psi$. -/
theorem robertson_schrodinger_deviationOp {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 4 : ℝ) *
        expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
      variance A ψ * variance B ψ := by
  rw [← (norm_sq_complexCovariance_eq_anticommutator_add_commutator hψ hA hB).1,
    ← stdDev_sq, ← stdDev_sq]
  exact (cauchy_schwarz_deviationOp hA ψ).2

/-- Schrödinger uncertainty relation in anticommutator covariance form for symmetric $A, B$ in a
normalized state $\psi$. -/
theorem robertson_schrodinger_anticommutator {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
        expectationValue A ψ * expectationValue B ψ) ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
      variance A ψ * variance B ψ := by
  simpa [covariance_apply] using robertson_schrodinger_uncertainty hψ hA hB

/-- Heisenberg–Robertson uncertainty relation for symmetric observables $A, B$. -/
theorem heisenberg_robertson_uncertainty {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (ψ : H) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤ stdDev A ψ * stdDev B ψ :=
  heisenberg_stdDev_uncertainty hA hB

/-- Shifting observables by their expectation values preserves their commutator:
$[\delta_\psi A, \delta_\psi B] = [A, B]$. -/
theorem commutatorOp_deviationOp_eq (A B : H →ₗ[ℂ] H) (ψ : H) :
    commutatorOp (deviationOp A ψ) (deviationOp B ψ) = commutatorOp A B :=
  commutatorOp_deviationOp A B ψ

/-- Decomposition of the squared modulus of complex covariance into its squared real and
imaginary parts: $|\mathcal{C}_\psi(A, B)|^2 = (\mathrm{Re}\,\mathcal{C}_\psi(A, B))^2 +
(\mathrm{Im}\,\mathcal{C}_\psi(A, B))^2$. -/
theorem norm_sq_complexCovariance_eq_re_sq_add_im_sq (A B : H →ₗ[ℂ] H) (ψ : H) :
    ‖complexCovariance A B ψ‖ ^ 2 =
      (complexCovariance A B ψ).re ^ 2 + (complexCovariance A B ψ).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Precision comparison between the Heisenberg–Robertson and Robertson–Schrödinger lower bounds
for symmetric observables $A, B$ in a normalized state $\psi$: the commutator lower bound is bounded
above by the anticommutator-plus-commutator Schrödinger bound, which in turn is bounded above by
$\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)$. -/
theorem heisenberg_lower_bound_le_robertson_schrodinger {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
        ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
          expectationValue A ψ * expectationValue B ψ) ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ∧
      ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
          expectationValue A ψ * expectationValue B ψ) ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 ≤
        variance A ψ * variance B ψ := by
  refine ⟨?_, robertson_schrodinger_anticommutator hψ hA hB⟩
  linarith [sq_nonneg ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ)]

end Section1Derivation

section EigenstatesAndFluctuations

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If $\psi$ is a normalized eigenvector of a symmetric observable $B$ with eigenvalue
$\mu \in \mathbb{C}$ (and $A$ is symmetric), then $\langle B \rangle_\psi = \mu$,
$\langle A B \rangle_\psi = \mu \langle A \rangle_\psi$, $\delta_\psi B \psi = 0$,
$\langle \psi | [A, B] | \psi \rangle = 0$, $\Delta_\psi B = 0$, $\mathcal{C}_\psi(A, B) = 0$,
and $\mathrm{cov}_\psi(A, B) = 0$. -/
theorem eigenstate_right_vanishing {A B : H →ₗ[ℂ] H} {ψ : H} {μ : ℂ}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hEig : B ψ = μ • ψ) :
    (expectationValue B ψ : ℂ) = μ ∧
      complexExpectation (A ∘ₗ B) ψ = μ * complexExpectation A ψ ∧
      deviationOp B ψ ψ = 0 ∧
      ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 ∧
      stdDev B ψ = 0 ∧
      complexCovariance A B ψ = 0 ∧
      covariance A B ψ = 0 := by
  have hmu : (expectationValue B ψ : ℂ) = μ := by
    rw [coe_expectationValue_of_isSymmetric hB ψ, hEig, inner_smul_right,
      hψ.inner_self_eq_one, mul_one]
  have hcomp : complexExpectation (A ∘ₗ B) ψ = μ * complexExpectation A ψ := by
    rw [complexExpectation_apply, LinearMap.comp_apply, hEig, map_smul, inner_smul_right,
      complexExpectation_apply]
  have hdev : deviationOp B ψ ψ = 0 := by
    rw [deviationOp_apply, hEig, hmu, sub_self]
  have hstd : stdDev B ψ = 0 := by
    rw [stdDev_apply, hdev, norm_zero]
  have hccov : complexCovariance A B ψ = 0 := by
    rw [complexCovariance_apply, LinearMap.comp_apply, hdev, map_zero, inner_zero_right]
  have hcomm : ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 := by
    rw [← inner_deviationOp_sub_swap hA hB ψ, hdev, inner_zero_left, inner_zero_right, sub_zero]
  have hcov : covariance A B ψ = 0 := by
    have hvar : variance B ψ = 0 := by rw [variance_apply, hdev, norm_zero, sq, mul_zero]
    exact covariance_eq_zero_of_variance_eq_zero_right hψ hA hB hvar
  exact ⟨hmu, hcomp, hdev, hcomm, hstd, hccov, hcov⟩

/-- Symmetric eigenstate collapse when $|\psi\rangle$ is a normalized eigenvector of $A$. -/
theorem eigenstate_left_vanishing {A B : H →ₗ[ℂ] H} {ψ : H} {μ : ℂ}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hEig : A ψ = μ • ψ) :
    deviationOp A ψ ψ = 0 ∧
      ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 ∧
      stdDev A ψ = 0 ∧
      complexCovariance A B ψ = 0 ∧
      covariance A B ψ = 0 := by
  have hr := eigenstate_right_vanishing (A := B) (B := A) hψ hB hA hEig
  rcases hr with ⟨_, _, hdev, hcomm, hstd, _, hcov⟩
  have hccov : complexCovariance A B ψ = 0 := by
    rw [complexCovariance_eq_inner_deviationOp hA, hdev, inner_zero_left]
  have hcomm' : ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 := by
    rw [commutatorOp_skew, LinearMap.neg_apply, inner_neg_right, hcomm, neg_zero]
  exact ⟨hdev, hcomm', hstd, hccov, covariance_comm B A ψ ▸ hcov⟩

/-- If $\psi$ is normalized, $A$ and $B$ are symmetric, $\Delta_\psi A > 0$, $\Delta_\psi B > 0$,
and $\delta_\psi A \psi \perp \delta_\psi B \psi$, then
$\{|\psi\rangle, |\psi_A^\perp\rangle, |\psi_B^\perp\rangle\}$ is an orthonormal triple in
$\mathcal{H}$. -/
theorem orthonormal_state_orthFluctuation {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ)
    (horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0) :
    Orthonormal ℂ ![ψ, orthFluctuation A ψ, orthFluctuation B ψ] := by
  have horth_fluc : ⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ = 0 := by
    rw [orthFluctuation_def, orthFluctuation_def, inner_smul_left, inner_smul_right, horth,
      mul_zero, mul_zero]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hψ.norm_eq_one
    · exact norm_orthFluctuation hA_pos
    · exact norm_orthFluctuation hB_pos
  · fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp
    · exact inner_orthFluctuation_self_left hψ hA
    · exact inner_orthFluctuation_self_left hψ hB
    · rw [← inner_conj_symm, inner_orthFluctuation_self_left hψ hA, map_zero]
    · exact horth_fluc
    · rw [← inner_conj_symm, inner_orthFluctuation_self_left hψ hB, map_zero]
    · rw [← inner_conj_symm, horth_fluc, map_zero]

/-- When $\psi$ is a normalized eigenstate of a symmetric observable $B$ (with $A$ symmetric), both
sides of the Cauchy–Schwarz inequality on deviation vectors and all lower bounds in the
Robertson–Schrödinger and Heisenberg–Robertson uncertainty relations vanish. -/
theorem eigenstate_uncertainty_sides_eq_zero {A B : H →ₗ[ℂ] H} {ψ : H} {μ : ℂ}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hEig : B ψ = μ • ψ) :
    stdDev A ψ ^ 2 * stdDev B ψ ^ 2 = 0 ∧
      ‖complexCovariance A B ψ‖ ^ 2 = 0 ∧
      (1 / 4 : ℝ) *
          expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = 0 ∧
      ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
          expectationValue A ψ * expectationValue B ψ) ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = 0 ∧
      (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = 0 := by
  rcases eigenstate_right_vanishing hψ hA hB hEig with ⟨_, _, _, hcomm, hstd, hccov, hcov⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstd]; ring
  · rw [hccov, norm_zero]; ring
  · rw [← (norm_sq_complexCovariance_eq_anticommutator_add_commutator hψ hA hB).1, hccov,
      norm_zero]
    ring
  · rw [← covariance_apply, hcov, hcomm, norm_zero]; ring
  · rw [hcomm, norm_zero, mul_zero]

/-- If $\delta_\psi F \psi = \alpha u$ for a unit vector $u$ and non-negative scalar $\alpha \ge 0$,
then $\alpha = \Delta_\psi F$. -/
theorem stdDev_eq_of_deviationOp_eq_smul_normalized {F : H →ₗ[ℂ] H} {ψ u : H} {α : ℝ}
    (hα : 0 ≤ α) (hu : ‖u‖ = 1) (hdev : deviationOp F ψ ψ = (α : ℂ) • u) :
    α = stdDev F ψ := by
  rw [stdDev_apply, hdev, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα, hu,
    mul_one]

/-- When $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$, orthogonality of the normalized
orthogonal fluctuation vectors $|\psi_A^\perp\rangle \perp |\psi_B^\perp\rangle$ is equivalent
to orthogonality of the shifted deviation vectors
$\delta_\psi A \psi \perp \delta_\psi B \psi$. -/
theorem inner_orthFluctuation_eq_zero_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    ⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ = 0 ↔
      ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
  rw [orthFluctuation_def, orthFluctuation_def, inner_smul_left, inner_smul_right, map_inv₀,
    Complex.conj_ofReal]
  have hA_ne : ((stdDev A ψ : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne')
  have hB_ne : ((stdDev B ψ : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hB_pos.ne')
  rw [mul_eq_zero, or_iff_right hA_ne, mul_eq_zero, or_iff_right hB_ne]

end EigenstatesAndFluctuations

section DimensionObstructionAndExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Any state with $\Delta_\psi A > 0$, $\Delta_\psi B > 0$, and
$\delta_\psi A \psi \perp \delta_\psi B \psi$ forces $\dim_{\mathbb{C}} \mathcal{H} \ge 3$. -/
theorem three_le_rank_of_orthogonal_deviations {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ)
    (horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0) :
    (3 : Cardinal) ≤ Module.rank ℂ H := by
  have horth3 := orthonormal_state_orthFluctuation hψ hA hB hA_pos hB_pos horth
  exact (Module.le_rank_iff (R := ℂ) (M := H) (n := 3)).mpr ⟨_, horth3.linearIndependent⟩

/-- Dimension obstruction: if $\mathrm{rank}_{\mathbb{C}}\,\mathcal{H} < 3$, then for any
symmetric observables $A, B$ we have $S_{AB} = \emptyset$. -/
theorem not_exists_zeroCorrelationState_of_rank_lt_three
    (hdim : Module.rank ℂ H < 3) {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    zeroCorrelationStates A B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ψ hmem
  rw [mem_zeroCorrelationStates_iff] at hmem
  rcases hmem with ⟨hψ, hA_pos, hB_pos, hpear⟩
  rw [quantumPearsonCoeff_apply, div_eq_zero_iff] at hpear
  have hmul : stdDev A ψ * stdDev B ψ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
  rcases hpear with hnorm | hzero
  · rw [norm_eq_zero, complexCovariance_eq_inner_deviationOp hA] at hnorm
    have h3 := three_le_rank_of_orthogonal_deviations hψ hA hB hA_pos hB_pos hnorm
    exact not_le_of_gt hdim h3
  · exact hmul hzero

/-- Finite-dimensional specialization of the dimension $< 3$ impossibility theorem. -/
theorem not_exists_zeroCorrelationState_of_finrank_lt_three [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H < 3) {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    zeroCorrelationStates A B = ∅ := by
  apply not_exists_zeroCorrelationState_of_rank_lt_three _ hA hB
  rw [← Module.finrank_eq_rank ℂ H]
  exact_mod_cast hdim

private noncomputable def rankOneOp (u w : H) : H →ₗ[ℂ] H where
  toFun x := ⟪u, x⟫_ℂ • w
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [inner_smul_right, RingHom.id_apply, mul_smul]

@[simp]
private lemma rankOneOp_apply (u w x : H) : rankOneOp u w x = ⟪u, x⟫_ℂ • w :=
  rfl

private lemma isSymmetric_rankOneOp_self (u : H) : (rankOneOp u u).IsSymmetric := by
  intro x y
  simp only [rankOneOp_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm x u]
  ring

private lemma isSymmetric_rankOneOp_symm (u w : H) :
    (rankOneOp u w + rankOneOp w u).IsSymmetric := by
  intro x y
  simp only [LinearMap.add_apply, rankOneOp_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm x u, ← inner_conj_symm x w]
  ring

/-- Existence for $\mathrm{rank}_{\mathbb{C}}\,\mathcal{H} \ge 3$: on every complex inner
product space of rank at least $3$, there exist non-commuting symmetric observables $A, B$ and a
normalized state $\psi \in S_{AB}$ with $\delta_\psi A \psi \perp \delta_\psi B \psi$. -/
theorem exists_noncommuting_zeroCorrelationState_of_three_le_rank
    (hdim : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ A B : H →ₗ[ℂ] H, A.IsSymmetric ∧ B.IsSymmetric ∧ commutatorOp A B ≠ 0 ∧
      ∃ ψ ∈ zeroCorrelationStates A B, ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
  obtain ⟨u, hu⟩ := (Module.le_rank_iff (R := ℂ) (M := H) (n := 3)).mp hdim
  let v : Fin 3 → H := InnerProductSpace.gramSchmidtNormed ℂ u
  have hv : Orthonormal ℂ v := InnerProductSpace.gramSchmidtNormed_orthonormal hu
  have hv_self : ∀ i : Fin 3, ⟪v i, v i⟫_ℂ = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, hv.1 i]
    norm_num
  have hv00 : ⟪v 0, v 0⟫_ℂ = 1 := hv_self 0
  have hv01 : ⟪v 0, v 1⟫_ℂ = 0 := hv.2 (by decide)
  have hv02 : ⟪v 0, v 2⟫_ℂ = 0 := hv.2 (by decide)
  have hv10 : ⟪v 1, v 0⟫_ℂ = 0 := hv.2 (by decide)
  have hv11 : ⟪v 1, v 1⟫_ℂ = 1 := hv_self 1
  have hv12 : ⟪v 1, v 2⟫_ℂ = 0 := hv.2 (by decide)
  have hv20 : ⟪v 2, v 0⟫_ℂ = 0 := hv.2 (by decide)
  have hv21 : ⟪v 2, v 1⟫_ℂ = 0 := hv.2 (by decide)
  have hv22 : ⟪v 2, v 2⟫_ℂ = 1 := hv_self 2
  let A : H →ₗ[ℂ] H := rankOneOp (v 0) (v 0) - rankOneOp (v 1) (v 1)
  let B : H →ₗ[ℂ] H := rankOneOp (v 2) (v 0) + rankOneOp (v 0) (v 2)
  have hA : A.IsSymmetric :=
    (isSymmetric_rankOneOp_self (v 0)).sub (isSymmetric_rankOneOp_self (v 1))
  have hB : B.IsSymmetric := isSymmetric_rankOneOp_symm (v 2) (v 0)
  have hAv0 : A (v 0) = v 0 := by
    simp only [A, LinearMap.sub_apply, rankOneOp_apply, hv00, hv10, one_smul, zero_smul, sub_zero]
  have hAv1 : A (v 1) = -v 1 := by
    simp only [A, LinearMap.sub_apply, rankOneOp_apply, hv01, hv11, zero_smul, one_smul, zero_sub]
  have hAv2 : A (v 2) = 0 := by
    simp only [A, LinearMap.sub_apply, rankOneOp_apply, hv02, hv12, zero_smul, sub_self]
  have hBv0 : B (v 0) = v 2 := by
    simp only [B, LinearMap.add_apply, rankOneOp_apply, hv20, hv00, zero_smul, one_smul, zero_add]
  have hBv1 : B (v 1) = 0 := by
    simp only [B, LinearMap.add_apply, rankOneOp_apply, hv21, hv01, zero_smul, add_zero]
  have hBv2 : B (v 2) = v 0 := by
    simp only [B, LinearMap.add_apply, rankOneOp_apply, hv22, hv02, one_smul, zero_smul, add_zero]
  have hcomm : commutatorOp A B ≠ 0 := by
    intro h0
    have hval := congrArg (fun T : H →ₗ[ℂ] H ↦ ⟪v 0, T (v 2)⟫_ℂ) h0
    rw [commutatorOp_apply, LinearMap.zero_apply, inner_zero_right, inner_sub_right, hBv2, hAv0,
      hAv2, map_zero, inner_zero_right, sub_zero, hv00] at hval
    exact one_ne_zero hval
  let c : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  let ψ : H := c • (v 0 + v 1)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : c * c = ((2⁻¹ : ℝ) : ℂ) := by
    dsimp [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv]
  have hc_conj : starRingEnd ℂ c = c := by
    dsimp [c]
    rw [map_inv₀, Complex.conj_ofReal]
  have hψ_norm : IsNormalizedState ψ := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    simp only [ψ, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hc_conj, hv00, hv01, hv10, hv11, add_zero, zero_add]
    calc
      c * (c * 1 + c * 1) = (c * c) * 2 := by ring
      _ = ((2⁻¹ : ℝ) : ℂ) * 2 := by rw [hsq2]
      _ = 1 := by push_cast; norm_num
  have hAψ : A ψ = c • (v 0 - v 1) := by
    simp only [ψ, map_smul, map_add, hAv0, hAv1, sub_eq_add_neg]
  have hBψ : B ψ = c • v 2 := by
    simp only [ψ, map_smul, map_add, hBv0, hBv1, add_zero]
  have hexpA : expectationValue A ψ = 0 := by
    rw [expectationValue_apply, hAψ]
    simp only [ψ, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hv00, hv01, hv10, hv11]
    simp
  have hexpB : expectationValue B ψ = 0 := by
    rw [expectationValue_apply, hBψ]
    simp only [ψ, inner_smul_left, inner_smul_right, inner_add_left,
      hv02, hv12, add_zero, mul_zero, Complex.zero_re]
  have hdevA : deviationOp A ψ ψ = c • (v 0 - v 1) := by
    rw [deviationOp_apply, hAψ, hexpA, Complex.ofReal_zero, zero_smul, sub_zero]
  have hdevB : deviationOp B ψ ψ = c • v 2 := by
    rw [deviationOp_apply, hBψ, hexpB, Complex.ofReal_zero, zero_smul, sub_zero]
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hs2.ne')
  have hA_pos : 0 < stdDev A ψ := by
    rw [stdDev_apply, norm_pos_iff]
    intro hzero
    have h0 := congrArg (fun x : H ↦ ⟪v 0, x⟫_ℂ) hzero
    rw [hdevA, inner_smul_right, inner_sub_right, hv00, hv01, sub_zero, mul_one,
      inner_zero_right] at h0
    exact hc_ne h0
  have hB_pos : 0 < stdDev B ψ := by
    rw [stdDev_apply, norm_pos_iff]
    intro hzero
    have h0 := congrArg (fun x : H ↦ ⟪v 2, x⟫_ℂ) hzero
    rw [hdevB, inner_smul_right, hv22, mul_one, inner_zero_right] at h0
    exact hc_ne h0
  have horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
    rw [hdevA, hdevB, inner_smul_left, inner_smul_right, inner_sub_left, hv02, hv12,
      sub_zero, mul_zero, mul_zero]
  have hmem : ψ ∈ zeroCorrelationStates A B := by
    refine (mem_zeroCorrelationStates_iff _ _ _).mpr ⟨hψ_norm, hA_pos, hB_pos, ?_⟩
    rw [quantumPearsonCoeff_apply, complexCovariance_eq_inner_deviationOp hA, horth, norm_zero,
      zero_div]
  exact ⟨A, B, hA, hB, hcomm, ψ, hmem, horth⟩

/-- Finite-dimensional existence theorem when $\dim_{\mathbb{C}} \mathcal{H} \ge 3$. -/
theorem exists_noncommuting_zeroCorrelationState_of_three_le_finrank [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H) :
    ∃ A B : H →ₗ[ℂ] H, A.IsSymmetric ∧ B.IsSymmetric ∧ commutatorOp A B ≠ 0 ∧
      ∃ ψ ∈ zeroCorrelationStates A B, ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
  apply exists_noncommuting_zeroCorrelationState_of_three_le_rank
  rw [← Module.finrank_eq_rank ℂ H]
  exact_mod_cast hdim

end DimensionObstructionAndExistence

section ComplexCovarianceAndPearson

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex covariance identity
$\mathcal{C}_\psi(A, B) = \langle AB \rangle_\psi - \langle A \rangle_\psi \langle B \rangle_\psi$
for symmetric observables $A, B$ in a normalized state $\psi$. -/
theorem complexCovariance_eq_complexExpectation_comp_sub {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    complexCovariance A B ψ =
      complexExpectation (A ∘ₗ B) ψ - complexExpectation A ψ * complexExpectation B ψ := by
  rw [complexCovariance_apply, LinearMap.comp_apply, deviationOp_apply, deviationOp_apply,
    map_sub, map_smul, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_sub_right, inner_smul_right, hψ.inner_self_eq_one, mul_one,
    coe_expectationValue_of_isSymmetric hA ψ, coe_expectationValue_of_isSymmetric hB ψ,
    complexExpectation_apply, complexExpectation_apply, complexExpectation_apply,
    LinearMap.comp_apply]
  ring

/-- Vanishing complex covariance characterization for symmetric observables $A, B$ in a normalized
state $\psi$: $\mathcal{C}_\psi(A, B) = 0 \iff \langle \psi | AB | \psi \rangle =
\langle A \rangle_\psi \langle B \rangle_\psi$. -/
theorem complexCovariance_eq_zero_iff_comp_eq_mul {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    complexCovariance A B ψ = 0 ↔
      complexExpectation (A ∘ₗ B) ψ = complexExpectation A ψ * complexExpectation B ψ := by
  rw [complexCovariance_eq_complexExpectation_comp_sub hψ hA hB, sub_eq_zero]

/-- For symmetric $A$, the complex covariance magnitude is bounded by the standard-deviation
product: $|\mathcal{C}_\psi(A, B)| \le \Delta_\psi A \cdot \Delta_\psi B$. -/
theorem norm_complexCovariance_le_stdDev_mul {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    ‖complexCovariance A B ψ‖ ≤ stdDev A ψ * stdDev B ψ := by
  rw [complexCovariance_eq_inner_deviationOp hA]
  exact (cauchy_schwarz_deviationOp hA ψ).1

/-- For symmetric observables $A, B$ in a normalized state $\psi$,
$|\langle AB \rangle_\psi - \langle A \rangle_\psi \langle B \rangle_\psi| \le
\Delta_\psi A \cdot \Delta_\psi B$. -/
theorem norm_complexExpectation_comp_sub_le_stdDev_mul {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ‖complexExpectation (A ∘ₗ B) ψ - complexExpectation A ψ * complexExpectation B ψ‖ ≤
      stdDev A ψ * stdDev B ψ := by
  rw [← complexCovariance_eq_complexExpectation_comp_sub hψ hA hB]
  exact norm_complexCovariance_le_stdDev_mul hA ψ

/-- For symmetric observables $A, B$ in a normalized state $\psi$,
$\mathrm{Re}[\mathcal{C}_\psi(A, B)] = \mathrm{cov}_\psi(A, B)$. -/
theorem re_complexCovariance_eq_covariance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (complexCovariance A B ψ).re = covariance A B ψ := by
  rw [complexCovariance_eq_inner_deviationOp hA, re_inner_deviationOp_eq_covariance hψ hA hB]

/-- Imaginary part of $\mathcal{C}_\psi(A, B)$ equals $\frac{1}{2}\mathrm{Im}
\langle \psi | [A, B] | \psi \rangle$ for symmetric observables $A, B$. -/
theorem im_complexCovariance_eq_half_im_commutatorOp {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    (complexCovariance A B ψ).im = (1 / 2 : ℝ) * (⟪ψ, commutatorOp A B ψ⟫_ℂ).im := by
  rw [complexCovariance_eq_inner_deviationOp hA,
    im_inner_deviationOp_eq_half_im_commutatorOp hA hB ψ]

/-- Self-covariance of a symmetric observable equals its squared standard deviation:
$\mathcal{C}_\psi(A, A) = (\Delta_\psi A)^2$. -/
theorem complexCovariance_self {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    complexCovariance A A ψ = ((stdDev A ψ ^ 2 : ℝ) : ℂ) := by
  rw [complexCovariance_eq_inner_deviationOp hA, inner_self_eq_norm_sq_to_K, stdDev_apply]
  push_cast
  rfl

/-- Conjugate symmetry of complex covariance for symmetric observables:
$\mathcal{C}_\psi(A, B) = [\mathcal{C}_\psi(B, A)]^\ast$. -/
theorem complexCovariance_symm {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : H) :
    complexCovariance A B ψ = star (complexCovariance B A ψ) := by
  rw [complexCovariance_eq_inner_deviationOp hA, complexCovariance_eq_inner_deviationOp hB,
    Complex.star_def, inner_conj_symm]

/-- Additivity of complex covariance in the second argument:
$\mathcal{C}_\psi(A, B_1 + B_2) = \mathcal{C}_\psi(A, B_1) + \mathcal{C}_\psi(A, B_2)$. -/
theorem complexCovariance_add_right (A B₁ B₂ : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A (B₁ + B₂) ψ =
      complexCovariance A B₁ ψ + complexCovariance A B₂ ψ := by
  simp only [complexCovariance_apply, LinearMap.comp_apply, deviationOp_add, LinearMap.add_apply,
    map_add, inner_add_right]

/-- Upper bound $\mathfrak{r}_\psi(A, B) \le 1$ for symmetric $A$ whenever $\Delta_\psi A > 0$
and $\Delta_\psi B > 0$. -/
theorem quantumPearsonCoeff_le_one {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    quantumPearsonCoeff A B ψ ≤ 1 := by
  rw [quantumPearsonCoeff_def, div_le_one (mul_pos hA_pos hB_pos)]
  exact norm_complexCovariance_le_stdDev_mul hA ψ

/-- When $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$, the quantum Pearson correlation bound
$\mathfrak{r}_\psi(A, B) \le 1$ is equivalent to $|\mathcal{C}_\psi(A, B)| \le
\Delta_\psi A \cdot \Delta_\psi B$. -/
theorem quantumPearsonCoeff_le_one_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    quantumPearsonCoeff A B ψ ≤ 1 ↔
      ‖complexCovariance A B ψ‖ ≤ stdDev A ψ * stdDev B ψ := by
  rw [quantumPearsonCoeff_def, div_le_one (mul_pos hA_pos hB_pos)]

/-- Self-correlation equals $1$ for symmetric $A$ whenever $\Delta_\psi A > 0$:
$\mathfrak{r}_\psi(A, A) = 1$. -/
theorem quantumPearsonCoeff_self {A : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) :
    quantumPearsonCoeff A A ψ = 1 := by
  rw [quantumPearsonCoeff_def, complexCovariance_self hA, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), sq, div_self (mul_pos hA_pos hA_pos).ne']

/-- Symmetry of the quantum Pearson correlation coefficient for symmetric observables:
$\mathfrak{r}_\psi(A, B) = \mathfrak{r}_\psi(B, A)$. -/
theorem quantumPearsonCoeff_comm {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : H) :
    quantumPearsonCoeff A B ψ = quantumPearsonCoeff B A ψ := by
  rw [quantumPearsonCoeff_def, quantumPearsonCoeff_def, complexCovariance_symm hA hB ψ,
    norm_star, mul_comm (stdDev A ψ)]

/-- For symmetric $A$ with $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$,
$\mathfrak{r}_\psi(A, B) = 0$ if and only if $\delta_\psi A \psi \perp \delta_\psi B \psi$. -/
theorem quantumPearsonCoeff_eq_zero_iff_orthogonal {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    quantumPearsonCoeff A B ψ = 0 ↔ ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
  rw [quantumPearsonCoeff_def, div_eq_zero_iff]
  have hmul : stdDev A ψ * stdDev B ψ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
  rw [or_iff_left hmul, norm_eq_zero, complexCovariance_eq_inner_deviationOp hA]

/-- For symmetric observables $A, B$, vanishing commutator expectation
$\langle \psi | [A, B] | \psi \rangle = 0$ is equivalent to
$\mathrm{Im}[\mathcal{C}_\psi(A, B)] = 0$. -/
theorem inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 ↔ (complexCovariance A B ψ).im = 0 := by
  have hre : (⟪ψ, commutatorOp A B ψ⟫_ℂ).re = 0 := re_inner_commutatorOp_eq_zero hA hB ψ
  rw [im_complexCovariance_eq_half_im_commutatorOp hA hB ψ]
  constructor
  · intro h
    rw [h, Complex.zero_im, mul_zero]
  · intro him
    apply Complex.ext
    · exact hre
    · rw [Complex.zero_im]; linarith

/-- For symmetric observables $A, B$, vanishing complex covariance implies vanishing commutator
expectation: $\mathcal{C}_\psi(A, B) = 0 \implies \langle \psi | [A, B] | \psi \rangle = 0$. -/
theorem inner_commutatorOp_eq_zero_of_complexCovariance_eq_zero {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hcov : complexCovariance A B ψ = 0) :
    ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 := by
  rw [inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero hA hB ψ, hcov, Complex.zero_im]

end ComplexCovarianceAndPearson

section NormedPearsonAndIntelligent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Product representation of complex covariance via orthogonal fluctuations for symmetric $A$:
$\mathcal{C}_\psi(A, B) = \Delta_\psi A \, \Delta_\psi B \,
\langle \psi_A^\perp | \psi_B^\perp \rangle$. -/
theorem complexCovariance_eq_stdDev_mul_inner_orthFluctuation {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (ψ : H) :
    complexCovariance A B ψ =
      (stdDev A ψ : ℂ) * (stdDev B ψ : ℂ) * ⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ := by
  rw [complexCovariance_eq_inner_deviationOp hA, ← stdDev_smul_orthFluctuation A ψ,
    ← stdDev_smul_orthFluctuation B ψ, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

/-- Squared quantum Pearson coefficient in terms of orthogonal fluctuations for symmetric $A$ and
positive $\Delta_\psi A, \Delta_\psi B$:
$(\mathfrak{r}_\psi(A, B))^2 = |\langle \psi_A^\perp | \psi_B^\perp \rangle|^2$. -/
theorem quantumPearsonCoeff_sq_eq_norm_sq_inner_orthFluctuation {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    quantumPearsonCoeff A B ψ ^ 2 = ‖⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ‖ ^ 2 := by
  rw [quantumPearsonCoeff_eq_norm_inner_orthFluctuation hA hA_pos hB_pos]

/-- Decomposition of $|\langle \psi_A^\perp | \psi_B^\perp \rangle|^2$ into normalized
real-covariance and imaginary-covariance squares for normalized $\psi$, symmetric $A, B$, and
positive $\Delta_\psi A, \Delta_\psi B$. -/
theorem norm_sq_inner_orthFluctuation_eq_re_sq_add_im_sq {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    ‖⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ‖ ^ 2 =
      (covariance A B ψ / (stdDev A ψ * stdDev B ψ)) ^ 2 +
        ((complexCovariance A B ψ).im / (stdDev A ψ * stdDev B ψ)) ^ 2 := by
  rw [← quantumPearsonCoeff_eq_norm_inner_orthFluctuation hA hA_pos hB_pos,
    quantumPearsonCoeff_def, div_pow, Complex.sq_norm, Complex.normSq_apply,
    re_complexCovariance_eq_covariance hψ hA hB]
  ring

/-- Single-qubit separation witness on `QubitSpace 1`: for Pauli-$X$ and Pauli-$Y$ in $|0\rangle$,
the classical real covariance vanishes while $\mathrm{Im}\,\mathcal{C} \ne 0$,
$|\langle \phi_X^\perp | \phi_Y^\perp \rangle|^2 \ne 0$, and $\mathfrak{r}^2 \ne 0$. -/
theorem exists_zero_covariance_ne_zero_pearson :
    ∃ (A B : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) (ψ : QubitSpace 1),
      A.IsSymmetric ∧ B.IsSymmetric ∧ IsNormalizedState ψ ∧
      0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
      covariance A B ψ = 0 ∧ (complexCovariance A B ψ).im ≠ 0 ∧
      ‖⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ‖ ^ 2 ≠ 0 ∧
      quantumPearsonCoeff A B ψ ^ 2 ≠ 0 := by
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let ψ : QubitSpace 1 := ket x₀
  let A : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliXOp 0
  let B : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliYOp 0
  have hψ : IsNormalizedState ψ := isNormalizedState_ket x₀
  have hA : A.IsSymmetric := isSymmetric_pauliXOp 0
  have hB : B.IsSymmetric := isSymmetric_pauliYOp 0
  have hA_std : stdDev A ψ = 1 := stdDev_pauliXOp_ket 0 x₀
  have hB_std : stdDev B ψ = 1 := stdDev_pauliYOp_ket 0 x₀
  have hA_pos : 0 < stdDev A ψ := by rw [hA_std]; exact zero_lt_one
  have hB_pos : 0 < stdDev B ψ := by rw [hB_std]; exact zero_lt_one
  have hcov : covariance A B ψ = 0 := by
    rw [covariance_apply, anticommutatorOp_pauliXOp_pauliYOp_same 0, expectationValue_zero,
      expectationValue_pauliXOp_ket, expectationValue_pauliYOp_ket]
    norm_num
  have him : (complexCovariance A B ψ).im = 1 := by
    rw [im_complexCovariance_eq_half_im_commutatorOp hA hB ψ,
      commutatorOp_pauliXOp_pauliYOp_same 0, LinearMap.smul_apply, inner_smul_right,
      ← coe_expectationValue_of_isSymmetric (isSymmetric_pauliZOp 0) ψ,
      expectationValue_pauliZOp_ket]
    simp [x₀, bitSpin_false]
  have him_ne : (complexCovariance A B ψ).im ≠ 0 := by rw [him]; exact one_ne_zero
  have hpear : quantumPearsonCoeff A B ψ ^ 2 ≠ 0 := by
    rw [quantumPearsonCoeff_def, div_pow, hA_std, hB_std, mul_one, one_pow, div_one,
      Complex.sq_norm, Complex.normSq_apply, re_complexCovariance_eq_covariance hψ hA hB,
      hcov, him]
    norm_num
  have hfluc : ‖⟪orthFluctuation A ψ, orthFluctuation B ψ⟫_ℂ‖ ^ 2 ≠ 0 := by
    rwa [← quantumPearsonCoeff_sq_eq_norm_sq_inner_orthFluctuation hA hA_pos hB_pos]
  exact ⟨A, B, ψ, hA, hB, hψ, hA_pos, hB_pos, hcov, him_ne, hfluc, hpear⟩

/-- Forward implication from intelligent states to saturation of the complex-covariance inequality
when $A$ is symmetric: $\delta_\psi A \psi = z \, \delta_\psi B \psi \implies
|\mathcal{C}_\psi(A, B)| = \Delta_\psi A \cdot \Delta_\psi B$. -/
theorem IsIntelligentState.norm_complexCovariance_eq {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hint : IsIntelligentState A B ψ) :
    ‖complexCovariance A B ψ‖ = stdDev A ψ * stdDev B ψ := by
  rcases (isIntelligentState_iff _ _ _).mp hint with ⟨z, hz⟩
  rw [complexCovariance_eq_inner_deviationOp hA, stdDev_apply, stdDev_apply, hz,
    inner_smul_left, norm_mul, Complex.norm_conj, inner_self_eq_norm_sq_to_K, norm_smul]
  simp [sq]
  ring

private lemma intelligent_of_norm_inner_eq {u v : H} (hv : 0 < ‖v‖)
    (heq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖) : ∃ z : ℂ, u = z • v := by
  let z : ℂ := ⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)
  let q : ℂ := (((‖⟪v, u⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 : ℝ)) : ℂ)
  refine ⟨z, ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  have hv0 : ‖v‖ ≠ 0 := hv.ne'
  have h1 : ⟪u, z • v⟫_ℂ = q := by
    rw [inner_smul_right, ← inner_conj_symm u v]
    dsimp [z, q]
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h2 : ⟪z • v, u⟫_ℂ = q := by
    rw [inner_smul_left]
    dsimp [z, q]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    push_cast
    rfl
  have h3 : ⟪z • v, z • v⟫_ℂ = q := by
    rw [inner_smul_left, inner_smul_right]
    dsimp [z, q]
    rw [map_div₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    have hvn : ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show (RCLike.ofReal ‖v‖ : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) from hvn]
    field_simp [Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hv0)]
    rw [Complex.conj_mul']
    push_cast
    rfl
  have hre : ‖u - z • v‖ ^ 2 = (⟪u - z • v, u - z • v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K,
      show (RCLike.ofReal ‖u - z • v‖ : ℂ) ^ 2 = ((‖u - z • v‖ ^ 2 : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.ofReal_re]
  have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K,
      show (RCLike.ofReal ‖u‖ : ℂ) ^ 2 = ((‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hre, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
  dsimp [q]
  simp only [huu, norm_inner_symm, heq, mul_pow]
  field_simp [hv0]
  ring

/-- When $A$ is symmetric and $\Delta_\psi A > 0$, $\Delta_\psi B > 0$, a state is intelligent for
$A, B$ if and only if $\mathfrak{r}_\psi(A, B) = 1$. -/
theorem isIntelligentState_iff_quantumPearsonCoeff_eq_one {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    IsIntelligentState A B ψ ↔ quantumPearsonCoeff A B ψ = 1 := by
  have hmul : 0 < stdDev A ψ * stdDev B ψ := mul_pos hA_pos hB_pos
  rw [quantumPearsonCoeff_def, div_eq_one_iff_eq hmul.ne']
  refine ⟨fun hint ↦ hint.norm_complexCovariance_eq hA, fun heq ↦ ?_⟩
  rw [complexCovariance_eq_inner_deviationOp hA] at heq
  exact (isIntelligentState_iff _ _ _).mpr
    (intelligent_of_norm_inner_eq (by simpa [stdDev_apply] using hB_pos) heq)

/-- For a state satisfying $\delta_\psi A \psi = z \, \delta_\psi B \psi$ with $\Delta_\psi B > 0$,
$\|z\| = \Delta_\psi A / \Delta_\psi B$; in particular, $\Delta_\psi A = \Delta_\psi B$ implies
$\|z\| = 1$. -/
theorem norm_eq_stdDev_div_of_deviationOp_eq_smul {A B : H →ₗ[ℂ] H} {ψ : H} {z : ℂ}
    (hB_pos : 0 < stdDev B ψ) (hz : deviationOp A ψ ψ = z • deviationOp B ψ ψ) :
    ‖z‖ = stdDev A ψ / stdDev B ψ ∧ (stdDev A ψ = stdDev B ψ → ‖z‖ = 1) := by
  have hnorm : stdDev A ψ = ‖z‖ * stdDev B ψ := by
    rw [stdDev_apply, hz, norm_smul, stdDev_apply]
  refine ⟨?_, ?_⟩
  · rw [hnorm, mul_div_cancel_right₀ _ hB_pos.ne']
  · intro heq
    rw [heq] at hnorm
    have hmul : ‖z‖ * stdDev B ψ = 1 * stdDev B ψ := by linarith
    exact mul_right_cancel₀ hB_pos.ne' hmul

/-- Equality characterization in the Cauchy–Schwarz inequality on a complex inner product space:
$|\langle u, v \rangle_{\mathbb{C}}| = \|u\|\,\|v\|$ if and only if $u = z v$ for some
$z \in \mathbb{C}$ or $v = 0$. -/
theorem norm_inner_eq_mul_iff (u v : H) :
    ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ ↔ (∃ z : ℂ, u = z • v) ∨ v = 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_cases hv : v = 0
    · exact Or.inr hv
    · exact Or.inl (intelligent_of_norm_inner_eq (norm_pos_iff.mpr hv) heq)
  · rcases h with ⟨z, hz⟩ | hv
    · rw [hz, inner_smul_left, norm_mul, Complex.norm_conj, inner_self_eq_norm_sq_to_K, norm_smul]
      simp [sq]
      ring
    · simp [hv]

/-- When $A$ is symmetric and $\Delta_\psi B > 0$, equality
$|\mathcal{C}_\psi(A, B)|^2 = (\Delta_\psi A)^2 (\Delta_\psi B)^2$ holds if and only if $\psi$ is
an intelligent state for $A$ and $B$. -/
theorem norm_sq_complexCovariance_eq_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hB_pos : 0 < stdDev B ψ) :
    ‖complexCovariance A B ψ‖ ^ 2 = stdDev A ψ ^ 2 * stdDev B ψ ^ 2 ↔
      IsIntelligentState A B ψ := by
  have hmul_nonneg : 0 ≤ stdDev A ψ * stdDev B ψ :=
    mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ)
  have hB_ne : deviationOp B ψ ψ ≠ 0 := by
    rw [← norm_ne_zero_iff, ← stdDev_apply]
    exact hB_pos.ne'
  rw [← mul_pow, sq_eq_sq₀ (norm_nonneg _) hmul_nonneg,
    complexCovariance_eq_inner_deviationOp hA, stdDev_apply A ψ, stdDev_apply B ψ,
    norm_inner_eq_mul_iff, or_iff_left hB_ne, isIntelligentState_iff]

/-- When $A$ is symmetric and $\Delta_\psi B > 0$, equality
$|\mathcal{C}_\psi(A, B)| = \Delta_\psi A \cdot \Delta_\psi B$ holds if and only if $\psi$ is
an intelligent state for $A$ and $B$. -/
theorem norm_complexCovariance_eq_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hB_pos : 0 < stdDev B ψ) :
    ‖complexCovariance A B ψ‖ = stdDev A ψ * stdDev B ψ ↔ IsIntelligentState A B ψ := by
  have hmul_nonneg : 0 ≤ stdDev A ψ * stdDev B ψ :=
    mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ)
  rw [← sq_eq_sq₀ (norm_nonneg _) hmul_nonneg, mul_pow]
  exact norm_sq_complexCovariance_eq_iff hA hB_pos

/-- In a normalized intelligent state for symmetric observables $A$ and $B$, both forms of the
Robertson–Schrödinger uncertainty relation hold with exact equality. -/
theorem IsIntelligentState.robertson_schrodinger_eq {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hint : IsIntelligentState A B ψ) :
    (1 / 4 : ℝ) *
        expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 =
      variance A ψ * variance B ψ ∧
    ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
        expectationValue A ψ * expectationValue B ψ) ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 =
      variance A ψ * variance B ψ := by
  have hsq : ‖complexCovariance A B ψ‖ ^ 2 = variance A ψ * variance B ψ := by
    rw [hint.norm_complexCovariance_eq hA, mul_pow, stdDev_sq, stdDev_sq]
  refine ⟨?_, ?_⟩
  · rw [← (norm_sq_complexCovariance_eq_anticommutator_add_commutator hψ hA hB).1, hsq]
  · rw [← covariance_apply, ← norm_sq_inner_deviationOp_eq hψ hA hB,
      ← complexCovariance_eq_inner_deviationOp hA, hsq]

/-- When $\psi$ is normalized, $A, B$ are symmetric, and $\Delta_\psi B > 0$, equality in the
deviation-operator form (\ref{Sch-2}) of the Robertson–Schrödinger uncertainty relation holds
if and only if $\psi$ is an intelligent state for $A$ and $B$. -/
theorem robertson_schrodinger_deviationOp_eq_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_pos : 0 < stdDev B ψ) :
    (1 / 4 : ℝ) *
        expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 =
      variance A ψ * variance B ψ ↔ IsIntelligentState A B ψ := by
  rw [← (norm_sq_complexCovariance_eq_anticommutator_add_commutator hψ hA hB).1,
    ← stdDev_sq A ψ, ← stdDev_sq B ψ]
  exact norm_sq_complexCovariance_eq_iff hA hB_pos

/-- When $\psi$ is normalized, $A, B$ are symmetric, and $\Delta_\psi B > 0$, equality in the
anticommutator form (\ref{Sch-3}) of the Robertson–Schrödinger uncertainty relation holds
if and only if $\psi$ is an intelligent state for $A$ and $B$. -/
theorem robertson_schrodinger_anticommutator_eq_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_pos : 0 < stdDev B ψ) :
    ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
        expectationValue A ψ * expectationValue B ψ) ^ 2 +
      (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 =
      variance A ψ * variance B ψ ↔ IsIntelligentState A B ψ := by
  rw [← covariance_apply, ← norm_sq_inner_deviationOp_eq hψ hA hB,
    ← complexCovariance_eq_inner_deviationOp hA, ← stdDev_sq A ψ, ← stdDev_sq B ψ]
  exact norm_sq_complexCovariance_eq_iff hA hB_pos

/-- Single-qubit intelligent-state witness on `QubitSpace 1`: for Pauli-$X$ and Pauli-$Y$ in
$|0\rangle$, we have $\delta_{|0\rangle} X |0\rangle = (-i)\,\delta_{|0\rangle} Y |0\rangle$ with
$\|-i\| = 1$, $\Delta_{|0\rangle} X = \Delta_{|0\rangle} Y = 1$, and
$\mathfrak{r}_{|0\rangle}(X, Y) = 1$. -/
theorem exists_noncommuting_intelligentState :
    ∃ (A B : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) (ψ : QubitSpace 1) (z : ℂ),
      A.IsSymmetric ∧ B.IsSymmetric ∧ commutatorOp A B ≠ 0 ∧
      IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
      stdDev A ψ = stdDev B ψ ∧
      deviationOp A ψ ψ = z • deviationOp B ψ ψ ∧
      ‖z‖ = 1 ∧ IsIntelligentState A B ψ ∧ quantumPearsonCoeff A B ψ = 1 := by
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let ψ : QubitSpace 1 := ket x₀
  let A : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliXOp 0
  let B : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliYOp 0
  let z : ℂ := -Complex.I
  have hψ : IsNormalizedState ψ := isNormalizedState_ket x₀
  have hA : A.IsSymmetric := isSymmetric_pauliXOp 0
  have hB : B.IsSymmetric := isSymmetric_pauliYOp 0
  have hcomm : commutatorOp A B ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 ψ
    rw [commutatorOp_pauliXOp_pauliYOp_same 0, LinearMap.smul_apply, pauliZOp_ket,
      LinearMap.zero_apply] at h1
    simp only [x₀, bitSpin_false, Complex.ofReal_one, one_smul, smul_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self, ket_ne_zero x₀] at h1
  have hA_std : stdDev A ψ = 1 := stdDev_pauliXOp_ket 0 x₀
  have hB_std : stdDev B ψ = 1 := stdDev_pauliYOp_ket 0 x₀
  have hA_pos : 0 < stdDev A ψ := by rw [hA_std]; exact zero_lt_one
  have hB_pos : 0 < stdDev B ψ := by rw [hB_std]; exact zero_lt_one
  have hdevA : deviationOp A ψ ψ = ket (bitFlip 0 x₀) := deviationOp_pauliXOp_ket 0 x₀
  have hdevB : deviationOp B ψ ψ = Complex.I • ket (bitFlip 0 x₀) := by
    rw [deviationOp_apply, pauliYOp_ket, expectationValue_pauliYOp_ket, Complex.ofReal_zero,
      zero_smul, sub_zero]
    simp [x₀, bitSpin_false]
  have hdev_eq : deviationOp A ψ ψ = z • deviationOp B ψ ψ := by
    rw [hdevA, hdevB]
    dsimp [z]
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hint : IsIntelligentState A B ψ := (isIntelligentState_iff A B ψ).mpr ⟨z, hdev_eq⟩
  have hpear : quantumPearsonCoeff A B ψ = 1 :=
    (isIntelligentState_iff_quantumPearsonCoeff_eq_one hA hA_pos hB_pos).mp hint
  exact ⟨A, B, ψ, z, hA, hB, hcomm, hψ, hA_pos, hB_pos, hA_std.trans hB_std.symm, hdev_eq,
    hz_norm, hint, hpear⟩

end NormedPearsonAndIntelligent

end Papers.arxiv_2411_08131
