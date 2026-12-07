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
public import Papers.arxiv_2411_08131.GellMannExamples

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
import Papers.arxiv_2411_08131.Uncertainty
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Sections 4–5: Sum Uncertainty Relations, State Sets, and Two Faces of Uncertainty

This module formalizes Sections 4 and 5 of Krzysztof Urbanowski's *"On some states minimizing
uncertainty relations: A new look at these relations"* (`arXiv:2411.08131v6`):

1. Section 4 ("Discussion"):
   - Two-observable sum uncertainty relations for standard deviations (\ref{n-t2}, \ref{n-t3})
     and variances (\ref{n-t4}) via the generalized triangle inequality (\ref{n-2t}).
   - Collapse of both (\ref{n-t3}) and (\ref{n-t4}) to tautologies on eigenstates and on states
     with orthogonal shifted deviation vectors ($\delta_\phi A |\phi\rangle \perp
     \delta_\phi B |\phi\rangle$).
   - $n$-observable sum uncertainty relation (\ref{t-n1}) from the $n$-vector triangle
     inequality (\ref{t-n}).
2. Section 5 ("Final remarks"):
   - The "two faces" equivalence of Eq. (\ref{gen-ur}) and (\ref{r1}).
   - Characterization and strict inclusion $S_{AB} \subset S_{[A,B]}$ with witness in
     $S_{[A,B]} \setminus S_{AB}$, plus $S_{AB} = S_{[A,B]} \cap S_{\{A,B\}}$.
   - Sharp lower bound (\ref{gen-ur3}) on $S_{[A,B]}$, exactness of the Heisenberg–Robertson
     bound iff $|\phi\rangle \in S_{\{A,B\}}$, and vanishing of all lower bounds on $S_{AB}$.

## Main declarations

- `Papers.arxiv_2411_08131.sum_uncertainty_stdDev`: Eqs. (\ref{n-t2}, \ref{n-t3}).
- `Papers.arxiv_2411_08131.norm_sq_add_le_two_mul_add`: Eq. (\ref{n-2t}).
- `Papers.arxiv_2411_08131.sum_uncertainty_variance`: Eq. (\ref{n-t4}).
- `Papers.arxiv_2411_08131.sum_uncertainty_eigenstate_collapse`,
  `Papers.arxiv_2411_08131.sum_uncertainty_orthogonal_collapse`,
  `Papers.arxiv_2411_08131.sum_uncertainty_orthogonal_collapse_sq`: trivialization of sum
  uncertainty relations on eigenstates and orthogonal-fluctuation states.
- `Papers.arxiv_2411_08131.sum_uncertainty_finset_stdDev`,
  `Papers.arxiv_2411_08131.sum_uncertainty_fin_stdDev`: Eqs. (\ref{t-n}, \ref{t-n1}).
- `Papers.arxiv_2411_08131.mem_classicalCorrelationStates_iff_commutator`,
  `Papers.arxiv_2411_08131.zeroCorrelationStates_subset_classicalCorrelationStates`,
  `Papers.arxiv_2411_08131.strict_subset_classicalCorrelationStates_gellMann`,
  `exists_noncommuting_strict_subset_classicalCorrelationStates_of_three_le_rank`,
  `Papers.arxiv_2411_08131.zeroCorrelationStates_eq_classical_inter_zeroReal`: structure of
  $S_{AB}$, $S_{[A,B]}$, and $S_{\{A,B\}}$.
- `Papers.arxiv_2411_08131.stdDev_mul_ge_abs_covariance_of_mem_classicalCorrelationStates`:
  Eq. (\ref{gen-ur3}).
- `Papers.arxiv_2411_08131.heisenberg_lower_bound_eq_robertson_schrodinger_iff_mem_zeroReal`,
  `Papers.arxiv_2411_08131.heisenberg_lower_bound_lt_robertson_schrodinger_of_not_mem_zeroReal`:
  exactness and strict-inequality criteria for the Heisenberg–Robertson bound via $S_{\{A,B\}}$.
- `Papers.arxiv_2411_08131.robertson_schrodinger_rhs_eq_zero_of_mem_zeroCorrelationStates`:
  vanishing of both Robertson–Schrödinger lower bounds on $S_{AB}$.

## Source correspondence

- `ku-09-2024-arx-6b-mpla-a-1a-rev1.tex` (`arXiv:2411.08131v6`,
  Sections 4 and 5):
  - `\label{n-t}`–`\label{n-t4}`: `sum_uncertainty_stdDev`, `norm_sq_add_le_two_mul_add`,
    `sum_uncertainty_variance`
  - Lines 432–447: `sum_uncertainty_eigenstate_collapse`,
    `variance_add_eq_of_orthogonal_deviations`, `sum_uncertainty_orthogonal_collapse`,
    `sum_uncertainty_orthogonal_collapse_sq`
  - `\label{t-n}`, `\label{t-n1}`: `deviationOp_sum`, `sum_uncertainty_finset_stdDev`,
    `sum_uncertainty_fin_stdDev`
  - Lines 470–528, `\label{gen-ur3}`: `uncertainty_two_faces`,
    `mem_classicalCorrelationStates_iff_commutator`,
    `classicalCorrelationStates_eq_commutator_zero`,
    `zeroCorrelationStates_subset_classicalCorrelationStates`,
    `strict_subset_classicalCorrelationStates_gellMann`,
    `exists_noncommuting_strict_subset_classicalCorrelationStates_of_three_le_rank`,
    `zeroCorrelationStates_eq_classical_inter_zeroReal`,
    `stdDev_mul_ge_abs_covariance_of_mem_classicalCorrelationStates`,
    `heisenberg_lower_bound_eq_robertson_schrodinger_iff_mem_zeroReal`,
    `heisenberg_lower_bound_lt_robertson_schrodinger_of_not_mem_zeroReal`,
    `zero_lower_bound_on_zeroCorrelationStates`,
    `robertson_schrodinger_rhs_eq_zero_of_mem_zeroCorrelationStates`,
    `not_eigenvector_of_mem_zeroCorrelationStates`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

open QuantumInformation

namespace Papers.arxiv_2411_08131

section SumUncertainty

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-observable sum uncertainty relation
$\Delta_\psi (A + B) \le \Delta_\psi A + \Delta_\psi B$ via additivity of the deviation operator
$\delta_\psi(A + B)|\psi\rangle = \delta_\psi A|\psi\rangle + \delta_\psi B|\psi\rangle$. -/
theorem sum_uncertainty_stdDev (A B : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (A + B) ψ ψ = deviationOp A ψ ψ + deviationOp B ψ ψ ∧
      stdDev (A + B) ψ ≤ stdDev A ψ + stdDev B ψ := by
  have hdev : deviationOp (A + B) ψ ψ = deviationOp A ψ ψ + deviationOp B ψ ψ := by
    rw [deviationOp_add, LinearMap.add_apply]
  refine ⟨hdev, ?_⟩
  rw [stdDev_apply, hdev, stdDev_apply, stdDev_apply]
  exact norm_add_le _ _

omit [InnerProductSpace ℂ H] in
/-- Quadratic triangle inequality in a seminormed space:
$\frac{1}{2}\|u + v\|^2 \le \|u\|^2 + \|v\|^2$. -/
theorem norm_sq_add_le_two_mul_add (u v : H) :
    (1 / 2 : ℝ) * ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Two-observable sum uncertainty relation for variances and squared standard deviations:
$\frac{1}{2}[\Delta_\psi(A + B)]^2 \le (\Delta_\psi A)^2 + (\Delta_\psi B)^2$. -/
theorem sum_uncertainty_variance (A B : H →ₗ[ℂ] H) (ψ : H) :
    (1 / 2 : ℝ) * variance (A + B) ψ ≤ variance A ψ + variance B ψ ∧
      (1 / 2 : ℝ) * stdDev (A + B) ψ ^ 2 ≤ stdDev A ψ ^ 2 + stdDev B ψ ^ 2 := by
  have hvar : (1 / 2 : ℝ) * variance (A + B) ψ ≤ variance A ψ + variance B ψ := by
    rw [variance_apply, variance_apply, variance_apply, deviationOp_add, LinearMap.add_apply]
    exact norm_sq_add_le_two_mul_add _ _
  refine ⟨hvar, ?_⟩
  simpa only [stdDev_sq] using hvar

/-- When $\psi$ is a normalized eigenstate of a symmetric observable $B$ (with $A$ also
symmetric), $\Delta_\psi B = 0$, $\mathrm{Var}_\psi(B) = 0$,
$\delta_\psi(A+B)\psi = \delta_\psi A\psi$, and the two-observable sum uncertainty relations
collapse to tautologies on $\Delta_\psi A$ and $\mathrm{Var}_\psi(A)$. -/
theorem sum_uncertainty_eigenstate_collapse {A B : H →ₗ[ℂ] H} {ψ : H} {μ : ℂ}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hEig : B ψ = μ • ψ) :
    stdDev B ψ = 0 ∧ variance B ψ = 0 ∧
      deviationOp (A + B) ψ ψ = deviationOp A ψ ψ ∧
      stdDev (A + B) ψ = stdDev A ψ ∧
      variance (A + B) ψ = variance A ψ ∧
      stdDev A ψ + stdDev B ψ = stdDev (A + B) ψ ∧
      (1 / 2 : ℝ) * variance (A + B) ψ ≤ variance A ψ + variance B ψ ∧
      variance A ψ + variance B ψ = variance A ψ := by
  have hcol := eigenstate_right_vanishing hψ hA hB hEig
  rcases hcol with ⟨_, _, hdevB, _, hstdB, _, _⟩
  have hvarB : variance B ψ = 0 := by rw [← stdDev_sq, hstdB, sq, mul_zero]
  have hdev_add : deviationOp (A + B) ψ ψ = deviationOp A ψ ψ := by
    rw [deviationOp_add, LinearMap.add_apply, hdevB, add_zero]
  have hstd_add : stdDev (A + B) ψ = stdDev A ψ := by
    rw [stdDev_apply, hdev_add, stdDev_apply]
  have hvar_add : variance (A + B) ψ = variance A ψ := by
    rw [← stdDev_sq, hstd_add, stdDev_sq]
  refine ⟨hstdB, hvarB, hdev_add, hstd_add, hvar_add, ?_, ?_, ?_⟩
  · rw [hstdB, hstd_add, add_zero]
  · exact (sum_uncertainty_variance A B ψ).1
  · rw [hvarB, add_zero]

/-- Pythagorean additivity of variance when $\delta_\psi A \psi \perp \delta_\psi B \psi$:
$[\Delta_\psi(A + B)]^2 = (\Delta_\psi A)^2 + (\Delta_\psi B)^2$. -/
theorem variance_add_eq_of_orthogonal_deviations {A B : H →ₗ[ℂ] H} {ψ : H}
    (horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0) :
    variance (A + B) ψ = variance A ψ + variance B ψ ∧
      stdDev (A + B) ψ ^ 2 = stdDev A ψ ^ 2 + stdDev B ψ ^ 2 := by
  have hre : RCLike.re ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0 := by
    rw [horth, map_zero]
  have hvar : variance (A + B) ψ = variance A ψ + variance B ψ := by
    rw [variance_apply, variance_apply, variance_apply, deviationOp_add, LinearMap.add_apply,
      norm_add_sq (𝕜 := ℂ), hre, mul_zero, add_zero]
  refine ⟨hvar, ?_⟩
  simpa only [stdDev_sq] using hvar

/-- When $\delta_\psi A \psi \perp \delta_\psi B \psi$, the variance adds as
$V = \mathrm{Var}_\psi(A) + \mathrm{Var}_\psi(B)$, the variance sum bound reduces to
$\frac{1}{2} V \le V$, and $(\Delta_\psi A + \Delta_\psi B)^2 - (\Delta_\psi(A + B))^2 =
2 \, \Delta_\psi A \cdot \Delta_\psi B$. -/
theorem sum_uncertainty_orthogonal_collapse {A B : H →ₗ[ℂ] H} {ψ : H}
    (horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0) :
    variance (A + B) ψ = variance A ψ + variance B ψ ∧
      (1 / 2 : ℝ) * (variance A ψ + variance B ψ) ≤ variance A ψ + variance B ψ ∧
      (stdDev A ψ + stdDev B ψ) ^ 2 - stdDev (A + B) ψ ^ 2 =
        2 * (stdDev A ψ * stdDev B ψ) := by
  rcases variance_add_eq_of_orthogonal_deviations horth with ⟨hvar, hstd2⟩
  refine ⟨hvar, ?_, ?_⟩
  · have := (sum_uncertainty_variance A B ψ).1
    rwa [hvar] at this
  · rw [hstd2]
    ring

/-- Squaring the two-observable sum uncertainty relation
$\Delta_\psi(A + B) \le \Delta_\psi A + \Delta_\psi B$ when $\delta_\psi A \psi \perp
\delta_\psi B \psi$ yields
$[\Delta_\psi(A + B)]^2 \le (\Delta_\psi A + \Delta_\psi B)^2 =
(\Delta_\psi A)^2 + (\Delta_\psi B)^2 + 2\,\Delta_\psi A \cdot \Delta_\psi B$,
which simplifies to $0 \le \Delta_\psi A \cdot \Delta_\psi B$. -/
theorem sum_uncertainty_orthogonal_collapse_sq {A B : H →ₗ[ℂ] H} {ψ : H}
    (horth : ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ = 0) :
    stdDev (A + B) ψ ^ 2 ≤ (stdDev A ψ + stdDev B ψ) ^ 2 ∧
      (stdDev A ψ + stdDev B ψ) ^ 2 =
        stdDev A ψ ^ 2 + stdDev B ψ ^ 2 + 2 * (stdDev A ψ * stdDev B ψ) ∧
      0 ≤ stdDev A ψ * stdDev B ψ := by
  have hsq : stdDev (A + B) ψ ^ 2 ≤ (stdDev A ψ + stdDev B ψ) ^ 2 :=
    pow_le_pow_left₀ (stdDev_nonneg (A + B) ψ) (sum_uncertainty_stdDev A B ψ).2 2
  have hexp : (stdDev A ψ + stdDev B ψ) ^ 2 =
      stdDev A ψ ^ 2 + stdDev B ψ ^ 2 + 2 * (stdDev A ψ * stdDev B ψ) := by
    ring
  have hstd2 : stdDev (A + B) ψ ^ 2 = stdDev A ψ ^ 2 + stdDev B ψ ^ 2 :=
    (variance_add_eq_of_orthogonal_deviations horth).2
  refine ⟨hsq, hexp, ?_⟩
  linarith

/-- Additivity of `deviationOp` over finite sums of observables. -/
lemma deviationOp_sum {ι : Type*} (s : Finset ι) (A : ι → H →ₗ[ℂ] H) (ψ : H) :
    deviationOp (∑ j ∈ s, A j) ψ = ∑ j ∈ s, deviationOp (A j) ψ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, deviationOp_add, ih]

omit [InnerProductSpace ℂ H] in
/-- Generalized triangle inequality for a finite sum of vectors in $\mathcal{H}$:
$\left\|\sum_{j \in s} v_j\right\| \le \sum_{j \in s} \|v_j\|$. -/
theorem norm_sum_le_sum_norm {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ j ∈ s, v j‖ ≤ ∑ j ∈ s, ‖v j‖ :=
  norm_sum_le s v

/-- Multi-observable sum uncertainty relation over an arbitrary `Finset`:
$\Delta_\psi\left(\sum_{j \in s} A_j\right) \le \sum_{j \in s} \Delta_\psi A_j$. -/
theorem sum_uncertainty_finset_stdDev {ι : Type*} (s : Finset ι) (A : ι → H →ₗ[ℂ] H) (ψ : H) :
    stdDev (∑ j ∈ s, A j) ψ ≤ ∑ j ∈ s, stdDev (A j) ψ := by
  rw [stdDev_apply, deviationOp_sum, LinearMap.sum_apply]
  simpa only [stdDev_apply] using norm_sum_le s (fun j ↦ deviationOp (A j) ψ ψ)

/-- Multi-observable sum uncertainty relation indexed by `Fin n`:
$\Delta_\psi\left(\sum_{j=0}^{n-1} A_j\right) \le \sum_{j=0}^{n-1} \Delta_\psi A_j$. -/
theorem sum_uncertainty_fin_stdDev {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (ψ : H) :
    stdDev (∑ j : Fin n, A j) ψ ≤ ∑ j : Fin n, stdDev (A j) ψ :=
  sum_uncertainty_finset_stdDev Finset.univ A ψ

end SumUncertainty

section StateSetsAndTwoFaces

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-sided uncertainty formulation for symmetric observables $A, B$ in a normalized state
$\psi$: $|\mathcal{C}_\psi(A, B)| \le \Delta_\psi A \cdot \Delta_\psi B$,
$\mathcal{C}_\psi(A, B) = \langle AB \rangle_\psi - \langle A \rangle_\psi \langle B \rangle_\psi$,
and whenever $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$,
$0 \le \mathfrak{r}_\psi(A, B) \le 1$. -/
theorem uncertainty_two_faces {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ‖complexCovariance A B ψ‖ ≤ stdDev A ψ * stdDev B ψ ∧
      complexCovariance A B ψ =
        complexExpectation (A ∘ₗ B) ψ - complexExpectation A ψ * complexExpectation B ψ ∧
      (0 < stdDev A ψ → 0 < stdDev B ψ →
        0 ≤ quantumPearsonCoeff A B ψ ∧ quantumPearsonCoeff A B ψ ≤ 1) := by
  refine ⟨norm_complexCovariance_le_stdDev_mul hA ψ,
    complexCovariance_eq_complexExpectation_comp_sub hψ hA hB, fun hA_pos hB_pos ↦
      ⟨quantumPearsonCoeff_nonneg A B ψ, quantumPearsonCoeff_le_one hA hA_pos hB_pos⟩⟩

/-- For symmetric observables $A, B$, membership in $S_{[A,B]}$ is equivalent to being
normalized with $\Delta_\psi A > 0$, $\Delta_\psi B > 0$, and
$\langle \psi | [A, B] | \psi \rangle = 0$. -/
theorem mem_classicalCorrelationStates_iff_commutator {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    ψ ∈ classicalCorrelationStates A B ↔
      IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 := by
  rw [mem_classicalCorrelationStates_iff,
    inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero hA hB ψ]
  have hstar : complexCovariance A B ψ = star (complexCovariance A B ψ) ↔
      (complexCovariance A B ψ).im = 0 := by
    rw [Complex.star_def]
    constructor
    · intro h
      have him := congrArg Complex.im h
      rw [Complex.conj_im] at him
      linarith
    · intro him
      apply Complex.ext
      · rfl
      · rw [Complex.conj_im, him, neg_zero]
  rw [hstar]

/-- For non-commuting symmetric observables $A, B$ ($[A, B] \ne 0$), $S_{[A,B]}$ coincides with
the set of normalized states with $\Delta_\psi A > 0$, $\Delta_\psi B > 0$, $[A, B] \ne 0$, and
$\langle \psi | [A, B] | \psi \rangle = 0$. -/
theorem classicalCorrelationStates_eq_commutator_zero {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hcomm : commutatorOp A B ≠ 0) :
    classicalCorrelationStates A B =
      {ψ : H | IsNormalizedState ψ ∧ 0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
        commutatorOp A B ≠ 0 ∧ ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0} := by
  ext ψ
  rw [mem_classicalCorrelationStates_iff_commutator hA hB ψ, Set.mem_ofPred_eq]
  tauto

/-- On $S_{[A,B]}$ for symmetric observables $A, B$, the complex quantum correlation function
coincides with the real covariance: $\mathcal{C}_\psi(A, B) = \mathrm{cov}_\psi(A, B)$. -/
theorem complexCovariance_eq_coe_covariance_of_mem_classicalCorrelationStates
    {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hmem : ψ ∈ classicalCorrelationStates A B) :
    complexCovariance A B ψ = (covariance A B ψ : ℂ) := by
  have hnorm : IsNormalizedState ψ :=
    ((mem_classicalCorrelationStates_iff A B ψ).mp hmem).1
  have him : ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 :=
    ((mem_classicalCorrelationStates_iff_commutator hA hB ψ).mp hmem).2.2.2
  rw [inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero hA hB ψ] at him
  apply Complex.ext
  · rw [re_complexCovariance_eq_covariance hnorm hA hB, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

/-- Inclusion $S_{AB} \subseteq S_{[A,B]}$ holds for all observables $A, B$. -/
theorem zeroCorrelationStates_subset_classicalCorrelationStates (A B : H →ₗ[ℂ] H) :
    zeroCorrelationStates A B ⊆ classicalCorrelationStates A B := by
  intro ψ hmem
  rw [mem_zeroCorrelationStates_iff] at hmem
  rcases hmem with ⟨hψ, hA_pos, hB_pos, hpear⟩
  rw [quantumPearsonCoeff_apply, div_eq_zero_iff] at hpear
  have hmul : stdDev A ψ * stdDev B ψ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
  have hcov : complexCovariance A B ψ = 0 := by
    rcases hpear with hnorm | hzero
    · exact norm_eq_zero.mp hnorm
    · exact absurd hzero hmul
  refine (mem_classicalCorrelationStates_iff _ _ _).mpr ⟨hψ, hA_pos, hB_pos, ?_⟩
  rw [hcov, star_zero]

/-- Relationship between the three sets:
$S_{AB} = S_{[A,B]} \cap S_{\{A,B\}}$. -/
theorem zeroCorrelationStates_eq_classical_inter_zeroReal (A B : H →ₗ[ℂ] H) :
    zeroCorrelationStates A B =
      classicalCorrelationStates A B ∩ zeroRealCovarianceStates A B := by
  ext ψ
  rw [Set.mem_inter_iff, mem_zeroCorrelationStates_iff, mem_classicalCorrelationStates_iff,
    mem_zeroRealCovarianceStates_iff, quantumPearsonCoeff_apply]
  constructor
  · rintro ⟨hψ, hA_pos, hB_pos, hpear⟩
    have hmul : stdDev A ψ * stdDev B ψ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
    rw [div_eq_zero_iff, or_iff_left hmul, norm_eq_zero] at hpear
    refine ⟨⟨hψ, hA_pos, hB_pos, ?_⟩, ⟨hψ, hA_pos, hB_pos, ?_⟩⟩
    · rw [hpear, star_zero]
    · rw [hpear, Complex.zero_re]
  · rintro ⟨⟨hψ, hA_pos, hB_pos, hstar⟩, ⟨_, _, _, hre⟩⟩
    refine ⟨hψ, hA_pos, hB_pos, ?_⟩
    have him : (complexCovariance A B ψ).im = 0 := by
      have him_eq := congrArg Complex.im hstar
      rw [Complex.star_def, Complex.conj_im] at him_eq
      linarith
    have hzero : complexCovariance A B ψ = 0 := Complex.ext hre him
    rw [hzero, norm_zero, zero_div]

/-- For the Gell–Mann operators $\lambda_3, \lambda_4$ on $\mathbb{C}^3$,
$S_{\lambda_3\lambda_4} \subset S_{[\lambda_3,\lambda_4]}$ and
$S_{[\lambda_3,\lambda_4]} \setminus S_{\lambda_3\lambda_4}$ is non-empty. -/
theorem strict_subset_classicalCorrelationStates_gellMann :
    zeroCorrelationStates gellMann3Op gellMann4Op ⊂
        classicalCorrelationStates gellMann3Op gellMann4Op ∧
      (classicalCorrelationStates gellMann3Op gellMann4Op \
        zeroCorrelationStates gellMann3Op gellMann4Op).Nonempty := by
  have hsub := zeroCorrelationStates_subset_classicalCorrelationStates gellMann3Op gellMann4Op
  have hwit : phi2State ∈
      classicalCorrelationStates gellMann3Op gellMann4Op \
        zeroCorrelationStates gellMann3Op gellMann4Op :=
    ⟨phi2State_mem_classicalCorrelationStates, phi2State_not_mem_zeroCorrelationStates⟩
  refine ⟨(Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩), ⟨phi2State, hwit⟩⟩
  intro heq
  have hmem : phi2State ∈ zeroCorrelationStates gellMann3Op gellMann4Op := by
    rw [heq]
    exact phi2State_mem_classicalCorrelationStates
  exact phi2State_not_mem_zeroCorrelationStates hmem

/-- For symmetric observables $A, B$ and $\psi \in S_{[A,B]}$, the commutator expectation
$\langle \psi | [A, B] | \psi \rangle$ vanishes while
$|\mathrm{Re}[\mathcal{C}_\psi(A, B)]| = |\mathrm{cov}_\psi(A, B)| \le
\Delta_\psi A \cdot \Delta_\psi B$. -/
theorem stdDev_mul_ge_abs_covariance_of_mem_classicalCorrelationStates
    {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hmem : ψ ∈ classicalCorrelationStates A B) :
    ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 ∧
      |(complexCovariance A B ψ).re| ≤ stdDev A ψ * stdDev B ψ ∧
      |covariance A B ψ| ≤ stdDev A ψ * stdDev B ψ := by
  have hnorm := ((mem_classicalCorrelationStates_iff A B ψ).mp hmem).1
  have hcomm := ((mem_classicalCorrelationStates_iff_commutator hA hB ψ).mp hmem).2.2.2
  have hccov := complexCovariance_eq_coe_covariance_of_mem_classicalCorrelationStates hA hB hmem
  have hbound : ‖complexCovariance A B ψ‖ ≤ stdDev A ψ * stdDev B ψ :=
    norm_complexCovariance_le_stdDev_mul hA ψ
  rw [hccov, Complex.norm_real, Real.norm_eq_abs] at hbound
  refine ⟨hcomm, ?_, hbound⟩
  rwa [re_complexCovariance_eq_covariance hnorm hA hB]

/-- On normalized states with $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$ for symmetric $A, B$,
the Heisenberg–Robertson lower bound $\frac{1}{2}|\langle \psi | [A, B] | \psi \rangle|$ equals
$|\mathcal{C}_\psi(A, B)|$ if and only if $\psi \in S_{\{A,B\}}$
(i.e. $\mathrm{Re}[\mathcal{C}_\psi(A, B)] = 0$). -/
theorem heisenberg_lower_bound_eq_robertson_schrodinger_iff_mem_zeroReal
    {A B : H →ₗ[ℂ] H} {ψ : H} (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = ‖complexCovariance A B ψ‖ ↔
      ψ ∈ zeroRealCovarianceStates A B := by
  rw [mem_zeroRealCovarianceStates_iff]
  have hsq_comm : ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2 =
      (complexCovariance A B ψ).im ^ 2 := by
    rw [mul_pow, show ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) by norm_num,
      norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ,
      im_complexCovariance_eq_half_im_commutatorOp hA hB ψ]
    ring
  have hsq_cov : ‖complexCovariance A B ψ‖ ^ 2 =
      (complexCovariance A B ψ).re ^ 2 + (complexCovariance A B ψ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  constructor
  · intro heq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [hsq_comm, hsq_cov] at hsq
    have hre2 : (complexCovariance A B ψ).re ^ 2 = 0 := by linarith
    exact ⟨hψ, hA_pos, hB_pos, sq_eq_zero_iff.mp hre2⟩
  · rintro ⟨_, _, _, hre⟩
    have hsq : ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2 =
        ‖complexCovariance A B ψ‖ ^ 2 := by
      rw [hsq_comm, hsq_cov, hre]
      norm_num
    have hl : 0 ≤ (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ := by positivity
    have hr : 0 ≤ ‖complexCovariance A B ψ‖ := norm_nonneg _
    nlinarith

/-- On normalized states with $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$ for symmetric $A, B$,
when $\psi \notin S_{\{A,B\}}$ (i.e. $\mathrm{Re}[\mathcal{C}_\psi(A, B)] \ne 0$), the
Heisenberg–Robertson lower bound is strictly smaller than the Robertson–Schrödinger lower bound:
$\frac{1}{2}|\langle \psi | [A, B] | \psi \rangle| < |\mathcal{C}_\psi(A, B)|$. -/
theorem heisenberg_lower_bound_lt_robertson_schrodinger_of_not_mem_zeroReal
    {A B : H →ₗ[ℂ] H} {ψ : H} (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hA_pos : 0 < stdDev A ψ) (hB_pos : 0 < stdDev B ψ)
    (hnot : ψ ∉ zeroRealCovarianceStates A B) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ < ‖complexCovariance A B ψ‖ := by
  have hsq_comm : ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2 =
      (complexCovariance A B ψ).im ^ 2 := by
    rw [mul_pow, show ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) by norm_num,
      norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ,
      im_complexCovariance_eq_half_im_commutatorOp hA hB ψ]
    ring
  have hsq_cov : ‖complexCovariance A B ψ‖ ^ 2 =
      (complexCovariance A B ψ).re ^ 2 + (complexCovariance A B ψ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hsq_le : ((1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖) ^ 2 ≤
      ‖complexCovariance A B ψ‖ ^ 2 := by
    rw [hsq_comm, hsq_cov]
    linarith [sq_nonneg (complexCovariance A B ψ).re]
  have hle : (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤ ‖complexCovariance A B ψ‖ :=
    le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq_le
  have hne : (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≠ ‖complexCovariance A B ψ‖ :=
    mt (heisenberg_lower_bound_eq_robertson_schrodinger_iff_mem_zeroReal
      hψ hA hB hA_pos hB_pos).mp hnot
  exact lt_of_le_of_ne hle hne

/-- For symmetric observables $A, B$ and every $\psi \in S_{AB}$, $\Delta_\psi A > 0$ and
$\Delta_\psi B > 0$, while $\mathcal{C}_\psi(A, B)$, $\mathrm{cov}_\psi(A, B)$,
$\langle \psi | [A, B] | \psi \rangle$, and
$\mathrm{cov}_\psi(A, B)^2 + \frac{1}{4}|\langle \psi | [A, B] | \psi \rangle|^2$ all vanish. -/
theorem zero_lower_bound_on_zeroCorrelationStates {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hmem : ψ ∈ zeroCorrelationStates A B) :
    0 < stdDev A ψ ∧ 0 < stdDev B ψ ∧
      complexCovariance A B ψ = 0 ∧
      covariance A B ψ = 0 ∧
      ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 ∧
      covariance A B ψ ^ 2 + (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = 0 := by
  rcases (mem_zeroCorrelationStates_iff _ _ _).mp hmem with ⟨hψ, hA_pos, hB_pos, hpear⟩
  rw [quantumPearsonCoeff_apply, div_eq_zero_iff] at hpear
  have hmul : stdDev A ψ * stdDev B ψ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
  have hccov : complexCovariance A B ψ = 0 := by
    rcases hpear with hnorm | hzero
    · exact norm_eq_zero.mp hnorm
    · exact absurd hzero hmul
  have hcov : covariance A B ψ = 0 := by
    rw [← re_complexCovariance_eq_covariance hψ hA hB, hccov, Complex.zero_re]
  have hcomm : ⟪ψ, commutatorOp A B ψ⟫_ℂ = 0 :=
    inner_commutatorOp_eq_zero_of_complexCovariance_eq_zero hA hB hccov
  refine ⟨hA_pos, hB_pos, hccov, hcov, hcomm, ?_⟩
  rw [hcov, hcomm, norm_zero]
  norm_num

/-- For symmetric observables $A, B$ and every $\psi \in S_{AB}$, both forms of the
Robertson–Schrödinger lower bound (\ref{Sch-2}) and (\ref{Sch-3}) vanish. -/
theorem robertson_schrodinger_rhs_eq_zero_of_mem_zeroCorrelationStates
    {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hmem : ψ ∈ zeroCorrelationStates A B) :
    (1 / 4 : ℝ) * expectationValue (anticommutatorOp (deviationOp A ψ) (deviationOp B ψ)) ψ ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = 0 ∧
      ((1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
          expectationValue A ψ * expectationValue B ψ) ^ 2 +
        (1 / 4 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ^ 2 = 0 := by
  have hψ : IsNormalizedState ψ := ((mem_zeroCorrelationStates_iff A B ψ).mp hmem).1
  rcases zero_lower_bound_on_zeroCorrelationStates hA hB hmem with
    ⟨_, _, hccov, hcov, hcomm, _⟩
  refine ⟨?_, ?_⟩
  · rw [← (norm_sq_complexCovariance_eq_anticommutator_add_commutator hψ hA hB).1, hccov,
      norm_zero]
    ring
  · rw [← covariance_apply, hcov, hcomm, norm_zero]
    ring

/-- For symmetric observables $A, B$, no state $\psi \in S_{AB}$ is an eigenvector of either
$A$ or $B$. -/
theorem not_eigenvector_of_mem_zeroCorrelationStates {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : H}
    (hmem : ψ ∈ zeroCorrelationStates A B) :
    (¬ ∃ μ : ℂ, A ψ = μ • ψ) ∧ (¬ ∃ μ : ℂ, B ψ = μ • ψ) := by
  rcases (mem_zeroCorrelationStates_iff _ _ _).mp hmem with ⟨hψ, hA_pos, hB_pos, _⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hEig⟩
    rcases eigenstate_left_vanishing hψ hA hB hEig with ⟨_, _, hstd, _⟩
    exact hA_pos.ne' hstd
  · rintro ⟨μ, hEig⟩
    rcases eigenstate_right_vanishing hψ hA hB hEig with ⟨_, _, _, _, hstd, _⟩
    exact hB_pos.ne' hstd

end StateSetsAndTwoFaces

section GeneralDimensionStrictInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def rankOneOp (u w : H) : H →ₗ[ℂ] H where
  toFun x := ⟪u, x⟫_ℂ • w
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [inner_smul_right, RingHom.id_apply, mul_smul]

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

/-- Strict inclusion $S_{AB} \subset S_{[A,B]}$ in arbitrary dimension $\ge 3$: whenever
$\mathrm{rank}_{\mathbb{C}}\,\mathcal{H} \ge 3$, there exist non-commuting symmetric observables
$A, B$ such that $S_{AB} \subset S_{[A,B]}$ and $S_{[A,B]} \setminus S_{AB} \ne \emptyset$. -/
theorem exists_noncommuting_strict_subset_classicalCorrelationStates_of_three_le_rank
    (hdim : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ A B : H →ₗ[ℂ] H, A.IsSymmetric ∧ B.IsSymmetric ∧ commutatorOp A B ≠ 0 ∧
      zeroCorrelationStates A B ⊂ classicalCorrelationStates A B ∧
      (classicalCorrelationStates A B \ zeroCorrelationStates A B).Nonempty := by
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
  let c : ℂ := ((Real.sqrt 3 : ℂ)⁻¹)
  let ψ : H := c • (v 0 + v 1 + v 2)
  have hsq3 : c * c = ((3⁻¹ : ℝ) : ℂ) := by
    dsimp [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv]
  have hc_conj : starRingEnd ℂ c = c := by
    dsimp [c]
    rw [map_inv₀, Complex.conj_ofReal]
  have hψ : IsNormalizedState ψ := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    simp only [ψ, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hc_conj, hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22, add_zero, zero_add]
    calc
      c * (c * 1 + c * 1 + c * 1) = (c * c) * 3 := by ring
      _ = ((3⁻¹ : ℝ) : ℂ) * 3 := by rw [hsq3]
      _ = 1 := by push_cast; norm_num
  have hAψ : A ψ = c • (v 0 - v 1) := by
    simp only [ψ, map_smul, map_add, hAv0, hAv1, hAv2, add_zero, sub_eq_add_neg]
  have hBψ : B ψ = c • (v 2 + v 0) := by
    simp only [ψ, map_smul, map_add, hBv0, hBv1, hBv2, add_zero]
  have hexpA : expectationValue A ψ = 0 := by
    rw [expectationValue_apply, hAψ]
    simp only [ψ, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hv00, hv01, hv10, hv11, hv20, hv21]
    simp
  have hdevA : deviationOp A ψ ψ = c • (v 0 - v 1) := by
    rw [deviationOp_apply, hAψ, hexpA, Complex.ofReal_zero, zero_smul, sub_zero]
  have hccov : complexCovariance A B ψ = (1 / 3 : ℂ) := by
    have h1 : ⟪v 0 - v 1, v 2 + v 0⟫_ℂ = 1 := by
      simp only [inner_sub_left, inner_add_right, hv02, hv00, hv12, hv10]
      norm_num
    have h2 : ⟪v 0 - v 1, ψ⟫_ℂ = 0 := by
      simp only [ψ, inner_smul_right, inner_sub_left, inner_add_right, hv00, hv01, hv02,
        hv10, hv11, hv12]
      norm_num
    rw [complexCovariance_eq_inner_deviationOp hA, hdevA, deviationOp_apply, hBψ,
      inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      hc_conj, h1, h2]
    calc
      c * (c * 1) - (expectationValue B ψ : ℂ) * (c * 0) = c * c := by ring
      _ = (1 / 3 : ℂ) := by rw [hsq3]; push_cast; norm_num
  have hA_pos : 0 < stdDev A ψ := by
    refine lt_of_not_ge fun hle ↦ ?_
    have h0 : stdDev A ψ = 0 := le_antisymm hle (stdDev_nonneg A ψ)
    rw [stdDev_apply, norm_eq_zero] at h0
    have hzero : complexCovariance A B ψ = 0 := by
      rw [complexCovariance_eq_inner_deviationOp hA, h0, inner_zero_left]
    rw [hccov] at hzero
    norm_num at hzero
  have hB_pos : 0 < stdDev B ψ := by
    refine lt_of_not_ge fun hle ↦ ?_
    have h0 : stdDev B ψ = 0 := le_antisymm hle (stdDev_nonneg B ψ)
    rw [stdDev_apply, norm_eq_zero] at h0
    have hzero : complexCovariance A B ψ = 0 := by
      rw [complexCovariance_eq_inner_deviationOp hA, h0, inner_zero_right]
    rw [hccov] at hzero
    norm_num at hzero
  have hmem_class : ψ ∈ classicalCorrelationStates A B := by
    refine (mem_classicalCorrelationStates_iff A B ψ).mpr ⟨hψ, hA_pos, hB_pos, ?_⟩
    rw [hccov]
    norm_num
  have hnot_zero : ψ ∉ zeroCorrelationStates A B := by
    intro hmem
    rcases (mem_zeroCorrelationStates_iff A B ψ).mp hmem with ⟨_, _, _, hpear⟩
    rw [quantumPearsonCoeff_apply, hccov] at hpear
    exact div_ne_zero (by norm_num) (mul_pos hA_pos hB_pos).ne' hpear
  have hsub := zeroCorrelationStates_subset_classicalCorrelationStates A B
  refine ⟨A, B, hA, hB, hcomm, Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩,
    ⟨ψ, hmem_class, hnot_zero⟩⟩
  intro heq
  exact hnot_zero (heq ▸ hmem_class)

end GeneralDimensionStrictInclusion

end Papers.arxiv_2411_08131
