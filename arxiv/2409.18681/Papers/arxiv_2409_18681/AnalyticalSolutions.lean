module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681v6,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18681.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Analytical Solutions in Eigenfunction and Observable Spaces

This module formalizes Sections 4.3 and 4.4 of Bryan Glaz,
*Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
(`arXiv:2409.18681v6`), deriving closed-form unitary solutions $C_{r_1}$ and $C_{r_2}$ in
eigenfunction ($\Phi$) space and the recovered observable-space transformation $T_C$ in
$\Psi$-space.

## Main declarations

- `unitaryProcrustes_isMin`, `exists_unitaryProcrustes_minimizer`: Schönemann's unitary Procrustes
  solution $C_{r_1} = U_\phi V_\phi^*$ minimizing the
  eigenfunction trajectory residual $r_1(C) = \|\Phi_g - C \Phi_f\|_F$ over $U(N_\Psi)$.
- `unitaryEigSystemResidual_diagonal_sq_eq`, `unitaryDiagConj_ge_perm_sum_sq`,
  `exists_perm_unitaryEigSystemResidual_isMin`: reduction of the unitary system residual
  $r_2(C) = \|\Lambda_f - C^* \Lambda_g C\|_F$ to the linear
  assignment problem via Birkhoff's theorem (`doublyStochastic_eq_convexHull_permMatrix`).
- `polarDiagUnitary`, `polarDiagUnitary_isMin`, `phaseAlignedPerm_dominates_perm`: optimal
  diagonal unitary phase alignment $\Gamma$ and $C_{r_2} = \Gamma P$ using $d_i =
  (\Phi_g (P \Phi_f)^*)_{ii}$, showing $r_2(C_{r_2}) = r_2(P)$ and $r_1(C_{r_2}) \le r_1(P)$.
- `moorePenrose_diagPhase_suboptimal`: explicit $2 \times 2$ counterexample showing that the
  Moore–Penrose pseudoinverse formula $\tilde{\Gamma} = \Phi_g (P \Phi_f)^\dagger$ in Eqs.
  (39)–(40) is suboptimal when rows of $P \Phi_f$ are non-orthogonal.
- `recoverObsTransform`, `recoverObsTransform_isUnit`, `recoverObsTransform_diagonal_eq`,
  `recoverObsTransform_conjugate_of_unitary`: observable-space recovery
  $T_C = (\Omega W_g)^{-1} C W_f$, invertibility, and preservation of zero
  conjugacy residuals.

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Section 4.3 (lines 653–694): Eqs. (35)–(37), (39)–(40), and Pareto dominance of
    $C_{r_2} = \Gamma P$ over $P$.
  - Section 4.4 (lines 696–721): Eq. (41) and observable-space recovery.

## Formalization Notes

- Section 4.3 (`metrics_paper_arxiv.tex`, lines 677–693, Eqs. (39)–(40))
  computes the diagonal unitary phase alignment $\Gamma$ by taking the polar factor of
  $\mathrm{Diag}(\Phi_g (P \Phi_f)^\dagger)$, using the Moore–Penrose pseudoinverse
  $(P \Phi_f)^\dagger$. When the rows of $P \Phi_f$ are not mutually orthogonal, this formula
  need not minimize $\|\Phi_g - \Gamma P \Phi_f\|_F$ and can even give a strictly worse
  residual than $\Gamma = I$ (`moorePenrose_diagPhase_suboptimal`). Expanding
  $\|\Phi_g - \Gamma P \Phi_f\|_F^2$ shows that the exact global minimizer over diagonal unitary
  $\Gamma$ is `polarDiagUnitary` applied to $d_i = (\Phi_g (P \Phi_f)^*)_{ii}$
  (`polarDiagUnitary_isMin`, `phaseAlignedPerm_dominates_perm`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2409_18681

section UnitaryHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

private lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U

private lemma unitary_mul_norm_sq {κ : Type*} [Fintype κ]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    ‖(U : Matrix ι ι ℂ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hU := unitary_conjTranspose_mul U
  have hnorm (B : Matrix ι κ ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [hnorm, hnorm]
  have hmul : ((U : Matrix ι ι ℂ) * A)ᴴ * ((U : Matrix ι ι ℂ) * A) = Aᴴ * A := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ, hU, Matrix.one_mul]
  rw [hmul]

private lemma unitary_col_norm_sq_sum (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j : ι, ‖(U : Matrix ι ι ℂ) j i‖ ^ 2 = 1 := by
  have hU := unitary_conjTranspose_mul U
  have hentry := congr_arg Complex.re (congr_fun (congr_fun hU i) i)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_mul',
    ← Complex.ofReal_pow] using hentry

private lemma unitary_row_norm_sq_sum (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i : ι, ‖(U : Matrix ι ι ℂ) j i‖ ^ 2 = 1 := by
  have hU := unitary_mul_conjTranspose U
  have hentry := congr_arg Complex.re (congr_fun (congr_fun hU j) j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj',
    ← Complex.ofReal_pow] using hentry

private lemma unitary_diag_re_le_one (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    Complex.re ((U : Matrix ι ι ℂ) i i) ≤ 1 := by
  have hsum := unitary_col_norm_sq_sum U i
  have hle : ‖(U : Matrix ι ι ℂ) i i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(U : Matrix ι ι ℂ) j i‖) (Finset.mem_univ i)
  have hnorm : ‖(U : Matrix ι ι ℂ) i i‖ ≤ 1 := by
    nlinarith [norm_nonneg ((U : Matrix ι ι ℂ) i i)]
  exact (Complex.re_le_norm _).trans hnorm

omit [DecidableEq ι] in
private lemma frobenius_sub_mul_norm_sq {κ : Type*} [Fintype κ]
    (Φ_g : Matrix ι κ ℂ) (C : Matrix ι ι ℂ) (Φ_f : Matrix ι κ ℂ) :
    ‖Φ_g - C * Φ_f‖ ^ 2 =
      ‖Φ_g‖ ^ 2 - 2 * Complex.re (C * (Φ_f * Φ_gᴴ)).trace + ‖C * Φ_f‖ ^ 2 := by
  have hnorm (B : Matrix ι κ ℂ) : ‖B‖ ^ 2 = Complex.re ⟪B, B⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hexp : ⟪Φ_g - C * Φ_f, Φ_g - C * Φ_f⟫_ℂ =
      ⟪Φ_g, Φ_g⟫_ℂ - ⟪Φ_g, C * Φ_f⟫_ℂ - ⟪C * Φ_f, Φ_g⟫_ℂ + ⟪C * Φ_f, C * Φ_f⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hsymm : Complex.re ⟪C * Φ_f, Φ_g⟫_ℂ = Complex.re ⟪Φ_g, C * Φ_f⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hre := congr_arg Complex.re hexp
  simp only [Complex.add_re, Complex.sub_re] at hre
  rw [hnorm (Φ_g - C * Φ_f), hnorm Φ_g, hnorm (C * Φ_f), hre, hsymm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul Φ_g (C * Φ_f), Matrix.trace_mul_comm,
    Matrix.mul_assoc]
  ring

private lemma unitary_isUnit (U : Matrix.unitaryGroup ι ℂ) : IsUnit (U : Matrix ι ι ℂ) :=
  ⟨⟨(U : Matrix ι ι ℂ), (U : Matrix ι ι ℂ)ᴴ,
    unitary_mul_conjTranspose U, unitary_conjTranspose_mul U⟩, rfl⟩

end UnitaryHelpers

section UnitaryProcrustes

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma procrustes_trace_re_eq (Φ_f Φ_g : Matrix ι κ ℂ)
    (U V C : Matrix.unitaryGroup ι ℂ) (σ : ι → ℝ)
    (hSVD : Φ_g * Φ_fᴴ =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix ι ι ℂ)) :
    Complex.re (((C : Matrix ι ι ℂ) * (Φ_f * Φ_gᴴ)).trace) =
      ∑ i : ι, Complex.re (((star U * C * star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i) *
        σ i := by
  have hAdj : Φ_f * Φ_gᴴ =
      (V : Matrix ι ι ℂ)ᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose hSVD
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal] at h1
    simpa only [Matrix.mul_assoc] using h1
  have htr : ((C : Matrix ι ι ℂ) * (Φ_f * Φ_gᴴ)).trace =
      (((U : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ) *
        Matrix.diagonal (fun i ↦ (σ i : ℂ))).trace := by
    rw [hAdj, ← Matrix.mul_assoc (C : Matrix ι ι ℂ), ← Matrix.mul_assoc (C : Matrix ι ι ℂ),
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hW : ((star U * C * star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  rw [htr, ← hW, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_diagonal]

/-- **Unitary Procrustes solution**:
if $\Phi_g \Phi_f^* = U_\phi \Sigma V_\phi^*$ with $U_\phi, V_\phi \in U(N_\Psi)$ and
$\Sigma = \mathrm{diag}(\sigma)$ having $\sigma_i \ge 0$ (where $V = V_\phi^*$), then
$C_{r_1} = U_\phi V_\phi^* = U V$ minimizes $r_1(C) = \|\Phi_g - C \Phi_f\|_F$ over all
$C \in U(N_\Psi)$. -/
theorem unitaryProcrustes_isMin (Φ_f Φ_g : Matrix ι κ ℂ)
    (U V : Matrix.unitaryGroup ι ℂ) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Φ_g * Φ_fᴴ =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix ι ι ℂ))
    (C : Matrix.unitaryGroup ι ℂ) :
    eigTrajResidual Φ_f Φ_g (U * V : Matrix.unitaryGroup ι ℂ) ≤ eigTrajResidual Φ_f Φ_g C := by
  have hnonneg1 : 0 ≤ eigTrajResidual Φ_f Φ_g (U * V : Matrix.unitaryGroup ι ℂ) := norm_nonneg _
  have hnonneg2 : 0 ≤ eigTrajResidual Φ_f Φ_g C := norm_nonneg _
  suffices hsq : eigTrajResidual Φ_f Φ_g (U * V : Matrix.unitaryGroup ι ℂ) ^ 2 ≤
      eigTrajResidual Φ_f Φ_g C ^ 2 by
    nlinarith
  rw [eigTrajResidual_def, eigTrajResidual_def,
    frobenius_sub_mul_norm_sq, frobenius_sub_mul_norm_sq,
    unitary_mul_norm_sq (U * V), unitary_mul_norm_sq C,
    procrustes_trace_re_eq Φ_f Φ_g U V (U * V) σ hSVD,
    procrustes_trace_re_eq Φ_f Φ_g U V C σ hSVD]
  have hUV : star U * (U * V) * star V = (1 : Matrix.unitaryGroup ι ℂ) := by
    simp [mul_assoc]
  rw [hUV]
  have hsum : ∑ i : ι,
      Complex.re (((star U * C * star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i) * σ i ≤
      ∑ i : ι, Complex.re (((1 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i i) * σ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Submonoid.coe_one, Matrix.one_apply_eq, Complex.one_re, one_mul]
    exact mul_le_of_le_one_left (hσ i) (unitary_diag_re_le_one (star U * C * star V) i)
  linarith

/-- Existence of a unitary Procrustes minimizer $C_{r_1} \in U(n)$ solving
Eq. (35) on `Fin n` via singular value decomposition of
$\Phi_g \Phi_f^*$. -/
theorem exists_unitaryProcrustes_minimizer {n : ℕ} (Φ_f Φ_g : Matrix (Fin n) κ ℂ) :
    ∃ C_r1 : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ C : Matrix.unitaryGroup (Fin n) ℂ,
        eigTrajResidual Φ_f Φ_g C_r1 ≤ eigTrajResidual Φ_f Φ_g C := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (Φ_g * Φ_fᴴ)
  exact ⟨U * V, unitaryProcrustes_isMin Φ_f Φ_g U V _
    (fun i ↦ LinearMap.singularValues_nonneg _ _) hSVD⟩

end UnitaryProcrustes

section EigenvalueAssignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Frobenius identity for unitary conjugation of diagonal eigenvalue matrices**: for
$\Lambda_f = \mathrm{diag}(\lambda_f)$,
$\Lambda_g = \mathrm{diag}(\lambda_g)$, and $C \in U(N_\Psi)$,
$$\|\Lambda_f - C^* \Lambda_g C\|_F^2 =
\sum_{i,j} |C_{ji}|^2 |\lambda_{f,i} - \lambda_{g,j}|^2.$$ -/
theorem unitaryEigSystemResidual_diagonal_sq_eq (lam_f lam_g : ι → ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖(C : Matrix ι ι ℂ) j i‖ ^ 2 * ‖lam_f i - lam_g j‖ ^ 2 := by
  rw [unitaryEigSystemResidual_def]
  have hnorm := unitary_mul_norm_sq C
    (Matrix.diagonal lam_f -
      (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ))
  rw [← hnorm]
  have hC := unitary_mul_conjTranspose C
  have hdiff :
      (C : Matrix ι ι ℂ) *
        (Matrix.diagonal lam_f -
          (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ)) =
        (C : Matrix ι ι ℂ) * Matrix.diagonal lam_f -
          Matrix.diagonal lam_g * (C : Matrix ι ι ℂ) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC, Matrix.one_mul]
  rw [hdiff, Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry :
      ((C : Matrix ι ι ℂ) * Matrix.diagonal lam_f -
        Matrix.diagonal lam_g * (C : Matrix ι ι ℂ)) j i =
        (C : Matrix ι ι ℂ) j i * (lam_f i - lam_g j) := by
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, ← sub_mul]
  rw [hentry, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

private noncomputable def unitarySqMatrix (C : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℝ :=
  fun i j ↦ ‖(C : Matrix ι ι ℂ) j i‖ ^ 2

private lemma unitarySqMatrix_mem_doublyStochastic (C : Matrix.unitaryGroup ι ℂ) :
    unitarySqMatrix C ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun i j ↦ sq_nonneg _, unitary_col_norm_sq_sum C, unitary_row_norm_sq_sum C⟩

/-- **Birkhoff-von Neumann lower bound for Eq. (37)**: for any unitary matrix
$C \in U(N_\Psi)$, the matrix $M_{ij} = |C_{ji}|^2$ is doubly stochastic, so by Birkhoff's
theorem (`doublyStochastic_eq_convexHull_permMatrix`) there exists a permutation
$\sigma \in S_{N_\Psi}$ with
$\sum_i |\lambda_{f,i} - \lambda_{g,\sigma(i)}|^2 \le \|\Lambda_f - C^* \Lambda_g C\|_F^2$. -/
theorem unitaryDiagConj_ge_perm_sum_sq (lam_f lam_g : ι → ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    ∃ σ : Equiv.Perm ι,
      ∑ i : ι, ‖lam_f i - lam_g (σ i)‖ ^ 2 ≤
        unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C ^ 2 := by
  have hM : unitarySqMatrix C ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm ι} :=
    doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := ι) ▸
      unitarySqMatrix_mem_doublyStochastic C
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic
      ((doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := ι)).symm ▸ hM)
  rw [unitaryEigSystemResidual_diagonal_sq_eq]
  set S : ℝ := ∑ i : ι, ∑ j : ι, ‖(C : Matrix ι ι ℂ) j i‖ ^ 2 * ‖lam_f i - lam_g j‖ ^ 2
  set cost : Equiv.Perm ι → ℝ := fun σ ↦ ∑ i : ι, ‖lam_f i - lam_g (σ i)‖ ^ 2
  have hcost_perm (σ : Equiv.Perm ι) :
      ∑ i : ι, ∑ j : ι, (σ.permMatrix ℝ) i j * ‖lam_f i - lam_g j‖ ^ 2 = cost σ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hS_conv : S = ∑ σ : Equiv.Perm ι, w σ * cost σ := by
    have hS1 : S = ∑ i : ι, ∑ j : ι, unitarySqMatrix C i j * ‖lam_f i - lam_g j‖ ^ 2 := rfl
    rw [hS1, ← hw_eq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (Equiv.Perm ι)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← hcost_perm σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  by_contra! hlt
  have hne : ∃ σ₀ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      w σ₀ * S < w σ₀ * cost σ₀ := by
    by_contra! hall
    have hzero : ∀ σ : Equiv.Perm ι, w σ = 0 := by
      intro σ
      have h1 := hall σ (Finset.mem_univ σ)
      have h2 := hlt σ
      nlinarith [hw_nonneg σ]
    simp [hzero] at hw_sum
  have hstrict : ∑ σ : Equiv.Perm ι, w σ * S < ∑ σ : Equiv.Perm ι, w σ * cost σ :=
    Finset.sum_lt_sum
      (fun σ _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hlt σ)) (hw_nonneg σ)) hne
  rw [← Finset.sum_mul, hw_sum, one_mul, ← hS_conv] at hstrict
  exact lt_irrefl S hstrict

/-- **Existence of optimal permutation minimizer for Eq. (37)**: there exists
a permutation $\sigma \in S_{N_\Psi}$ whose permutation unitary matrix achieves the minimum of
$r_2(C) = \|\Lambda_f - C^* \Lambda_g C\|_F$ over all $C \in U(N_\Psi)$. -/
theorem exists_perm_unitaryEigSystemResidual_isMin (lam_f lam_g : ι → ℂ) :
    ∃ σ_opt : Equiv.Perm ι,
      ∀ C : Matrix.unitaryGroup ι ℂ,
        unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
            (Matrix.permutationUnitary σ_opt) ≤
          unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C := by
  obtain ⟨σ_min, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm ι))
      (fun σ : Equiv.Perm ι ↦ ∑ i : ι, ‖lam_f i - lam_g (σ i)‖ ^ 2) Finset.univ_nonempty
  refine ⟨σ_min, fun C ↦ ?_⟩
  have hnonneg1 : 0 ≤ unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
      (Matrix.permutationUnitary σ_min) := norm_nonneg _
  have hnonneg2 : 0 ≤ unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C :=
    norm_nonneg _
  suffices hsq :
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
          (Matrix.permutationUnitary σ_min) ^ 2 ≤
        unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C ^ 2 by
    nlinarith
  obtain ⟨σ_C, hσ_C⟩ := unitaryDiagConj_ge_perm_sum_sq lam_f lam_g C
  have hperm_eq :
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
          (Matrix.permutationUnitary σ_min) ^ 2 =
        ∑ i : ι, ‖lam_f i - lam_g (σ_min i)‖ ^ 2 := by
    rw [unitaryEigSystemResidual_diagonal_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry (j : ι) :
        ((Matrix.permutationUnitary (R := ℂ) σ_min : Matrix ι ι ℂ) j i) =
          if j = σ_min i then (1 : ℂ) else 0 := by
      simp [Matrix.coe_permutationUnitary, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Equiv.symm_apply_eq]
    have hsum_j :
        ∑ j : ι, ‖(Matrix.permutationUnitary (R := ℂ) σ_min : Matrix ι ι ℂ) j i‖ ^ 2 *
          ‖lam_f i - lam_g j‖ ^ 2 =
        ∑ j : ι, (if j = σ_min i then (1 : ℝ) else 0) * ‖lam_f i - lam_g j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hentry j]
      split_ifs <;> simp
    rw [hsum_j]
    simp
  rw [hperm_eq]
  exact (hmin σ_C (Finset.mem_univ σ_C)).trans hσ_C

end EigenvalueAssignment

section PolarPhaseAlignment

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma diagonal_mem_unitaryGroup_of_norm_eq_one {γ : ι → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) :
    Matrix.diagonal γ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
  split_ifs with hij
  · subst hij
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ i]
    norm_num
  · rfl

private lemma polar_entry_norm_eq_one (z : ℂ) :
    ‖if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)‖ = 1 := by
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]

/-- **Diagonal unitary polar factor**: given a diagonal vector
$d \in \mathbb{C}^\iota$, `polarDiagUnitary d` is the diagonal unitary matrix
with entries $\Gamma_{ii} = d_i / |d_i|$ when $d_i \ne 0$ and $\Gamma_{ii} = 1$ when $d_i = 0$.
In Section 4.3, applying this to the conjugate-transpose diagonal $d_i = (\Phi_g (P \Phi_f)^*)_{ii}$
(correcting the Moore–Penrose pseudoinverse $(P \Phi_f)^\dagger$ in Eq. (39))
yields the exact diagonal unitary minimizer of $\|\Phi_g - \Gamma P \Phi_f\|_F$. -/
@[expose] noncomputable def polarDiagUnitary (d : ι → ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun i ↦ if d i = 0 then 1 else d i / (‖d i‖ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      set z : ℂ := if d i = 0 then 1 else d i / (‖d i‖ : ℂ)
      have hz : ‖z‖ = 1 := by
        dsimp only [z]
        split_ifs with hdi
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
            div_self (norm_ne_zero_iff.mpr hdi)]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    · simp [hij]⟩

@[simp]
theorem coe_polarDiagUnitary (d : ι → ℂ) :
    (polarDiagUnitary d : Matrix ι ι ℂ) =
      Matrix.diagonal fun i ↦ if d i = 0 then 1 else d i / (‖d i‖ : ℂ) :=
  rfl

@[simp]
theorem polarDiagUnitary_apply (d : ι → ℂ) (i j : ι) :
    (polarDiagUnitary d : Matrix ι ι ℂ) i j =
      if i = j then (if d i = 0 then 1 else d i / (‖d i‖ : ℂ)) else 0 := by
  simp [Matrix.diagonal_apply]

private lemma diag_mul_trace_re (Φ_g : Matrix ι κ ℂ) (Ψ : Matrix ι κ ℂ) (γ : ι → ℂ) :
    Complex.re ((Matrix.diagonal γ * (Ψ * Φ_gᴴ)).trace) =
      ∑ i : ι, Complex.re (γ i * star ((Φ_g * Ψᴴ) i i)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (Matrix.diagonal γ * (Ψ * Φ_gᴴ)) i i = γ i * (Ψ * Φ_gᴴ) i i := by
    simp [Matrix.diagonal_mul]
  have hadj : (Ψ * Φ_gᴴ) i i = star ((Φ_g * Ψᴴ) i i) := by
    have h1 := congr_fun (congr_fun (Matrix.conjTranspose_mul Φ_g Ψᴴ) i) i
    simpa [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h1.symm
  rw [hdiag, hadj]

/-- **Optimality of the polar unitary diagonal phase factor**:
for $d_i = (\Phi_g (P \Phi_f)^*)_{ii}$, `polarDiagUnitary d` minimizes
$\|\Phi_g - \Gamma (P \Phi_f)\|_F$ among all diagonal unitary matrices
$\Gamma = \mathrm{diag}(\gamma)$ with $|\gamma_i| = 1$. -/
theorem polarDiagUnitary_isMin (Φ_f Φ_g : Matrix ι κ ℂ) (P : Matrix ι ι ℂ)
    {γ : ι → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) :
    ‖Φ_g - (polarDiagUnitary (fun i ↦ (Φ_g * (P * Φ_f)ᴴ) i i) : Matrix ι ι ℂ) * (P * Φ_f)‖ ≤
      ‖Φ_g - Matrix.diagonal γ * (P * Φ_f)‖ := by
  set Ψ : Matrix ι κ ℂ := P * Φ_f
  set d : ι → ℂ := fun i ↦ (Φ_g * Ψᴴ) i i
  let Γ_opt : Matrix.unitaryGroup ι ℂ := polarDiagUnitary d
  let Γ : Matrix.unitaryGroup ι ℂ :=
    ⟨Matrix.diagonal γ, diagonal_mem_unitaryGroup_of_norm_eq_one hγ⟩
  have hnonneg1 : 0 ≤ ‖Φ_g - (Γ_opt : Matrix ι ι ℂ) * Ψ‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ ‖Φ_g - (Γ : Matrix ι ι ℂ) * Ψ‖ := norm_nonneg _
  suffices hsq : ‖Φ_g - (Γ_opt : Matrix ι ι ℂ) * Ψ‖ ^ 2 ≤ ‖Φ_g - (Γ : Matrix ι ι ℂ) * Ψ‖ ^ 2 by
    nlinarith
  rw [frobenius_sub_mul_norm_sq, frobenius_sub_mul_norm_sq,
    unitary_mul_norm_sq Γ_opt, unitary_mul_norm_sq Γ]
  have hopt_coe : (Γ_opt : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i ↦ if d i = 0 then 1 else d i / (‖d i‖ : ℂ)) := rfl
  have hcoe : (Γ : Matrix ι ι ℂ) = Matrix.diagonal γ := rfl
  rw [hopt_coe, hcoe, diag_mul_trace_re, diag_mul_trace_re]
  have hsum :
      ∑ i : ι, Complex.re (γ i * star (d i)) ≤
        ∑ i : ι, Complex.re ((if d i = 0 then (1 : ℂ) else d i / (‖d i‖ : ℂ)) * star (d i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hopt_val :
          Complex.re ((d i / (‖d i‖ : ℂ)) * star (d i)) = ‖d i‖ := by
        have hmul : (d i / (‖d i‖ : ℂ)) * star (d i) = ((‖d i‖ : ℝ) : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            sq, Complex.ofReal_mul, mul_div_cancel_right₀ _
              (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdi))]
        rw [hmul, Complex.ofReal_re]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdi), hopt_val]
      calc Complex.re (γ i * star (d i))
          ≤ ‖γ i * star (d i)‖ := Complex.re_le_norm _
        _ = ‖γ i‖ * ‖star (d i)‖ := norm_mul _ _
        _ = ‖d i‖ := by rw [hγ i, norm_star, one_mul]
  linarith

/-- **Pareto dominance of $C_{r_2} = \Gamma P$ over $P$ (Eq. (40), Section 4.3)**:
setting $C_{r_2} = \Gamma P$ where $\Gamma = \mathrm{polarDiagUnitary}(d)$ with
$d_i = (\Phi_g (P \Phi_f)^*)_{ii}$ leaves the diagonal eigenvalue residual unchanged,
$r_2(C_{r_2}) = r_2(P)$, while improving or preserving the trajectory residual,
$r_1(C_{r_2}) \le r_1(P)$. -/
theorem phaseAlignedPerm_dominates_perm (Φ_f Φ_g : Matrix ι κ ℂ)
    (lam_f lam_g : ι → ℂ) (P : Matrix.unitaryGroup ι ℂ) :
    let d : ι → ℂ := fun i ↦ (Φ_g * ((P : Matrix ι ι ℂ) * Φ_f)ᴴ) i i
    unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
        (polarDiagUnitary d * P) =
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) P ∧
    eigTrajResidual Φ_f Φ_g (polarDiagUnitary d * P) ≤ eigTrajResidual Φ_f Φ_g P := by
  intro d
  constructor
  · rw [unitaryEigSystemResidual_def, unitaryEigSystemResidual_def]
    congr 2
    have hconj_diag :
        (polarDiagUnitary d : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g *
          (polarDiagUnitary d : Matrix ι ι ℂ) = Matrix.diagonal lam_g := by
      rw [coe_polarDiagUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        set z : ℂ := if d i = 0 then (1 : ℂ) else d i / (‖d i‖ : ℂ)
        have hz_norm : ‖z‖ = 1 := polar_entry_norm_eq_one (d i)
        have hunit : starRingEnd ℂ z * z = 1 := by
          rw [Complex.conj_mul', hz_norm]
          norm_num
        calc starRingEnd ℂ z * lam_g i * z
            = (starRingEnd ℂ z * z) * lam_g i := by ring
          _ = lam_g i := by rw [hunit, one_mul]
      · simp [hij]
    calc ((polarDiagUnitary d * P : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ *
          Matrix.diagonal lam_g *
          ((polarDiagUnitary d * P : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)
        = (P : Matrix ι ι ℂ)ᴴ *
            ((polarDiagUnitary d : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g *
              (polarDiagUnitary d : Matrix ι ι ℂ)) * (P : Matrix ι ι ℂ) := by
          simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (P : Matrix ι ι ℂ) := by
          rw [hconj_diag]
  · rw [eigTrajResidual_def, eigTrajResidual_def]
    have h1 := polarDiagUnitary_isMin Φ_f Φ_g (P : Matrix ι ι ℂ)
      (γ := fun _ ↦ (1 : ℂ)) (fun _ ↦ norm_one)
    simpa only [Submonoid.coe_mul, Matrix.mul_assoc, Matrix.diagonal_one, Matrix.one_mul] using h1

/-- **Suboptimality of the Moore–Penrose diagonal phase formula (Section 4.3, Eqs.
(39)–(40), `metrics_paper_arxiv.tex:677–693`)**:
when rows of $P \Phi_f$ are non-orthogonal, forming $\tilde{\Gamma} = \Phi_g (P \Phi_f)^\dagger$
and taking the polar factor $U V$ of $\Delta_{\tilde{\Gamma}} = \mathrm{Diag}(\tilde{\Gamma})$ need
not minimize $\|\Phi_g - \Gamma (P \Phi_f)\|_F$ over diagonal unitary $\Gamma$, and can violate
$r_1(C_{r_2}) \le r_1(P)$. Explicitly, for $\Phi_f = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$,
$\Phi_g = \begin{pmatrix} -1 & 2 \\ 0 & 1 \end{pmatrix}$, and $P = I_2$, the unique Moore–Penrose
pseudoinverse is $G = (P \Phi_f)^{-1} = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$,
$\Delta_{\tilde{\Gamma}} = \mathrm{diag}(-1, 1)$ is already unitary (so every SVD
$U \mathrm{diag}(\sigma) V = \Delta_{\tilde{\Gamma}}$ has $U V = \mathrm{diag}(-1, 1)$), and
$r_1(U V P) = 3 > \sqrt{5} = r_1(P) = r_1(\Gamma_{\mathrm{opt}} P)$. -/
theorem moorePenrose_diagPhase_suboptimal :
    ∃ (Φ_f Φ_g : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix.unitaryGroup (Fin 2) ℂ),
      let A : Matrix (Fin 2) (Fin 2) ℂ := (P : Matrix (Fin 2) (Fin 2) ℂ) * Φ_f
      (∃ G : Matrix (Fin 2) (Fin 2) ℂ,
          A * G * A = A ∧ G * A * G = G ∧ (A * G)ᴴ = A * G ∧ (G * A)ᴴ = G * A) ∧
      (∀ (G : Matrix (Fin 2) (Fin 2) ℂ),
          A * G * A = A → G * A * G = G → (A * G)ᴴ = A * G → (G * A)ᴴ = G * A →
          ∃ (U V : Matrix.unitaryGroup (Fin 2) ℂ) (σ : Fin 2 → ℝ),
            (∀ i, 0 ≤ σ i) ∧
            Matrix.diagonal (fun i ↦ (Φ_g * G) i i) =
              (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
                (V : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ (G : Matrix (Fin 2) (Fin 2) ℂ) (U V : Matrix.unitaryGroup (Fin 2) ℂ) (σ : Fin 2 → ℝ),
          A * G * A = A → G * A * G = G → (A * G)ᴴ = A * G → (G * A)ᴴ = G * A →
          (∀ i, 0 ≤ σ i) →
          Matrix.diagonal (fun i ↦ (Φ_g * G) i i) =
            (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
              (V : Matrix (Fin 2) (Fin 2) ℂ) →
          eigTrajResidual Φ_f Φ_g
              (polarDiagUnitary (fun i ↦ (Φ_g * Aᴴ) i i) * P) <
            eigTrajResidual Φ_f Φ_g ((U * V) * P) ∧
          eigTrajResidual Φ_f Φ_g P < eigTrajResidual Φ_f Φ_g ((U * V) * P)) := by
  let Φ_f : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  let Φ_g : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 2; 0, 1]
  let P : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let G₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]
  let D : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![-1, 1], diagonal_mem_unitaryGroup_of_norm_eq_one (fun i ↦ by
      fin_cases i <;> simp)⟩
  have hAG₀ : Φ_f * G₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ_f, G₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hG₀A : G₀ * Φ_f = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ_f, G₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hG_eq : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, Φ_f * G * Φ_f = Φ_f → G = G₀ := by
    intro G hAGA
    calc G = (G₀ * Φ_f) * G * (Φ_f * G₀) := by rw [hG₀A, hAG₀, Matrix.one_mul, Matrix.mul_one]
      _ = G₀ * (Φ_f * G * Φ_f) * G₀ := by simp only [Matrix.mul_assoc]
      _ = G₀ * (Φ_f * G₀) := by rw [hAGA, Matrix.mul_assoc]
      _ = G₀ := by rw [hAG₀, Matrix.mul_one]
  have hdiag_G₀ : Matrix.diagonal (fun i ↦ (Φ_g * G₀) i i) = (D : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Φ_g, G₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hopt_d : (fun i ↦ (Φ_g * Φ_fᴴ) i i) = (fun _ ↦ (1 : ℂ)) := by
    ext i
    fin_cases i <;>
      simp [Φ_g, Φ_f, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
  have hpolar_one : polarDiagUnitary (fun _ : Fin 2 ↦ (1 : ℂ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hr1_one_sq : eigTrajResidual Φ_f Φ_g (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 5 := by
    rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_mul, Φ_g, Φ_f,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hr1_D_sq : eigTrajResidual Φ_f Φ_g (D : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 9 := by
    rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, D, Φ_g, Φ_f,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num
  have hlt_norm :
      eigTrajResidual Φ_f Φ_g (1 : Matrix (Fin 2) (Fin 2) ℂ) <
        eigTrajResidual Φ_f Φ_g (D : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hnonneg1 : 0 ≤ eigTrajResidual Φ_f Φ_g (1 : Matrix (Fin 2) (Fin 2) ℂ) := norm_nonneg _
    have hnonneg2 : 0 ≤ eigTrajResidual Φ_f Φ_g (D : Matrix (Fin 2) (Fin 2) ℂ) := norm_nonneg _
    nlinarith
  refine ⟨Φ_f, Φ_g, P, ?_, ?_, ?_⟩
  · refine ⟨G₀, ?_, ?_, ?_, ?_⟩
    · simp [P, hAG₀]
    · simp [P, hG₀A]
    · simp [P, hAG₀]
    · simp [P, hG₀A]
  · intro G hAGA _ _ _
    have hG : G = G₀ := hG_eq G (by simpa [P] using hAGA)
    refine ⟨D, 1, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩
    rw [hG, hdiag_G₀]
    simp
  · intro G U V σ hAGA _ _ _ hσ hSVD
    have hG : G = G₀ := hG_eq G (by simpa [P] using hAGA)
    have hD_SVD : (D : Matrix (Fin 2) (Fin 2) ℂ) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
          (V : Matrix (Fin 2) (Fin 2) ℂ) := by
      rwa [hG, hdiag_G₀] at hSVD
    have hD_gram :
        (D : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (D : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      unitary_conjTranspose_mul D
    have hgram_eq :
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2)) *
            (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      have hU_mul := unitary_conjTranspose_mul U
      have hdiag_conj :
          (Matrix.diagonal fun i ↦ (σ i : ℂ))ᴴ = Matrix.diagonal fun i ↦ (σ i : ℂ) := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1
        ext i
        simp
      calc (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2)) *
              (V : Matrix (Fin 2) (Fin 2) ℂ)
          = (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
              ((Matrix.diagonal (fun i ↦ (σ i : ℂ)))ᴴ *
                ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ)) *
                Matrix.diagonal (fun i ↦ (σ i : ℂ))) *
              (V : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hU_mul, Matrix.mul_one, hdiag_conj, Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp [Matrix.diagonal_apply, sq]
        _ = ((U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
                (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
              ((U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
                (V : Matrix (Fin 2) (Fin 2) ℂ)) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (D : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (D : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← hD_SVD]
        _ = 1 := hD_gram
    have hdiag_sq : Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2)) = 1 := by
      have hV_mul := unitary_mul_conjTranspose V
      calc Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2))
          = ((V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
              Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2)) *
              ((V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
            rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = (V : Matrix (Fin 2) (Fin 2) ℂ) *
              ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal (fun i ↦ ((σ i : ℂ) ^ 2)) *
                (V : Matrix (Fin 2) (Fin 2) ℂ)) *
              (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgram_eq, Matrix.mul_one, hV_mul]
    have hσ_one : ∀ i, σ i = 1 := by
      intro i
      have hentry := congr_arg Complex.re (congr_fun (congr_fun hdiag_sq i) i)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.one_re] at hentry
      have hsq : σ i ^ 2 = 1 := by
        simpa [← Complex.ofReal_pow] using hentry
      nlinarith [hσ i]
    have hSigma_one : Matrix.diagonal (fun i ↦ (σ i : ℂ)) = 1 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, hσ_one]
      split_ifs <;> simp
    have hUV : ((U * V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = D := by
      calc ((U * V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
          = (U : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (V : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Submonoid.coe_mul, Matrix.mul_one]
        _ = (D : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← hSigma_one, ← hD_SVD]
    have hP1 : (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hopt_coe :
        (polarDiagUnitary (fun i ↦ (Φ_g * ((P : Matrix (Fin 2) (Fin 2) ℂ) * Φ_f)ᴴ) i i) :
            Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simp [hopt_d, hpolar_one, hP1]
    have hUVP_coe :
        (U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) *
          (P : Matrix (Fin 2) (Fin 2) ℂ) = D := by
      simpa [Submonoid.coe_mul, hP1] using hUV
    have h_res_opt :
        eigTrajResidual Φ_f Φ_g
            (polarDiagUnitary (fun i ↦ (Φ_g * ((P : Matrix (Fin 2) (Fin 2) ℂ) * Φ_f)ᴴ) i i) *
              P) =
          eigTrajResidual Φ_f Φ_g (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hopt_coe]
    have h_res_mp :
        eigTrajResidual Φ_f Φ_g ((U * V) * P) =
          eigTrajResidual Φ_f Φ_g (D : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hUVP_coe]
    have h_res_P :
        eigTrajResidual Φ_f Φ_g P =
          eigTrajResidual Φ_f Φ_g (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hP1]
    refine ⟨?_, ?_⟩
    · rw [h_res_opt, h_res_mp]
      exact hlt_norm
    · rw [h_res_P, h_res_mp]
      exact hlt_norm

end PolarPhaseAlignment

section PsiSpaceRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Observable-space transformation recovery**:
given an eigenvector scaling matrix $\Omega$, eigenvector matrices $W_f, W_g$, and an
eigenfunction-space transformation $C$, returns $T_C = (\Omega W_g)^{-1} C W_f$. -/
@[expose] noncomputable def recoverObsTransform
    (Ω W_g C W_f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Ω * W_g)⁻¹ * C * W_f

theorem recoverObsTransform_def (Ω W_g C W_f : Matrix ι ι ℂ) :
    recoverObsTransform Ω W_g C W_f = (Ω * W_g)⁻¹ * C * W_f :=
  rfl

/-- Invertibility of $T_C = (\Omega W_g)^{-1} C W_f$ whenever $\Omega, W_g, C, W_f$ are
invertible. -/
theorem recoverObsTransform_isUnit {Ω W_g C W_f : Matrix ι ι ℂ}
    (hΩ : IsUnit Ω) (hWg : IsUnit W_g) (hC : IsUnit C) (hWf : IsUnit W_f) :
    IsUnit (recoverObsTransform Ω W_g C W_f) := by
  have hΩWg : IsUnit (Ω * W_g) := hΩ.mul hWg
  have hΩWg_inv : IsUnit (Ω * W_g)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff (A := Ω * W_g)).mpr hΩWg
  rw [recoverObsTransform_def]
  exact (hΩWg_inv.mul hC).mul hWf

/-- When $\Omega = \mathrm{diag}(\omega)$ has nonzero diagonal entries and $W_g$ is invertible,
$T_C = W_g^{-1} \Omega^{-1} C W_f$. -/
theorem recoverObsTransform_diagonal_eq {ω : ι → ℂ} (hω : ∀ i, ω i ≠ 0)
    {W_g C W_f : Matrix ι ι ℂ} (hWg : IsUnit W_g) :
    recoverObsTransform (Matrix.diagonal ω) W_g C W_f =
      W_g⁻¹ * Matrix.diagonal (fun i ↦ (ω i)⁻¹) * C * W_f := by
  have hWg_mul : W_g * W_g⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_g ((Matrix.isUnit_iff_isUnit_det _).mp hWg)
  have hΩ_mul : Matrix.diagonal ω * Matrix.diagonal (fun i ↦ (ω i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (hω i)
    · rfl
  have hinv : (Matrix.diagonal ω * W_g)⁻¹ = W_g⁻¹ * Matrix.diagonal (fun i ↦ (ω i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    calc (Matrix.diagonal ω * W_g) * (W_g⁻¹ * Matrix.diagonal (fun i ↦ (ω i)⁻¹))
        = Matrix.diagonal ω * (W_g * W_g⁻¹) * Matrix.diagonal (fun i ↦ (ω i)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWg_mul, Matrix.mul_one, hΩ_mul]
  rw [recoverObsTransform_def, hinv]

/-- **Exact conjugacy recovery in $\Psi$-space (Eq. (41), Proposition 1)**:
when $\Omega = I$, $K_f = W_f^{-1} \Lambda_f W_f$, $K_g = W_g^{-1} \Lambda_g W_g$,
$\Phi_f = W_f \Psi_f$, $\Phi_g = W_g \Psi_g$ with $W_f, W_g$ invertible, any unitary matrix
$C \in U(N_\Psi)$ with zero eigenfunction residuals $r_1(C) = 0$ and $r_2(C) = 0$ induces
$T_C = W_g^{-1} C W_f$ with zero observable-space system and trajectory residuals. -/
theorem recoverObsTransform_conjugate_of_unitary
    {κ : Type*} [Fintype κ]
    {K_f K_g W_f W_g Λ_f Λ_g : Matrix ι ι ℂ} {Ψ_f Ψ_g Φ_f Φ_g : Matrix ι κ ℂ}
    (hKf : K_f = W_f⁻¹ * Λ_f * W_f) (hKg : K_g = W_g⁻¹ * Λ_g * W_g)
    (hΦf : Φ_f = W_f * Ψ_f) (hΦg : Φ_g = W_g * Ψ_g)
    (hWf : IsUnit W_f) (hWg : IsUnit W_g)
    (C : Matrix.unitaryGroup ι ℂ)
    (hr1 : eigTrajResidual Φ_f Φ_g C = 0)
    (hr2 : unitaryEigSystemResidual Λ_f Λ_g C = 0) :
    obsSystemResidual K_f K_g (recoverObsTransform 1 W_g C W_f) = 0 ∧
      obsTrajResidual Ψ_f Ψ_g (recoverObsTransform 1 W_g C W_f) = 0 := by
  set T : Matrix ι ι ℂ := recoverObsTransform 1 W_g C W_f
  have hWg_mul : W_g * W_g⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_g ((Matrix.isUnit_iff_isUnit_det _).mp hWg)
  have hWf_mul : W_f * W_f⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_f ((Matrix.isUnit_iff_isUnit_det _).mp hWf)
  have hconj : W_g * T * W_f⁻¹ = (C : Matrix ι ι ℂ) := by
    calc W_g * ((1 * W_g)⁻¹ * (C : Matrix ι ι ℂ) * W_f) * W_f⁻¹
        = (W_g * W_g⁻¹) * (C : Matrix ι ι ℂ) * (W_f * W_f⁻¹) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (C : Matrix ι ι ℂ) := by rw [hWg_mul, hWf_mul, Matrix.one_mul, Matrix.mul_one]
  have hT_unit : IsUnit T :=
    recoverObsTransform_isUnit isUnit_one hWg (unitary_isUnit C) hWf
  have heigSys : eigSystemResidual Λ_f Λ_g C = 0 := by
    rw [← unitaryEigSystemResidual_eq_eigSystemResidual]
    exact hr2
  constructor
  · rw [obsSystemResidual_eq_zero_iff_eigSystemResidual_eq_zero hKf hKg hWf hWg hT_unit, hconj]
    exact heigSys
  · rw [obsTrajResidual_eq_zero_iff_eigTrajResidual_eq_zero hΦf hΦg hWf hWg, hconj]
    exact hr1

end PsiSpaceRecovery

end Papers.arxiv_2409_18681
