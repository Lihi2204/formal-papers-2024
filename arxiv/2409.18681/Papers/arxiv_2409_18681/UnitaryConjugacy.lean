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
public import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Unitary Conjugacy Solutions in Koopman Eigenfunction Space

This module formalizes Section 4.1 and Section 4.2.1 (Theorem 4.1 and Remark 4)
of Bryan Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
(`arXiv:2409.18681v6`).

## Main declarations

- `frobenius_norm_unitary_mul`, `frobenius_norm_mul_unitary`: invariance of the Frobenius norm on
  rectangular complex matrices under left and right unitary multiplication.
- `permMatrix_mem_unitary`, `diagonal_mem_unitaryGroup_iff`,
  `diagonal_mem_unitaryGroup_of_norm_eq_one`: unitarity of permutation matrices and unit-modulus
  diagonal matrices.
- `unitaryEigSystemResidual_sq_eq`: Frobenius trace expansion
  $\|\Lambda_f - C^* \Lambda_g C\|_F^2 = \|\Lambda_f\|_F^2 + \|\Lambda_g\|_F^2 -
  2 \mathrm{Re}\mathrm{Tr}(C^* \Lambda_g C \Lambda_f^*)$.
- `harmonicTrajectoryMatrix`: discrete-time harmonic eigenfunction trajectory matrix
  $\Phi_{i,t} = \phi_{0,i} \lambda_i^{t+1}$.
- `unitary_opt_soln_eq_zero`, `exists_unitary_eig_residuals_eq_zero`,
  `unitary_opt_soln_eq_zero_of_row_max_eq_one`,
  `exists_unitary_eig_residuals_eq_zero_of_row_max_eq_one`: Theorem 4.1, constructing
  $C = \Theta P \in U(N_\Psi)$ with phase-aligning diagonal unitary $\Theta$ and
  eigenvalue-aligning permutation matrix $P$ so that both
  $r_1(C) = \|\Phi_g - C \Phi_f\|_F = 0$ and $r_2(C) = \|\Lambda_f - C^{-1} \Lambda_g C\|_F = 0$,
  both under initial-amplitude normalization $|\phi_{0,i}| = 1$ (from the proof) and under
  row-maximum normalization $\max_t |\Phi_{i,t}| = 1$ (from the theorem statement).
- `exists_unit_initial_koopmanEigenfunction`: unit-amplitude normalization of nonzero Koopman
  eigenfunctions (Remark 2).
- `conjTranspose_diag_mul_diag_mul`, `unitaryEigSystemResidual_diag_mul`: Remark 4, invariance
  of $C^* \Lambda_g C$ and $r_2(C)$ under left multiplication
  by any diagonal unitary matrix $\Gamma$.

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Section 4.2.1 (lines 367–558):
    - Eq. (21) (lines 381–411): `harmonicTrajectoryMatrix`
    - Eqs. (22) and (25) (lines 413–481)
    - Eqs. (26)–(27) (lines 484–501): `unitaryEigSystemResidual_sq_eq`
    - Theorem 4.1 (lines 374–504): `unitary_opt_soln_eq_zero`,
      `exists_unitary_eig_residuals_eq_zero`, `unitary_opt_soln_eq_zero_of_row_max_eq_one`,
      `exists_unitary_eig_residuals_eq_zero_of_row_max_eq_one`
    - Remark 2 (lines 506–508): `exists_unit_initial_koopmanEigenfunction`
    - Remark 4 (lines 538–553): `conjTranspose_diag_mul_diag_mul`,
      `unitaryEigSystemResidual_diag_mul`

## Formalization Notes

- Theorem 4.1 (line 376) states the normalization as
  $\max(\Phi_{f,i}), \max(\Phi_{g,i}) = 1$, while the proof (line 481) uses $|\phi_{0,i}| = 1$
  so that $D_{\phi,f}$ and $D_{\phi,g}$ are individually unitary. Both versions are formalized
  above; under row-maximum normalization $\max_t |\Phi_{i,t}| = 1$, matched eigenvalues
  $\lambda_{g,i} = \lambda_{f,\sigma(i)}$ still force $|\phi_{0,g,i}| = |\phi_{0,f,\sigma(i)}| > 0$,
  so $\Theta = D_{\phi,g} D_{\phi,f}^{-1}$ remains unitary even when $|\phi_{0,i}| \ne 1$.
- Eq. (26) (`metrics_paper_arxiv.tex:486-488`) omits the square on the left-hand side
  $\|\Lambda_f - C^* \Lambda_g C\|_F$ and writes $2 \mathrm{Tr}(\cdots)$ without taking the real
  part; `unitaryEigSystemResidual_sq_eq` formalizes the exact squared identity with
  $2\,\mathrm{Re}\,\mathrm{Tr}(C^* \Lambda_g C \Lambda_f^*)$.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_18681

section UnitaryFrobeniusInvariance

/-- Left multiplication by a unitary matrix preserves the Frobenius norm of a rectangular complex
matrix. -/
theorem frobenius_norm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    ‖(U : Matrix m m ℂ) * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have hinner : ⟪(U : Matrix m m ℂ) * A, (U : Matrix m m ℂ) * A⟫_ℂ = ⟪A, A⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    congr 1
    calc ((U : Matrix m m ℂ) * A)ᴴ * ((U : Matrix m m ℂ) * A)
        = Aᴴ * ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) * A := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  simp only [inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast hinner

/-- Right multiplication by a unitary matrix preserves the Frobenius norm of a rectangular complex
matrix. -/
theorem frobenius_norm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    ‖A * (V : Matrix n n ℂ)‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hV : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hinner : ⟪A * (V : Matrix n n ℂ), A * (V : Matrix n n ℂ)⟫_ℂ = ⟪A, A⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    calc ((A * (V : Matrix n n ℂ))ᴴ * (A * (V : Matrix n n ℂ))).trace
        = ((V : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (V : Matrix n n ℂ)).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Aᴴ * A * ((V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ)).trace := by
          rw [← Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hV, Matrix.mul_one]
  simp only [inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast hinner

/-- Every permutation matrix over $\mathbb{C}$ lies in the unitary group $U(\iota)$. -/
theorem permMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ :=
  Matrix.permMatrix_mem_unitary σ

/-- A complex diagonal matrix $\mathrm{diag}(d)$ is unitary if and only if
$\overline{d_i} d_i = 1$ for every $i \in \iota$. -/
theorem diagonal_mem_unitaryGroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ ↔ ∀ i, star (d i) * d i = 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  constructor
  · intro h i
    have hi := congrFun (congrFun h i) i
    simpa only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq] using hi
  · intro h
    ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact h i
    · rfl

/-- A complex diagonal matrix $\mathrm{diag}(d)$ with unit-modulus entries $|d_i| = 1$ lies in
the unitary group $U(\iota)$. -/
theorem diagonal_mem_unitaryGroup_of_norm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [diagonal_mem_unitaryGroup_iff]
  intro i
  have hnsq : Complex.normSq (d i) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hd i, one_pow]
  have hmul : d i * star (d i) = 1 := by
    simp only [RCLike.star_def, Complex.mul_conj, hnsq, Complex.ofReal_one]
  rwa [mul_comm] at hmul

end UnitaryFrobeniusInvariance

section TraceExpansion

/-- Frobenius trace expansion for the unitary eigenfunction-space system residual:
$$\|\Lambda_f - C^* \Lambda_g C\|_F^2 = \|\Lambda_f\|_F^2 + \|\Lambda_g\|_F^2 -
2 \mathrm{Re}\mathrm{Tr}(C^* \Lambda_g C \Lambda_f^*).$$ -/
theorem unitaryEigSystemResidual_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ_f Λ_g : Matrix ι ι ℂ) (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual Λ_f Λ_g C ^ 2 =
      ‖Λ_f‖ ^ 2 + ‖Λ_g‖ ^ 2 -
        2 * Complex.re ((C : Matrix ι ι ℂ)ᴴ * Λ_g * C * Λ_fᴴ).trace := by
  rw [unitaryEigSystemResidual_def]
  set M : Matrix ι ι ℂ := (C : Matrix ι ι ℂ)ᴴ * Λ_g * C
  have hMnorm : ‖M‖ ^ 2 = ‖Λ_g‖ ^ 2 :=
    Matrix.frobenius_norm_sq_conj_unitary (C : Matrix ι ι ℂ) Λ_g C.2
  have hinner : ⟪Λ_f, M⟫_ℂ = (M * Λ_fᴴ).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]
  rw [norm_sub_sq (𝕜 := ℂ) Λ_f M, hMnorm, hinner]
  change ‖Λ_f‖ ^ 2 - 2 * Complex.re (M * Λ_fᴴ).trace + ‖Λ_g‖ ^ 2 = _
  ring

end TraceExpansion

section HarmonicTrajectoryAndTheorem1

/-- Discrete-time harmonic eigenfunction trajectory matrix
$\Phi \in \mathbb{C}^{\iota \times \mathrm{Fin}\,T}$ with $(i, t)$-entry
$\phi_{0,i} \lambda_i^{t+1}$. -/
@[expose] def harmonicTrajectoryMatrix {ι : Type*} {T : ℕ} (φ₀ lam : ι → ℂ) :
    Matrix ι (Fin T) ℂ :=
  fun i t ↦ φ₀ i * lam i ^ (t.val + 1)

theorem harmonicTrajectoryMatrix_def {ι : Type*} {T : ℕ} (φ₀ lam : ι → ℂ) :
    harmonicTrajectoryMatrix (T := T) φ₀ lam = fun i t ↦ φ₀ i * lam i ^ (t.val + 1) :=
  rfl

@[simp]
theorem harmonicTrajectoryMatrix_apply {ι : Type*} {T : ℕ} (φ₀ lam : ι → ℂ) (i : ι) (t : Fin T) :
    harmonicTrajectoryMatrix φ₀ lam i t = φ₀ i * lam i ^ (t.val + 1) :=
  rfl

private theorem permMatrix_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (σ.permMatrix ℂ * A) i j = A (σ i) j := by
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]

private theorem permMatrix_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (lam_f lam_g : ι → ℂ) (hlam : ∀ i, lam_g i = lam_f (σ i)) :
    (σ.permMatrix ℂ)ᴴ * Matrix.diagonal lam_g * σ.permMatrix ℂ = Matrix.diagonal lam_f := by
  rw [Matrix.conjTranspose_permMatrix, Matrix.mul_assoc]
  ext i j
  rw [permMatrix_mul_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix, Equiv.toPEquiv]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [hlam (σ.symm i)]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Theorem 4.1 (initial-amplitude normalization, explicit witness)**: for discrete-spectrum
systems with matched eigenvalues $\lambda_{g,i} = \lambda_{f,\sigma(i)}$ and unit-modulus initial
eigenfunction amplitudes $|\phi_{0,f,i}| = |\phi_{0,g,i}| = 1$, the unitary matrix
$C = \Theta P \in U(\iota)$ with $P = \sigma.\mathrm{permMatrix}\ \mathbb{C}$ and
$\Theta = \mathrm{diag}(\phi_{0,g,i} \overline{\phi_{0,f,\sigma(i)}})$ simultaneously annihilates
both the trajectory residual $r_1(C) = \|\Phi_g - C \Phi_f\|_F$ and the system residual
$r_2(C) = \|\Lambda_f - C^* \Lambda_g C\|_F = \|\Lambda_f - C^{-1} \Lambda_g C\|_F$. -/
theorem unitary_opt_soln_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (φ₀_f φ₀_g lam_f lam_g : ι → ℂ) (σ : Equiv.Perm ι)
    (hlam : ∀ i, lam_g i = lam_f (σ i))
    (hφf : ∀ i, ‖φ₀_f i‖ = 1) (hφg : ∀ i, ‖φ₀_g i‖ = 1) :
    let P : Matrix.unitaryGroup ι ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩
    let Θ : Matrix.unitaryGroup ι ℂ :=
      ⟨Matrix.diagonal (fun i ↦ φ₀_g i * star (φ₀_f (σ i))),
        diagonal_mem_unitaryGroup_of_norm_eq_one (fun i ↦ by
          rw [norm_mul, norm_star, hφg i, hφf (σ i), mul_one])⟩
    let C : Matrix.unitaryGroup ι ℂ := Θ * P
    eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
        (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 ∧
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 ∧
      eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
  intro P Θ C
  have hCmat : (C : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i ↦ φ₀_g i * star (φ₀_f (σ i))) * σ.permMatrix ℂ :=
    rfl
  have htraj :
      (C : Matrix ι ι ℂ) * harmonicTrajectoryMatrix (T := T) φ₀_f lam_f =
        harmonicTrajectoryMatrix (T := T) φ₀_g lam_g := by
    ext i t
    rw [hCmat, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, permMatrix_mul_apply, harmonicTrajectoryMatrix_apply]
    have hstar : star (φ₀_f (σ i)) * φ₀_f (σ i) = 1 :=
      (diagonal_mem_unitaryGroup_iff φ₀_f).mp
        (diagonal_mem_unitaryGroup_of_norm_eq_one hφf) (σ i)
    calc φ₀_g i * star (φ₀_f (σ i)) * (φ₀_f (σ i) * lam_f (σ i) ^ (t.val + 1))
        = φ₀_g i * (star (φ₀_f (σ i)) * φ₀_f (σ i)) * lam_g i ^ (t.val + 1) := by
          rw [hlam i]
          ring
      _ = φ₀_g i * lam_g i ^ (t.val + 1) := by rw [hstar, mul_one]
  have hΘdiag :
      (Θ : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (Θ : Matrix ι ι ℂ) =
        Matrix.diagonal lam_g := by
    ext i j
    simp only [Θ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hunit :
          star (φ₀_g i * star (φ₀_f (σ i))) * (φ₀_g i * star (φ₀_f (σ i))) = 1 :=
        (diagonal_mem_unitaryGroup_iff _).mp Θ.2 i
      calc star (φ₀_g i * star (φ₀_f (σ i))) * lam_g i * (φ₀_g i * star (φ₀_f (σ i)))
          = (star (φ₀_g i * star (φ₀_f (σ i))) * (φ₀_g i * star (φ₀_f (σ i)))) * lam_g i := by
            ring
        _ = lam_g i := by rw [hunit, one_mul]
    · rfl
  have hsys :
      (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ) =
        Matrix.diagonal lam_f := by
    calc (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ)
        = (P : Matrix ι ι ℂ)ᴴ *
            ((Θ : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (Θ : Matrix ι ι ℂ)) *
            (P : Matrix ι ι ℂ) := by
          simp only [C, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (σ.permMatrix ℂ)ᴴ * Matrix.diagonal lam_g * σ.permMatrix ℂ := by
          rw [hΘdiag]
      _ = Matrix.diagonal lam_f := permMatrix_conj_diagonal σ lam_f lam_g hlam
  have hr1 :
      eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
        (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 := by
    rw [eigTrajResidual_def, htraj, sub_self, norm_zero]
  have hr2u :
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
    rw [unitaryEigSystemResidual_def, hsys, sub_self, norm_zero]
  have hr2 :
      eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
    rwa [← unitaryEigSystemResidual_eq_eigSystemResidual]
  exact ⟨hr1, hr2u, hr2⟩

/-- **Theorem 4.1 (initial-amplitude normalization)**: if two discrete-spectrum systems have matched
eigenvalues $\lambda_{g,i} = \lambda_{f,\sigma(i)}$ and Koopman eigenfunctions normalized so
that $|\phi_{0,f,i}| = |\phi_{0,g,i}| = 1$, there exists a unitary matrix $C \in U(\iota)$
such that $\|\Phi_g - C \Phi_f\|_F = 0$, $\|\Lambda_f - C^* \Lambda_g C\|_F = 0$, and
$\|\Lambda_f - C^{-1} \Lambda_g C\|_F = 0$. -/
theorem exists_unitary_eig_residuals_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (φ₀_f φ₀_g lam_f lam_g : ι → ℂ) (σ : Equiv.Perm ι)
    (hlam : ∀ i, lam_g i = lam_f (σ i))
    (hφf : ∀ i, ‖φ₀_f i‖ = 1) (hφg : ∀ i, ‖φ₀_g i‖ = 1) :
    ∃ C : Matrix.unitaryGroup ι ℂ,
      eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
          (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 ∧
        unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 ∧
        eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
  let P : Matrix.unitaryGroup ι ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩
  let Θ : Matrix.unitaryGroup ι ℂ :=
    ⟨Matrix.diagonal (fun i ↦ φ₀_g i * star (φ₀_f (σ i))),
      diagonal_mem_unitaryGroup_of_norm_eq_one (fun i ↦ by
        rw [norm_mul, norm_star, hφg i, hφf (σ i), mul_one])⟩
  refine ⟨Θ * P, ?_⟩
  exact unitary_opt_soln_eq_zero φ₀_f φ₀_g lam_f lam_g σ hlam hφf hφg

private lemma finset_sup'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    s.sup' hs (fun a ↦ c * g a) = c * s.sup' hs g := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun a ha ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' g ha) hc
  · obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hsup]
    exact Finset.le_sup' (fun a ↦ c * g a) ha₀

private lemma harmonicTrajectoryMatrix_row_max_eq {ι : Type*} {T : ℕ} (hT : 0 < T)
    (φ₀ lam : ι → ℂ) (i : ι) :
    Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀ lam i t‖) =
      ‖φ₀ i‖ *
        Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t : Fin T ↦ ‖lam i ^ (t.val + 1)‖) := by
  have hfun : (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀ lam i t‖) =
      (fun t : Fin T ↦ ‖φ₀ i‖ * ‖lam i ^ (t.val + 1)‖) := by
    ext t
    simp [harmonicTrajectoryMatrix_apply]
  rw [hfun]
  exact finset_sup'_const_mul Finset.univ ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (norm_nonneg _) _

/-- **Theorem 4.1 (row-maximum normalization, explicit witness)**:
for discrete-spectrum systems with $T > 0$, matched eigenvalues
$\lambda_{g,i} = \lambda_{f,\sigma(i)}$,
and Koopman eigenfunction trajectory rows scaled so that
$\max_t |\Phi_{f,i,t}| = \max_t |\Phi_{g,i,t}| = 1$ (line 376 of `metrics_paper_arxiv.tex`),
matched eigenvalues and equal row maxima imply $|\phi_{0,g,i}| = |\phi_{0,f,\sigma(i)}| > 0$, so
the diagonal phase matrix $\Theta = \mathrm{diag}(\phi_{0,g,i} / \phi_{0,f,\sigma(i)})$ is still
unitary (even when $|\phi_{0,i}| \ne 1$) and $C = \Theta P \in U(\iota)$ simultaneously annihilates
$r_1(C)$ and $r_2(C)$. -/
theorem unitary_opt_soln_eq_zero_of_row_max_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : 0 < T)
    (φ₀_f φ₀_g lam_f lam_g : ι → ℂ) (σ : Equiv.Perm ι)
    (hlam : ∀ i, lam_g i = lam_f (σ i))
    (hmax_f : ∀ i,
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀_f lam_f i t‖) = 1)
    (hmax_g : ∀ i,
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀_g lam_g i t‖) = 1) :
    ∃ Θ : Matrix.unitaryGroup ι ℂ,
      (Θ : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ φ₀_g i / φ₀_f (σ i)) ∧
        let P : Matrix.unitaryGroup ι ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩
        let C : Matrix.unitaryGroup ι ℂ := Θ * P
        eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
            (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 ∧
          unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 ∧
          eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
  have hφ_norm : ∀ i, ‖φ₀_g i / φ₀_f (σ i)‖ = 1 ∧ φ₀_f (σ i) ≠ 0 := by
    intro i
    have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    set M : ℝ := Finset.univ.sup' hne (fun t : Fin T ↦ ‖lam_g i ^ (t.val + 1)‖)
    have hMg : ‖φ₀_g i‖ * M = 1 := by
      simpa only [harmonicTrajectoryMatrix_row_max_eq hT] using hmax_g i
    have hMf : ‖φ₀_f (σ i)‖ * M = 1 := by
      have h1 := hmax_f (σ i)
      rw [harmonicTrajectoryMatrix_row_max_eq hT] at h1
      have hlam_eq : (fun t : Fin T ↦ ‖lam_f (σ i) ^ (t.val + 1)‖) =
          (fun t : Fin T ↦ ‖lam_g i ^ (t.val + 1)‖) := by
        ext t
        rw [hlam i]
      rwa [hlam_eq] at h1
    have hMne : M ≠ 0 := fun hM0 ↦ by simp [hM0] at hMg
    have hnorm_eq : ‖φ₀_g i‖ = ‖φ₀_f (σ i)‖ := by
      calc ‖φ₀_g i‖ = ‖φ₀_g i‖ * M * M⁻¹ := by rw [mul_inv_cancel_right₀ hMne]
        _ = 1 * M⁻¹ := by rw [hMg]
        _ = (‖φ₀_f (σ i)‖ * M) * M⁻¹ := by rw [hMf]
        _ = ‖φ₀_f (σ i)‖ := by rw [mul_inv_cancel_right₀ hMne]
    have hf_ne : φ₀_f (σ i) ≠ 0 := fun h0 ↦ by simp [h0] at hMf
    exact ⟨by rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hf_ne)], hf_ne⟩
  let P : Matrix.unitaryGroup ι ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩
  let Θ : Matrix.unitaryGroup ι ℂ :=
    ⟨Matrix.diagonal (fun i ↦ φ₀_g i / φ₀_f (σ i)),
      diagonal_mem_unitaryGroup_of_norm_eq_one (fun i ↦ (hφ_norm i).1)⟩
  let C : Matrix.unitaryGroup ι ℂ := Θ * P
  refine ⟨Θ, rfl, ?_⟩
  have hCmat : (C : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i ↦ φ₀_g i / φ₀_f (σ i)) * σ.permMatrix ℂ :=
    rfl
  have htraj :
      (C : Matrix ι ι ℂ) * harmonicTrajectoryMatrix (T := T) φ₀_f lam_f =
        harmonicTrajectoryMatrix (T := T) φ₀_g lam_g := by
    ext i t
    rw [hCmat, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, permMatrix_mul_apply, harmonicTrajectoryMatrix_apply]
    calc (φ₀_g i / φ₀_f (σ i)) * (φ₀_f (σ i) * lam_f (σ i) ^ (t.val + 1))
        = (φ₀_g i / φ₀_f (σ i) * φ₀_f (σ i)) * lam_g i ^ (t.val + 1) := by
          rw [hlam i]
          ring
      _ = φ₀_g i * lam_g i ^ (t.val + 1) := by
          rw [div_mul_cancel₀ _ (hφ_norm i).2]
  have hΘdiag :
      (Θ : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (Θ : Matrix ι ι ℂ) =
        Matrix.diagonal lam_g := by
    ext i j
    simp only [Θ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hunit :
          star (φ₀_g i / φ₀_f (σ i)) * (φ₀_g i / φ₀_f (σ i)) = 1 :=
        (diagonal_mem_unitaryGroup_iff _).mp Θ.2 i
      calc star (φ₀_g i / φ₀_f (σ i)) * lam_g i * (φ₀_g i / φ₀_f (σ i))
          = (star (φ₀_g i / φ₀_f (σ i)) * (φ₀_g i / φ₀_f (σ i))) * lam_g i := by ring
        _ = lam_g i := by rw [hunit, one_mul]
    · rfl
  have hsys :
      (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ) =
        Matrix.diagonal lam_f := by
    calc (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (C : Matrix ι ι ℂ)
        = (P : Matrix ι ι ℂ)ᴴ *
            ((Θ : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * (Θ : Matrix ι ι ℂ)) *
            (P : Matrix ι ι ℂ) := by
          simp only [C, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (σ.permMatrix ℂ)ᴴ * Matrix.diagonal lam_g * σ.permMatrix ℂ := by
          rw [hΘdiag]
      _ = Matrix.diagonal lam_f := permMatrix_conj_diagonal σ lam_f lam_g hlam
  have hr1 :
      eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
        (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 := by
    rw [eigTrajResidual_def, htraj, sub_self, norm_zero]
  have hr2u :
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
    rw [unitaryEigSystemResidual_def, hsys, sub_self, norm_zero]
  have hr2 :
      eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
    rwa [← unitaryEigSystemResidual_eq_eigSystemResidual]
  exact ⟨hr1, hr2u, hr2⟩

/-- **Theorem 4.1 (row-maximum normalization)**:
if two discrete-spectrum systems with $T > 0$ have matched eigenvalues
$\lambda_{g,i} = \lambda_{f,\sigma(i)}$ and Koopman eigenfunctions normalized so that
$\max_t |\Phi_{f,i,t}| = \max_t |\Phi_{g,i,t}| = 1$, there exists a unitary matrix $C \in U(\iota)$
such that $\|\Phi_g - C \Phi_f\|_F = 0$, $\|\Lambda_f - C^* \Lambda_g C\|_F = 0$, and
$\|\Lambda_f - C^{-1} \Lambda_g C\|_F = 0$. -/
theorem exists_unitary_eig_residuals_eq_zero_of_row_max_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : 0 < T)
    (φ₀_f φ₀_g lam_f lam_g : ι → ℂ) (σ : Equiv.Perm ι)
    (hlam : ∀ i, lam_g i = lam_f (σ i))
    (hmax_f : ∀ i,
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀_f lam_f i t‖) = 1)
    (hmax_g : ∀ i,
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
        (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀_g lam_g i t‖) = 1) :
    ∃ C : Matrix.unitaryGroup ι ℂ,
      eigTrajResidual (harmonicTrajectoryMatrix (T := T) φ₀_f lam_f)
          (harmonicTrajectoryMatrix (T := T) φ₀_g lam_g) C = 0 ∧
        unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 ∧
        eigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C = 0 := by
  obtain ⟨Θ, _, h⟩ :=
    unitary_opt_soln_eq_zero_of_row_max_eq_one hT φ₀_f φ₀_g lam_f lam_g σ hlam hmax_f hmax_g
  exact ⟨_, h⟩

/-- **Remark 2**: Any Koopman eigenfunction $\varphi$ that is nonzero at $x_0$ can be rescaled by
a nonzero complex scalar $c$ to yield an eigenfunction $c \varphi$ for the same eigenvalue with
unit amplitude $|(c \varphi)(x_0)| = 1$. -/
theorem exists_unit_initial_koopmanEigenfunction {X : Type*} {f : X → X} {lam : ℂ} {φ : X → ℂ}
    (hφ : IsKoopmanEigenfunction f lam φ) {x₀ : X} (hx₀ : φ x₀ ≠ 0) :
    ∃ c : ℂ, IsKoopmanEigenfunction f lam (fun x ↦ c * φ x) ∧ ‖c * φ x₀‖ = 1 := by
  refine ⟨(φ x₀)⁻¹, hφ.smul (φ x₀)⁻¹, ?_⟩
  rw [inv_mul_cancel₀ hx₀, norm_one]

end HarmonicTrajectoryAndTheorem1

section MezićMetricRemark

/-- **Remark 4 (conjugation identity)**: left multiplication of any
unitary matrix $C \in U(\iota)$ by a diagonal unitary matrix $\Gamma = \mathrm{diag}(\gamma)$
leaves $C^* \Lambda_g C$ invariant for diagonal $\Lambda_g = \mathrm{diag}(\lambda_g)$:
$$(\Gamma C)^* \Lambda_g (\Gamma C) = C^* \Lambda_g C.$$ -/
theorem conjTranspose_diag_mul_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam_g γ : ι → ℂ) (hγ : Matrix.diagonal γ ∈ Matrix.unitaryGroup ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    ((⟨Matrix.diagonal γ, hγ⟩ * C : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ *
        Matrix.diagonal lam_g * (⟨Matrix.diagonal γ, hγ⟩ * C : Matrix.unitaryGroup ι ℂ) =
      (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * C := by
  have hγ_unit : ∀ i, star (γ i) * γ i = 1 := (diagonal_mem_unitaryGroup_iff γ).mp hγ
  have hdiag :
      (Matrix.diagonal γ)ᴴ * Matrix.diagonal lam_g * Matrix.diagonal γ =
        Matrix.diagonal lam_g := by
    ext i j
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      calc star (γ i) * lam_g i * γ i = (star (γ i) * γ i) * lam_g i := by ring
        _ = lam_g i := by rw [hγ_unit i, one_mul]
    · rfl
  calc ((⟨Matrix.diagonal γ, hγ⟩ * C : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ *
          Matrix.diagonal lam_g * (⟨Matrix.diagonal γ, hγ⟩ * C : Matrix.unitaryGroup ι ℂ)
      = (C : Matrix ι ι ℂ)ᴴ *
          ((Matrix.diagonal γ)ᴴ * Matrix.diagonal lam_g * Matrix.diagonal γ) *
          (C : Matrix ι ι ℂ) := by
        simp only [Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (C : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lam_g * C := by rw [hdiag]

/-- **Remark 4**: for diagonal eigenvalue matrices $\Lambda_f, \Lambda_g$,
the unitary system residual $r_2(C) = \|\Lambda_f - C^* \Lambda_g C\|_F$ is invariant under left
multiplication of $C$ by any diagonal unitary matrix $\Gamma = \mathrm{diag}(\gamma)$, leaving the
diagonal phases $\Gamma$ free to minimize $r_1(\Gamma C)$. -/
theorem unitaryEigSystemResidual_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam_f lam_g γ : ι → ℂ) (hγ : Matrix.diagonal γ ∈ Matrix.unitaryGroup ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g)
        (⟨Matrix.diagonal γ, hγ⟩ * C) =
      unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C := by
  rw [unitaryEigSystemResidual_def, unitaryEigSystemResidual_def,
    conjTranspose_diag_mul_diag_mul lam_g γ hγ C]

end MezićMetricRemark

end Papers.arxiv_2409_18681
