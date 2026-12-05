module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2402_16080.ProblemAndMethods
public import Papers.arxiv_2402_16080.UniformMesh1D

/-!
# Analytical 1D Eigenpairs and Spectral Completeness for GSFEM, SoftFEMBQ, and GSFEMBQ

Formalization of Lemmas 4.1, 4.6, and 4.9, parameter specializations (Remark 4.2), denominator
and eigenvalue positivity (including the one-parameter Remark 4.12 family `α ≤ 3 / 2`), and
spectral completeness via `Matrix.dstOneMatrix` for `arXiv:2402.16080v1`.

## Main declarations

* `Papers.arxiv_2402_16080.discreteAngle1D`,
  `Papers.arxiv_2402_16080.scaledSineMode1D`: discrete wave numbers `t_j = (j + 1) π / N ∈ (0, π)`
  and scaled discrete sine eigenvectors `U_{j,k} = c sin((k + 1) t_j)`.
* `Papers.arxiv_2402_16080.gsfemEigval1D`,
  `Papers.arxiv_2402_16080.softfembqEigval1D`,
  `Papers.arxiv_2402_16080.gsfembqEigval1D`: analytical eigenvalues (Lemmas 4.1, 4.6, and 4.9)
  and exact parameter specializations.
* `Papers.arxiv_2402_16080.gsfem_isGenEigenpair_1d`,
  `Papers.arxiv_2402_16080.softfembq_isGenEigenpair_1d`,
  `Papers.arxiv_2402_16080.gsfembq_isGenEigenpair_1d`: proofs that `(λ_{*,j}^h, U_{*,j})` solves
  each generalized matrix eigenvalue problem.
* `Papers.arxiv_2402_16080.gsfembq_eigenvalue_mem_range`,
  `Papers.arxiv_2402_16080.gsfem_eigenvalue_mem_range`,
  `Papers.arxiv_2402_16080.softfembq_eigenvalue_mem_range`: full spectral completeness via
  simultaneous diagonalization by `Matrix.dstOneMatrix`.
* `Papers.arxiv_2402_16080.gsfembq_denom_pos`,
  `Papers.arxiv_2402_16080.gsfembqEigval1D_pos`,
  `Papers.arxiv_2402_16080.gsfembq_denom_pos_remark411`,
  `Papers.arxiv_2402_16080.gsfembqEigval1D_pos_remark411`: denominator and eigenvalue positivity
  both for standard `η_M ≥ 0` regimes and for the entire Remark 4.12 family `α ≤ 3 / 2`.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * Lemma 4.1 (Equation (4.4)), Remark 4.2: `gsfemEigval1D`, `scaledSineMode1D`,
    `gsfem_isGenEigenpair_1d`, `gsfem_eigenvalue_mem_range`.
  * Lemma 4.6 (Equation (4.9)): `softfembqEigval1D`, `softfembq_isGenEigenpair_1d`,
    `softfembq_eigenvalue_mem_range`.
  * Lemma 4.9 (Equation (4.14)): `gsfembqEigval1D`, `gsfembq_isGenEigenpair_1d`,
    `gsfembq_eigenvalue_mem_range`, `gsfembqEigval1D_one`, `gsfembqEigval1D_zero`,
    `gsfembqEigval1D_pos`, `gsfembqEigval1D_pos_remark411`.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2402_16080

/-! ### 1. Discrete Wave Numbers, Eigenmodes, and Analytical Eigenvalues -/

section Definitions

/-- Discrete angle `t_j := (j + 1) π h = (j + 1) π / N` for `j : Fin (N - 1)`
(Section 4). -/
noncomputable def discreteAngle1D (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  ((j.1 : ℝ) + 1) * Real.pi / (N : ℝ)

/-- Definitional unfolding of `discreteAngle1D`. -/
theorem discreteAngle1D_def (N : ℕ) (j : Fin (N - 1)) :
    discreteAngle1D N j = ((j.1 : ℝ) + 1) * Real.pi / (N : ℝ) := by
  rfl

/-- Every discrete angle `t_j = (j + 1) π / N` (`j : Fin (N - 1)`) lies strictly inside `(0, π)`
for `2 ≤ N`. -/
theorem discreteAngle1D_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    discreteAngle1D N j ∈ Ioo 0 Real.pi := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  have hj_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
  have hj_lt : (j.1 : ℝ) + 1 < (N : ℝ) := by
    have hj : j.1 + 1 < N := by omega
    exact_mod_cast hj
  refine ⟨div_pos (mul_pos hj_pos hpi) hN_pos, ?_⟩
  rw [discreteAngle1D_def, div_lt_iff₀ hN_pos]
  nlinarith

/-- Scaled discrete sine eigenvector `U_{j,k} = c * sin((k + 1) t_j)` for `k : Fin (N - 1)`
(Equation (4.4)). -/
noncomputable def scaledSineMode1D (N : ℕ) (c : ℝ) (j : Fin (N - 1)) : Fin (N - 1) → ℝ :=
  fun k ↦ c * Matrix.discreteSineMode (N - 1) j k

/-- Definitional unfolding of `scaledSineMode1D`. -/
theorem scaledSineMode1D_def (N : ℕ) (c : ℝ) (j : Fin (N - 1)) :
    scaledSineMode1D N c j = fun k ↦ c * Matrix.discreteSineMode (N - 1) j k := by
  rfl

/-- Explicit trigonometric entry formula for `scaledSineMode1D N c j k` when `2 ≤ N`. -/
theorem scaledSineMode1D_apply {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (j k : Fin (N - 1)) :
    scaledSineMode1D N c j k = c * Real.sin (((k.1 : ℝ) + 1) * discreteAngle1D N j) := by
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  rw [scaledSineMode1D_def]
  dsimp only
  rw [Matrix.discreteSineMode_apply, discreteAngle1D_def, hcast]
  congr 2
  push_cast
  ring

/-- `scaledSineMode1D N c j ≠ 0` whenever `c ≠ 0`. -/
theorem scaledSineMode1D_ne_zero (N : ℕ) {c : ℝ} (hc : c ≠ 0) (j : Fin (N - 1)) :
    scaledSineMode1D N c j ≠ 0 := by
  intro hzero
  have h0 := Matrix.discreteSineMode_ne_zero (N - 1) j
  apply h0
  ext k
  have hk := congrFun hzero k
  rw [scaledSineMode1D_def, Pi.zero_apply] at hk
  exact (mul_eq_zero.mp hk).resolve_left hc

/-- Closed-form analytical GSFEM eigenvalue `λ_{gs,j}^h`
(Lemma 4.1, Equation (4.4)). -/
noncomputable def gsfemEigval1D (N : ℕ) (η_K η_M : ℝ) (j : Fin (N - 1)) : ℝ :=
  let t := discreteAngle1D N j
  let h := uniformMeshSize N
  (12 / h ^ 2) *
    (((1 - 2 * η_K + 2 * η_K * Real.cos t) * Real.sin (t / 2) ^ 2) /
      (2 + 18 * η_M + (1 - 24 * η_M) * Real.cos t + 6 * η_M * Real.cos (2 * t)))

/-- Definitional unfolding of `gsfemEigval1D`. -/
theorem gsfemEigval1D_def (N : ℕ) (η_K η_M : ℝ) (j : Fin (N - 1)) :
    gsfemEigval1D N η_K η_M j =
      (12 / uniformMeshSize N ^ 2) *
        (((1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
            Real.sin (discreteAngle1D N j / 2) ^ 2) /
          (2 + 18 * η_M + (1 - 24 * η_M) * Real.cos (discreteAngle1D N j) +
            6 * η_M * Real.cos (2 * discreteAngle1D N j))) := by
  rfl

/-- Closed-form analytical SoftFEMBQ eigenvalue `λ_{sq,j}^h` (Lemma 4.6). -/
noncomputable def softfembqEigval1D (N : ℕ) (η_K α : ℝ) (j : Fin (N - 1)) : ℝ :=
  let t := discreteAngle1D N j
  let h := uniformMeshSize N
  (12 / h ^ 2) *
    (((1 - 2 * η_K + 2 * η_K * Real.cos t) * Real.sin (t / 2) ^ 2) /
      (3 - α + α * Real.cos t))

/-- Definitional unfolding of `softfembqEigval1D`. -/
theorem softfembqEigval1D_def (N : ℕ) (η_K α : ℝ) (j : Fin (N - 1)) :
    softfembqEigval1D N η_K α j =
      (12 / uniformMeshSize N ^ 2) *
        (((1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
            Real.sin (discreteAngle1D N j / 2) ^ 2) /
          (3 - α + α * Real.cos (discreteAngle1D N j))) := by
  rfl

/-- Closed-form analytical GSFEMBQ eigenvalue `λ_{gsq,j}^h` (Lemma 4.9). -/
noncomputable def gsfembqEigval1D (N : ℕ) (η_K η_M α : ℝ) (j : Fin (N - 1)) : ℝ :=
  let t := discreteAngle1D N j
  let h := uniformMeshSize N
  (12 / h ^ 2) *
    (((1 - 2 * η_K + 2 * η_K * Real.cos t) * Real.sin (t / 2) ^ 2) /
      (3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos t + 6 * η_M * Real.cos (2 * t)))

/-- Definitional unfolding of `gsfembqEigval1D`. -/
theorem gsfembqEigval1D_def (N : ℕ) (η_K η_M α : ℝ) (j : Fin (N - 1)) :
    gsfembqEigval1D N η_K η_M α j =
      (12 / uniformMeshSize N ^ 2) *
        (((1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
            Real.sin (discreteAngle1D N j / 2) ^ 2) /
          (3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos (discreteAngle1D N j) +
            6 * η_M * Real.cos (2 * discreteAngle1D N j))) := by
  rfl

/-- At `α = 1`, `gsfembqEigval1D` reduces to `gsfemEigval1D`. -/
@[simp]
theorem gsfembqEigval1D_one (N : ℕ) (η_K η_M : ℝ) (j : Fin (N - 1)) :
    gsfembqEigval1D N η_K η_M 1 j = gsfemEigval1D N η_K η_M j := by
  simp only [gsfembqEigval1D_def, gsfemEigval1D_def]
  ring_nf

/-- At `η_M = 0`, `gsfembqEigval1D` reduces to `softfembqEigval1D`. -/
@[simp]
theorem gsfembqEigval1D_zero (N : ℕ) (η_K α : ℝ) (j : Fin (N - 1)) :
    gsfembqEigval1D N η_K 0 α j = softfembqEigval1D N η_K α j := by
  simp only [gsfembqEigval1D_def, softfembqEigval1D_def]
  ring_nf

/-- At `α = 1`, `softfembqEigval1D` reduces to SoftFEM `gsfemEigval1D N η_K 0 j`. -/
@[simp]
theorem softfembqEigval1D_one (N : ℕ) (η_K : ℝ) (j : Fin (N - 1)) :
    softfembqEigval1D N η_K 1 j = gsfemEigval1D N η_K 0 j := by
  rw [← gsfembqEigval1D_zero, gsfembqEigval1D_one]

/-- At `η_K = η_M = 0`, `gsfemEigval1D` reduces to standard Galerkin `P₁` FEM (Remark 4.2). -/
theorem gsfemEigval1D_zero_zero (N : ℕ) (j : Fin (N - 1)) :
    gsfemEigval1D N 0 0 j =
      (12 / uniformMeshSize N ^ 2) *
        (Real.sin (discreteAngle1D N j / 2) ^ 2 / (2 + Real.cos (discreteAngle1D N j))) := by
  simp [gsfemEigval1D_def]

end Definitions

/-! ### 2. Analytical Eigenpair Proofs (Lemmas 4.1, 4.6, 4.9) and Spectral Completeness -/

section EigenpairAndCompleteness

private lemma poissonTridiagEig_eq_angle {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    Matrix.poissonTridiagEig (N - 1) j = 4 * Real.sin (discreteAngle1D N j / 2) ^ 2 ∧
      Matrix.poissonTridiagEig (N - 1) j = 2 - 2 * Real.cos (discreteAngle1D N j) := by
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : N - 1 + 1 = N := by omega
    exact_mod_cast this
  have h1 : (((j.1 : ℝ) + 1) * Real.pi) / (2 * (((N - 1 : ℕ) : ℝ) + 1)) =
      discreteAngle1D N j / 2 := by
    rw [hcast, discreteAngle1D_def]; ring
  have h2 : (((j.1 : ℝ) + 1) * Real.pi) / (((N - 1 : ℕ) : ℝ) + 1) =
      discreteAngle1D N j := by
    rw [hcast, discreteAngle1D_def]
  refine ⟨?_, ?_⟩
  · rw [Matrix.poissonTridiagEig_def, h1]
  · rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos, h2]

private lemma gsfembq_denom_eq_quad_mu (η_M α t : ℝ) :
    3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos t + 6 * η_M * Real.cos (2 * t) =
      3 * (1 - (α / 6) * (2 - 2 * Real.cos t) + η_M * (2 - 2 * Real.cos t) ^ 2) := by
  rw [Real.cos_two_mul]
  ring

private lemma gsfembq_num_eq_mu (η_K t : ℝ) :
    4 * (1 - 2 * η_K + 2 * η_K * Real.cos t) * Real.sin (t / 2) ^ 2 =
      (2 - 2 * Real.cos t) * (1 - η_K * (2 - 2 * Real.cos t)) := by
  have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (t / 2)
  have hpyth := Real.cos_sq_add_sin_sq (t / 2)
  have hsin : 2 * Real.sin (t / 2) ^ 2 = 1 - Real.cos t := by linarith
  calc 4 * (1 - 2 * η_K + 2 * η_K * Real.cos t) * Real.sin (t / 2) ^ 2
      = 2 * (1 - 2 * η_K + 2 * η_K * Real.cos t) * (2 * Real.sin (t / 2) ^ 2) := by ring
    _ = 2 * (1 - 2 * η_K + 2 * η_K * Real.cos t) * (1 - Real.cos t) := by rw [hsin]
    _ = (2 - 2 * Real.cos t) * (1 - η_K * (2 - 2 * Real.cos t)) := by ring

private lemma mulVec_poissonTridiag_sq_discreteSineMode (N : ℕ) (j : Fin (N - 1)) :
    (Matrix.poissonTridiag (N - 1) ^ 2) *ᵥ Matrix.discreteSineMode (N - 1) j =
      (Matrix.poissonTridiagEig (N - 1) j ^ 2) • Matrix.discreteSineMode (N - 1) j := by
  have hT : Matrix.poissonTridiag (N - 1) *ᵥ Matrix.discreteSineMode (N - 1) j =
      Matrix.poissonTridiagEig (N - 1) j • Matrix.discreteSineMode (N - 1) j := by
    rw [Matrix.mulVec_poissonTridiag_discreteSineMode]; rfl
  rw [sq, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_smul, hT, smul_smul, sq]

private lemma gsfembq_mulVec_sineMode {N : ℕ} (hN : 2 ≤ N) (η_K η_M α c : ℝ)
    (j : Fin (N - 1)) :
    let μ := Matrix.poissonTridiagEig (N - 1) j
    softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K *ᵥ
        scaledSineMode1D N c j =
      ((N : ℝ) * μ * (1 - η_K * μ)) • scaledSineMode1D N c j ∧
    gsfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N)
        (scaledJumpPenaltyMatrix1D N) α η_M *ᵥ scaledSineMode1D N c j =
      (uniformMeshSize N * (1 - (α / 6) * μ + η_M * μ ^ 2)) • scaledSineMode1D N c j := by
  let v := Matrix.discreteSineMode (N - 1) j
  let μ := Matrix.poissonTridiagEig (N - 1) j
  have hv_eq : scaledSineMode1D N c j = c • v := by
    ext k
    simp [scaledSineMode1D_def, v]
  have hT : Matrix.poissonTridiag (N - 1) *ᵥ v = μ • v := by
    rw [Matrix.mulVec_poissonTridiag_discreteSineMode]; rfl
  have hT2 : (Matrix.poissonTridiag (N - 1) ^ 2) *ᵥ v = (μ ^ 2) • v :=
    mulVec_poissonTridiag_sq_discreteSineMode N j
  have hK : softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K *ᵥ v =
      ((N : ℝ) * μ * (1 - η_K * μ)) • v := by
    rw [softStiffnessMatrix_def, stiffnessMatrix1D_def, jumpPenaltyMatrix1D_def]
    ext k
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hT, hT2, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hM : gsfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N)
      (scaledJumpPenaltyMatrix1D N) α η_M *ᵥ v =
      (uniformMeshSize N * (1 - (α / 6) * μ + η_M * μ ^ 2)) • v := by
    ext k
    rw [gsfembqMassMatrix_def, softfembqMassMatrix_def,
      gaussLegendreMassMatrix1D_eq_massMatrix1D hN,
      massMatrix1D_eq_sub_poissonTridiag hN, gaussLobattoMassMatrix1D_eq_diagonal hN,
      scaledJumpPenaltyMatrix1D_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hT, hT2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_smul, hK, smul_comm]
  · rw [Matrix.mulVec_smul, hM, smul_comm]

/-- **Analytical eigenpairs of linear 1D GSFEMBQ (Lemma 4.9)**:
for every `2 ≤ N`, `c ≠ 0`, and `j : Fin (N - 1)` with nonvanishing denominator,
`(gsfembqEigval1D N η_K η_M α j, scaledSineMode1D N c j)` satisfies the GSFEMBQ generalized
matrix eigenvalue problem `K_s U = λ M_{gsq} U`. -/
theorem gsfembq_isGenEigenpair_1d {N : ℕ} (hN : 2 ≤ N) (η_K η_M α : ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : Fin (N - 1))
    (hden : 3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos (discreteAngle1D N j) +
      6 * η_M * Real.cos (2 * discreteAngle1D N j) ≠ 0) :
    IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (gsfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N)
        (scaledJumpPenaltyMatrix1D N) α η_M)
      (gsfembqEigval1D N η_K η_M α j)
      (scaledSineMode1D N c j) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hK, hM⟩ := gsfembq_mulVec_sineMode hN η_K η_M α c j
  rw [isGenEigenpair_iff]
  refine ⟨scaledSineMode1D_ne_zero N hc j, ?_⟩
  rw [hK, hM, smul_smul]
  congr 1
  have hμ := (poissonTridiagEig_eq_angle hN j).2
  have hnum := gsfembq_num_eq_mu η_K (discreteAngle1D N j)
  have hden_eq := gsfembq_denom_eq_quad_mu η_M α (discreteAngle1D N j)
  rw [gsfembqEigval1D_def, uniformMeshSize_def]
  rw [← hμ] at hnum hden_eq
  rw [hden_eq] at hden
  have hquad_ne : 1 - α / 6 * Matrix.poissonTridiagEig (N - 1) j +
      η_M * Matrix.poissonTridiagEig (N - 1) j ^ 2 ≠ 0 := by
    intro h0; apply hden; rw [h0, mul_zero]
  rw [gsfembq_denom_eq_quad_mu, ← hμ]
  have hnum' : (1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
      Real.sin (discreteAngle1D N j / 2) ^ 2 =
      Matrix.poissonTridiagEig (N - 1) j *
        (1 - η_K * Matrix.poissonTridiagEig (N - 1) j) / 4 := by
    linarith [hnum]
  rw [hnum']
  set μ := Matrix.poissonTridiagEig (N - 1) j
  simp only [div_div, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [eq_div_iff]
  · field_simp [hN_pos.ne']
    ring
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (one_div_ne_zero hN_pos.ne'))
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ?_))) hN_pos.ne'
    intro h0; apply hquad_ne; linarith

/-- **Analytical eigenpairs of linear 1D GSFEM (Lemma 4.1, Equation (4.4))**:
for every `2 ≤ N`, `c ≠ 0`, and `j : Fin (N - 1)` with nonvanishing denominator,
`(gsfemEigval1D N η_K η_M j, scaledSineMode1D N c j)` solves `K_s U = λ M_{gs} U`. -/
theorem gsfem_isGenEigenpair_1d {N : ℕ} (hN : 2 ≤ N) (η_K η_M : ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : Fin (N - 1))
    (hden : 2 + 18 * η_M + (1 - 24 * η_M) * Real.cos (discreteAngle1D N j) +
      6 * η_M * Real.cos (2 * discreteAngle1D N j) ≠ 0) :
    IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (gsfemMassMatrix (massMatrix1D N) (scaledJumpPenaltyMatrix1D N) η_M)
      (gsfemEigval1D N η_K η_M j)
      (scaledSineMode1D N c j) := by
  have h := gsfembq_isGenEigenpair_1d hN η_K η_M 1 hc j (by
    convert hden using 1; ring)
  simpa [gaussLegendreMassMatrix1D_eq_massMatrix1D hN] using h

/-- **Analytical eigenpairs of linear 1D SoftFEMBQ (Lemma 4.6)**:
for every `2 ≤ N`, `c ≠ 0`, and `j : Fin (N - 1)` with nonvanishing denominator,
`(softfembqEigval1D N η_K α j, scaledSineMode1D N c j)` solves `K_s U = λ M_{sq} U`. -/
theorem softfembq_isGenEigenpair_1d {N : ℕ} (hN : 2 ≤ N) (η_K α : ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : Fin (N - 1))
    (hden : 3 - α + α * Real.cos (discreteAngle1D N j) ≠ 0) :
    IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (softfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N) α)
      (softfembqEigval1D N η_K α j)
      (scaledSineMode1D N c j) := by
  have h := gsfembq_isGenEigenpair_1d hN η_K 0 α hc j (by
    convert hden using 1; ring)
  simpa using h

private lemma dstOne_conj_linear {m : ℕ} (f g : Fin m → ℝ) (a b : ℝ) :
    Matrix.dstOneMatrix m * Matrix.diagonal (fun j ↦ a * f j + b * g j) * Matrix.dstOneMatrix m =
      a • (Matrix.dstOneMatrix m * Matrix.diagonal f * Matrix.dstOneMatrix m) +
        b • (Matrix.dstOneMatrix m * Matrix.diagonal g * Matrix.dstOneMatrix m) := by
  have hd : Matrix.diagonal (fun j ↦ a * f j + b * g j) =
      a • Matrix.diagonal f + b • Matrix.diagonal g := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Spectral completeness of GSFEMBQ**: whenever the blended mass denominators are nonzero across
all `N - 1` modes, every generalized eigenvalue `lam` of `(K_s, M_{gsq})` belongs to
`Set.range (gsfembqEigval1D N η_K η_M α)`. -/
theorem gsfembq_eigenvalue_mem_range {N : ℕ} (hN : 2 ≤ N) (η_K η_M α lam : ℝ)
    (hden : ∀ j : Fin (N - 1),
      3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos (discreteAngle1D N j) +
        6 * η_M * Real.cos (2 * discreteAngle1D N j) ≠ 0)
    {U : Fin (N - 1) → ℝ}
    (heig : IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (gsfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N)
        (scaledJumpPenaltyMatrix1D N) α η_M)
      lam U) :
    lam ∈ Set.range (gsfembqEigval1D N η_K η_M α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q := Matrix.dstOneMatrix (N - 1)
  have hQ2 : Q * Q = 1 := Matrix.dstOneMatrix_mul_self (N - 1)
  have hT_diag : Matrix.poissonTridiag (N - 1) =
      Q * Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) * Q :=
    Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal (N - 1)
  have hT2_diag : Matrix.poissonTridiag (N - 1) ^ 2 =
      Q * Matrix.diagonal (fun j ↦ Matrix.poissonTridiagEig (N - 1) j ^ 2) * Q := by
    calc Matrix.poissonTridiag (N - 1) ^ 2
        = (Q * Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) * Q) *
            (Q * Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) * Q) := by
          rw [sq, hT_diag]
      _ = Q * Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) * (Q * Q) *
            Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) * Q := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) *
            Matrix.diagonal (Matrix.poissonTridiagEig (N - 1))) * Q := by
          rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun j ↦ Matrix.poissonTridiagEig (N - 1) j ^ 2) * Q := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext j; exact (sq (Matrix.poissonTridiagEig (N - 1) j)).symm
  let κ : Fin (N - 1) → ℝ := fun j ↦
    (N : ℝ) * Matrix.poissonTridiagEig (N - 1) j *
      (1 - η_K * Matrix.poissonTridiagEig (N - 1) j)
  let β : Fin (N - 1) → ℝ := fun j ↦
    uniformMeshSize N * (1 - (α / 6) * Matrix.poissonTridiagEig (N - 1) j +
      η_M * Matrix.poissonTridiagEig (N - 1) j ^ 2)
  have hK_diag : softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K =
      Q * Matrix.diagonal κ * Q := by
    rw [softStiffnessMatrix_def, stiffnessMatrix1D_def, jumpPenaltyMatrix1D_def, hT2_diag, hT_diag]
    have hκ_eq : κ = fun j ↦
        (N : ℝ) * Matrix.poissonTridiagEig (N - 1) j +
          (-(η_K * (N : ℝ))) * (Matrix.poissonTridiagEig (N - 1) j ^ 2) := by
      ext j; dsimp [κ]; ring
    rw [hκ_eq]
    dsimp only [Q]
    rw [dstOne_conj_linear, sub_eq_add_neg, neg_smul, ← smul_assoc, smul_eq_mul]
  have hM_diag : gsfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N)
      (scaledJumpPenaltyMatrix1D N) α η_M = Q * Matrix.diagonal β * Q := by
    rw [gsfembqMassMatrix_def, softfembqMassMatrix_def,
      gaussLegendreMassMatrix1D_eq_massMatrix1D hN,
      massMatrix1D_eq_sub_poissonTridiag hN, gaussLobattoMassMatrix1D_eq_diagonal hN,
      scaledJumpPenaltyMatrix1D_def, hT2_diag, hT_diag]
    have hd1 : Matrix.diagonal (fun _ : Fin (N - 1) ↦ (1 : ℝ)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have h1Q : (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) =
        Q * Matrix.diagonal (fun _ ↦ 1) * Q := by
      rw [hd1, Matrix.mul_one, hQ2]
    have hd_beta : Matrix.diagonal β =
        uniformMeshSize N • Matrix.diagonal (fun _ ↦ (1 : ℝ)) +
          ((-(α * uniformMeshSize N * (1 / 6))) •
              Matrix.diagonal (Matrix.poissonTridiagEig (N - 1)) +
            (η_M * uniformMeshSize N) •
              Matrix.diagonal (fun j ↦ Matrix.poissonTridiagEig (N - 1) j ^ 2)) := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        β]; split_ifs <;> ring
    rw [hd_beta, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← h1Q]
    simp only [smul_sub, ← smul_assoc, smul_eq_mul, neg_smul]
    module
  rw [isGenEigenpair_iff] at heig
  rcases heig with ⟨hU_ne, heq⟩
  have hQ_eq : (Q *ᵥ (Matrix.diagonal (fun j ↦ κ j - lam * β j) *ᵥ (Q *ᵥ U))) = 0 := by
    have hdiff : (fun j ↦ κ j - lam * β j) = fun j ↦ 1 * κ j + (-lam) * β j := by
      ext j; ring
    have h1 : Q * Matrix.diagonal (fun j ↦ κ j - lam * β j) * Q =
        Q * Matrix.diagonal κ * Q - lam • (Q * Matrix.diagonal β * Q) := by
      rw [hdiff]
      dsimp only [Q]
      rw [dstOne_conj_linear, one_smul, neg_smul, sub_eq_add_neg]
    calc Q *ᵥ (Matrix.diagonal (fun j ↦ κ j - lam * β j) *ᵥ (Q *ᵥ U))
        = (Q * Matrix.diagonal (fun j ↦ κ j - lam * β j) * Q) *ᵥ U := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (Q * Matrix.diagonal κ * Q) *ᵥ U - lam • ((Q * Matrix.diagonal β * Q) *ᵥ U) := by
          rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec]
      _ = 0 := by rw [← hK_diag, ← hM_diag, heq, sub_self]
  have hdiag0 : Matrix.diagonal (fun j ↦ κ j - lam * β j) *ᵥ (Q *ᵥ U) = 0 := by
    have := congrArg (Q *ᵥ ·) hQ_eq
    rwa [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hQU_ne : Q *ᵥ U ≠ 0 := by
    intro h0
    apply hU_ne
    have := congrArg (Q *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  obtain ⟨j, hj⟩ : ∃ j : Fin (N - 1), (Q *ᵥ U) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hQU_ne (funext h)
  have hkj : (κ j - lam * β j) * (Q *ᵥ U) j = 0 := by
    simpa [Matrix.mulVec_diagonal] using congrFun hdiag0 j
  have hlam_eq : κ j = lam * β j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hkj).resolve_right hj)
  have hβ_ne : β j ≠ 0 := by
    have hμ := (poissonTridiagEig_eq_angle hN j).2
    have hde := gsfembq_denom_eq_quad_mu η_M α (discreteAngle1D N j)
    rw [← hμ] at hde
    intro h0
    apply hden j
    rw [hde]
    have hq0 : 1 - (α / 6) * Matrix.poissonTridiagEig (N - 1) j +
        η_M * Matrix.poissonTridiagEig (N - 1) j ^ 2 = 0 := by
      have hh_ne : uniformMeshSize N ≠ 0 := by
        rw [uniformMeshSize_def]; exact (div_pos one_pos hN_pos).ne'
      exact (mul_eq_zero.mp h0).resolve_left hh_ne
    rw [hq0, mul_zero]
  refine ⟨j, ?_⟩
  have hμ := (poissonTridiagEig_eq_angle hN j).2
  have hnum := gsfembq_num_eq_mu η_K (discreteAngle1D N j)
  have hde := gsfembq_denom_eq_quad_mu η_M α (discreteAngle1D N j)
  rw [← hμ] at hnum hde
  rw [gsfembqEigval1D_def, hde, uniformMeshSize_def]
  have hnum' : (1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
      Real.sin (discreteAngle1D N j / 2) ^ 2 =
      Matrix.poissonTridiagEig (N - 1) j *
        (1 - η_K * Matrix.poissonTridiagEig (N - 1) j) / 4 := by
    linarith [hnum]
  rw [hnum']
  have hlam_div : lam = κ j / β j := (eq_div_iff hβ_ne).mpr hlam_eq.symm
  rw [hlam_div]
  dsimp only [κ, β]
  rw [uniformMeshSize_def]
  have hq_ne : 1 - (α / 6) * Matrix.poissonTridiagEig (N - 1) j +
      η_M * Matrix.poissonTridiagEig (N - 1) j ^ 2 ≠ 0 := by
    intro h0
    apply hβ_ne
    dsimp only [β]
    rw [h0, mul_zero]
  set μ := Matrix.poissonTridiagEig (N - 1) j
  have hq' : 1 - α * μ / 6 + η_M * μ ^ 2 ≠ 0 := by
    intro h0; apply hq_ne; linarith
  simp only [div_div, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [div_eq_div_iff]
  · field_simp [hN_pos.ne']
    ring
  · exact mul_ne_zero (pow_ne_zero 2 (one_div_ne_zero hN_pos.ne'))
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hq'))
  · rw [one_mul]
    exact div_ne_zero hq' hN_pos.ne'

/-- **Spectral completeness of GSFEM**: every generalized eigenvalue of `(K_s, M_{gs})` equals
`gsfemEigval1D N η_K η_M j` for some `j : Fin (N - 1)` when the denominators are nonzero. -/
theorem gsfem_eigenvalue_mem_range {N : ℕ} (hN : 2 ≤ N) (η_K η_M lam : ℝ)
    (hden : ∀ j : Fin (N - 1),
      2 + 18 * η_M + (1 - 24 * η_M) * Real.cos (discreteAngle1D N j) +
        6 * η_M * Real.cos (2 * discreteAngle1D N j) ≠ 0)
    {U : Fin (N - 1) → ℝ}
    (heig : IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (gsfemMassMatrix (massMatrix1D N) (scaledJumpPenaltyMatrix1D N) η_M)
      lam U) :
    lam ∈ Set.range (gsfemEigval1D N η_K η_M) := by
  have h := gsfembq_eigenvalue_mem_range hN η_K η_M 1 lam (fun j ↦ by
    convert hden j using 1; ring) (by
      simpa [gaussLegendreMassMatrix1D_eq_massMatrix1D hN] using heig)
  rcases h with ⟨j, rfl⟩
  exact ⟨j, (gsfembqEigval1D_one N η_K η_M j).symm⟩

/-- **Spectral completeness of SoftFEMBQ**: every generalized eigenvalue of `(K_s, M_{sq})` equals
`softfembqEigval1D N η_K α j` for some `j : Fin (N - 1)` when the denominators are nonzero. -/
theorem softfembq_eigenvalue_mem_range {N : ℕ} (hN : 2 ≤ N) (η_K α lam : ℝ)
    (hden : ∀ j : Fin (N - 1), 3 - α + α * Real.cos (discreteAngle1D N j) ≠ 0)
    {U : Fin (N - 1) → ℝ}
    (heig : IsGenEigenpair
      (softStiffnessMatrix (stiffnessMatrix1D N) (jumpPenaltyMatrix1D N) η_K)
      (softfembqMassMatrix (gaussLegendreMassMatrix1D N) (gaussLobattoMassMatrix1D N) α)
      lam U) :
    lam ∈ Set.range (softfembqEigval1D N η_K α) := by
  have h := gsfembq_eigenvalue_mem_range hN η_K 0 α lam (fun j ↦ by
    convert hden j using 1; ring) (by simpa using heig)
  rcases h with ⟨j, rfl⟩
  exact ⟨j, (gsfembqEigval1D_zero N η_K α j).symm⟩

end EigenpairAndCompleteness

/-! ### 3. Denominator and Eigenvalue Positivity (Including Remark 4.12) -/

section Positivity

private lemma poissonTridiagEig_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    Matrix.poissonTridiagEig (N - 1) j ∈ Ioo 0 4 := by
  have hμ_pos := Matrix.poissonTridiagEig_pos (N - 1) j
  have hθ := discreteAngle1D_mem_Ioo hN j
  have hpi := Real.pi_pos
  have hsin : Real.sin (discreteAngle1D N j / 2) < 1 := by
    have hlt : discreteAngle1D N j / 2 < Real.pi / 2 := by linarith [hθ.2]
    have hsin_lt : Real.sin (discreteAngle1D N j / 2) < Real.sin (Real.pi / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1]) le_rfl hlt
    simpa using hsin_lt
  have hsin_nonneg : 0 ≤ Real.sin (discreteAngle1D N j / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).le
  have hsq : Real.sin (discreteAngle1D N j / 2) ^ 2 < 1 := by nlinarith
  have hμ := (poissonTridiagEig_eq_angle hN j).1
  refine ⟨hμ_pos, ?_⟩
  rw [hμ]
  linarith

/-- Denominator positivity for GSFEMBQ whenever `0 ≤ η_M` and `α ≤ 3 / 2`. -/
theorem gsfembq_denom_pos {N : ℕ} (hN : 2 ≤ N) {η_M α : ℝ}
    (hηM : 0 ≤ η_M) (hα : α ≤ 3 / 2) (j : Fin (N - 1)) :
    0 < 3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos (discreteAngle1D N j) +
      6 * η_M * Real.cos (2 * discreteAngle1D N j) := by
  have hμ_eq := (poissonTridiagEig_eq_angle hN j).2
  have hμ := poissonTridiagEig_mem_Ioo hN j
  rw [gsfembq_denom_eq_quad_mu, ← hμ_eq]
  have h1 : (α / 6) * Matrix.poissonTridiagEig (N - 1) j < 1 := by
    nlinarith [hμ.1, hμ.2]
  have h2 : 0 ≤ η_M * Matrix.poissonTridiagEig (N - 1) j ^ 2 := by positivity
  linarith

/-- Denominator positivity for GSFEM whenever `0 ≤ η_M`. -/
theorem gsfem_denom_pos {N : ℕ} (hN : 2 ≤ N) {η_M : ℝ} (hηM : 0 ≤ η_M) (j : Fin (N - 1)) :
    0 < 2 + 18 * η_M + (1 - 24 * η_M) * Real.cos (discreteAngle1D N j) +
      6 * η_M * Real.cos (2 * discreteAngle1D N j) := by
  have h := gsfembq_denom_pos hN hηM (α := 1) (by norm_num) j
  convert h using 1
  ring

/-- Eigenvalue positivity for GSFEMBQ whenever `η_K ≤ 1 / 4`, `0 ≤ η_M`, and `α ≤ 3 / 2`. -/
theorem gsfembqEigval1D_pos {N : ℕ} (hN : 2 ≤ N) {η_K η_M α : ℝ}
    (hηK : η_K ≤ 1 / 4) (hηM : 0 ≤ η_M) (hα : α ≤ 3 / 2) (j : Fin (N - 1)) :
    0 < gsfembqEigval1D N η_K η_M α j := by
  have hden := gsfembq_denom_pos hN hηM hα j
  have hμ := poissonTridiagEig_mem_Ioo hN j
  have hμ_eq := (poissonTridiagEig_eq_angle hN j).2
  have hnum := gsfembq_num_eq_mu η_K (discreteAngle1D N j)
  rw [← hμ_eq] at hnum
  have hnum_pos : 0 < (1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N j)) *
      Real.sin (discreteAngle1D N j / 2) ^ 2 := by
    have hfac : 0 < 1 - η_K * Matrix.poissonTridiagEig (N - 1) j := by
      nlinarith [hμ.1, hμ.2]
    have hprod := mul_pos hμ.1 hfac
    linarith
  have hpre : 0 < 12 / uniformMeshSize N ^ 2 := by
    rw [uniformMeshSize_def]; positivity
  rw [gsfembqEigval1D_def]
  exact mul_pos hpre (div_pos hnum_pos hden)

/-- Denominator positivity along the entire one-parameter Remark 4.12 family
`η_M(α) = (5 * α - 4) / 360` for every `α ≤ 3 / 2` (covering negative `η_M` down to `α = 0`). -/
theorem gsfembq_denom_pos_remark411 {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≤ 3 / 2)
    (j : Fin (N - 1)) :
    let η_M := (5 * α - 4) / 360
    0 < 3 + 18 * η_M - α + (α - 24 * η_M) * Real.cos (discreteAngle1D N j) +
      6 * η_M * Real.cos (2 * discreteAngle1D N j) := by
  dsimp only
  have hμ_eq := (poissonTridiagEig_eq_angle hN j).2
  have hμ := poissonTridiagEig_mem_Ioo hN j
  rw [gsfembq_denom_eq_quad_mu, ← hμ_eq]
  set μ := Matrix.poissonTridiagEig (N - 1) j
  have hrew : 1 - (α / 6) * μ + ((5 * α - 4) / 360) * μ ^ 2 =
      (1 - μ / 4 + 7 * μ ^ 2 / 720) + (3 / 2 - α) * μ * (12 - μ) / 72 := by
    ring
  rw [hrew]
  have h1 : 0 < 1 - μ / 4 + 7 * μ ^ 2 / 720 := by
    have h1a : 0 < 1 - μ / 4 := by linarith [hμ.2]
    have h1b : 0 ≤ 7 * μ ^ 2 / 720 := by positivity
    linarith
  have h2 : 0 ≤ (3 / 2 - α) * μ * (12 - μ) / 72 := by
    have ha : 0 ≤ 3 / 2 - α := by linarith
    have hb : 0 ≤ 12 - μ := by linarith [hμ.2]
    have hc : 0 ≤ μ := hμ.1.le
    positivity
  linarith

/-- Eigenvalue positivity along the entire one-parameter Remark 4.12 family
`η_K(α) = (2 * α - 1) / 12`, `η_M(α) = (5 * α - 4) / 360` for every `α ≤ 3 / 2`. -/
theorem gsfembqEigval1D_pos_remark411 {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≤ 3 / 2)
    (j : Fin (N - 1)) :
    0 < gsfembqEigval1D N ((2 * α - 1) / 12) ((5 * α - 4) / 360) α j := by
  have hden := gsfembq_denom_pos_remark411 hN hα j
  have hμ := poissonTridiagEig_mem_Ioo hN j
  have hμ_eq := (poissonTridiagEig_eq_angle hN j).2
  have hnum := gsfembq_num_eq_mu ((2 * α - 1) / 12) (discreteAngle1D N j)
  rw [← hμ_eq] at hnum
  have hnum_pos : 0 < (1 - 2 * ((2 * α - 1) / 12) +
        2 * ((2 * α - 1) / 12) * Real.cos (discreteAngle1D N j)) *
      Real.sin (discreteAngle1D N j / 2) ^ 2 := by
    set μ := Matrix.poissonTridiagEig (N - 1) j
    have hrew : 1 - ((2 * α - 1) / 12) * μ = (1 + μ / 12) - (α / 6) * μ := by ring
    have hfac : 0 < 1 - ((2 * α - 1) / 12) * μ := by
      rw [hrew]
      nlinarith [hμ.1, hμ.2]
    have hprod := mul_pos hμ.1 hfac
    linarith
  have hpre : 0 < 12 / uniformMeshSize N ^ 2 := by
    rw [uniformMeshSize_def]; positivity
  rw [gsfembqEigval1D_def]
  exact mul_pos hpre (div_pos hnum_pos hden)

end Positivity

end Papers.arxiv_2402_16080
