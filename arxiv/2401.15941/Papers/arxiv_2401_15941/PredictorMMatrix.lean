module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import Papers.arxiv_2401_15941.ContinuousModel
public import Papers.arxiv_2401_15941.IMEXTableaux
public import Papers.arxiv_2401_15941.LDGMatrixProperties

/-!
# Predictor-Corrector Block Matrices and M-Matrix Theorem

Formalization under standard Lean axioms of the $\mathcal{Q}^0$ predictor-corrector block matrix
assembly, Main Theorem 1, inverse monotonicity of the predictor and corrector
linear systems, invertibility of the diagonal atomic-coupling block `M₃`, and genuine
compiled-source discrepancy / hypothesis-sharpness witnesses from Section 3.4 of Zheng, Tang,
Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- **Block predictor and corrector matrices**: `predictorBlock11`, `predictorBlock12`,
  `predictorBlock21`, `predictorBlock22`, `predictorMatrixQ0`, `predictorMatrixQ0OfTemp`,
  `correctorQMatrixQ0`, `correctorEMatrixQ0`, `isZMatrix_fromBlocks_iff`,
  `predictorBlock21_isUnit`, `predictorBlock21_inv_eq`.
- **Main Theorem 1 and inverse monotonicity**:
  `predictorMatrixQ0_isZMatrix`, `predictorMatrixQ0_diag_pos`, `predictorMatrixQ0_rowDomMargin_ge`,
  `predictorMatrixQ0_isStrictlyRowDiagDominant`, `predictorMatrixQ0_isPMatrix`,
  `predictorMatrixQ0_isNonsingularMMatrix`, `predictorMatrixQ0_isMonotone`,
  `predictorMatrixQ0OfTemp_isNonsingularMMatrix`,
  `predictorMatrixQ0OfTemp_fourth_root_isNonsingularMMatrix`,
  `predictorMatrixQ0Periodic1D_isNonsingularMMatrix`,
  `predictorMatrixQ0Neumann1D_isNonsingularMMatrix`,
  `predictorMatrixQ0Periodic2D_isNonsingularMMatrix`,
  `predictorMatrixQ0Neumann2D_isNonsingularMMatrix`,
  `predictorMatrixQ0_tableaux_stage_isNonsingularMMatrix`,
  `correctorQMatrixQ0_isNonsingularMMatrix`, `correctorEMatrixQ0_isNonsingularMMatrix`.
- **Source-discrepancy counterexamples and intended-domain witnesses**:
  `predictorSignTypo_not_isZMatrix_witness`, `predictorNegAii_not_isZMatrix_witness`,
  `predictorNegAlpha_not_isZMatrix_witness`, `predictorNegBeta_not_isZMatrix_witness`,
  `predictorNegZ_not_isZMatrix_witness`, `predictorNegTemp_not_isZMatrix_witness`,
  `predictorAtomicScale_discrepancy_witness`, `witness_theorem1_periodic1D_two`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.4, Eqs. (3.7a)–(3.12a) (lines 618–706), Theorem 1 (lines 713–718), and Appendix A
    Tableaux A.1–A.3.

## Formalization Notes

- Eq. (3.1b) and Eq. (3.4b) write $z^3(B - E)$ in the predictor `B`-equation instead of
  $4 z^3(E - B)$ from Eq. (2.1b), whereas Eq. (3.7b) writes `-a_{ii} Z_h` on the left-hand side.
  Assembling the reversed-sign source into `M₃ = +a_{ii} Z_h` breaks `IsZMatrix` and
  `IsNonsingularMMatrix` (`predictorSignTypo_not_isZMatrix_witness`).
- Eq. (3.7b) defines $Z_h$ with entries $z^3$ omitting the factor `4` from $4 z^3(E - B)$ in
  Eq. (2.1b) (`predictorAtomicScale_discrepancy_witness`). Both `4 z^3` and `z^3` couplings are
  covered by the general `cB ≥ 0` parameter and concrete specializations.
- Theorem 1 (`main.tex`, line 715) writes $\tilde{U}^{(i)} \ge 0$, whereas $\sigma(\tilde{T}) =
  z^3 / \tilde{T}^3$ (Eq. (1.2)) divides by zero at $\tilde{T} = \tilde{B}^{1/4} = 0$ (where
  Requirement III in Section 1 assumes $T > 0$). Thus `predictorMatrixQ0_isNonsingularMMatrix`
  covers all $\sigma \ge 0$ and $c_B \ge 0$, while `predictorMatrixQ0OfTemp_isNonsingularMMatrix`
  and `predictorMatrixQ0OfTemp_fourth_root_isNonsingularMMatrix` require the classical domain
  guard $0 < \tilde{T}$ ($0 < \tilde{B}$) together with explicit $0 < \mathrm{vol}, \Delta t$ and
  $0 \le a_{ii}, \alpha_0, \beta_0, z$ (witnessed sharp by `predictorNegAii_not_isZMatrix_witness`,
  `predictorNegAlpha_not_isZMatrix_witness`, `predictorNegBeta_not_isZMatrix_witness`,
  `predictorNegZ_not_isZMatrix_witness`, and `predictorNegTemp_not_isZMatrix_witness`).
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators Matrix

/-! ### Block Matrix Definitions and Z-Matrix Characterization -/

section BlockMatrices

/-- Top-left block `M₁(U) = (1 / Δt) M_h - a_ii α₀ S_h + a_ii Λ_{h,T}` of the $\mathcal{Q}^0$
predictor algebraic system. -/
noncomputable def predictorBlock11 {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / dt) • massMatrixQ0 ι vol - (aii * α₀) • S + aii • absorptionMatrixQ0 vol σ

/-- Definitional unfolding of `predictorBlock11`. -/
theorem predictorBlock11_def {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ) (σ : ι → ℝ) :
    predictorBlock11 vol dt aii α₀ S σ =
      (1 / dt) • massMatrixQ0 ι vol - (aii * α₀) • S + aii • absorptionMatrixQ0 vol σ := by rfl

/-- Top-right block `M₂(U) = -a_ii Λ_{h,T}` of the $\mathcal{Q}^0$ predictor algebraic system. -/
noncomputable def predictorBlock12 {ι : Type*} [DecidableEq ι]
    (vol aii : ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ := -aii • absorptionMatrixQ0 vol σ

/-- Definitional unfolding of `predictorBlock12`. -/
theorem predictorBlock12_def {ι : Type*} [DecidableEq ι] (vol aii : ℝ) (σ : ι → ℝ) :
    predictorBlock12 vol aii σ = -aii • absorptionMatrixQ0 vol σ := by rfl

/-- Bottom-left block `M₃ = -a_ii C_B` of the $\mathcal{Q}^0$ predictor algebraic system, where
`C_B = diagonal (fun c ↦ vol * cB c)` covers both `atomicMatrixQ0Scaled` (`cB = 4 z³`) and
`atomicMatrixQ0` (`cB = z³`). -/
noncomputable def predictorBlock21 {ι : Type*} [DecidableEq ι]
    (vol aii : ℝ) (cB : ι → ℝ) : Matrix ι ι ℝ := -aii • Matrix.diagonal (fun c ↦ vol * cB c)

/-- Definitional unfolding of `predictorBlock21`. -/
theorem predictorBlock21_def {ι : Type*} [DecidableEq ι] (vol aii : ℝ) (cB : ι → ℝ) :
    predictorBlock21 vol aii cB = -aii • Matrix.diagonal (fun c ↦ vol * cB c) := by rfl

/-- With `cB c = (z c)^3`, `predictorBlock21` equals `-aii • atomicMatrixQ0 vol z`. -/
@[simp]
theorem predictorBlock21_eq_atomicMatrixQ0 {ι : Type*} [DecidableEq ι] (vol aii : ℝ) (z : ι → ℝ) :
    predictorBlock21 vol aii (fun c ↦ (z c) ^ 3) = -aii • atomicMatrixQ0 vol z := by
  rw [predictorBlock21_def, atomicMatrixQ0_def]

/-- With `cB c = 4 * (z c)^3`, `predictorBlock21` equals `-aii • atomicMatrixQ0Scaled vol z`. -/
@[simp]
theorem predictorBlock21_eq_atomicMatrixQ0Scaled {ι : Type*} [DecidableEq ι]
    (vol aii : ℝ) (z : ι → ℝ) :
    predictorBlock21 vol aii (fun c ↦ 4 * (z c) ^ 3) = -aii • atomicMatrixQ0Scaled vol z := by
  ext i j
  rw [predictorBlock21_def, atomicMatrixQ0Scaled_def, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Invertibility of the diagonal bottom-left block `predictorBlock21 = -a_ii C_B` when
`a_ii ≠ 0`, `vol ≠ 0`, and `cB c ≠ 0` everywhere (`z c ≠ 0` for piecewise constant atomic
number). -/
theorem predictorBlock21_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol aii : ℝ} {cB : ι → ℝ} (hvol : vol ≠ 0) (haii : aii ≠ 0) (hcB : ∀ c, cB c ≠ 0) :
    IsUnit (predictorBlock21 vol aii cB) ∧
      (predictorBlock21 vol aii cB)⁻¹ = Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) := by
  have hdiag : predictorBlock21 vol aii cB = Matrix.diagonal (fun c ↦ -(aii * vol * cB c)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [predictorBlock21_def]; ring
    · simp [predictorBlock21_def, hij]
  have hne : ∀ c : ι, -(aii * vol * cB c) ≠ 0 := fun c ↦ by simp [haii, hvol, hcB c]
  have hmul : Matrix.diagonal (fun c ↦ -(aii * vol * cB c)) *
      Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) = (1 : Matrix ι ι ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]; simp_rw [fun i ↦ mul_inv_cancel₀ (hne i)]
    exact Matrix.diagonal_one
  have hmull : Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) *
      Matrix.diagonal (fun c ↦ -(aii * vol * cB c)) = (1 : Matrix ι ι ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]; simp_rw [fun i ↦ inv_mul_cancel₀ (hne i)]
    exact Matrix.diagonal_one
  have hmul' : predictorBlock21 vol aii cB *
      Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) = 1 := hdiag ▸ hmul
  have hmull' : Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) *
      predictorBlock21 vol aii cB = 1 := hdiag ▸ hmull
  exact ⟨⟨⟨predictorBlock21 vol aii cB, Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹),
      hmul', hmull'⟩, rfl⟩, Matrix.inv_eq_right_inv hmul'⟩

/-- Exact inverse formula `(predictorBlock21 vol aii cB)⁻¹` under nonvanishing `vol, a_ii, cB`. -/
theorem predictorBlock21_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol aii : ℝ} {cB : ι → ℝ} (hvol : vol ≠ 0) (haii : aii ≠ 0) (hcB : ∀ c, cB c ≠ 0) :
    (predictorBlock21 vol aii cB)⁻¹ = Matrix.diagonal (fun c ↦ (-(aii * vol * cB c))⁻¹) :=
  (predictorBlock21_isUnit hvol haii hcB).2

/-- Bottom-right block `M₄ = (1 / Δt) M_h + a_ii C_B - a_ii β₀ S_h` of the $\mathcal{Q}^0$
predictor algebraic system. -/
noncomputable def predictorBlock22 {ι : Type*} [DecidableEq ι]
    (vol dt aii β₀ : ℝ) (S : Matrix ι ι ℝ) (cB : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / dt) • massMatrixQ0 ι vol + aii • Matrix.diagonal (fun c ↦ vol * cB c) - (aii * β₀) • S

/-- Definitional unfolding of `predictorBlock22`. -/
theorem predictorBlock22_def {ι : Type*} [DecidableEq ι]
    (vol dt aii β₀ : ℝ) (S : Matrix ι ι ℝ) (cB : ι → ℝ) :
    predictorBlock22 vol dt aii β₀ S cB = (1 / dt) • massMatrixQ0 ι vol +
      aii • Matrix.diagonal (fun c ↦ vol * cB c) - (aii * β₀) • S := by rfl

/-- Full $2 \times 2$ block predictor system matrix `A(U)` for $\mathcal{Q}^0$ finite elements. -/
noncomputable def predictorMatrixQ0 {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (σ cB : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (predictorBlock11 vol dt aii α₀ S σ) (predictorBlock12 vol aii σ)
    (predictorBlock21 vol aii cB) (predictorBlock22 vol dt aii β₀ S cB)

/-- Definitional unfolding of `predictorMatrixQ0`. -/
theorem predictorMatrixQ0_def {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (σ cB : ι → ℝ) :
    predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB =
      Matrix.fromBlocks (predictorBlock11 vol dt aii α₀ S σ) (predictorBlock12 vol aii σ)
        (predictorBlock21 vol aii cB) (predictorBlock22 vol dt aii β₀ S cB) := by rfl

/-- Temperature-parameterized $\mathcal{Q}^0$ predictor matrix `A(T̃)` with
`σ c = absorptionCrossSection (z c) (T c)`. -/
noncomputable def predictorMatrixQ0OfTemp {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (z T cB : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  predictorMatrixQ0 vol dt aii α₀ β₀ S (fun c ↦ absorptionCrossSection (z c) (T c)) cB

/-- Definitional unfolding of `predictorMatrixQ0OfTemp`. -/
theorem predictorMatrixQ0OfTemp_def {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ β₀ : ℝ) (S : Matrix ι ι ℝ) (z T cB : ι → ℝ) :
    predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z T cB =
      predictorMatrixQ0 vol dt aii α₀ β₀ S (fun c ↦ absorptionCrossSection (z c) (T c)) cB := by rfl

/-- Corrector linear total-energy system matrix `(1 / Δt) M_h - a_ii γ₀ S_h`. -/
noncomputable def correctorQMatrixQ0 {ι : Type*} [DecidableEq ι]
    (vol dt aii γ₀ : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / dt) • massMatrixQ0 ι vol - (aii * γ₀) • S

/-- Definitional unfolding of `correctorQMatrixQ0`. -/
theorem correctorQMatrixQ0_def {ι : Type*} [DecidableEq ι] (vol dt aii γ₀ : ℝ) (S : Matrix ι ι ℝ) :
    correctorQMatrixQ0 vol dt aii γ₀ S = (1 / dt) • massMatrixQ0 ι vol - (aii * γ₀) • S := by rfl

/-- Corrector Picard radiation-energy system matrix `(1 / Δt) M_h - a_ii α₀ S_h + a_ii Λ_{h,T}`,
equal to `predictorBlock11`. -/
noncomputable def correctorEMatrixQ0 {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  predictorBlock11 vol dt aii α₀ S σ

/-- Definitional unfolding of `correctorEMatrixQ0`. -/
theorem correctorEMatrixQ0_def {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ) (σ : ι → ℝ) :
    correctorEMatrixQ0 vol dt aii α₀ S σ = predictorBlock11 vol dt aii α₀ S σ := by rfl

/-- Equivalence characterizing when a $2 \times 2$ block matrix `fromBlocks M₁ M₂ M₃ M₄` is a
Z-matrix: both diagonal blocks are Z-matrices and both off-diagonal blocks are entrywise
nonpositive. -/
theorem isZMatrix_fromBlocks_iff {m n R : Type*} [LE R] [Zero R]
    (M₁ : Matrix m m R) (M₂ : Matrix m n R) (M₃ : Matrix n m R) (M₄ : Matrix n n R) :
    (Matrix.fromBlocks M₁ M₂ M₃ M₄).IsZMatrix ↔
      M₁.IsZMatrix ∧ M₄.IsZMatrix ∧ (∀ i j, M₂ i j ≤ 0) ∧ (∀ i j, M₃ i j ≤ 0) := by
  rw [Matrix.isZMatrix_iff, Matrix.isZMatrix_iff, Matrix.isZMatrix_iff]
  refine ⟨fun h ↦ ⟨fun _ _ hij ↦ by simpa using h (Sum.inl_injective.ne hij),
      fun _ _ hij ↦ by simpa using h (Sum.inr_injective.ne hij),
      fun _ _ ↦ by simpa using h Sum.inl_ne_inr,
      fun _ _ ↦ by simpa using h Sum.inr_ne_inl⟩, ?_⟩
  rintro ⟨h1, h4, h2, h3⟩ (i | i) (j | j) hrc
  · simpa using h1 (ne_of_apply_ne Sum.inl hrc)
  · simpa using h2 i j
  · simpa using h3 i j
  · simpa using h4 (ne_of_apply_ne Sum.inr hrc)

private lemma predictorBlock11_eq_diag_add_smul {ι : Type*} [DecidableEq ι]
    (vol dt aii α₀ : ℝ) (S : Matrix ι ι ℝ) (σ : ι → ℝ) :
    predictorBlock11 vol dt aii α₀ S σ =
      Matrix.diagonal (fun c ↦ vol / dt + aii * vol * σ c) + (aii * α₀) • (-S) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [predictorBlock11_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply,
      absorptionMatrixQ0_apply, Matrix.diagonal_apply_eq, ite_true]; ring
  · simp only [predictorBlock11_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply, absorptionMatrixQ0_apply,
      Matrix.diagonal_apply_ne _ hij, ite_eq_right hij]; ring

private lemma predictorBlock22_eq_diag_add_smul {ι : Type*} [DecidableEq ι]
    (vol dt aii β₀ : ℝ) (S : Matrix ι ι ℝ) (cB : ι → ℝ) :
    predictorBlock22 vol dt aii β₀ S cB =
      Matrix.diagonal (fun c ↦ vol / dt + aii * vol * cB c) + (aii * β₀) • (-S) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [predictorBlock22_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply,
      Matrix.diagonal_apply_eq, ite_true]; ring
  · simp only [predictorBlock22_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply, Matrix.diagonal_apply_ne _ hij,
      ite_eq_right hij]; ring

private lemma correctorQMatrixQ0_eq_diag_add_smul {ι : Type*} [DecidableEq ι]
    (vol dt aii γ₀ : ℝ) (S : Matrix ι ι ℝ) :
    correctorQMatrixQ0 vol dt aii γ₀ S =
      Matrix.diagonal (fun _ ↦ vol / dt) + (aii * γ₀) • (-S) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [correctorQMatrixQ0_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply,
      Matrix.diagonal_apply_eq, ite_true]; ring
  · simp only [correctorQMatrixQ0_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, massMatrixQ0_apply, Matrix.diagonal_apply_ne _ hij,
      ite_eq_right hij]; ring

private lemma offDiagRowSum_diag_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (K : Matrix ι ι ℝ) (i : ι) :
    (Matrix.diagonal d + c • K).offDiagRowSum i = c * K.offDiagRowSum i := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm, zero_add,
    Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]

private lemma sum_norm_neg_smul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a vol : ℝ} (ha : 0 ≤ a) (hvol : 0 ≤ vol) {g : ι → ℝ} (hg : ∀ c, 0 ≤ g c) (i : ι) :
    ∑ j : ι, ‖(-a • Matrix.diagonal (fun c ↦ vol * g c)) i j‖ = a * vol * g i := by
  have hsingle : ∀ j : ι, ‖(-a • Matrix.diagonal (fun c ↦ vol * g c)) i j‖ =
      if j = i then a * vol * g i else 0 := fun j ↦ by
    by_cases hij : j = i
    · subst hij; rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, neg_mul,
        Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hvol,
        abs_of_nonneg (hg j), ite_eq_left rfl]; ring
    · rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ (Ne.symm hij),
        mul_zero, norm_zero, ite_eq_right hij]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma diag_add_smul_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {c : ℝ} {K : Matrix ι ι ℝ} (hc : 0 ≤ c)
    (hK_Z : K.IsZMatrix) (hK_diag : ∀ i, 0 ≤ K i i) (hK_dom : K.IsRowDiagDominant)
    (hd_pos : ∀ i, 0 < d i) : (Matrix.diagonal d + c • K).IsNonsingularMMatrix := by
  have hZ : (Matrix.diagonal d + c • K).IsZMatrix :=
    (Matrix.isZMatrix_diagonal d).add (hK_Z.smul_of_nonneg hc)
  have hdiag : ∀ i, 0 < (Matrix.diagonal d + c • K) i i := fun i ↦ by
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hd_pos i) (mul_nonneg hc (hK_diag i))
  have hdom : (Matrix.diagonal d + c • K).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]; intro i
    rw [offDiagRowSum_diag_add_smul d hc K i, Real.norm_of_nonneg (hdiag i).le,
      Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    have hk : K.offDiagRowSum i ≤ K i i := by simpa [Real.norm_of_nonneg (hK_diag i)] using hK_dom i
    linarith [hd_pos i, mul_le_mul_of_nonneg_left hk hc]
  exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

end BlockMatrices

/-! ### Predictor and Corrector M-Matrix Properties -/

section MainMMatrixTheorem

/-- Under nonnegative IMEX diagonal `0 ≤ a_ii`, `0 ≤ α₀, β₀`, `0 ≤ vol`, `0 ≤ σ`, `0 ≤ cB`, and
Z-matrix stiffness `-S`, the block predictor matrix `predictorMatrixQ0` is a Z-matrix. -/
theorem predictorMatrixQ0_isZMatrix {ι : Type*} [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 ≤ vol) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).IsZMatrix := by
  rw [predictorMatrixQ0_def, isZMatrix_fromBlocks_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [predictorBlock11_eq_diag_add_smul]
    exact (Matrix.isZMatrix_diagonal _).add (hKZ.smul_of_nonneg (mul_nonneg haii hα₀))
  · rw [predictorBlock22_eq_diag_add_smul]
    exact (Matrix.isZMatrix_diagonal _).add (hKZ.smul_of_nonneg (mul_nonneg haii hβ₀))
  · intro i j
    rw [predictorBlock12_def, Matrix.smul_apply, smul_eq_mul, absorptionMatrixQ0_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; linarith [mul_nonneg haii (mul_nonneg hvol (hσ i))]
    · rw [ite_eq_right hij, mul_zero]
  · intro i j
    rw [predictorBlock21_def, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; linarith [mul_nonneg haii (mul_nonneg hvol (hcB i))]
    · rw [ite_eq_right hij, mul_zero]

/-- Every diagonal entry of `predictorMatrixQ0` is bounded below by `vol / Δt > 0`. -/
theorem predictorMatrixQ0_diag_pos {ι : Type*} [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKdiag : ∀ c, 0 ≤ (-S) c c) (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) (x : ι ⊕ ι) :
    vol / dt ≤ predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB x x ∧
      0 < predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB x x := by
  have hvdt : 0 < vol / dt := div_pos hvol hdt
  cases x with
  | inl c =>
    have heq : predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB (Sum.inl c) (Sum.inl c) =
        vol / dt + aii * vol * σ c + (aii * α₀) * (-S) c c := by
      simp [predictorMatrixQ0_def, predictorBlock11_eq_diag_add_smul]
    have hge : vol / dt ≤ predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB (Sum.inl c) (Sum.inl c) := by
      rw [heq]; linarith [mul_nonneg (mul_nonneg haii hvol.le) (hσ c),
        mul_nonneg (mul_nonneg haii hα₀) (hKdiag c)]
    exact ⟨hge, hvdt.trans_le hge⟩
  | inr c =>
    have heq : predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB (Sum.inr c) (Sum.inr c) =
        vol / dt + aii * vol * cB c + (aii * β₀) * (-S) c c := by
      simp [predictorMatrixQ0_def, predictorBlock22_eq_diag_add_smul]
    have hge : vol / dt ≤ predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB (Sum.inr c) (Sum.inr c) := by
      rw [heq]; linarith [mul_nonneg (mul_nonneg haii hvol.le) (hcB c),
        mul_nonneg (mul_nonneg haii hβ₀) (hKdiag c)]
    exact ⟨hge, hvdt.trans_le hge⟩

/-- Every row of `predictorMatrixQ0` has diagonal-dominance margin at least `vol / Δt > 0`, and
hence `predictorMatrixQ0` is strictly row diagonally dominant. -/
theorem predictorMatrixQ0_rowDomMargin_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) (x : ι ⊕ ι) :
    vol / dt ≤ (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).rowDomMargin x := by
  rw [Matrix.rowDomMargin_def, predictorMatrixQ0_def]
  cases x with
  | inl c =>
    have hdiag_pos : 0 < predictorBlock11 vol dt aii α₀ S σ c c := by
      simpa [predictorMatrixQ0_def] using
        (predictorMatrixQ0_diag_pos hvol hdt haii hα₀ hβ₀ hKdiag hσ hcB (Sum.inl c)).2
    have hdiag_eq : predictorBlock11 vol dt aii α₀ S σ c c =
        vol / dt + aii * vol * σ c + (aii * α₀) * (-S) c c := by
      simp [predictorBlock11_eq_diag_add_smul]
    rw [Matrix.fromBlocks_apply₁₁, Matrix.offDiagRowSum_fromBlocks_inl,
      Real.norm_of_nonneg hdiag_pos.le, hdiag_eq,
      predictorBlock11_eq_diag_add_smul, offDiagRowSum_diag_add_smul _ (mul_nonneg haii hα₀),
      predictorBlock12_def, absorptionMatrixQ0_def, sum_norm_neg_smul_diagonal haii hvol.le hσ]
    have hk : (-S).offDiagRowSum c ≤ (-S) c c :=
      (hKdom c).trans_eq (Real.norm_of_nonneg (hKdiag c))
    linarith [mul_le_mul_of_nonneg_left hk (mul_nonneg haii hα₀)]
  | inr c =>
    have hdiag_pos : 0 < predictorBlock22 vol dt aii β₀ S cB c c := by
      simpa [predictorMatrixQ0_def] using
        (predictorMatrixQ0_diag_pos hvol hdt haii hα₀ hβ₀ hKdiag hσ hcB (Sum.inr c)).2
    have hdiag_eq : predictorBlock22 vol dt aii β₀ S cB c c =
        vol / dt + aii * vol * cB c + (aii * β₀) * (-S) c c := by
      simp [predictorBlock22_eq_diag_add_smul]
    rw [Matrix.fromBlocks_apply₂₂, Matrix.offDiagRowSum_fromBlocks_inr,
      Real.norm_of_nonneg hdiag_pos.le, hdiag_eq,
      predictorBlock22_eq_diag_add_smul, offDiagRowSum_diag_add_smul _ (mul_nonneg haii hβ₀),
      predictorBlock21_def, sum_norm_neg_smul_diagonal haii hvol.le hcB]
    have hk : (-S).offDiagRowSum c ≤ (-S) c c :=
      (hKdom c).trans_eq (Real.norm_of_nonneg (hKdiag c))
    linarith [mul_le_mul_of_nonneg_left hk (mul_nonneg haii hβ₀)]

/-- Strict row diagonal dominance of `predictorMatrixQ0`. -/
theorem predictorMatrixQ0_isStrictlyRowDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun x ↦
    (div_pos hvol hdt).trans_le
      (predictorMatrixQ0_rowDomMargin_ge hvol hdt haii hα₀ hβ₀ hKdiag hKdom hσ hcB x)

/-- P-matrix property of `predictorMatrixQ0`. -/
theorem predictorMatrixQ0_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    (predictorMatrixQ0_isStrictlyRowDiagDominant hvol hdt haii hα₀ hβ₀ hKdiag hKdom hσ hcB)
    fun x ↦ (predictorMatrixQ0_diag_pos hvol hdt haii hα₀ hβ₀ hKdiag hσ hcB x).2

/-- Under nonnegative IMEX diagonal `0 ≤ a_ii`, positive cell volume `vol` and time step `Δt`,
nonnegative penalization `α₀, β₀ ≥ 0`, nonnegative absorption and coupling `σ ≥ 0, cB ≥ 0`, and
Z-matrix weakly diagonally dominant stiffness `-S`, the $\mathcal{Q}^0$ predictor matrix
`predictorMatrixQ0` is a nonsingular M-matrix. -/
theorem predictorMatrixQ0_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨predictorMatrixQ0_isZMatrix hvol.le haii hα₀ hβ₀ hKZ hσ hcB,
      predictorMatrixQ0_isPMatrix hvol hdt haii hα₀ hβ₀ hKdiag hKdom hσ hcB⟩

/-- Inverse monotonicity of `predictorMatrixQ0` (`IsUnit` and entrywise `A⁻¹ ≥ 0`), so nonnegative
right-hand sides yield unique nonnegative solutions `(Etilde, Btilde)`. -/
theorem predictorMatrixQ0_isMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {σ cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0 vol dt aii α₀ β₀ S σ cB).IsMonotone :=
  (predictorMatrixQ0_isNonsingularMMatrix hvol hdt haii hα₀ hβ₀ hKZ hKdiag hKdom hσ hcB).isMonotone

/-- For `0 ≤ z` and physical temperature `0 < T̃` (guaranteeing well-defined `σ = z³ / T̃³ ≥ 0`
without division by zero), `predictorMatrixQ0OfTemp` is a nonsingular M-matrix and monotone. -/
theorem predictorMatrixQ0OfTemp_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {z Ttilde cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) (hcB : ∀ c, 0 ≤ cB c) :
    (predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde cB).IsNonsingularMMatrix ∧
      (predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde cB).IsMonotone := by
  have hσ : ∀ c, 0 ≤ absorptionCrossSection (z c) (Ttilde c) := fun c ↦
    absorptionCrossSection_nonneg (hz c) (hT c)
  have hM := predictorMatrixQ0_isNonsingularMMatrix hvol hdt haii hα₀ hβ₀ hKZ hKdiag hKdom hσ hcB
  exact ⟨hM, hM.isMonotone⟩

/-- Specialization of `predictorMatrixQ0OfTemp` to a positive predictor `B̃ > 0` with
`T̃ = B̃^{1/4}`. -/
theorem predictorMatrixQ0OfTemp_fourth_root_isNonsingularMMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {z Btilde : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hz : ∀ c, 0 ≤ z c) (hB : ∀ c, 0 < Btilde c) :
    let Ttilde : ι → ℝ := fun c ↦ Btilde c ^ ((1 : ℝ) / 4)
    (predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde
        (fun c ↦ 4 * (z c) ^ 3)).IsNonsingularMMatrix ∧
      (predictorMatrixQ0OfTemp vol dt aii α₀ β₀ S z Ttilde
        (fun c ↦ (z c) ^ 3)).IsNonsingularMMatrix :=
  ⟨(predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt haii hα₀ hβ₀ hKZ hKdiag hKdom hz
      (fun c ↦ Real.rpow_pos_of_pos (hB c) _)
      (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))).1,
   (predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt haii hα₀ hβ₀ hKZ hKdiag hKdom hz
      (fun c ↦ Real.rpow_pos_of_pos (hB c) _) (fun c ↦ pow_nonneg (hz c) 3)).1⟩

/-- Concrete 1D periodic $\mathcal{Q}^0$ specialization of the predictor M-matrix property. -/
theorem predictorMatrixQ0Periodic1D_isNonsingularMMatrix (N : ℕ) [NeZero N]
    {hx dt aii α₀ β₀ : ℝ} {z Ttilde : ZMod N → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) :
    let A4 := predictorMatrixQ0OfTemp hx dt aii α₀ β₀
      (stiffnessQ0Periodic1D N hx) z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    let A1 := predictorMatrixQ0OfTemp hx dt aii α₀ β₀
      (stiffnessQ0Periodic1D N hx) z Ttilde (fun c ↦ (z c) ^ 3)
    A4.IsNonsingularMMatrix ∧ A4.IsMonotone ∧ A1.IsNonsingularMMatrix ∧ A1.IsMonotone := by
  intro A4 A1
  have h4 := predictorMatrixQ0OfTemp_isNonsingularMMatrix
    (cB := fun c ↦ 4 * (z c) ^ 3) hhx hdt haii hα₀ hβ₀
    (isZMatrix_neg_stiffnessQ0Periodic1D N hhx) (neg_stiffnessQ0Periodic1D_diag_nonneg N hhx)
    (isRowDiagDominant_neg_stiffnessQ0Periodic1D N hhx)
    hz hT (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))
  have h1 := predictorMatrixQ0OfTemp_isNonsingularMMatrix
    (cB := fun c ↦ (z c) ^ 3) hhx hdt haii hα₀ hβ₀
    (isZMatrix_neg_stiffnessQ0Periodic1D N hhx) (neg_stiffnessQ0Periodic1D_diag_nonneg N hhx)
    (isRowDiagDominant_neg_stiffnessQ0Periodic1D N hhx) hz hT (fun c ↦ pow_nonneg (hz c) 3)
  exact ⟨h4.1, h4.2, h1.1, h1.2⟩

/-- Concrete 1D homogeneous Neumann $\mathcal{Q}^0$ specialization of the predictor M-matrix
property. -/
theorem predictorMatrixQ0Neumann1D_isNonsingularMMatrix (N : ℕ)
    {hx dt aii α₀ β₀ : ℝ} {z Ttilde : Fin N → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) :
    let A4 := predictorMatrixQ0OfTemp hx dt aii α₀ β₀
      (stiffnessQ0Neumann1D N hx) z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    let A1 := predictorMatrixQ0OfTemp hx dt aii α₀ β₀
      (stiffnessQ0Neumann1D N hx) z Ttilde (fun c ↦ (z c) ^ 3)
    A4.IsNonsingularMMatrix ∧ A4.IsMonotone ∧ A1.IsNonsingularMMatrix ∧ A1.IsMonotone := by
  intro A4 A1
  have h4 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ 4 * (z c) ^ 3)
    hhx hdt haii hα₀ hβ₀ (isZMatrix_neg_stiffnessQ0Neumann1D N hhx)
    (neg_stiffnessQ0Neumann1D_diag_nonneg N hhx) (isRowDiagDominant_neg_stiffnessQ0Neumann1D N hhx)
    hz hT (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))
  have h1 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ (z c) ^ 3)
    hhx hdt haii hα₀ hβ₀ (isZMatrix_neg_stiffnessQ0Neumann1D N hhx)
    (neg_stiffnessQ0Neumann1D_diag_nonneg N hhx) (isRowDiagDominant_neg_stiffnessQ0Neumann1D N hhx)
    hz hT (fun c ↦ pow_nonneg (hz c) 3)
  exact ⟨h4.1, h4.2, h1.1, h1.2⟩

/-- Concrete 2D periodic $\mathcal{Q}^0$ specialization of the predictor M-matrix property. -/
theorem predictorMatrixQ0Periodic2D_isNonsingularMMatrix (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {hx hy dt aii α₀ β₀ : ℝ} {z Ttilde : ZMod Nx × ZMod Ny → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) :
    let A4 := predictorMatrixQ0OfTemp (hx * hy) dt aii α₀ β₀
      (stiffnessQ0Periodic2D Nx Ny hx hy) z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    let A1 := predictorMatrixQ0OfTemp (hx * hy) dt aii α₀ β₀
      (stiffnessQ0Periodic2D Nx Ny hx hy) z Ttilde (fun c ↦ (z c) ^ 3)
    A4.IsNonsingularMMatrix ∧ A4.IsMonotone ∧ A1.IsNonsingularMMatrix ∧ A1.IsMonotone := by
  intro A4 A1
  have hKZ := isZMatrix_neg_stiffnessQ0Periodic2D Nx Ny hhx hhy
  have hKd := neg_stiffnessQ0Periodic2D_diag_nonneg Nx Ny hhx hhy
  have hKdom := isRowDiagDominant_neg_stiffnessQ0Periodic2D Nx Ny hhx hhy
  have h4 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ 4 * (z c) ^ 3)
    (mul_pos hhx hhy) hdt haii hα₀ hβ₀ hKZ hKd hKdom hz hT
    (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))
  have h1 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ (z c) ^ 3)
    (mul_pos hhx hhy) hdt haii hα₀ hβ₀ hKZ hKd hKdom hz hT (fun c ↦ pow_nonneg (hz c) 3)
  exact ⟨h4.1, h4.2, h1.1, h1.2⟩

/-- Concrete 2D homogeneous Neumann $\mathcal{Q}^0$ specialization of the predictor M-matrix
property. -/
theorem predictorMatrixQ0Neumann2D_isNonsingularMMatrix (Nx Ny : ℕ)
    {hx hy dt aii α₀ β₀ : ℝ} {z Ttilde : Fin Nx × Fin Ny → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) :
    let A4 := predictorMatrixQ0OfTemp (hx * hy) dt aii α₀ β₀
      (stiffnessQ0Neumann2D Nx Ny hx hy) z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    let A1 := predictorMatrixQ0OfTemp (hx * hy) dt aii α₀ β₀
      (stiffnessQ0Neumann2D Nx Ny hx hy) z Ttilde (fun c ↦ (z c) ^ 3)
    A4.IsNonsingularMMatrix ∧ A4.IsMonotone ∧ A1.IsNonsingularMMatrix ∧ A1.IsMonotone := by
  intro A4 A1
  have hKZ := isZMatrix_neg_stiffnessQ0Neumann2D Nx Ny hhx hhy
  have hKd := neg_stiffnessQ0Neumann2D_diag_nonneg Nx Ny hhx hhy
  have hKdom := isRowDiagDominant_neg_stiffnessQ0Neumann2D Nx Ny hhx hhy
  have h4 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ 4 * (z c) ^ 3)
    (mul_pos hhx hhy) hdt haii hα₀ hβ₀ hKZ hKd hKdom hz hT
    (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))
  have h1 := predictorMatrixQ0OfTemp_isNonsingularMMatrix (cB := fun c ↦ (z c) ^ 3)
    (mul_pos hhx hhy) hdt haii hα₀ hβ₀ hKZ hKd hKdom hz hT (fun c ↦ pow_nonneg (hz c) 3)
  exact ⟨h4.1, h4.2, h1.1, h1.2⟩

/-- Stage specialization of `predictorMatrixQ0OfTemp` across `imexOrder1Tableau`,
`imexOrder2Tableau`, and `imexOrder3Tableau`: every stage has nonnegative implicit diagonal
`a_{ii}`, so `predictorMatrixQ0OfTemp` is a nonsingular M-matrix on every Z-matrix weakly
diagonally dominant $\mathcal{Q}^0$ grid. -/
theorem predictorMatrixQ0_tableaux_stage_isNonsingularMMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt α₀ β₀ : ℝ} {S : Matrix ι ι ℝ} {z Ttilde cB : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hz : ∀ c, 0 ≤ z c) (hT : ∀ c, 0 < Ttilde c) (hcB : ∀ c, 0 ≤ cB c) :
    (∀ i : Fin 2, (predictorMatrixQ0OfTemp vol dt
        (imexOrder1Tableau.implicit.matrix i i) α₀ β₀ S z Ttilde cB).IsNonsingularMMatrix) ∧
      (∀ i : Fin 3, (predictorMatrixQ0OfTemp vol dt
        (imexOrder2Tableau.implicit.matrix i i) α₀ β₀ S z Ttilde cB).IsNonsingularMMatrix) ∧
      (∀ i : Fin 5, (predictorMatrixQ0OfTemp vol dt
        (imexOrder3Tableau.implicit.matrix i i) α₀ β₀ S z Ttilde cB).IsNonsingularMMatrix) :=
  ⟨fun i ↦ (predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt
      (imexOrder1Tableau_implicit_diag_nonneg i) hα₀ hβ₀ hKZ hKdiag hKdom hz hT hcB).1,
   fun i ↦ (predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt
      (imexOrder2Tableau_implicit_diag_nonneg i) hα₀ hβ₀ hKZ hKdiag hKdom hz hT hcB).1,
   fun i ↦ (predictorMatrixQ0OfTemp_isNonsingularMMatrix hvol hdt
      (imexOrder3Tableau_implicit_diag_nonneg i) hα₀ hβ₀ hKZ hKdiag hKdom hz hT hcB).1⟩

/-- The corrector total-energy matrix `correctorQMatrixQ0` is a nonsingular M-matrix and monotone
whenever `0 < vol, 0 < dt, 0 ≤ a_ii, 0 ≤ γ₀` and `-S` is a weakly diagonally dominant Z-matrix
with nonnegative diagonal. -/
theorem correctorQMatrixQ0_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii γ₀ : ℝ} {S : Matrix ι ι ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hγ₀ : 0 ≤ γ₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant) :
    (correctorQMatrixQ0 vol dt aii γ₀ S).IsNonsingularMMatrix ∧
      (correctorQMatrixQ0 vol dt aii γ₀ S).IsMonotone := by
  rw [correctorQMatrixQ0_eq_diag_add_smul]
  have hM := diag_add_smul_isNonsingularMMatrix (mul_nonneg haii hγ₀) hKZ hKdiag hKdom
    fun _ ↦ div_pos hvol hdt
  exact ⟨hM, hM.isMonotone⟩

/-- The corrector Picard radiation matrix `correctorEMatrixQ0` is a nonsingular M-matrix and
monotone whenever `0 < vol, 0 < dt, 0 ≤ a_ii, 0 ≤ α₀, 0 ≤ σ` and `-S` is a weakly diagonally
dominant Z-matrix with nonnegative diagonal. -/
theorem correctorEMatrixQ0_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii α₀ : ℝ} {S : Matrix ι ι ℝ} {σ : ι → ℝ}
    (hvol : 0 < vol) (hdt : 0 < dt) (haii : 0 ≤ aii) (hα₀ : 0 ≤ α₀)
    (hKZ : (-S).IsZMatrix) (hKdiag : ∀ c, 0 ≤ (-S) c c) (hKdom : (-S).IsRowDiagDominant)
    (hσ : ∀ c, 0 ≤ σ c) :
    (correctorEMatrixQ0 vol dt aii α₀ S σ).IsNonsingularMMatrix ∧
      (correctorEMatrixQ0 vol dt aii α₀ S σ).IsMonotone := by
  rw [correctorEMatrixQ0_def, predictorBlock11_eq_diag_add_smul]
  have hM := diag_add_smul_isNonsingularMMatrix (mul_nonneg haii hα₀) hKZ hKdiag hKdom
    fun c ↦ add_pos_of_pos_of_nonneg (div_pos hvol hdt)
      (mul_nonneg (mul_nonneg haii hvol.le) (hσ c))
  exact ⟨hM, hM.isMonotone⟩

end MainMMatrixTheorem

/-! ### Source-Discrepancy Counterexamples, Sharpness, and Intended-Domain Witnesses -/

section CounterexamplesAndWitnesses

/-- Sign-reversal witness: if the predictor `B`-equation right-hand side is assembled with the
reversed-sign term `z³ (B - E)` (putting `+a_ii Z_h` instead of `-a_ii Z_h` into the bottom-left
block `M₃`), the resulting matrix has a strictly positive off-diagonal entry `+a_ii vol cB c`
whenever `0 < a_ii, 0 < vol, 0 < cB c`, failing `IsZMatrix`, `IsMMatrix`, and
`IsNonsingularMMatrix`. -/
theorem predictorSignTypo_not_isZMatrix_witness :
    let M₁ := predictorBlock11 (ι := ZMod 2) 1 1 1 1 (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1)
    let M₂ := predictorBlock12 (ι := ZMod 2) 1 1 (fun _ ↦ 1)
    let M₃Typo := (1 : ℝ) • atomicMatrixQ0 (ι := ZMod 2) 1 (fun _ ↦ 1)
    let M₄ := predictorBlock22 (ι := ZMod 2) 1 1 1 1 (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1)
    let ATypo := Matrix.fromBlocks M₁ M₂ M₃Typo M₄
    (0 : ℝ) < ATypo (Sum.inr 0) (Sum.inl 0) ∧
      ¬ ATypo.IsZMatrix ∧ ¬ ATypo.IsMMatrix ∧ ¬ ATypo.IsNonsingularMMatrix := by
  intro M₁ M₂ M₃Typo M₄ ATypo
  have hentry : ATypo (Sum.inr 0) (Sum.inl 0) = 1 := by simp [ATypo, M₃Typo, atomicMatrixQ0_apply]
  have hnotZ : ¬ ATypo.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos (Sum.inr_ne_inl (a := (0 : ZMod 2)) (b := (0 : ZMod 2)))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness in `0 ≤ a_ii`: when an IMEX tableau has a negative implicit diagonal entry
`a_ii = -1 < 0`, `predictorMatrixQ0` fails `IsZMatrix`, `IsMMatrix`, and `IsNonsingularMMatrix`
even when all other hypotheses hold. -/
theorem predictorNegAii_not_isZMatrix_witness :
    let A := predictorMatrixQ0 (ι := ZMod 2) 1 1 (-1) 1 1
      (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1) (fun _ ↦ 4)
    (0 : ℝ) < A (Sum.inl 0) (Sum.inr 0) ∧
      ¬ A.IsZMatrix ∧ ¬ A.IsMMatrix ∧ ¬ A.IsNonsingularMMatrix := by
  intro A
  have hentry : A (Sum.inl 0) (Sum.inr 0) = 1 := by
    simp [A, predictorMatrixQ0_def, predictorBlock12_def, absorptionMatrixQ0_apply]
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos (Sum.inl_ne_inr (a := (0 : ZMod 2)) (b := (0 : ZMod 2)))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness in `0 ≤ α₀`: when the linear diffusion stabilization weight is negative (`α₀ = -1`),
`predictorMatrixQ0` has a strictly positive off-diagonal entry in `M₁` and fails `IsZMatrix`,
`IsMMatrix`, and `IsNonsingularMMatrix`. -/
theorem predictorNegAlpha_not_isZMatrix_witness :
    let A := predictorMatrixQ0 (ι := ZMod 2) 1 1 1 (-1) 1
      (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1) (fun _ ↦ 4)
    (0 : ℝ) < A (Sum.inl 0) (Sum.inl 1) ∧
      ¬ A.IsZMatrix ∧ ¬ A.IsMMatrix ∧ ¬ A.IsNonsingularMMatrix := by
  intro A
  have hstiff01 : (-stiffnessQ0Periodic1D 2 1) (0 : ZMod 2) 1 = -2 := by
    simp only [stiffnessQ0Periodic1D_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply,
      ite_eq_right (by decide : (1 : ZMod 2) ≠ 0),
      ite_eq_left (by decide : (1 : ZMod 2) = 0 - 1)]
    norm_num
  have hentry : A (Sum.inl 0) (Sum.inl 1) = 2 := by
    simp only [A, predictorMatrixQ0_def, Matrix.fromBlocks_apply₁₁,
      predictorBlock11_eq_diag_add_smul, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : ZMod 2) ≠ 1), zero_add,
      Matrix.smul_apply, smul_eq_mul, hstiff01]
    norm_num
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos
      (Sum.inl_injective.ne (by decide : (0 : ZMod 2) ≠ 1))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness in `0 ≤ β₀`: when the `B`-equation linear diffusion stabilization weight is negative
(`β₀ = -1`), `predictorMatrixQ0` has a strictly positive off-diagonal entry in `M₄` and fails
`IsZMatrix`, `IsMMatrix`, and `IsNonsingularMMatrix`. -/
theorem predictorNegBeta_not_isZMatrix_witness :
    let A := predictorMatrixQ0 (ι := ZMod 2) 1 1 1 1 (-1)
      (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1) (fun _ ↦ 4)
    (0 : ℝ) < A (Sum.inr 0) (Sum.inr 1) ∧
      ¬ A.IsZMatrix ∧ ¬ A.IsMMatrix ∧ ¬ A.IsNonsingularMMatrix := by
  intro A
  have hstiff01 : (-stiffnessQ0Periodic1D 2 1) (0 : ZMod 2) 1 = -2 := by
    simp only [stiffnessQ0Periodic1D_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply,
      ite_eq_right (by decide : (1 : ZMod 2) ≠ 0),
      ite_eq_left (by decide : (1 : ZMod 2) = 0 - 1)]
    norm_num
  have hentry : A (Sum.inr 0) (Sum.inr 1) = 2 := by
    simp only [A, predictorMatrixQ0_def, Matrix.fromBlocks_apply₂₂,
      predictorBlock22_eq_diag_add_smul, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ (by decide : (0 : ZMod 2) ≠ 1), zero_add,
      Matrix.smul_apply, smul_eq_mul, hstiff01]
    norm_num
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos
      (Sum.inr_injective.ne (by decide : (0 : ZMod 2) ≠ 1))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness in `0 ≤ z`: when atomic mass number is negative (`z = -1 < 0`) at positive
temperature `T̃ = 1`, `σ(-1, 1) = -1 < 0` produces a positive off-diagonal entry in `M₂` so
`predictorMatrixQ0OfTemp` fails `IsZMatrix`, `IsMMatrix`, and `IsNonsingularMMatrix`. -/
theorem predictorNegZ_not_isZMatrix_witness :
    let A := predictorMatrixQ0OfTemp (ι := ZMod 2) 1 1 1 1 1
      (stiffnessQ0Periodic1D 2 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ -4)
    (0 : ℝ) < A (Sum.inl 0) (Sum.inr 0) ∧
      ¬ A.IsZMatrix ∧ ¬ A.IsMMatrix ∧ ¬ A.IsNonsingularMMatrix := by
  intro A
  have hentry : A (Sum.inl 0) (Sum.inr 0) = 1 := by
    simp [A, predictorMatrixQ0OfTemp_def, predictorMatrixQ0_def, predictorBlock12_def,
      absorptionMatrixQ0_apply, absorptionCrossSection_def]; norm_num
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos (Sum.inl_ne_inr (a := (0 : ZMod 2)) (b := (0 : ZMod 2)))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness in `0 < T̃`: when a temperature cell has `T̃ = -1 < 0`, `σ(1, -1) = -1 < 0`,
producing a positive off-diagonal entry in `M₂` so `predictorMatrixQ0OfTemp` fails `IsZMatrix`,
`IsMMatrix`, and `IsNonsingularMMatrix`. -/
theorem predictorNegTemp_not_isZMatrix_witness :
    let A := predictorMatrixQ0OfTemp (ι := ZMod 2) 1 1 1 1 1
      (stiffnessQ0Periodic1D 2 1) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 4)
    (0 : ℝ) < A (Sum.inl 0) (Sum.inr 0) ∧
      ¬ A.IsZMatrix ∧ ¬ A.IsMMatrix ∧ ¬ A.IsNonsingularMMatrix := by
  intro A
  have hentry : A (Sum.inl 0) (Sum.inr 0) = 1 := by
    simp [A, predictorMatrixQ0OfTemp_def, predictorMatrixQ0_def, predictorBlock12_def,
      absorptionMatrixQ0_apply, absorptionCrossSection_def]; norm_num
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    linarith [hentry, hZ.offDiag_nonpos (Sum.inl_ne_inr (a := (0 : ZMod 2)) (b := (0 : ZMod 2)))]
  exact ⟨by linarith [hentry], hnotZ, fun hM ↦ hnotZ hM.isZMatrix, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Factor `4` omission witness in `predictorMatrixQ0`: for nonzero `a_ii, vol, z c`, the
predictor block entry `(Sum.inr c, Sum.inl c)` under `4 z³` differs strictly from that under `z³`.
-/
theorem predictorAtomicScale_discrepancy_witness {ι : Type*} [DecidableEq ι]
    {vol dt aii α₀ β₀ : ℝ} (hvol : vol ≠ 0) (haii : aii ≠ 0) (S : Matrix ι ι ℝ)
    (σ z : ι → ℝ) {c : ι} (hz : z c ≠ 0) :
    predictorMatrixQ0 vol dt aii α₀ β₀ S σ (fun k ↦ 4 * (z k) ^ 3) (Sum.inr c) (Sum.inl c) ≠
      predictorMatrixQ0 vol dt aii α₀ β₀ S σ (fun k ↦ (z k) ^ 3) (Sum.inr c) (Sum.inl c) := by
  simp only [predictorMatrixQ0_def, Matrix.fromBlocks_apply₂₁, predictorBlock21_def,
    Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, neg_mul]
  intro h
  have hdiff : (3 : ℝ) * (aii * (vol * (z c) ^ 3)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h3 | hrem
  · norm_num at h3
  · exact (mul_ne_zero haii (mul_ne_zero hvol (pow_ne_zero 3 hz))) hrem

/-- Concrete intended-domain non-vacuity witness on a 1D periodic 2-cell grid (`ZMod 2`):
with `hx = 1`, `Δt = 1 / 2`, `a_ii = 1` (stage 1 of `imexOrder1Tableau`), `α₀ = 1`, `β₀ = 1`,
`z = ![1, 2]`, `T̃ = ![1, 1]`, the full `4 × 4` block matrix `predictorMatrixQ0OfTemp` satisfies
`IsZMatrix`, `IsStrictlyRowDiagDominant`, `IsPMatrix`, `IsNonsingularMMatrix`, `IsMonotone`,
`0 < det`, `IsUnit`, entrywise `A⁻¹ ≥ 0`, and invertible Schur complement block `M₃`. -/
theorem witness_theorem1_periodic1D_two :
    let z : ZMod 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let Ttilde : ZMod 2 → ℝ := fun _ ↦ 1
    let aii := imexOrder1Tableau.implicit.matrix 1 1
    let A := predictorMatrixQ0OfTemp 1 (1 / 2) aii 1 1 (stiffnessQ0Periodic1D 2 1)
      z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    A.IsZMatrix ∧ A.IsStrictlyRowDiagDominant ∧ A.IsPMatrix ∧
      A.IsNonsingularMMatrix ∧ A.IsMonotone ∧ 0 < A.det ∧ IsUnit A ∧
      (∀ r c, 0 ≤ A⁻¹ r c) ∧ A (Sum.inl 0) (Sum.inl 1) < 0 ∧
      A (Sum.inr 0) (Sum.inl 0) = -4 ∧
      IsUnit (predictorBlock21 1 aii (fun c ↦ 4 * (z c) ^ 3)) := by
  intro z Ttilde aii A
  have haii : aii = 1 := by simp [aii, imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  have haii_nn : 0 ≤ aii := by rw [haii]; exact zero_le_one
  have hz : ∀ c, 0 ≤ z c := fun c ↦ by dsimp [z]; split_ifs <;> norm_num
  have hT : ∀ c, 0 < Ttilde c := fun _ ↦ one_pos
  have h1d := predictorMatrixQ0Periodic1D_isNonsingularMMatrix 2 (hx := (1 : ℝ))
    (dt := (1 / 2 : ℝ)) (aii := aii) one_pos (by norm_num) haii_nn one_pos.le one_pos.le hz hT
  have hdom : A.IsStrictlyRowDiagDominant :=
    predictorMatrixQ0_isStrictlyRowDiagDominant one_pos (by norm_num) haii_nn
      one_pos.le one_pos.le (neg_stiffnessQ0Periodic1D_diag_nonneg 2 one_pos)
      (isRowDiagDominant_neg_stiffnessQ0Periodic1D 2 one_pos)
      (fun c ↦ absorptionCrossSection_nonneg (hz c) (hT c))
      (fun c ↦ mul_nonneg (by norm_num) (pow_nonneg (hz c) 3))
  have hstiff01 : (-stiffnessQ0Periodic1D 2 1) (0 : ZMod 2) 1 = -2 := by
    simp only [stiffnessQ0Periodic1D_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply,
      ite_eq_right (by decide : (1 : ZMod 2) ≠ 0),
      ite_eq_left (by decide : (1 : ZMod 2) = 0 - 1)]; norm_num
  have hA01 : A (Sum.inl 0) (Sum.inl 1) = -2 := by
    simp [A, predictorMatrixQ0OfTemp_def, predictorMatrixQ0_def, predictorBlock11_eq_diag_add_smul,
      haii, hstiff01]
  have hA_inr0 : A (Sum.inr 0) (Sum.inl 0) = -4 := by
    simp [A, predictorMatrixQ0OfTemp_def, predictorMatrixQ0_def, predictorBlock21_def, haii, z]
  have hu21 : IsUnit (predictorBlock21 1 aii (fun c ↦ 4 * (z c) ^ 3)) :=
    (predictorBlock21_isUnit one_ne_zero (by rw [haii]; exact one_ne_zero) fun c ↦ by
      dsimp [z]; split_ifs <;> norm_num).1
  exact ⟨h1d.1.isZMatrix, hdom, h1d.1.isPMatrix, h1d.1, h1d.2.1, h1d.1.det_pos, h1d.1.isUnit,
    h1d.2.1.inv_apply_nonneg, by linarith [hA01], hA_inr0, hu21⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2401_15941
