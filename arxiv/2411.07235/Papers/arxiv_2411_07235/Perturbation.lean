module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Antti Lehikoinen, Anouar
   Belahcen, "Circulating Currents in Electric Machines: Positive Impact of The End Windings
   Length on Losses", arXiv:2411.07235 (v1), https://arxiv.org/abs/2411.07235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07235.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# General Block-Bordered System Inverse and Off-Diagonal Impedance Perturbation

Invertibility, Schur-complement inverse formulas, and continuity under off-diagonal impedance
perturbations for the general (non-diagonal) hybrid circuit–FEM block-bordered linear system,
formalized under standard Lean axioms from Section 2 and the Section 4 Summary of El Hajji,
Lehikoinen, and Belahcen (*Circulating Currents in Electric Machines: Positive Impact of The End
Windings Length on Losses*, `arXiv:2411.07235v1`).

## Main declarations

* **Total network admittance and general bordered inverse**: `totalAdmittance`,
  `totalAdmittance_def`, `totalAdmittance_eq_sum`, `schurComplementScalar_harmonicSystemMatrix`,
  `det_harmonicSystemMatrix`, `isUnit_harmonicSystemMatrix_det`, `generalHarmonicSystemInv`,
  `generalHarmonicSystemInv_def`, `inv_harmonicSystemMatrix_eq_generalHarmonicSystemInv`,
  `inv_harmonicSystemMatrix_of_isSymm`, `harmonicSystem_mulVec_unique_of_isUnit_det`.
* **Continuity of matrix inversion and impedance perturbation convergence**:
  `continuousAt_matrix_inv`, `continuous_harmonicSystemMatrix`,
  `continuousAt_harmonicSystemMatrix_inv`, `eventually_isUnit_harmonicSystemMatrix_det`,
  `tendsto_harmonicSystem_inv_mulVec`, `tendsto_multiHarmonic_solution_of_tendsto_impedance`,
  `tendsto_hybridSystem_solution_of_tendsto_impedance`,
  `tendsto_multiHarmonic_solution_of_tendsto_diagonal`.

## Source correspondence

Corresponds to `Doc_CC_EW.tex` (`arXiv:2411.07235v1`):

* Section 2, `\label{Xk}` and `\label{HM}` ($\mathbf{A}_k \cdot \mathbf{X}_k = \mathbf{B}_k$
  and $\mathbf{A} \cdot \mathbf{X} = \mathbf{B}$): `totalAdmittance`, `det_harmonicSystemMatrix`,
  `isUnit_harmonicSystemMatrix_det`, `generalHarmonicSystemInv`,
  `inv_harmonicSystemMatrix_eq_generalHarmonicSystemInv`, `inv_harmonicSystemMatrix_of_isSymm`,
  `harmonicSystem_mulVec_unique_of_isUnit_det`.
* Section 4, Summary (generalization from diagonal impedance matrices to impedance matrices with
  negligible off-diagonal entries via continuity of matrix inversion): `continuousAt_matrix_inv`,
  `continuous_harmonicSystemMatrix`, `continuousAt_harmonicSystemMatrix_inv`,
  `eventually_isUnit_harmonicSystemMatrix_det`, `tendsto_harmonicSystem_inv_mulVec`,
  `tendsto_multiHarmonic_solution_of_tendsto_impedance`,
  `tendsto_hybridSystem_solution_of_tendsto_impedance`,
  `tendsto_multiHarmonic_solution_of_tendsto_diagonal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07235

/-! ### 1. General Block-Bordered System Invertibility and Schur Inverse -/

section GeneralBorderedInverse

/-- Total network admittance `(1, ..., 1)ᵀ ⬝ (ZA⁻¹ *ᵥ (1, ..., 1))` of a general phase impedance
matrix `ZA`. -/
def totalAdmittance {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) : ℂ :=
  (fun _ : Fin Nsh ↦ (1 : ℂ)) ⬝ᵥ (ZA⁻¹ *ᵥ fun _ : Fin Nsh ↦ (1 : ℂ))

/-- Definitional equation for `totalAdmittance`. -/
theorem totalAdmittance_def {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    totalAdmittance ZA =
      (fun _ : Fin Nsh ↦ (1 : ℂ)) ⬝ᵥ (ZA⁻¹ *ᵥ fun _ : Fin Nsh ↦ (1 : ℂ)) := rfl

/-- Sum-of-entries expansion `totalAdmittance ZA = ∑ i, ∑ j, ZA⁻¹ i j`. -/
theorem totalAdmittance_eq_sum {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    totalAdmittance ZA = ∑ i : Fin Nsh, ∑ j : Fin Nsh, ZA⁻¹ i j := by
  simp [totalAdmittance_def, dotProduct, Matrix.mulVec]

/-- The scalar Schur complement of `ZA` in `harmonicSystemMatrix ZA` is `-totalAdmittance ZA`. -/
theorem schurComplementScalar_harmonicSystemMatrix {Nsh : ℕ}
    (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    Matrix.schurComplementScalar ZA (fun _ ↦ 1) 0 = -totalAdmittance ZA := by
  rw [Matrix.schurComplementScalar_def, totalAdmittance_def, zero_sub]

/-- Determinant factorization `(harmonicSystemMatrix ZA).det = -(ZA.det * totalAdmittance ZA)`
whenever `ZA.det` is a unit. -/
theorem det_harmonicSystemMatrix {Nsh : ℕ} {ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hdet : IsUnit ZA.det) :
    (harmonicSystemMatrix ZA).det = -(ZA.det * totalAdmittance ZA) := by
  rw [harmonicSystemMatrix_def, Matrix.det_blockBorder hdet,
    schurComplementScalar_harmonicSystemMatrix, mul_neg]

/-- `harmonicSystemMatrix ZA` has unit determinant whenever `ZA.det` is a unit and
`totalAdmittance ZA ≠ 0`. -/
theorem isUnit_harmonicSystemMatrix_det {Nsh : ℕ} {ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hdet : IsUnit ZA.det) (hadm : totalAdmittance ZA ≠ 0) :
    IsUnit (harmonicSystemMatrix ZA).det := by
  rw [det_harmonicSystemMatrix hdet]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hdet.ne_zero hadm))

/-- Explicit block-bordered inverse of `harmonicSystemMatrix ZA` for a general (not necessarily
diagonal or symmetric) phase impedance matrix `ZA`. -/
def generalHarmonicSystemInv {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    Matrix (Fin Nsh ⊕ Unit) (Fin Nsh ⊕ Unit) ℂ :=
  Matrix.blockBorderInv ZA (fun _ ↦ 1) (-totalAdmittance ZA)

/-- Definitional equation for `generalHarmonicSystemInv`. -/
theorem generalHarmonicSystemInv_def {Nsh : ℕ} (ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ) :
    generalHarmonicSystemInv ZA =
      Matrix.blockBorderInv ZA (fun _ ↦ 1) (-totalAdmittance ZA) := rfl

/-- General block-bordered inverse identity `(harmonicSystemMatrix ZA)⁻¹ =
generalHarmonicSystemInv ZA` when `IsUnit ZA.det` and `totalAdmittance ZA ≠ 0`. -/
theorem inv_harmonicSystemMatrix_eq_generalHarmonicSystemInv {Nsh : ℕ}
    {ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ} (hdet : IsUnit ZA.det)
    (hadm : totalAdmittance ZA ≠ 0) :
    (harmonicSystemMatrix ZA)⁻¹ = generalHarmonicSystemInv ZA := by
  have hzero :
      -totalAdmittance ZA + (fun _ : Fin Nsh ↦ (1 : ℂ)) ⬝ᵥ (ZA⁻¹ *ᵥ fun _ ↦ 1) = 0 := by
    rw [← totalAdmittance_def, neg_add_cancel]
  have hinv :=
    Matrix.inv_blockBorder_schur hdet (fun _ : Fin Nsh ↦ (1 : ℂ)) (neg_ne_zero.mpr hadm)
  rw [hzero, ← harmonicSystemMatrix_def, ← generalHarmonicSystemInv_def] at hinv
  exact hinv

/-- Symmetric specialization of the inverse of `harmonicSystemMatrix ZA` when `ZA` is complex
symmetric (`ZAᵀ = ZA`), as holds for `phaseImpedanceMatrix RA LA ω k`. -/
theorem inv_harmonicSystemMatrix_of_isSymm {Nsh : ℕ} {ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ZA.IsSymm) (hdet : IsUnit ZA.det) (hadm : totalAdmittance ZA ≠ 0) :
    (harmonicSystemMatrix ZA)⁻¹ =
      Matrix.blockBorder
        (ZA⁻¹ - (totalAdmittance ZA)⁻¹ •
          Matrix.vecMulVec (ZA⁻¹ *ᵥ fun _ ↦ 1) (ZA⁻¹ *ᵥ fun _ ↦ 1))
        ((totalAdmittance ZA)⁻¹ • (ZA⁻¹ *ᵥ fun _ ↦ 1))
        (-(totalAdmittance ZA)⁻¹) := by
  have hs : Matrix.schurComplementScalar ZA (fun _ ↦ 1) 0 ≠ 0 := by
    rw [schurComplementScalar_harmonicSystemMatrix]
    exact neg_ne_zero.mpr hadm
  rw [harmonicSystemMatrix_def, Matrix.inv_blockBorder_of_isSymm hZA hdet (fun _ ↦ 1) hs,
    schurComplementScalar_harmonicSystemMatrix]
  simp only [inv_neg, neg_smul, sub_eq_add_neg, neg_neg]

/-- Unique solvability of the single-harmonic bordered linear system `A_k *ᵥ X = B` when
`A_k.det` is a unit. -/
theorem harmonicSystem_mulVec_unique_of_isUnit_det {Nsh : ℕ}
    {ZA : Matrix (Fin Nsh) (Fin Nsh) ℂ} (hdet : IsUnit (harmonicSystemMatrix ZA).det)
    (X B : Fin Nsh ⊕ Unit → ℂ) :
    harmonicSystemMatrix ZA *ᵥ X = B ↔ X = (harmonicSystemMatrix ZA)⁻¹ *ᵥ B := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end GeneralBorderedInverse

/-! ### 2. Continuity of Matrix Inversion and Off-Diagonal Impedance Perturbation -/

section ContinuityAndPerturbation

/-- Continuity of complex matrix inversion at any matrix `A₀` with nonzero determinant, proved via
Cramer's adjugate formula `A⁻¹ = (det A)⁻¹ • adjugate A`. -/
theorem continuousAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ : Matrix n n ℂ} (hdet : A₀.det ≠ 0) :
    ContinuousAt (fun A : Matrix n n ℂ ↦ A⁻¹) A₀ := by
  have heq : (fun A : Matrix n n ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ hdet).smul
    continuous_id.matrix_adjugate.continuousAt

/-- Continuity of the block-bordered single-harmonic system matrix constructor
`ZA ↦ harmonicSystemMatrix ZA`. -/
theorem continuous_harmonicSystemMatrix {Nsh : ℕ} : Continuous (@harmonicSystemMatrix Nsh) := by
  have heq : (@harmonicSystemMatrix Nsh) =
      fun ZA ↦ Matrix.fromBlocks ZA (Matrix.replicateCol Unit (fun _ ↦ 1))
        (Matrix.replicateRow Unit (fun _ ↦ 1)) (Matrix.of fun _ _ ↦ 0) := by
    funext ZA
    rw [harmonicSystemMatrix_def, Matrix.blockBorder_def]
  rw [heq]
  exact continuous_id.matrix_fromBlocks continuous_const continuous_const continuous_const

/-- Continuity of `Z ↦ (harmonicSystemMatrix Z)⁻¹` at any impedance matrix `Z₀` whose bordered
system matrix has nonzero determinant. -/
theorem continuousAt_harmonicSystemMatrix_inv {Nsh : ℕ} {Z₀ : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hdet : (harmonicSystemMatrix Z₀).det ≠ 0) :
    ContinuousAt (fun Z : Matrix (Fin Nsh) (Fin Nsh) ℂ ↦ (harmonicSystemMatrix Z)⁻¹) Z₀ :=
  (continuousAt_matrix_inv hdet).comp continuous_harmonicSystemMatrix.continuousAt

/-- If `Z t → Z₀` along a filter `l` and `(harmonicSystemMatrix Z₀).det ≠ 0`, then eventually
`IsUnit (harmonicSystemMatrix (Z t)).det` along `l`. -/
theorem eventually_isUnit_harmonicSystemMatrix_det {α : Type*} {l : Filter α} {Nsh : ℕ}
    {Z : α → Matrix (Fin Nsh) (Fin Nsh) ℂ} {Z₀ : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZ : Filter.Tendsto Z l (nhds Z₀)) (hdet : (harmonicSystemMatrix Z₀).det ≠ 0) :
    ∀ᶠ t in l, IsUnit (harmonicSystemMatrix (Z t)).det := by
  have hdet_tendsto :
      Filter.Tendsto (fun t ↦ (harmonicSystemMatrix (Z t)).det) l
        (nhds (harmonicSystemMatrix Z₀).det) :=
    (continuous_id.matrix_det.comp continuous_harmonicSystemMatrix).continuousAt.tendsto.comp hZ
  exact (hdet_tendsto.eventually_ne hdet).mono fun _ ht ↦ isUnit_iff_ne_zero.mpr ht

/-- Convergence of the single-harmonic bordered linear solve `(harmonicSystemMatrix (Z t))⁻¹ *ᵥ b`
when `Z t → Z₀` and `(harmonicSystemMatrix Z₀).det ≠ 0`. -/
theorem tendsto_harmonicSystem_inv_mulVec {α : Type*} {l : Filter α} {Nsh : ℕ}
    {Z : α → Matrix (Fin Nsh) (Fin Nsh) ℂ} {Z₀ : Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZ : Filter.Tendsto Z l (nhds Z₀)) (hdet : (harmonicSystemMatrix Z₀).det ≠ 0)
    (b : Fin Nsh ⊕ Unit → ℂ) :
    Filter.Tendsto (fun t ↦ (harmonicSystemMatrix (Z t))⁻¹ *ᵥ b) l
      (nhds ((harmonicSystemMatrix Z₀)⁻¹ *ᵥ b)) := by
  have hmul :
      Continuous (fun A : Matrix (Fin Nsh ⊕ Unit) (Fin Nsh ⊕ Unit) ℂ ↦ A *ᵥ b) :=
    continuous_id.matrix_mulVec continuous_const
  exact (hmul.continuousAt.comp (continuousAt_harmonicSystemMatrix_inv hdet)).tendsto.comp hZ

/-- Multi-harmonic convergence theorem across all harmonics `h : Fin Nh`: if `ZA t h → Z₀ h` along
`l` for every `h`, with `IsUnit (Z₀ h).det` and `totalAdmittance (Z₀ h) ≠ 0`, then eventually for
every `h` the perturbed bordered system has the unique solution
`X_pert t h := (harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ harmonicRhsVec (φA h) (Ibundle h) ω (harm h)`,
and `X_pert t h` converges along `l` to
`(harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ harmonicRhsVec (φA h) (Ibundle h) ω (harm h)`. -/
theorem tendsto_multiHarmonic_solution_of_tendsto_impedance {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    {Z₀ : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l (nhds (Z₀ h)))
    (hdet : ∀ h : Fin Nh, IsUnit (Z₀ h).det)
    (hadm : ∀ h : Fin Nh, totalAdmittance (Z₀ h) ≠ 0)
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) :
    (∀ᶠ t in l, ∀ h : Fin Nh, ∀ X : Fin Nsh ⊕ Unit → ℂ,
      harmonicSystemMatrix (ZA t h) *ᵥ X = harmonicRhsVec (φA h) (Ibundle h) ω (harm h) ↔
        X = (harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) ∧
    (∀ h : Fin Nh, Filter.Tendsto
      (fun t ↦ (harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
        harmonicRhsVec (φA h) (Ibundle h) ω (harm h))
      l (nhds ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
        harmonicRhsVec (φA h) (Ibundle h) ω (harm h)))) := by
  have hdet₀ : ∀ h : Fin Nh, (harmonicSystemMatrix (Z₀ h)).det ≠ 0 :=
    fun h ↦ (isUnit_harmonicSystemMatrix_det (hdet h) (hadm h)).ne_zero
  have hev : ∀ᶠ t in l, ∀ h : Fin Nh, IsUnit (harmonicSystemMatrix (ZA t h)).det :=
    Filter.eventually_all.mpr fun h ↦
      eventually_isUnit_harmonicSystemMatrix_det (hZA h) (hdet₀ h)
  refine ⟨hev.mono fun t ht h X ↦ ?_, fun h ↦ ?_⟩
  · exact harmonicSystem_mulVec_unique_of_isUnit_det (ht h) X
      (harmonicRhsVec (φA h) (Ibundle h) ω (harm h))
  · exact tendsto_harmonicSystem_inv_mulVec (hZA h) (hdet₀ h)
      (harmonicRhsVec (φA h) (Ibundle h) ω (harm h))

private lemma hybridSystemMatrix_isUnit_and_inv {Nsh Nh : ℕ}
    {ZA : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hdet : ∀ h : Fin Nh, IsUnit (harmonicSystemMatrix (ZA h)).det) :
    IsUnit (hybridSystemMatrix ZA).det ∧
      (hybridSystemMatrix ZA)⁻¹ =
        Matrix.blockDiagonal fun h ↦ (harmonicSystemMatrix (ZA h))⁻¹ := by
  let B : Matrix ((Fin Nsh ⊕ Unit) × Fin Nh) ((Fin Nsh ⊕ Unit) × Fin Nh) ℂ :=
    Matrix.blockDiagonal fun h ↦ (harmonicSystemMatrix (ZA h))⁻¹
  have hmul : hybridSystemMatrix ZA * B = 1 := by
    rw [hybridSystemMatrix_def, ← Matrix.blockDiagonal_mul]
    have h1 : (fun h ↦ harmonicSystemMatrix (ZA h) * (harmonicSystemMatrix (ZA h))⁻¹) = 1 := by
      funext h
      exact Matrix.mul_nonsing_inv _ (hdet h)
    rw [h1, Matrix.blockDiagonal_one]
  exact ⟨Matrix.isUnit_det_of_right_inverse hmul, Matrix.inv_eq_right_inv hmul⟩

private lemma blockDiagonal_mulVec_apply {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m m ℂ) (v : m × o → ℂ) (i : m) (h : o) :
    (Matrix.blockDiagonal M *ᵥ v) (i, h) = (M h *ᵥ fun j ↦ v (j, h)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ h) hmem

/-- Global block-diagonal multi-harmonic convergence theorem for `hybridSystemMatrix` and
`hybridRhsVec`: under the hypotheses of `tendsto_multiHarmonic_solution_of_tendsto_impedance`,
eventually `hybridSystemMatrix (ZA t) *ᵥ X = hybridRhsVec φA Ibundle ω harm` has the unique
solution `(hybridSystemMatrix (ZA t))⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm`, which converges along
`l` to `(hybridSystemMatrix Z₀)⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm`. -/
theorem tendsto_hybridSystem_solution_of_tendsto_impedance {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    {Z₀ : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l (nhds (Z₀ h)))
    (hdet : ∀ h : Fin Nh, IsUnit (Z₀ h).det)
    (hadm : ∀ h : Fin Nh, totalAdmittance (Z₀ h) ≠ 0)
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) :
    (∀ᶠ t in l, ∀ X : (Fin Nsh ⊕ Unit) × Fin Nh → ℂ,
      hybridSystemMatrix (ZA t) *ᵥ X = hybridRhsVec φA Ibundle ω harm ↔
        X = (hybridSystemMatrix (ZA t))⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm) ∧
    Filter.Tendsto
      (fun t ↦ (hybridSystemMatrix (ZA t))⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm)
      l (nhds ((hybridSystemMatrix Z₀)⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm)) := by
  have hdet₀ : ∀ h : Fin Nh, IsUnit (harmonicSystemMatrix (Z₀ h)).det :=
    fun h ↦ isUnit_harmonicSystemMatrix_det (hdet h) (hadm h)
  have hev : ∀ᶠ t in l, ∀ h : Fin Nh, IsUnit (harmonicSystemMatrix (ZA t h)).det :=
    Filter.eventually_all.mpr fun h ↦
      eventually_isUnit_harmonicSystemMatrix_det (hZA h) (hdet₀ h).ne_zero
  refine ⟨hev.mono fun t ht X ↦ ?_, ?_⟩
  · have hunit := (hybridSystemMatrix_isUnit_and_inv ht).1
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · rw [tendsto_pi_nhds]
    rintro ⟨i, h⟩
    have hcoord₀ :
        ((hybridSystemMatrix Z₀)⁻¹ *ᵥ hybridRhsVec φA Ibundle ω harm) (i, h) =
          ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
            harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) i := by
      rw [(hybridSystemMatrix_isUnit_and_inv hdet₀).2, blockDiagonal_mulVec_apply]
      rfl
    rw [hcoord₀]
    have hlim :=
      (continuous_apply i).continuousAt.tendsto.comp
        (tendsto_harmonicSystem_inv_mulVec (hZA h) (hdet₀ h).ne_zero
          (harmonicRhsVec (φA h) (Ibundle h) ω (harm h)))
    refine Filter.Tendsto.congr' ?_ hlim
    refine hev.mono fun t ht ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(hybridSystemMatrix_isUnit_and_inv ht).2, blockDiagonal_mulVec_apply]
    rfl

private lemma isUnit_det_diagonal_const {Nsh : ℕ} {z : ℂ} (hz : z ≠ 0) :
    IsUnit (Matrix.diagonal fun _ : Fin Nsh ↦ z).det := by
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero Nsh hz)

private lemma inv_diagonal_const {Nsh : ℕ} {z : ℂ} (hz : z ≠ 0) :
    (Matrix.diagonal fun _ : Fin Nsh ↦ z)⁻¹ = Matrix.diagonal fun _ : Fin Nsh ↦ z⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ hz]

private lemma totalAdmittance_diagonal_const_ne_zero {Nsh : ℕ} (hN : Nsh ≠ 0) {z : ℂ}
    (hz : z ≠ 0) :
    totalAdmittance (Matrix.diagonal fun _ : Fin Nsh ↦ z) ≠ 0 := by
  rw [totalAdmittance_eq_sum, inv_diagonal_const hz]
  have hsum :
      (∑ i : Fin Nsh, ∑ j : Fin Nsh, (Matrix.diagonal fun _ : Fin Nsh ↦ z⁻¹) i j) =
        (Nsh : ℂ) * z⁻¹ := by
    simp [Matrix.diagonal_apply]
  rw [hsum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hN) (inv_ne_zero hz)

/-- Off-diagonal perturbation specialization for diagonal strand-impedance matrices: when `Nsh ≠ 0`,
`0 < Rstrd`, and `ZA t h` converges along `l` to the scalar-diagonal impedance matrix
`Matrix.diagonal (fun _ ↦ strandImpedance Rstrd Lstrd ω (harm h))` (i.e. off-diagonal entries
become negligible), the perturbed system is eventually uniquely solvable and its solution
converges to the unperturbed diagonal solution. -/
theorem tendsto_multiHarmonic_solution_of_tendsto_diagonal {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {Rstrd Lstrd ω : ℝ} (hR : 0 < Rstrd) (harm : Fin Nh → ℕ)
    {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l
      (nhds (Matrix.diagonal fun _ ↦ strandImpedance Rstrd Lstrd ω (harm h))))
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) :
    (∀ᶠ t in l, ∀ h : Fin Nh, ∀ X : Fin Nsh ⊕ Unit → ℂ,
      harmonicSystemMatrix (ZA t h) *ᵥ X =
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h) ↔
        X = (harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) ∧
    (∀ h : Fin Nh, Filter.Tendsto
      (fun t ↦ (harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
        harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h))
      l (nhds ((harmonicSystemMatrix
          (Matrix.diagonal fun _ ↦ strandImpedance Rstrd Lstrd ω (harm h)))⁻¹ *ᵥ
        harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)))) := by
  have hz : ∀ h : Fin Nh, strandImpedance Rstrd Lstrd ω (harm h) ≠ 0 :=
    fun h ↦ strandImpedance_ne_zero_of_pos_res hR Lstrd ω (harm h)
  exact tendsto_multiHarmonic_solution_of_tendsto_impedance hZA
    (fun h ↦ isUnit_det_diagonal_const (hz h))
    (fun h ↦ totalAdmittance_diagonal_const_ne_zero hN (hz h))
    φA Ibundle (ω : ℂ) harm

end ContinuityAndPerturbation

end Papers.arxiv_2411_07235
