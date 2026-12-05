module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.HyperelasticPotential
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Papers.arxiv_2408_03821.CiarletGeymonat
public import Papers.arxiv_2408_03821.GeneralNeoHooke
public import Papers.arxiv_2408_03821.RivlinRadial

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Polar

/-!
# Polar Decomposition, Biot–Piola Relation, and Unit-Cube Divergence Theorem

Formalization of the Section 2 continuum-mechanics foundations from `arXiv:2408.03821v1` using
the canonical upstream carriers `Matrix.rightCauchyGreen`, `CFC.sqrt`, `Matrix.polarFactor`, and
`Elasticity.fderivMatrix`:

1. **Polar decomposition (`F = R U = V R`)**:
   properties and uniqueness of the symmetric positive-definite right stretch tensor
   `U = CFC.sqrt (Matrix.rightCauchyGreen F)`, orthogonal rotation factor `R = polarFactor F ∈
   SO(3)`, and left stretch tensor `V = CFC.sqrt (Matrix.rightCauchyGreen Fᵀ)` for `F ∈ GL⁺(3)`,
   together with `SO(3) × SO(3)` singular-value factorization
   (`exists_SO3_mul_diagonal_mul_SO3_of_det_pos`).
2. **Biot–Piola relation (`T_Biot = Rᵀ S₁`)**:
   invariance of `neoHookeEnergy` and `cgEnergy` under the polar stretch (`W(F) = W(U)`),
   identity `Rᵀ * S₁(F) = T_Biot(U)` (Eq. (2.6)), and linearly-independent face-normal
   equivalence `T *ᵥ N i = α • N i ↔ T = α • 1` (Eq. (2.7) ↔ Eq. (2.8)).
3. **Unit-cube divergence theorem (Eq. (2.5))**:
   rigorous Bochner-integral identity converting the boundary dead-load traction work on the
   six faces of `unitCube = [0, 1]³` into `-α ∫_{unitCube} tr(D φ)`, yielding the variational
   total-energy functional `I(φ) = ∫_{unitCube} (W(D φ) - α * tr(D φ))`.

## Main declarations

- `Papers.arxiv_2408_03821.polarFactor`,
  `Papers.arxiv_2408_03821.rightStretch_isSymm`,
  `Papers.arxiv_2408_03821.rightStretch_sq`,
  `Papers.arxiv_2408_03821.rightStretch_posDef`,
  `Papers.arxiv_2408_03821.det_rightStretch_eq`,
  `Papers.arxiv_2408_03821.polarFactor_mem_orthogonal`,
  `Papers.arxiv_2408_03821.polarFactor_mem_SO3`,
  `Papers.arxiv_2408_03821.polar_decomposition`,
  `Papers.arxiv_2408_03821.polar_decomposition_unique`,
  `Papers.arxiv_2408_03821.leftPolar_decomposition`,
  `Papers.arxiv_2408_03821.exists_SO3_mul_diagonal_mul_SO3_of_det_pos`.
- `Papers.arxiv_2408_03821.neoHookeEnergy_polar`,
  `Papers.arxiv_2408_03821.cgEnergy_polar`,
  `Papers.arxiv_2408_03821.transpose_polarFactor_mul_neoHookePiolaStress`,
  `Papers.arxiv_2408_03821.transpose_polarFactor_mul_cgPiolaStress`,
  `Papers.arxiv_2408_03821.deadLoad_basis_normals_iff`.
- `Papers.arxiv_2408_03821.integral_unitCube_trace_eq_boundary_flux`,
  `Papers.arxiv_2408_03821.integral_unitCube_totalEnergy_eq`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 2
  (Eqs. (2.4), (2.5), (2.6), (2.7), (2.8)) and Appendix A.
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Finset Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### Section 1: Polar Decomposition `F = R U = V R` in `GL⁺(3)` -/

section PolarDecomposition

private lemma unitary_transpose_mem_orth {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 3) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma orth_mul_right' {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp hQ

private lemma orth_mul_left' {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ

/-- Symmetry of the right stretch tensor `CFC.sqrt (Matrix.rightCauchyGreen F)` for all `F`. -/
theorem rightStretch_isSymm (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (CFC.sqrt (Matrix.rightCauchyGreen F)).IsSymm := by
  have hsa := (CFC.sqrt_nonneg (Matrix.rightCauchyGreen F)).isSelfAdjoint
  rw [Matrix.IsSymm]
  simpa only [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hsa

/-- `CFC.sqrt (Matrix.rightCauchyGreen F) ^ 2 = Matrix.rightCauchyGreen F` for every
`3 × 3` real matrix `F`. -/
theorem rightStretch_sq (F : Matrix (Fin 3) (Fin 3) ℝ) :
    CFC.sqrt (Matrix.rightCauchyGreen F) ^ 2 = Matrix.rightCauchyGreen F := by
  rw [sq, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_rightCauchyGreen F).nonneg]

/-- For invertible `F` (`F.det ≠ 0`), the right stretch tensor
`CFC.sqrt (Matrix.rightCauchyGreen F)` is positive definite. -/
theorem rightStretch_posDef {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) :
    (CFC.sqrt (Matrix.rightCauchyGreen F)).PosDef := by
  have hFt : Fᵀ.det ≠ 0 := by simpa only [det_transpose] using hF
  have hunit : IsUnit Fᵀ := (Matrix.isUnit_iff_isUnit_det Fᵀ).mpr (isUnit_iff_ne_zero.mpr hFt)
  let gFt : GL (Fin 3) ℝ := hunit.unit
  have hgFt : (gFt : Matrix (Fin 3) (Fin 3) ℝ) = Fᵀ := hunit.unit_spec
  have hgram : (gFt : Matrix (Fin 3) (Fin 3) ℝ) * star (gFt : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.rightCauchyGreen F := by
    rw [hgFt, Matrix.rightCauchyGreen_def, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  simpa only [hgram] using Matrix.GeneralLinearGroup.posDef_sqrt_mul_star gFt

/-- For `0 < F.det`, `(CFC.sqrt (Matrix.rightCauchyGreen F)).det = F.det`. -/
theorem det_rightStretch_eq {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    (CFC.sqrt (Matrix.rightCauchyGreen F)).det = F.det := by
  have h := Matrix.det_sqrt_mul_star Fᵀ
  have hgram : Fᵀ * star Fᵀ = Matrix.rightCauchyGreen F := by
    rw [Matrix.rightCauchyGreen_def, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  rw [hgram, det_transpose, Real.norm_of_nonneg hF.le] at h
  exact h

/-- Existence of a left factor `R` in `F = R * CFC.sqrt (Matrix.rightCauchyGreen F)` for every
`3 × 3` real matrix `F` (including singular `F`). -/
theorem exists_mul_rightStretch_eq (F : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, F = R * CFC.sqrt (Matrix.rightCauchyGreen F) := by
  set U := CFC.sqrt (Matrix.rightCauchyGreen F)
  have hUH : U.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (rightStretch_isSymm F)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
  have hQ_R : Q * Qᵀ = 1 := by
    dsimp [Q]; rw [transpose_transpose]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hUH.eigenvectorUnitary.prop
  have hQ_L : Qᵀ * Q = 1 := by
    dsimp [Q]; rw [transpose_transpose]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hUH.eigenvectorUnitary.prop
  have hU_spec : U = Qᵀ * Matrix.diagonal hUH.eigenvalues * Q := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hUH.spectral_theorem
  let μ := hUH.eigenvalues
  let F' := F * Qᵀ
  have hgram : F'ᵀ * F' = Matrix.diagonal (fun k ↦ μ k * μ k) := by
    have hUU : U * U = Fᵀ * F := by
      rw [← sq, rightStretch_sq F, Matrix.rightCauchyGreen_def]
    calc F'ᵀ * F' = Q * (Fᵀ * F) * Qᵀ := by
            simp only [F', transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Q * (U * U) * Qᵀ := by rw [hUU]
      _ = Q * ((Qᵀ * Matrix.diagonal μ * Q) * (Qᵀ * Matrix.diagonal μ * Q)) * Qᵀ := by
            rw [hU_spec]
      _ = (Q * Qᵀ) * Matrix.diagonal μ * (Q * Qᵀ) * Matrix.diagonal μ * (Q * Qᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ * Matrix.diagonal μ := by
            rw [hQ_R, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun k ↦ μ k * μ k) := by
            rw [Matrix.diagonal_mul_diagonal]
  have hzero : ∀ i j : Fin 3, μ j = 0 → F' i j = 0 := by
    intro i j hμj
    have hdiag := congrFun (congrFun hgram j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hμj,
      mul_zero] at hdiag
    have hsq : F' i j * F' i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (F' k j))).mp hdiag
        i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq
  let R' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if μ j = 0 then 0 else F' i j / μ j
  refine ⟨R' * Q, ?_⟩
  have hR'μ : R' * Matrix.diagonal μ = F' := by
    ext i j
    rw [Matrix.mul_diagonal]
    dsimp only [R', Matrix.of_apply]
    split_ifs with hμj
    · rw [hμj, mul_zero, (hzero i j hμj).symm]
    · exact div_mul_cancel₀ _ hμj
  calc F = F * (Qᵀ * Q) := by rw [hQ_L, Matrix.mul_one]
    _ = (F * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    _ = (R' * Matrix.diagonal μ) * Q := by rw [hR'μ]
    _ = R' * (Q * Qᵀ) * Matrix.diagonal μ * Q := by rw [hQ_R, Matrix.mul_one]
    _ = (R' * Q) * (Qᵀ * Matrix.diagonal μ * Q) := by simp only [Matrix.mul_assoc]
    _ = (R' * Q) * U := by rw [hU_spec]

/-- Polar rotation factor `R` in the right polar decomposition `F = R * U` (`R = F * U⁻¹` when
`F.det ≠ 0`). -/
noncomputable def polarFactor (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if F.det ≠ 0 then F * (CFC.sqrt (Matrix.rightCauchyGreen F))⁻¹
  else (exists_mul_rightStretch_eq F).choose

/-- For invertible `F`, `polarFactor F` belongs to `O(3)`. -/
theorem polarFactor_mem_orthogonal {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) :
    polarFactor F ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [polarFactor, ite_eq_left hF, Matrix.mem_orthogonalGroup_iff']
  set U := CFC.sqrt (Matrix.rightCauchyGreen F)
  have hU_det : U.det ≠ 0 := (rightStretch_posDef hF).det_pos.ne'
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hU_det
  have hU_sym : Uᵀ = U := (rightStretch_isSymm F).eq
  have hUinv_sym : U⁻¹ᵀ = U⁻¹ := by rw [transpose_nonsing_inv, hU_sym]
  have hUU : Fᵀ * F = U * U := by
    rw [← Matrix.rightCauchyGreen_def, ← sq, rightStretch_sq F]
  calc (F * U⁻¹)ᵀ * (F * U⁻¹)
      = U⁻¹ * (Fᵀ * F) * U⁻¹ := by simp only [transpose_mul, hUinv_sym, Matrix.mul_assoc]
    _ = (U⁻¹ * U) * (U * U⁻¹) := by rw [hUU]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul U hU_unit, mul_nonsing_inv U hU_unit, Matrix.mul_one]

/-- For `0 < F.det`, `polarFactor F ∈ SO(3)`. -/
theorem polarFactor_mem_SO3 {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    polarFactor F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨polarFactor_mem_orthogonal hF.ne', ?_⟩
  rw [polarFactor, ite_eq_left hF.ne', det_mul, det_nonsing_inv, det_rightStretch_eq hF]
  simp [hF.ne']

/-- Right polar decomposition identity `F = polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F)`
for every `3 × 3` real matrix `F`. -/
theorem polar_decomposition (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F = polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) := by
  by_cases hF : F.det ≠ 0
  · rw [polarFactor, ite_eq_left hF]
    set U := CFC.sqrt (Matrix.rightCauchyGreen F)
    have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr (rightStretch_posDef hF).det_pos.ne'
    rw [Matrix.mul_assoc, nonsing_inv_mul U hU_unit, Matrix.mul_one]
  · rw [polarFactor, ite_eq_right hF]
    exact (exists_mul_rightStretch_eq F).choose_spec

/-- Uniqueness of the polar decomposition: if `F = R * U` with `F.det ≠ 0`, `R ∈ O(3)`, and
`U.PosDef`, then `R = polarFactor F` and `U = CFC.sqrt (Matrix.rightCauchyGreen F)`. -/
theorem polar_decomposition_unique {F R U : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hU : U.PosDef) (hFU : F = R * U) :
    R = polarFactor F ∧ U = CFC.sqrt (Matrix.rightCauchyGreen F) := by
  have hunit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF)
  let g : GL (Fin 3) ℝ := hunit.unit
  have hg : (g : Matrix (Fin 3) (Fin 3) ℝ) = F := hunit.unit_spec
  let v : unitary (Matrix (Fin 3) (Fin 3) ℝ) := ⟨R, hR⟩
  have hU_nn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ U :=
    Matrix.nonneg_iff_posSemidef.mpr hU.posSemidef
  have hmul : (v : Matrix (Fin 3) (Fin 3) ℝ) * U = (g : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hg]; exact hFU.symm
  have hUeq : CFC.sqrt (star (g : Matrix (Fin 3) (Fin 3) ℝ) * g) = U :=
    Units.sqrt_star_mul_eq_of_mul_eq g hU_nn hmul
  have hstr : CFC.sqrt (Matrix.rightCauchyGreen F) = U := by
    simpa only [Matrix.rightCauchyGreen_def, hg, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hUeq
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have hpol : polarFactor F = R := by
    rw [polarFactor, ite_eq_left hF, hstr, hFU, Matrix.mul_assoc, mul_nonsing_inv U hU_unit,
      Matrix.mul_one]
  exact ⟨hpol.symm, hstr.symm⟩

/-- For invertible `F`, the left stretch tensor `V = CFC.sqrt (Matrix.rightCauchyGreen Fᵀ)` is
positive definite, satisfies `V ^ 2 = Matrix.rightCauchyGreen Fᵀ = F * Fᵀ`, equals
`polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) * (polarFactor F)ᵀ`, and gives the left
polar factorization `F = V * polarFactor F`. -/
theorem leftPolar_decomposition {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) :
    (CFC.sqrt (Matrix.rightCauchyGreen Fᵀ)).PosDef ∧
      CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) ^ 2 = Matrix.rightCauchyGreen Fᵀ ∧
      CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) =
        polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) * (polarFactor F)ᵀ ∧
      F = CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) * polarFactor F := by
  have hunit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF)
  let g : GL (Fin 3) ℝ := hunit.unit
  have hg : (g : Matrix (Fin 3) (Fin 3) ℝ) = F := hunit.unit_spec
  have hgramL : (g : Matrix (Fin 3) (Fin 3) ℝ) * star (g : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.rightCauchyGreen Fᵀ := by
    rw [hg, Matrix.rightCauchyGreen_def, transpose_transpose, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hpd : (CFC.sqrt (Matrix.rightCauchyGreen Fᵀ)).PosDef := by
    simpa only [hgramL] using Matrix.GeneralLinearGroup.posDef_sqrt_mul_star g
  have hsq : CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) ^ 2 = Matrix.rightCauchyGreen Fᵀ := by
    rw [sq, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_rightCauchyGreen Fᵀ).nonneg]
  have hconj : CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) =
      polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) * (polarFactor F)ᵀ := by
    let U := CFC.sqrt (Matrix.rightCauchyGreen F)
    let Vconj := polarFactor F * U * (polarFactor F)ᵀ
    have hR := polarFactor_mem_orthogonal hF
    have hR_L := orth_mul_left' hR
    have hR_R := orth_mul_right' hR
    let uR : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := ⟨(polarFactor F)ᵀ, polarFactor F, hR_L, hR_R⟩
    have hu : IsUnit (polarFactor F)ᵀ := ⟨uR, rfl⟩
    have hVconj_pd : Vconj.PosDef := by
      change (polarFactor F * U * (polarFactor F)ᵀ).PosDef
      rw [show polarFactor F * U * (polarFactor F)ᵀ =
          star (polarFactor F)ᵀ * U * (polarFactor F)ᵀ by
        simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
          transpose_transpose]]
      exact hu.posDef_star_left_conjugate_iff.mpr (rightStretch_posDef hF)
    have hVconj_nn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ Vconj :=
      Matrix.nonneg_iff_posSemidef.mpr hVconj_pd.posSemidef
    have hU_nn : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ U :=
      Matrix.nonneg_iff_posSemidef.mpr (rightStretch_posDef hF).posSemidef
    have hpol_eq : g.polarUnitary = ⟨polarFactor F, hR⟩ := by
      refine Units.polarUnitary_eq_of_mul_eq' g hU_nn ?_
      rw [hg]; exact (polar_decomposition F).symm
    have hmul : Vconj * (g.polarUnitary : Matrix (Fin 3) (Fin 3) ℝ) =
        (g : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hpol_eq, hg]
      calc Vconj * polarFactor F
          = polarFactor F * U * ((polarFactor F)ᵀ * polarFactor F) := by
              simp only [Vconj, Matrix.mul_assoc]
        _ = polarFactor F * U := by rw [hR_L, Matrix.mul_one]
        _ = F := (polar_decomposition F).symm
    simpa only [hgramL] using Units.sqrt_mul_star_eq_of_mul_eq g hVconj_nn hmul
  have hfac : F = CFC.sqrt (Matrix.rightCauchyGreen Fᵀ) * polarFactor F := by
    rw [hconj]
    have hR := polarFactor_mem_orthogonal hF
    calc F
        = polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) := polar_decomposition F
      _ = polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) *
            ((polarFactor F)ᵀ * polarFactor F) := by rw [orth_mul_left' hR, Matrix.mul_one]
      _ = (polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) * (polarFactor F)ᵀ) *
            polarFactor F := by simp only [Matrix.mul_assoc]
  exact ⟨hpd, hsq, hconj, hfac⟩

/-- Singular-value `SO(3) × SO(3)` factorization: every `F` with `0 < F.det` decomposes as
`F = Q₁ * diagonal lam * Q₂` with `Q₁, Q₂ ∈ SO(3)` and `∀ i, 0 < lam i`. -/
theorem exists_SO3_mul_diagonal_mul_SO3_of_det_pos {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    ∃ Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ,
      Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∃ lam : Fin 3 → ℝ, (∀ i, 0 < lam i) ∧ F = Q₁ * Matrix.diagonal lam * Q₂ := by
  set U := CFC.sqrt (Matrix.rightCauchyGreen F)
  have hU_pd := rightStretch_posDef hF.ne'
  set hUH := hU_pd.isHermitian
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    unitary_transpose_mem_orth hUH.eigenvectorUnitary.prop
  let lam := hUH.eigenvalues
  have hlam : ∀ i, 0 < lam i := fun i ↦ hU_pd.eigenvalues_pos i
  have hU_spec : U = Qᵀ * Matrix.diagonal lam * Q := by
    simpa only [Q, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hUH.spectral_theorem
  have hR_SO : polarFactor F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    polarFactor_mem_SO3 hF
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Q.det * Q.det := sq Q.det
      _ = Q.det * Qᵀ.det := by rw [det_transpose Q]
      _ = (Q * Qᵀ).det := (det_mul Q Qᵀ).symm
      _ = 1 := by rw [orth_mul_right' hQ, det_one]
  rcases sq_eq_one_iff.mp hQ_det_sq with hQ1 | hQm1
  · have hQ_SO : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ, hQ1⟩
    have hQt_SO : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr
            (by rw [transpose_transpose]; exact orth_mul_left' hQ),
          by rw [det_transpose, hQ1]⟩
    refine ⟨polarFactor F * Qᵀ, Q, Submonoid.mul_mem _ hR_SO hQt_SO, hQ_SO, lam, hlam, ?_⟩
    calc F = polarFactor F * U := polar_decomposition F
      _ = polarFactor F * (Qᵀ * Matrix.diagonal lam * Q) := by rw [hU_spec]
      _ = (polarFactor F * Qᵀ) * Matrix.diagonal lam * Q := by simp only [Matrix.mul_assoc]
  · let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    have hS_orth : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
    have hS_det : S.det = -1 := by
      rw [det_diagonal, Fin.prod_univ_three]; norm_num
    have hS_sym : Sᵀ = S := (Matrix.isSymm_diagonal _).eq
    have hS_diag : S * Matrix.diagonal lam * S = Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [S]
      · simp [S, hij]
    let Q' := S * Q
    have hQ'_orth : Q' ∈ Matrix.orthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ hS_orth hQ
    have hQ'_det : Q'.det = 1 := by rw [det_mul, hS_det, hQm1]; norm_num
    have hQ'_SO : Q' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ'_orth, hQ'_det⟩
    have hQ't_SO : Q'ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr
            (by rw [transpose_transpose]; exact orth_mul_left' hQ'_orth),
          by rw [det_transpose, hQ'_det]⟩
    have hU_spec' : U = Q'ᵀ * Matrix.diagonal lam * Q' := by
      rw [hU_spec]
      calc Qᵀ * Matrix.diagonal lam * Q
          = Qᵀ * (S * Matrix.diagonal lam * S) * Q := by rw [hS_diag]
        _ = (S * Q)ᵀ * Matrix.diagonal lam * (S * Q) := by
            rw [transpose_mul, hS_sym]; simp only [Matrix.mul_assoc]
    refine ⟨polarFactor F * Q'ᵀ, Q', Submonoid.mul_mem _ hR_SO hQ't_SO, hQ'_SO, lam, hlam, ?_⟩
    calc F = polarFactor F * U := polar_decomposition F
      _ = polarFactor F * (Q'ᵀ * Matrix.diagonal lam * Q') := by rw [hU_spec']
      _ = (polarFactor F * Q'ᵀ) * Matrix.diagonal lam * Q' := by simp only [Matrix.mul_assoc]

end PolarDecomposition

/-! ### Section 2: Energy Polar Reduction, Biot–Piola Identity, and Dead-Load Basis Normals -/

section BiotPiolaAndNormals

/-- Objectivity reduction of `neoHookeEnergy` via polar decomposition:
`W_NH(F) = W_NH(CFC.sqrt (Matrix.rightCauchyGreen F))` for `0 < F.det`. -/
theorem neoHookeEnergy_polar (μ : ℝ) (h : ℝ → ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    neoHookeEnergy μ h F = neoHookeEnergy μ h (CFC.sqrt (Matrix.rightCauchyGreen F)) := by
  have hR : polarFactor F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := polarFactor_mem_SO3 hF
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.one_mem _
  conv_lhs => rw [polar_decomposition F]
  rw [show polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) =
      polarFactor F * CFC.sqrt (Matrix.rightCauchyGreen F) * 1 by rw [Matrix.mul_one]]
  exact neoHookeEnergy_specialOrthogonal_invariant μ h hR h1 _

/-- Objectivity reduction of `cgEnergy` via polar decomposition:
`W_CG^M(F) = W_CG^M(CFC.sqrt (Matrix.rightCauchyGreen F))` for `0 < F.det`. -/
theorem cgEnergy_polar (M : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    cgEnergy M F = cgEnergy M (CFC.sqrt (Matrix.rightCauchyGreen F)) := by
  have heq := neoHookeEnergy_polar 1 (hCGNormalized M) hF
  simpa only [cgEnergy_def, neoHookeEnergy_apply] using heq

/-- **Biot–Piola stress relation (Eq. (2.6))** for the general normalized Neo-Hooke model:
`T_Biot^{NH}(U) = Rᵀ * S₁^{NH}(F)` for `F = R * U` with `0 < F.det`, where
`R = polarFactor F` and `U = CFC.sqrt (Matrix.rightCauchyGreen F)`. -/
theorem transpose_polarFactor_mul_neoHookePiolaStress (μ : ℝ) (h : ℝ → ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    (polarFactor F)ᵀ * neoHookePiolaStress μ h F =
      neoHookeBiotStress μ h (CFC.sqrt (Matrix.rightCauchyGreen F)) := by
  set R := polarFactor F
  set U := CFC.sqrt (Matrix.rightCauchyGreen F)
  have hR_orth := polarFactor_mem_orthogonal hF.ne'
  have hR_L := orth_mul_left' hR_orth
  have hR_R := orth_mul_right' hR_orth
  have hU_pd := rightStretch_posDef hF.ne'
  have hU_det : U.det ≠ 0 := hU_pd.det_pos.ne'
  have hU_sym : Uᵀ = U := (rightStretch_isSymm F).eq
  have hUinv_sym : U⁻¹ᵀ = U⁻¹ := by rw [transpose_nonsing_inv, hU_sym]
  have hFU : F = R * U := polar_decomposition F
  have hdetF : F.det = U.det := (det_rightStretch_eq hF).symm
  have hFinv : F⁻¹ = U⁻¹ * Rᵀ := by
    refine inv_eq_right_inv ?_
    calc F * (U⁻¹ * Rᵀ) = R * (U * U⁻¹) * Rᵀ := by rw [hFU]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU_det), Matrix.mul_one, hR_R]
  have hcofT : F.cofactorᵀ = U.det • (U⁻¹ * Rᵀ) := by
    have hF_inv_mul : F⁻¹ * F = 1 := nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF.ne')
    calc F.cofactorᵀ = (F⁻¹ * F) * F.cofactorᵀ := by rw [hF_inv_mul, Matrix.one_mul]
      _ = F⁻¹ * (F * F.cofactorᵀ) := by simp only [Matrix.mul_assoc]
      _ = F⁻¹ * (F.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [Matrix.mul_cofactor_transpose]
      _ = U.det • (U⁻¹ * Rᵀ) := by rw [Matrix.mul_smul, Matrix.mul_one, hdetF, hFinv]
  have hcof : F.cofactor = U.det • (R * U⁻¹) := by
    rw [← transpose_transpose F.cofactor, hcofT, transpose_smul, transpose_mul,
      transpose_transpose, hUinv_sym]
  rw [neoHookePiolaStress_def, neoHookeBiotStress_def, hdetF, hcof, hFU]
  calc Rᵀ * (R * U + ((1 / μ) * deriv h U.det) • (U.det • (R * U⁻¹)))
      = (Rᵀ * R) * U + ((1 / μ) * deriv h U.det * U.det) • ((Rᵀ * R) * U⁻¹) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = U + ((1 / μ) * deriv h U.det * U.det) • U⁻¹ := by
          rw [hR_L, Matrix.one_mul, Matrix.one_mul]

/-- **Biot–Piola stress relation (Eq. (2.6))** for the Ciarlet–Geymonat model:
`T_Biot(U) = Rᵀ * S₁(F)` for `F = R * U` with `0 < F.det`. -/
theorem transpose_polarFactor_mul_cgPiolaStress (M : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) :
    (polarFactor F)ᵀ * cgPiolaStress M F =
      cgBiotStress M (CFC.sqrt (Matrix.rightCauchyGreen F)) := by
  have hU_pd := rightStretch_posDef hF.ne'
  have hpiola : cgPiolaStress M F = neoHookePiolaStress 1 (hCGNormalized M) F := by
    rw [cgPiolaStress_def, neoHookePiolaStress_def, deriv_hCGNormalized M hF, div_one, one_mul]
  rw [hpiola, cgBiotStress_eq_neoHookeBiotStress M hU_pd]
  exact transpose_polarFactor_mul_neoHookePiolaStress 1 (hCGNormalized M) hF

/-- General linearly independent face-normals equivalence Eq. (2.7) ↔ Eq. (2.8):
for any matrix `N : Matrix (Fin 3) (Fin 3) ℝ` with `N.det ≠ 0` (whose columns are three linearly
independent face normals), `T *ᵥ (Nᵀ i) = α • (Nᵀ i)` for all `i : Fin 3` iff `T = α • 1`. -/
theorem deadLoad_basis_normals_iff (T : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ)
    {N : Fin 3 → Fin 3 → ℝ} (hN : (Matrix.of N)ᵀ.det ≠ 0) :
    (∀ i : Fin 3, T *ᵥ N i = α • N i) ↔ T = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  set B : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of N)ᵀ
  constructor
  · intro h
    have hTB : T * B = α • B := by
      ext r i
      have hi := congrFun (h i) r
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      simpa only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul] using hi
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hN
    calc T = T * (B * B⁻¹) := by rw [mul_nonsing_inv B hunit, Matrix.mul_one]
      _ = (T * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (α • B) * B⁻¹ := by rw [hTB]
      _ = α • (B * B⁻¹) := Matrix.smul_mul α B B⁻¹
      _ = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [mul_nonsing_inv B hunit]
  · rintro rfl i
    ext r; simp only [smul_mulVec, one_mulVec, Pi.smul_apply]

end BiotPiolaAndNormals

/-! ### Section 3: Unit-Cube Divergence Theorem and Total Dead-Load Energy (Eq. (2.5)) -/

section UnitCubeDivergence

private lemma trace_fderivMatrix_eq (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (Elasticity.fderivMatrix φ x).trace = ∑ i : Fin 3, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i := by
  simp only [Matrix.trace, Matrix.diag, Elasticity.fderivMatrix_apply]

/-- **Unit-cube divergence theorem**: for any vector field `φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
continuous on `unitCube = [0, 1]³` and Fréchet differentiable on `(0, 1)³` with integrable
divergence `tr(Elasticity.fderivMatrix φ x)`, the volume integral equals the net outward boundary
flux across the six faces of `unitCube`. -/
theorem integral_unitCube_trace_eq_boundary_flux
    (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (Hc : ContinuousOn φ unitCube)
    (Hd : ∀ x ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1), DifferentiableAt ℝ φ x)
    (Hi : IntegrableOn (fun x ↦ (Elasticity.fderivMatrix φ x).trace) unitCube) :
    (∫ x in unitCube, (Elasticity.fderivMatrix φ x).trace) =
      ∑ i : Fin 3,
        ((∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
            (Pi.single i (1 : ℝ)) ⬝ᵥ φ (Fin.insertNth i (1 : ℝ) y)) +
          (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
            (-(Pi.single i (1 : ℝ))) ⬝ᵥ φ (Fin.insertNth i (0 : ℝ) y))) := by
  have hle : (0 : Fin 3 → ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have Hc_i : ∀ i : Fin 3, ContinuousOn (fun x ↦ φ x i) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
    fun i ↦ (continuous_apply i).comp_continuousOn Hc
  have Hd_i : ∀ x ∈ (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) \ ∅,
      ∀ i : Fin 3, HasFDerivAt (fun z ↦ φ z i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (fderiv ℝ φ x)) x :=
    fun x hx i ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp
      x (Hd x hx.1).hasFDerivAt)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (n := 2) (E := ℝ) (0 : Fin 3 → ℝ) 1 hle (fun i x ↦ φ x i)
    (fun i x ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (fderiv ℝ φ x))
    ∅ countable_empty Hc_i Hd_i
    (by
      simpa only [unitCube_def, trace_fderivMatrix_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] using Hi)
  rw [unitCube_def]
  simp_rw [trace_fderivMatrix_eq]
  refine hdiv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h0 : (0 : Fin 3 → ℝ) ∘ Fin.succAbove i = (0 : Fin 2 → ℝ) := funext fun _ ↦ rfl
  have h1 : (1 : Fin 3 → ℝ) ∘ Fin.succAbove i = (1 : Fin 2 → ℝ) := funext fun _ ↦ rfl
  simp only [h0, h1, Pi.zero_apply, Pi.one_apply, single_dotProduct, neg_dotProduct, one_mul,
    integral_neg, sub_eq_add_neg]

/-- **Total energy equivalence (Eq. (2.5))** for Rivlin's dead-load cube problem:
for any stored-energy density `W : Matrix (Fin 3) (Fin 3) ℝ → ℝ`, load `α : ℝ`, and deformation
`φ` satisfying the hypotheses of `integral_unitCube_trace_eq_boundary_flux` with
`IntegrableOn (fun x ↦ W (Elasticity.fderivMatrix φ x)) unitCube`, subtracting the boundary
dead-load traction work yields
`∫ x in unitCube, (W (Elasticity.fderivMatrix φ x) - α * (Elasticity.fderivMatrix φ x).trace)`. -/
theorem integral_unitCube_totalEnergy_eq (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (α : ℝ)
    (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (Hc : ContinuousOn φ unitCube)
    (Hd : ∀ x ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1), DifferentiableAt ℝ φ x)
    (HW : IntegrableOn (fun x ↦ W (Elasticity.fderivMatrix φ x)) unitCube)
    (Htr : IntegrableOn (fun x ↦ (Elasticity.fderivMatrix φ x).trace) unitCube) :
    (∫ x in unitCube, W (Elasticity.fderivMatrix φ x)) -
      ∑ i : Fin 3,
        ((∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
            (α • Pi.single i (1 : ℝ)) ⬝ᵥ φ (Fin.insertNth i (1 : ℝ) y)) +
          (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
            (α • -(Pi.single i (1 : ℝ))) ⬝ᵥ φ (Fin.insertNth i (0 : ℝ) y))) =
      ∫ x in unitCube,
        (W (Elasticity.fderivMatrix φ x) - α * (Elasticity.fderivMatrix φ x).trace) := by
  have hflux := integral_unitCube_trace_eq_boundary_flux φ Hc Hd Htr
  have hbd : ∑ i : Fin 3,
      ((∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          (α • Pi.single i (1 : ℝ)) ⬝ᵥ φ (Fin.insertNth i (1 : ℝ) y)) +
        (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          (α • -(Pi.single i (1 : ℝ))) ⬝ᵥ φ (Fin.insertNth i (0 : ℝ) y))) =
      α * ∫ x in unitCube, (Elasticity.fderivMatrix φ x).trace := by
    rw [hflux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_dotProduct, smul_eq_mul, MeasureTheory.integral_const_mul, mul_add]
  rw [hbd, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub HW (Htr.const_mul α)]

end UnitCubeDivergence

end Papers.arxiv_2408_03821
