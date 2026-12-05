module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Petrov–Galerkin Oblique Projections and Reduced-Order Trajectory Realizations

This module formalizes the linear-algebraic and dynamical foundations of Petrov–Galerkin oblique
projections and Non-intrusive Trajectory-based Optimization of Reduced-Order Models (NiTROM) from
Sections 1, 2.1, and 2.2 of `manuscript.tex` (`arXiv:2401.01290v1`,
Padovan, Vollmer, and Bodony) under standard Lean axioms.

## Main declarations

- **Oblique decoder and Petrov–Galerkin projector**:
  `petrovGalerkinDecoder`, `petrovGalerkinProj`, `petrovGalerkinProj_eq_mul`,
  `petrovGalerkinProj_eq_obliqueProj`, `transpose_mul_petrovGalerkinDecoder`,
  `isBiorthogonalPair_petrovGalerkinDecoder`, `petrovGalerkinProj_mul_self`,
  `petrovGalerkinProj_mul_left`, `petrovGalerkinProj_mul_decoder`,
  `transpose_mul_petrovGalerkinProj`, `range_petrovGalerkinProj`,
  `ker_petrovGalerkinProj`, `linearIndependent_and_rank_of_isUnit_transpose_mul`,
  `linearIndependent_and_rank_of_mem_stiefelMatrixSet`,
  `isSymm_petrovGalerkinProj_self`, `dotProduct_mulVec_sub_petrovGalerkinProj_self`,
  `petrovGalerkinProj_self_of_mem_stiefelMatrixSet`, `isUnit_transpose_mul_mul_right`,
  `petrovGalerkinDecoder_mul_right`, `isUnit_transpose_mul_mul_left_mul_right`,
  `petrovGalerkinDecoder_mul_psi_right`, `petrovGalerkinProj_mul_left_mul_right`.
- **Trajectories, subspace invariance, and realization equivalence**:
  `IsFullOrderTrajectory`, `IsAmbientPGTrajectory`, `IsReducedPGTrajectory`,
  `IsNiTROMTrajectory`, `nitromOutput`, `nitromCost`, `dotProduct_self_eq_norm_toLp_sq`,
  `nitromCost_eq_sum_norm_toLp_sq`, `petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory`,
  `mem_range_mulVecLin_of_isAmbientPGTrajectory`, `ambient_to_reduced_petrovGalerkin`,
  `reduced_to_ambient_petrovGalerkin`, `isNiTROMTrajectory_petrovGalerkin_iff`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{sec:math_form}`, `\eqref{eq:fom}` (lines 134–142): `IsFullOrderTrajectory`.
  - `\label{subsec:petrov_galerkin_models}`, `\eqref{eq:rom}`, `\eqref{eq:rom_z}` (lines 76–84,
    148–176): `petrovGalerkinDecoder`, `petrovGalerkinProj`, biorthogonality, idempotence,
    range/kernel characterization, full-rank necessity, Galerkin orthogonality,
    `IsAmbientPGTrajectory`, `IsReducedPGTrajectory`, `ambient_to_reduced_petrovGalerkin`,
    `reduced_to_ambient_petrovGalerkin`.
  - `\label{subsec:non_intrusive_models}`, `\eqref{eq:rom_ni}`, `\eqref{eq:opt_problem}`
    (lines 178–235): `IsNiTROMTrajectory`, `nitromOutput`, `nitromCost`, and
    `isNiTROMTrajectory_petrovGalerkin_iff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_01290

/-! ### 1. Oblique Decoder and Petrov–Galerkin Projection -/

section DecoderAndProjector

open Matrix

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- The linear Petrov–Galerkin decoder $\Phi (\Psi^{\mathsf{T}} \Phi)^{-1}$ mapping reduced
coordinates in `r → ℝ` into the ambient state space `n → ℝ`. -/
noncomputable def petrovGalerkinDecoder (Φ Ψ : Matrix n r ℝ) : Matrix n r ℝ := Φ * (Ψᵀ * Φ)⁻¹

/-- Definitional expansion of `petrovGalerkinDecoder`. -/
theorem petrovGalerkinDecoder_def (Φ Ψ : Matrix n r ℝ) :
    petrovGalerkinDecoder Φ Ψ = Φ * (Ψᵀ * Φ)⁻¹ := by rfl

@[simp, grind =] theorem petrovGalerkinDecoder_zero_left (Ψ : Matrix n r ℝ) :
    petrovGalerkinDecoder (0 : Matrix n r ℝ) Ψ = 0 := by
  rw [petrovGalerkinDecoder_def, Matrix.zero_mul]

@[simp, grind =] theorem petrovGalerkinDecoder_zero_right (Φ : Matrix n r ℝ) :
    petrovGalerkinDecoder Φ (0 : Matrix n r ℝ) = 0 := by
  rw [petrovGalerkinDecoder_def, transpose_zero, Matrix.zero_mul, Matrix.inv_zero, Matrix.mul_zero]

/-- The oblique Petrov–Galerkin projection operator
$\mathbb{P} = \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \Psi^{\mathsf{T}}$. -/
noncomputable def petrovGalerkinProj (Φ Ψ : Matrix n r ℝ) : Matrix n n ℝ :=
  petrovGalerkinDecoder Φ Ψ * Ψᵀ

/-- Definitional expansion of `petrovGalerkinProj`. -/
theorem petrovGalerkinProj_def (Φ Ψ : Matrix n r ℝ) :
    petrovGalerkinProj Φ Ψ = petrovGalerkinDecoder Φ Ψ * Ψᵀ := by rfl

/-- Explicit triple-product expansion `petrovGalerkinProj Φ Ψ = Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ`. -/
theorem petrovGalerkinProj_eq_mul (Φ Ψ : Matrix n r ℝ) :
    petrovGalerkinProj Φ Ψ = Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ := by rfl

/-- Bridge expressing `petrovGalerkinProj` via `Matrix.obliqueProj`. -/
theorem petrovGalerkinProj_eq_obliqueProj (Φ Ψ : Matrix n r ℝ) :
    petrovGalerkinProj Φ Ψ = obliqueProj (petrovGalerkinDecoder Φ Ψ) Ψ := by
  rw [petrovGalerkinProj_def, obliqueProj_def]

@[simp, grind =] theorem petrovGalerkinProj_zero_left (Ψ : Matrix n r ℝ) :
    petrovGalerkinProj (0 : Matrix n r ℝ) Ψ = 0 := by
  rw [petrovGalerkinProj_def, petrovGalerkinDecoder_zero_left, Matrix.zero_mul]

@[simp, grind =] theorem petrovGalerkinProj_zero_right (Φ : Matrix n r ℝ) :
    petrovGalerkinProj Φ (0 : Matrix n r ℝ) = 0 := by
  rw [petrovGalerkinProj_def, transpose_zero, Matrix.mul_zero]

/-- When `Ψᵀ * Φ` is invertible, `Ψᵀ` is a left inverse of `petrovGalerkinDecoder Φ Ψ`. -/
theorem transpose_mul_petrovGalerkinDecoder {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    Ψᵀ * petrovGalerkinDecoder Φ Ψ = 1 := by
  rw [petrovGalerkinDecoder_def, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM)]

/-- Matrix–vector encoder left-invertibility `Ψᵀ *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ z) = z`. -/
theorem transpose_mulVec_petrovGalerkinDecoder {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (z : r → ℝ) : Ψᵀ *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ z) = z := by
  rw [mulVec_mulVec, transpose_mul_petrovGalerkinDecoder hM, one_mulVec]

/-- When `Ψᵀ * Φ` is invertible, `(petrovGalerkinDecoder Φ Ψ, Ψ)` forms a biorthogonal pair. -/
theorem isBiorthogonalPair_petrovGalerkinDecoder {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    IsBiorthogonalPair (petrovGalerkinDecoder Φ Ψ) Ψ :=
  isBiorthogonalPair_real_iff.mpr (transpose_mul_petrovGalerkinDecoder hM)

/-- Idempotence of the oblique Petrov–Galerkin projector when `Ψᵀ * Φ` is invertible. -/
theorem petrovGalerkinProj_mul_self {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    petrovGalerkinProj Φ Ψ * petrovGalerkinProj Φ Ψ = petrovGalerkinProj Φ Ψ := by
  rw [petrovGalerkinProj_eq_obliqueProj]
  exact obliqueProj_mul_self (isBiorthogonalPair_petrovGalerkinDecoder hM)

/-- Matrix–vector idempotence of `petrovGalerkinProj Φ Ψ`. -/
theorem petrovGalerkinProj_mulVec_self {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (x : n → ℝ) :
    petrovGalerkinProj Φ Ψ *ᵥ (petrovGalerkinProj Φ Ψ *ᵥ x) = petrovGalerkinProj Φ Ψ *ᵥ x := by
  rw [mulVec_mulVec, petrovGalerkinProj_mul_self hM]

/-- The Petrov–Galerkin projector fixes the trial basis on the left. -/
theorem petrovGalerkinProj_mul_left {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    petrovGalerkinProj Φ Ψ * Φ = Φ := by
  calc petrovGalerkinProj Φ Ψ * Φ
      = Φ * ((Ψᵀ * Φ)⁻¹ * (Ψᵀ * Φ)) := by
          rw [petrovGalerkinProj_eq_mul]; simp only [Matrix.mul_assoc]
    _ = Φ := by rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM), Matrix.mul_one]

/-- Matrix–vector trial-basis invariance `petrovGalerkinProj Φ Ψ *ᵥ (Φ *ᵥ z) = Φ *ᵥ z`. -/
theorem petrovGalerkinProj_mulVec_left {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (z : r → ℝ) :
    petrovGalerkinProj Φ Ψ *ᵥ (Φ *ᵥ z) = Φ *ᵥ z := by
  rw [mulVec_mulVec, petrovGalerkinProj_mul_left hM]

/-- The Petrov–Galerkin projector fixes the oblique decoder on the left. -/
theorem petrovGalerkinProj_mul_decoder {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    petrovGalerkinProj Φ Ψ * petrovGalerkinDecoder Φ Ψ = petrovGalerkinDecoder Φ Ψ := by
  rw [petrovGalerkinProj_eq_obliqueProj]
  exact obliqueProj_mul_left (isBiorthogonalPair_petrovGalerkinDecoder hM)

/-- Matrix–vector decoder invariance under `petrovGalerkinProj Φ Ψ`. -/
theorem petrovGalerkinProj_mulVec_decoder {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (z : r → ℝ) :
    petrovGalerkinProj Φ Ψ *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ z) =
      petrovGalerkinDecoder Φ Ψ *ᵥ z := by rw [mulVec_mulVec, petrovGalerkinProj_mul_decoder hM]

/-- Left-transpose invariance of the test basis: `Ψᵀ * petrovGalerkinProj Φ Ψ = Ψᵀ`. -/
theorem transpose_mul_petrovGalerkinProj {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    Ψᵀ * petrovGalerkinProj Φ Ψ = Ψᵀ := by
  rw [petrovGalerkinProj_eq_obliqueProj]
  exact transpose_mul_obliqueProj (isBiorthogonalPair_petrovGalerkinDecoder hM)

/-- Matrix–vector test-basis invariance `Ψᵀ *ᵥ (petrovGalerkinProj Φ Ψ *ᵥ x) = Ψᵀ *ᵥ x`. -/
theorem transpose_mulVec_petrovGalerkinProj {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (x : n → ℝ) : Ψᵀ *ᵥ (petrovGalerkinProj Φ Ψ *ᵥ x) = Ψᵀ *ᵥ x := by
  rw [mulVec_mulVec, transpose_mul_petrovGalerkinProj hM]

/-- When `Ψᵀ * Φ` is invertible, the range of `petrovGalerkinProj Φ Ψ` equals `Range(Φ)`. -/
theorem range_petrovGalerkinProj {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    LinearMap.range (petrovGalerkinProj Φ Ψ).mulVecLin = LinearMap.range Φ.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Ψᵀ * Φ)⁻¹ *ᵥ (Ψᵀ *ᵥ x), by
      simp only [mulVecLin_apply, petrovGalerkinProj_eq_mul, mulVec_mulVec, Matrix.mul_assoc]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨Φ *ᵥ z, by simp only [mulVecLin_apply, petrovGalerkinProj_mulVec_left hM]⟩

/-- When `Ψᵀ * Φ` is invertible, the kernel of `petrovGalerkinProj Φ Ψ` equals `Ker(Ψᵀ)`. -/
theorem ker_petrovGalerkinProj {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    LinearMap.ker (petrovGalerkinProj Φ Ψ).mulVecLin = LinearMap.ker Ψᵀ.mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact ⟨fun hx ↦ by rw [← transpose_mulVec_petrovGalerkinProj hM, hx, mulVec_zero],
    fun hx ↦ by rw [petrovGalerkinProj_def, ← mulVec_mulVec, hx, mulVec_zero]⟩

private lemma linearIndependent_transpose_and_rank_of_isUnit {Φ Ψ : Matrix n r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) : LinearIndependent ℝ Φᵀ ∧ Φ.rank = Fintype.card r := by
  have hleft : ((Ψᵀ * Φ)⁻¹ * Ψᵀ) * Φ = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM)]
  have hinj : Function.Injective Φ.mulVecLin := fun u v huv ↦ by
    have hmul : ((Ψᵀ * Φ)⁻¹ * Ψᵀ) *ᵥ (Φ *ᵥ u) = ((Ψᵀ * Φ)⁻¹ * Ψᵀ) *ᵥ (Φ *ᵥ v) :=
      congrArg (((Ψᵀ * Φ)⁻¹ * Ψᵀ) *ᵥ ·) huv
    rwa [mulVec_mulVec, mulVec_mulVec, hleft, one_mulVec, one_mulVec] at hmul
  have hli : LinearIndependent ℝ Φᵀ :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hmul0 : Φ *ᵥ c = 0 := by
        ext i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, mulVec,
          dotProduct, mul_comm, Pi.zero_apply] using congr_fun hc i
      exact fun j ↦ congr_fun (hinj (hmul0.trans Φ.mulVec_zero.symm)) j
  have hrank : Φ.rank = Fintype.card r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  exact ⟨hli, hrank⟩

/-- Full-rank necessity: if `Ψᵀ * Φ` is invertible, then both `Φ` and `Ψ` have linearly independent
columns and full column rank `Fintype.card r`. -/
theorem linearIndependent_and_rank_of_isUnit_transpose_mul {Φ Ψ : Matrix n r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) :
    LinearIndependent ℝ Φᵀ ∧ LinearIndependent ℝ Ψᵀ ∧
      Φ.rank = Fintype.card r ∧ Ψ.rank = Fintype.card r := by
  have hM_tr : IsUnit (Φᵀ * Ψ) := by
    rw [isUnit_iff_isUnit_det, show Φᵀ * Ψ = (Ψᵀ * Φ)ᵀ by rw [transpose_mul, transpose_transpose],
      det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hM
  obtain ⟨hΦ_li, hΦ_rk⟩ := linearIndependent_transpose_and_rank_of_isUnit hM
  obtain ⟨hΨ_li, hΨ_rk⟩ := linearIndependent_transpose_and_rank_of_isUnit hM_tr
  exact ⟨hΦ_li, hΨ_li, hΦ_rk, hΨ_rk⟩

/-- Every matrix in `Matrix.stiefelMatrixSet n r` has linearly independent columns and full rank
`Fintype.card r`. -/
theorem linearIndependent_and_rank_of_mem_stiefelMatrixSet {Ψ : Matrix n r ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet n r) :
    LinearIndependent ℝ Ψᵀ ∧ Ψ.rank = Fintype.card r := by
  have hunit : IsUnit (Ψᵀ * Ψ) := by
    rw [isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hΨ)]; exact isUnit_one
  have hall := linearIndependent_and_rank_of_isUnit_transpose_mul hunit
  exact ⟨hall.1, hall.2.2.1⟩

/-- In the Galerkin special case `Ψ = Φ`, the projector `petrovGalerkinProj Φ Φ` is symmetric. -/
theorem isSymm_petrovGalerkinProj_self (Φ : Matrix n r ℝ) : (petrovGalerkinProj Φ Φ).IsSymm := by
  change (petrovGalerkinProj Φ Φ)ᵀ = petrovGalerkinProj Φ Φ
  rw [petrovGalerkinProj_eq_mul, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Galerkin orthogonality: when `Φᵀ * Φ` is invertible, `x - petrovGalerkinProj Φ Φ *ᵥ x` is
Euclidean-orthogonal to every `Φ *ᵥ v` in the column span of `Φ`. -/
theorem dotProduct_mulVec_sub_petrovGalerkinProj_self {Φ : Matrix n r ℝ} (hΦ : IsUnit (Φᵀ * Φ))
    (v : r → ℝ) (x : n → ℝ) :
    dotProduct (Φ *ᵥ v) (x - petrovGalerkinProj Φ Φ *ᵥ x) = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub,
    transpose_mulVec_petrovGalerkinProj hΦ, sub_self, zero_dotProduct]

/-- For `Φ ∈ Matrix.stiefelMatrixSet n r`, the Galerkin projector reduces to `Φ * Φᵀ`. -/
theorem petrovGalerkinProj_self_of_mem_stiefelMatrixSet {Φ : Matrix n r ℝ}
    (hΦ : Φ ∈ stiefelMatrixSet n r) : petrovGalerkinProj Φ Φ = Φ * Φᵀ := by
  rw [petrovGalerkinProj_eq_mul, isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hΦ),
    inv_one, Matrix.mul_one]

/-- Right `GL_r` basis-change preservation of invertibility in `Φ`. -/
theorem isUnit_transpose_mul_mul_right {Φ Ψ : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) : IsUnit (Ψᵀ * (Φ * R)) := by
  rw [← Matrix.mul_assoc]; exact hM.mul hR

/-- Right `GL_r` invariance of the oblique decoder in `Φ`. -/
theorem petrovGalerkinDecoder_mul_right {Φ Ψ : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) :
    petrovGalerkinDecoder (Φ * R) Ψ = petrovGalerkinDecoder Φ Ψ := by
  have hMdet : IsUnit (Ψᵀ * Φ).det := (isUnit_iff_isUnit_det _).mp hM
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR
  have hinv : (Ψᵀ * (Φ * R))⁻¹ = R⁻¹ * (Ψᵀ * Φ)⁻¹ := inv_eq_left_inv <| by
    calc R⁻¹ * (Ψᵀ * Φ)⁻¹ * (Ψᵀ * (Φ * R))
        = R⁻¹ * ((Ψᵀ * Φ)⁻¹ * (Ψᵀ * Φ)) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hMdet, Matrix.mul_one, nonsing_inv_mul _ hRdet]
  rw [petrovGalerkinDecoder_def, petrovGalerkinDecoder_def, hinv,
    ← Matrix.mul_assoc (Φ * R), Matrix.mul_assoc Φ R R⁻¹, mul_nonsing_inv _ hRdet, Matrix.mul_one]

/-- Simultaneous `GL_r × GL_r` basis-change preservation of invertibility. -/
theorem isUnit_transpose_mul_mul_left_mul_right {Φ Ψ : Matrix n r ℝ} {R S : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) (hS : IsUnit S) :
    IsUnit ((Ψ * S)ᵀ * (Φ * R)) := by
  have hST : IsUnit Sᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hS
  rw [transpose_mul, Matrix.mul_assoc Sᵀ Ψᵀ (Φ * R), ← Matrix.mul_assoc Ψᵀ Φ R]
  exact hST.mul (hM.mul hR)

/-- Right `GL_r` equivariance of the oblique decoder in `Ψ`. -/
theorem petrovGalerkinDecoder_mul_psi_right {Φ Ψ : Matrix n r ℝ} {S : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hS : IsUnit S) :
    petrovGalerkinDecoder Φ (Ψ * S) = petrovGalerkinDecoder Φ Ψ * (Sᵀ)⁻¹ := by
  have hMdet : IsUnit (Ψᵀ * Φ).det := (isUnit_iff_isUnit_det _).mp hM
  have hSTdet : IsUnit Sᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hS
  have hinv : ((Ψ * S)ᵀ * Φ)⁻¹ = (Ψᵀ * Φ)⁻¹ * (Sᵀ)⁻¹ := inv_eq_left_inv <| by
    calc (Ψᵀ * Φ)⁻¹ * (Sᵀ)⁻¹ * ((Ψ * S)ᵀ * Φ)
        = (Ψᵀ * Φ)⁻¹ * ((Sᵀ)⁻¹ * Sᵀ) * (Ψᵀ * Φ) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hSTdet, Matrix.mul_one, nonsing_inv_mul _ hMdet]
  rw [petrovGalerkinDecoder_def, petrovGalerkinDecoder_def, hinv, Matrix.mul_assoc]

/-- Bi-`GL_r` invariance of the oblique Petrov–Galerkin projector. -/
theorem petrovGalerkinProj_mul_left_mul_right {Φ Ψ : Matrix n r ℝ} {R S : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) (hS : IsUnit S) :
    petrovGalerkinProj (Φ * R) (Ψ * S) = petrovGalerkinProj Φ Ψ := by
  have hMS : IsUnit ((Ψ * S)ᵀ * Φ) := by
    have hST : IsUnit Sᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hS
    rw [transpose_mul, Matrix.mul_assoc]; exact hST.mul hM
  have hSTdet : IsUnit Sᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hS
  rw [petrovGalerkinProj_def, petrovGalerkinDecoder_mul_right hMS hR,
    petrovGalerkinDecoder_mul_psi_right hM hS, transpose_mul,
    Matrix.mul_assoc (petrovGalerkinDecoder Φ Ψ) (Sᵀ)⁻¹ (Sᵀ * Ψᵀ),
    ← Matrix.mul_assoc (Sᵀ)⁻¹ Sᵀ Ψᵀ, nonsing_inv_mul _ hSTdet, Matrix.one_mul,
    ← petrovGalerkinProj_def]

end DecoderAndProjector

/-! ### 2. Full-Order, Petrov–Galerkin, and NiTROM Trajectories -/

section TrajectoryDefs

/-- Predicate that `x` solves `dx/dt = f (x t) (u t)` on `[t₀, T]` with `x t₀ = x₀`. -/
def IsFullOrderTrajectory {n m : Type*} (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : ℝ → n → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f (x t) (u t)) t

/-- Definitional expansion of `IsFullOrderTrajectory`. -/
theorem isFullOrderTrajectory_def {n m : Type*} (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : ℝ → n → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) : IsFullOrderTrajectory f x u x₀ t₀ T ↔
      x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f (x t) (u t)) t := by rfl

@[simp, grind =] theorem isFullOrderTrajectory_iff {n m : Type*}
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ} :
    IsFullOrderTrajectory f x u x₀ t₀ T ↔
      x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f (x t) (u t)) t := by rfl

section PGAndNiTROMDefs

variable {n r m p : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Predicate that `xHat` solves the ambient Petrov–Galerkin model on `[t₀, T]`. -/
def IsAmbientPGTrajectory (Φ Ψ : Matrix n r ℝ) (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xHat : ℝ → n → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) : Prop :=
  xHat t₀ = petrovGalerkinProj Φ Ψ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
    HasDerivAt xHat (petrovGalerkinProj Φ Ψ *ᵥ f (petrovGalerkinProj Φ Ψ *ᵥ xHat t) (u t)) t

/-- Definitional expansion of `IsAmbientPGTrajectory`. -/
theorem isAmbientPGTrajectory_def (Φ Ψ : Matrix n r ℝ) (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xHat : ℝ → n → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) :
    IsAmbientPGTrajectory Φ Ψ f xHat u x₀ t₀ T ↔
      xHat t₀ = petrovGalerkinProj Φ Ψ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
        HasDerivAt xHat
          (petrovGalerkinProj Φ Ψ *ᵥ f (petrovGalerkinProj Φ Ψ *ᵥ xHat t) (u t)) t := by rfl

@[simp, grind =] theorem isAmbientPGTrajectory_iff {Φ Ψ : Matrix n r ℝ}
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ} :
    IsAmbientPGTrajectory Φ Ψ f xHat u x₀ t₀ T ↔
      xHat t₀ = petrovGalerkinProj Φ Ψ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
        HasDerivAt xHat
          (petrovGalerkinProj Φ Ψ *ᵥ f (petrovGalerkinProj Φ Ψ *ᵥ xHat t) (u t)) t := by rfl

/-- Predicate that `zHat` solves the reduced Petrov–Galerkin system on `[t₀, T]`. -/
def IsReducedPGTrajectory (Φ Ψ : Matrix n r ℝ) (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (zHat : ℝ → r → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) : Prop :=
  zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
    HasDerivAt zHat (Ψᵀ *ᵥ f (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) (u t)) t

/-- Definitional expansion of `IsReducedPGTrajectory`. -/
theorem isReducedPGTrajectory_def (Φ Ψ : Matrix n r ℝ) (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (zHat : ℝ → r → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) :
    IsReducedPGTrajectory Φ Ψ f zHat u x₀ t₀ T ↔ zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
      HasDerivAt zHat (Ψᵀ *ᵥ f (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) (u t)) t := by rfl

@[simp, grind =] theorem isReducedPGTrajectory_iff {Φ Ψ : Matrix n r ℝ}
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {zHat : ℝ → r → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ} :
    IsReducedPGTrajectory Φ Ψ f zHat u x₀ t₀ T ↔ zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
      HasDerivAt zHat (Ψᵀ *ᵥ f (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) (u t)) t := by rfl

/-- Decoded NiTROM output trajectory `t ↦ h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t)`. -/
noncomputable def nitromOutput (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (zHat : ℝ → r → ℝ)
    (t : ℝ) : p → ℝ := h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t)

/-- Definitional expansion of `nitromOutput`. -/
theorem nitromOutput_def (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (zHat : ℝ → r → ℝ) :
    nitromOutput Φ Ψ h zHat = fun t ↦ h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) := by rfl

@[simp, grind =] theorem nitromOutput_apply (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ))
    (zHat : ℝ → r → ℝ) (t : ℝ) :
    nitromOutput Φ Ψ h zHat t = h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) := by rfl

end PGAndNiTROMDefs

/-- Predicate that `zHat` solves the non-intrusive reduced model `dzHat/dt = fr (zHat t) (u t)` on
`[t₀, T]` with `zHat t₀ = Ψᵀ *ᵥ x₀`. -/
def IsNiTROMTrajectory {n r m : Type*} [Fintype n] (Ψ : Matrix n r ℝ)
    (fr : (r → ℝ) → (m → ℝ) → (r → ℝ)) (zHat : ℝ → r → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (t₀ T : ℝ) : Prop :=
  zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt zHat (fr (zHat t) (u t)) t

/-- Definitional expansion of `IsNiTROMTrajectory`. -/
theorem isNiTROMTrajectory_def {n r m : Type*} [Fintype n] (Ψ : Matrix n r ℝ)
    (fr : (r → ℝ) → (m → ℝ) → (r → ℝ)) (zHat : ℝ → r → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (t₀ T : ℝ) : IsNiTROMTrajectory Ψ fr zHat u x₀ t₀ T ↔
      zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt zHat (fr (zHat t) (u t)) t := by rfl

@[simp, grind =] theorem isNiTROMTrajectory_iff {n r m : Type*} [Fintype n] {Ψ : Matrix n r ℝ}
    {fr : (r → ℝ) → (m → ℝ) → (r → ℝ)} {zHat : ℝ → r → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ} :
    IsNiTROMTrajectory Ψ fr zHat u x₀ t₀ T ↔
      zHat t₀ = Ψᵀ *ᵥ x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt zHat (fr (zHat t) (u t)) t := by rfl

/-- Sampled squared Euclidean output-error cost
$J = \sum_{i=0}^{N-1} \|y(t_i) - \hat{y}(t_i)\|_2^2$. -/
noncomputable def nitromCost {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, dotProduct (y (times i) - nitromOutput Φ Ψ h zHat (times i))
    (y (times i) - nitromOutput Φ Ψ h zHat (times i))

/-- Definitional expansion of `nitromCost`. -/
theorem nitromCost_def {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) : nitromCost Φ Ψ h y zHat times = ∑ i : Fin N,
      dotProduct (y (times i) - nitromOutput Φ Ψ h zHat (times i))
        (y (times i) - nitromOutput Φ Ψ h zHat (times i)) := by rfl

@[simp, grind =] theorem nitromCost_zero_samples {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) (times : Fin 0 → ℝ) : nitromCost Φ Ψ h y zHat times = 0 := by
  rw [nitromCost_def, Finset.univ_eq_empty, Finset.sum_empty]

/-- Nonnegativity of `nitromCost`. -/
theorem nitromCost_nonneg {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) : 0 ≤ nitromCost Φ Ψ h y zHat times := by
  rw [nitromCost_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Bridge identifying `dotProduct v v` on `p → ℝ` with `‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem dotProduct_self_eq_norm_toLp_sq {p : Type*} [Fintype p] (v : p → ℝ) :
    dotProduct v v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ p)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

/-- `nitromCost` equals the sum of squared Euclidean $\ell_2$ output errors on `EuclideanSpace ℝ p`.
-/
theorem nitromCost_eq_sum_norm_toLp_sq {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) :
    nitromCost Φ Ψ h y zHat times = ∑ i : Fin N,
      ‖(WithLp.toLp 2 (y (times i) - nitromOutput Φ Ψ h zHat (times i)) :
        EuclideanSpace ℝ p)‖ ^ 2 := by
  rw [nitromCost_def]; exact Finset.sum_congr rfl fun _ _ ↦ dotProduct_self_eq_norm_toLp_sq _

end TrajectoryDefs

/-! ### 3. Realization Equivalence and Subspace Invariance -/

section RealizationEquivalence

private lemma hasDerivAt_mulVec {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    {g : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ} (hg : HasDerivAt g v t) :
    HasDerivAt (fun s ↦ A *ᵥ g s) (A *ᵥ v) t := by
  rw [hasDerivAt_pi] at hg ⊢
  exact fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hg j).const_mul (A i j)

private lemma eq_of_hasDerivAt_zero_on_Icc {α : Type*} {e : ℝ → α → ℝ} {t₀ T : ℝ}
    (he0 : e t₀ = 0) (hderiv : ∀ s ∈ Set.Icc t₀ T, HasDerivAt e 0 s)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) : e t = 0 := by
  ext i
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact congr_fun he0 i
  · let g : ℝ → ℝ := fun s ↦ e s i
    have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
    have hcont : ContinuousOn g (Set.Icc t₀ t) := fun s hs ↦
      ((hasDerivAt_pi.mp (hderiv s (hsub hs)) i).continuousAt).continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt g 0 s := fun s hs ↦
      hasDerivAt_pi.mp (hderiv s (hsub (Set.Ioo_subset_Icc_self hs))) i
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hdiff
    have hsub0 : e t i - e t₀ i = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    have hg0 : e t₀ i = 0 := by simpa only [Pi.zero_apply] using congr_fun he0 i
    simp only [Pi.zero_apply]; linarith

variable {n r m p : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Subspace invariance of the ambient Petrov–Galerkin model on `[t₀, T]`. -/
theorem petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory
    {Φ Ψ : Matrix n r ℝ} {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hx : IsAmbientPGTrajectory Φ Ψ f xHat u x₀ t₀ T)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    petrovGalerkinProj Φ Ψ *ᵥ xHat t = xHat t := by
  rcases (isAmbientPGTrajectory_def _ _ _ _ _ _ _ _).mp hx with ⟨hx0, hxderiv⟩
  let P := petrovGalerkinProj Φ Ψ
  let e : ℝ → n → ℝ := (fun s ↦ P *ᵥ xHat s) - xHat
  have he0 : e t₀ = 0 := by
    ext i
    simp only [e, Pi.sub_apply, hx0, P, petrovGalerkinProj_mulVec_self hM, sub_self, Pi.zero_apply]
  have hederiv : ∀ s ∈ Set.Icc t₀ T, HasDerivAt e 0 s := fun s hs ↦ by
    have h1 := hasDerivAt_mulVec P (hxderiv s hs)
    rw [petrovGalerkinProj_mulVec_self hM] at h1
    simpa only [sub_self] using h1.sub (hxderiv s hs)
  exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_on_Icc he0 hederiv ht)

/-- Every ambient Petrov–Galerkin trajectory remains inside `LinearMap.range Φ.mulVecLin` on
`[t₀, T]`. -/
theorem mem_range_mulVecLin_of_isAmbientPGTrajectory
    {Φ Ψ : Matrix n r ℝ} {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hx : IsAmbientPGTrajectory Φ Ψ f xHat u x₀ t₀ T)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    xHat t ∈ LinearMap.range Φ.mulVecLin := by
  rw [← range_petrovGalerkinProj hM]
  exact ⟨xHat t, petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory hM hx ht⟩

/-- Forward Petrov–Galerkin realization equivalence: encoding an ambient trajectory via `Ψᵀ` yields
a reduced trajectory that exactly reconstructs `xHat` and its outputs on `[t₀, T]`. -/
theorem ambient_to_reduced_petrovGalerkin
    {Φ Ψ : Matrix n r ℝ} {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {xHat : ℝ → n → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hx : IsAmbientPGTrajectory Φ Ψ f xHat u x₀ t₀ T) :
    IsReducedPGTrajectory Φ Ψ f (fun t ↦ Ψᵀ *ᵥ xHat t) u x₀ t₀ T ∧
      (∀ t ∈ Set.Icc t₀ T, petrovGalerkinDecoder Φ Ψ *ᵥ (Ψᵀ *ᵥ xHat t) = xHat t) ∧
      (∀ t ∈ Set.Icc t₀ T, h (petrovGalerkinProj Φ Ψ *ᵥ xHat t) =
        nitromOutput Φ Ψ h (fun s ↦ Ψᵀ *ᵥ xHat s) t) := by
  have hrec : ∀ t ∈ Set.Icc t₀ T, petrovGalerkinDecoder Φ Ψ *ᵥ (Ψᵀ *ᵥ xHat t) = xHat t :=
    fun t ht ↦ by
      rw [Matrix.mulVec_mulVec, ← petrovGalerkinProj_def,
        petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory hM hx ht]
  rcases (isAmbientPGTrajectory_def _ _ _ _ _ _ _ _).mp hx with ⟨hx0, hxderiv⟩
  have hred : IsReducedPGTrajectory Φ Ψ f (fun t ↦ Ψᵀ *ᵥ xHat t) u x₀ t₀ T := by
    rw [isReducedPGTrajectory_def]
    refine ⟨by rw [hx0, transpose_mulVec_petrovGalerkinProj hM], fun t ht ↦ ?_⟩
    have h1 := hasDerivAt_mulVec Ψᵀ (hxderiv t ht)
    rwa [transpose_mulVec_petrovGalerkinProj hM,
      petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory hM hx ht, ← hrec t ht] at h1
  refine ⟨hred, hrec, fun t ht ↦ ?_⟩
  rw [nitromOutput_apply, hrec t ht, petrovGalerkinProj_mulVec_eq_of_isAmbientPGTrajectory hM hx ht]

/-- Backward Petrov–Galerkin realization equivalence: decoding a reduced trajectory via
`petrovGalerkinDecoder Φ Ψ` yields an ambient trajectory whose `Ψᵀ`-encoding is `zHat`. -/
theorem reduced_to_ambient_petrovGalerkin
    {Φ Ψ : Matrix n r ℝ} {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {zHat : ℝ → r → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hz : IsReducedPGTrajectory Φ Ψ f zHat u x₀ t₀ T) :
    IsAmbientPGTrajectory Φ Ψ f (fun t ↦ petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) u x₀ t₀ T ∧
      ∀ t : ℝ, Ψᵀ *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t) = zHat t := by
  rcases (isReducedPGTrajectory_def _ _ _ _ _ _ _ _).mp hz with ⟨hz0, hzderiv⟩
  refine ⟨?_, fun t ↦ transpose_mulVec_petrovGalerkinDecoder hM (zHat t)⟩
  rw [isAmbientPGTrajectory_def]
  refine ⟨by rw [hz0, Matrix.mulVec_mulVec, ← petrovGalerkinProj_def], fun t ht ↦ ?_⟩
  have h1 := hasDerivAt_mulVec (petrovGalerkinDecoder Φ Ψ) (hzderiv t ht)
  rw [Matrix.mulVec_mulVec, ← petrovGalerkinProj_def] at h1
  rwa [petrovGalerkinProj_mulVec_decoder hM]

/-- Specializing `IsNiTROMTrajectory` to the Petrov–Galerkin projected drift recovers
`IsReducedPGTrajectory` identically. -/
theorem isNiTROMTrajectory_petrovGalerkin_iff (Φ Ψ : Matrix n r ℝ)
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (zHat : ℝ → r → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (t₀ T : ℝ) :
    IsNiTROMTrajectory Ψ (fun z v ↦ Ψᵀ *ᵥ f (petrovGalerkinDecoder Φ Ψ *ᵥ z) v)
      zHat u x₀ t₀ T ↔ IsReducedPGTrajectory Φ Ψ f zHat u x₀ t₀ T := by rfl

end RealizationEquivalence

end Papers.arxiv_2401_01290
