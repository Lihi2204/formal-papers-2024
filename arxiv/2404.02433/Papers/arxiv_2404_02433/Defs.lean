module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Core TPFA Discretization and Homogeneous Reference Operators

Shared discrete grid carriers, harmonic face conductivities, scaled Two-Point Flux-Approximation
(TPFA) bilinear forms and symmetric positive definite stiffness matrices, discrete boundary flux
recovery and effective thermal conductivity formulas, and spatially homogeneous reference
preconditioner operators on structured three-dimensional meshes.

## Main declarations

* `Papers.arxiv_2404_02433.GridIndex`, `Papers.arxiv_2404_02433.meshStep`,
  `Papers.arxiv_2404_02433.scaledConductivity`: structured `Nx × Ny × Nz` voxel grid index set
  `\mathcal{I}_h`, directional mesh spacing `h^\diamond = L^\diamond / N^\diamond`, and scaled
  elementwise conductivities `\tilde{\kappa}^\diamond_{i,j,k} = \kappa^\diamond_{i,j,k} / h^2`.
* `Papers.arxiv_2404_02433.harmonicFaceX`, `Papers.arxiv_2404_02433.harmonicFaceY`,
  `Papers.arxiv_2404_02433.harmonicFaceZ`: internal face harmonic-average conductivities via
  `NumericalAnalysis.DiscontinuousGalerkin.harmonicMean`.
* `Papers.arxiv_2404_02433.tpfaBilinearStar`, `Papers.arxiv_2404_02433.tpfaBilinearIn`,
  `Papers.arxiv_2404_02433.tpfaBilinearOut`, `Papers.arxiv_2404_02433.tpfaBilinear`,
  `Papers.arxiv_2404_02433.tpfaMatrix`, `Papers.arxiv_2404_02433.tpfaRhs`: scaled TPFA
  bilinear forms, symmetric positive definite system matrix `A`, right-hand vector `b`, and
  constant-solution invariance when `pIn = pOut`.
* `Papers.arxiv_2404_02433.inletFaceFlux`, `Papers.arxiv_2404_02433.outletFaceFlux`,
  `Papers.arxiv_2404_02433.discreteEffectiveConductivityZ`: boundary flux recovery and discrete
  effective thermal conductivity `\kappa^z_{\mathrm{eff}}`.
* `Papers.arxiv_2404_02433.HomogeneousReference`, `Papers.arxiv_2404_02433.unitReference`,
  `Papers.arxiv_2404_02433.refBilinearStar`, `Papers.arxiv_2404_02433.refBilinearIn`,
  `Papers.arxiv_2404_02433.refBilinearOut`, `Papers.arxiv_2404_02433.refBilinear`,
  `Papers.arxiv_2404_02433.refMatrix`: homogeneous reference medium, bilinear forms, and
  symmetric positive definite preconditioner matrix `A_{\mathrm{ref}}`.

## Source correspondence

* `main-text.tex` (`arXiv:2404.02433`):
  * Section 2.2 (`\label{sec:preliminaries}`, lines 173–368): `GridIndex`, `meshStep`,
    `scaledConductivity`, `harmonicFaceX`, `harmonicFaceY`, `harmonicFaceZ`,
    `\label{eq:effective formula dis}` (`discreteEffectiveConductivityZ`),
    `\label{eq:flux}` (`inletFaceFlux`, `outletFaceFlux`),
    `\label{eq:scaled bilinear forms}` (`tpfaBilinearStar`, `tpfaBilinearIn`, `tpfaBilinearOut`,
    `tpfaBilinear`, `tpfaMatrix`, `tpfaRhs`).
  * Section 3.1 (`\label{sec:methods}`, lines 370–379): `\label{eq:refer bilinear forms}`
    (`HomogeneousReference`, `unitReference`, `refBilinearStar`, `refBilinearIn`,
    `refBilinearOut`, `refBilinear`, `refMatrix`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for source statement notes covered
in companion modules.
-/

public section

namespace Papers.arxiv_2404_02433

open Matrix NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Structured 3D Voxel Grid and Harmonic Face Conductivities -/

/-- Three-dimensional structured voxel index set
`\mathcal{I}_h = \{0, …, Nx - 1\} × \{0, …, Ny - 1\} × \{0, …, Nz - 1\}`. -/
abbrev GridIndex (Nx Ny Nz : ℕ) : Type := Fin Nx × Fin Ny × Fin Nz

/-- Directional voxel width `h^\diamond = L^\diamond / N^\diamond`. -/
noncomputable def meshStep (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

theorem meshStep_def (L : ℝ) (N : ℕ) : meshStep L N = L / (N : ℝ) := by rfl

@[simp, grind =]
theorem meshStep_apply (L : ℝ) (N : ℕ) : meshStep L N = L / (N : ℝ) := by rfl

/-- When `0 < L` and `N > 0`, the directional mesh spacing `L / N` is strictly positive. -/
theorem meshStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) [NeZero N] : 0 < meshStep L N := by
  rw [meshStep_def]
  exact div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))

/-- Mesh-scaled elementwise conductivity `\tilde{\kappa}_{i,j,k} = \kappa_{i,j,k} / h^2`. -/
noncomputable def scaledConductivity {Nx Ny Nz : ℕ}
    (κ : GridIndex Nx Ny Nz → ℝ) (h : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  κ idx / h ^ 2

theorem scaledConductivity_def {Nx Ny Nz : ℕ} (κ : GridIndex Nx Ny Nz → ℝ) (h : ℝ) :
    scaledConductivity κ h = fun idx ↦ κ idx / h ^ 2 := by rfl

@[simp, grind =]
theorem scaledConductivity_apply {Nx Ny Nz : ℕ}
    (κ : GridIndex Nx Ny Nz → ℝ) (h : ℝ) (idx : GridIndex Nx Ny Nz) :
    scaledConductivity κ h idx = κ idx / h ^ 2 := by rfl

/-- Scaling a strictly positive conductivity by a nonzero mesh width preserves positivity. -/
theorem scaledConductivity_pos {Nx Ny Nz : ℕ} {κ : GridIndex Nx Ny Nz → ℝ} {h : ℝ}
    {idx : GridIndex Nx Ny Nz} (hκ : 0 < κ idx) (hh : h ≠ 0) :
    0 < scaledConductivity κ h idx := by
  rw [scaledConductivity_apply]
  exact div_pos hκ (sq_pos_of_ne_zero hh)

/-- Reciprocal-average identity `harmonicMean a b = 2 / (1 / a + 1 / b)` for nonzero scalars. -/
theorem harmonicMean_eq_two_div_inv_add_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) :
    harmonicMean a b = 2 / (1 / a + 1 / b) := by
  rw [harmonicMean_def]
  have hinv : 1 / a + 1 / b = (a + b) / (a * b) := by field_simp; ring
  rw [hinv]
  field_simp

/-- Harmonic mean lies in `[K', K'']` whenever both positive inputs lie in `[K', K'']`. -/
theorem harmonicMean_mem_Icc {K' K'' a b : ℝ} (hK' : 0 < K')
    (ha : a ∈ Set.Icc K' K'') (hb : b ∈ Set.Icc K' K'') :
    harmonicMean a b ∈ Set.Icc K' K'' := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  have ha_pos : 0 < a := lt_of_lt_of_le hK' ha1
  have hb_pos : 0 < b := lt_of_lt_of_le hK' hb1
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  rw [harmonicMean_def]
  refine ⟨(le_div_iff₀ hsum_pos).mpr ?_, (div_le_iff₀ hsum_pos).mpr ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1),
      mul_nonneg (sub_nonneg.mpr ha1) hb_pos.le, mul_nonneg ha_pos.le (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2),
      mul_nonneg (sub_nonneg.mpr ha2) hb_pos.le, mul_nonneg ha_pos.le (sub_nonneg.mpr hb2)]

/-- Strictly positive inputs have strictly positive harmonic mean. -/
theorem harmonicMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonicMean a b := by
  rw [harmonicMean_def]
  positivity

/-- Internal `x`-face harmonic conductivity `\tilde{\kappa}_{i+1/2,j,k}` for `0 ≤ i < Nx - 1`. -/
noncomputable def harmonicFaceX {Nx Ny Nz : ℕ} (κx : GridIndex Nx Ny Nz → ℝ)
    (i : Fin (Nx - 1)) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  harmonicMean (κx (⟨i.1, by omega⟩, j, k)) (κx (⟨i.1 + 1, by omega⟩, j, k))

theorem harmonicFaceX_def {Nx Ny Nz : ℕ} (κx : GridIndex Nx Ny Nz → ℝ)
    (i : Fin (Nx - 1)) (j : Fin Ny) (k : Fin Nz) :
    harmonicFaceX κx i j k =
      harmonicMean (κx (⟨i.1, by omega⟩, j, k)) (κx (⟨i.1 + 1, by omega⟩, j, k)) := by rfl

@[simp, grind =]
theorem harmonicFaceX_apply {Nx Ny Nz : ℕ} (κx : GridIndex Nx Ny Nz → ℝ)
    (i : Fin (Nx - 1)) (j : Fin Ny) (k : Fin Nz) :
    harmonicFaceX κx i j k =
      harmonicMean (κx (⟨i.1, by omega⟩, j, k)) (κx (⟨i.1 + 1, by omega⟩, j, k)) := by rfl

/-- Internal `y`-face harmonic conductivity `\tilde{\kappa}_{i,j+1/2,k}` for `0 ≤ j < Ny - 1`. -/
noncomputable def harmonicFaceY {Nx Ny Nz : ℕ} (κy : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin (Ny - 1)) (k : Fin Nz) : ℝ :=
  harmonicMean (κy (i, ⟨j.1, by omega⟩, k)) (κy (i, ⟨j.1 + 1, by omega⟩, k))

theorem harmonicFaceY_def {Nx Ny Nz : ℕ} (κy : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin (Ny - 1)) (k : Fin Nz) :
    harmonicFaceY κy i j k =
      harmonicMean (κy (i, ⟨j.1, by omega⟩, k)) (κy (i, ⟨j.1 + 1, by omega⟩, k)) := by rfl

@[simp, grind =]
theorem harmonicFaceY_apply {Nx Ny Nz : ℕ} (κy : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin (Ny - 1)) (k : Fin Nz) :
    harmonicFaceY κy i j k =
      harmonicMean (κy (i, ⟨j.1, by omega⟩, k)) (κy (i, ⟨j.1 + 1, by omega⟩, k)) := by rfl

/-- Internal `z`-face harmonic conductivity `\tilde{\kappa}_{i,j,k+1/2}` for `0 ≤ k < Nz - 1`. -/
noncomputable def harmonicFaceZ {Nx Ny Nz : ℕ} (κz : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin (Nz - 1)) : ℝ :=
  harmonicMean (κz (i, j, ⟨k.1, by omega⟩)) (κz (i, j, ⟨k.1 + 1, by omega⟩))

theorem harmonicFaceZ_def {Nx Ny Nz : ℕ} (κz : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin (Nz - 1)) :
    harmonicFaceZ κz i j k =
      harmonicMean (κz (i, j, ⟨k.1, by omega⟩)) (κz (i, j, ⟨k.1 + 1, by omega⟩)) := by rfl

@[simp, grind =]
theorem harmonicFaceZ_apply {Nx Ny Nz : ℕ} (κz : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin (Nz - 1)) :
    harmonicFaceZ κz i j k =
      harmonicMean (κz (i, j, ⟨k.1, by omega⟩)) (κz (i, j, ⟨k.1 + 1, by omega⟩)) := by rfl

/-! ### 2. Private General Weighted Grid Bilinear Engine -/

private noncomputable def weightedGridBilinear {Nx Ny Nz : ℕ}
    (wx : Fin (Nx - 1) → Fin Ny → Fin Nz → ℝ)
    (wy : Fin Nx → Fin (Ny - 1) → Fin Nz → ℝ)
    (wz : Fin Nx → Fin Ny → Fin (Nz - 1) → ℝ)
    (wIn wOut : Fin Nx → Fin Ny → ℝ)
    (p q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  ((∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
      wx i j k * (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) +
    (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
      wy i j k * (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) +
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
      wz i j k * (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)))) +
  (if hNz : 0 < Nz then
    ∑ i : Fin Nx, ∑ j : Fin Ny, 2 * wIn i j * p (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)
  else 0) +
  (if hNz : 0 < Nz then
    ∑ i : Fin Nx, ∑ j : Fin Ny,
      2 * wOut i j * p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
        q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
  else 0)

private lemma weightedGridBilinear_comm {Nx Ny Nz : ℕ}
    (wx : Fin (Nx - 1) → Fin Ny → Fin Nz → ℝ)
    (wy : Fin Nx → Fin (Ny - 1) → Fin Nz → ℝ)
    (wz : Fin Nx → Fin Ny → Fin (Nz - 1) → ℝ)
    (wIn wOut : Fin Nx → Fin Ny → ℝ)
    (p q : GridIndex Nx Ny Nz → ℝ) :
    weightedGridBilinear wx wy wz wIn wOut p q =
      weightedGridBilinear wx wy wz wIn wOut q p := by
  dsimp [weightedGridBilinear]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases hNz : 0 < Nz <;> simp only [hNz, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases hNz : 0 < Nz <;> simp only [hNz, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weightedGridBilinear_add_left {Nx Ny Nz : ℕ}
    (wx : Fin (Nx - 1) → Fin Ny → Fin Nz → ℝ)
    (wy : Fin Nx → Fin (Ny - 1) → Fin Nz → ℝ)
    (wz : Fin Nx → Fin Ny → Fin (Nz - 1) → ℝ)
    (wIn wOut : Fin Nx → Fin Ny → ℝ)
    (p₁ p₂ q : GridIndex Nx Ny Nz → ℝ) :
    weightedGridBilinear wx wy wz wIn wOut (p₁ + p₂) q =
      weightedGridBilinear wx wy wz wIn wOut p₁ q +
        weightedGridBilinear wx wy wz wIn wOut p₂ q := by
  dsimp [weightedGridBilinear]
  have hx : ∀ i : Fin (Nx - 1), ∀ j : Fin Ny, ∀ k : Fin Nz,
      wx i j k * ((p₁ (⟨i.1 + 1, by omega⟩, j, k) + p₂ (⟨i.1 + 1, by omega⟩, j, k)) -
        (p₁ (⟨i.1, by omega⟩, j, k) + p₂ (⟨i.1, by omega⟩, j, k))) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k)) =
      wx i j k * (p₁ (⟨i.1 + 1, by omega⟩, j, k) - p₁ (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k)) +
      wx i j k * (p₂ (⟨i.1 + 1, by omega⟩, j, k) - p₂ (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k)) := fun _ _ _ ↦ by ring
  have hy : ∀ i : Fin Nx, ∀ j : Fin (Ny - 1), ∀ k : Fin Nz,
      wy i j k * ((p₁ (i, ⟨j.1 + 1, by omega⟩, k) + p₂ (i, ⟨j.1 + 1, by omega⟩, k)) -
        (p₁ (i, ⟨j.1, by omega⟩, k) + p₂ (i, ⟨j.1, by omega⟩, k))) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k)) =
      wy i j k * (p₁ (i, ⟨j.1 + 1, by omega⟩, k) - p₁ (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k)) +
      wy i j k * (p₂ (i, ⟨j.1 + 1, by omega⟩, k) - p₂ (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k)) := fun _ _ _ ↦ by ring
  have hz : ∀ i : Fin Nx, ∀ j : Fin Ny, ∀ k : Fin (Nz - 1),
      wz i j k * ((p₁ (i, j, ⟨k.1 + 1, by omega⟩) + p₂ (i, j, ⟨k.1 + 1, by omega⟩)) -
        (p₁ (i, j, ⟨k.1, by omega⟩) + p₂ (i, j, ⟨k.1, by omega⟩))) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)) =
      wz i j k * (p₁ (i, j, ⟨k.1 + 1, by omega⟩) - p₁ (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)) +
      wz i j k * (p₂ (i, j, ⟨k.1 + 1, by omega⟩) - p₂ (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)) := fun _ _ _ ↦ by ring
  simp_rw [hx, hy, hz, Finset.sum_add_distrib]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte]
    have hin : ∀ i : Fin Nx, ∀ j : Fin Ny,
        2 * wIn i j * (p₁ (i, j, ⟨0, hNz⟩) + p₂ (i, j, ⟨0, hNz⟩)) * q (i, j, ⟨0, hNz⟩) =
        2 * wIn i j * p₁ (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩) +
          2 * wIn i j * p₂ (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩) := fun _ _ ↦ by ring
    have hout : ∀ i : Fin Nx, ∀ j : Fin Ny,
        2 * wOut i j *
          (p₁ (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) +
            p₂ (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)) *
          q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) =
        2 * wOut i j * p₁ (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) +
          2 * wOut i j * p₂ (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) := fun _ _ ↦ by ring
    simp_rw [hin, hout, Finset.sum_add_distrib]
    ring
  · simp only [hNz, ↓reduceDIte]
    ring

private lemma weightedGridBilinear_smul_left {Nx Ny Nz : ℕ}
    (wx : Fin (Nx - 1) → Fin Ny → Fin Nz → ℝ)
    (wy : Fin Nx → Fin (Ny - 1) → Fin Nz → ℝ)
    (wz : Fin Nx → Fin Ny → Fin (Nz - 1) → ℝ)
    (wIn wOut : Fin Nx → Fin Ny → ℝ)
    (c : ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    weightedGridBilinear wx wy wz wIn wOut (c • p) q =
      c * weightedGridBilinear wx wy wz wIn wOut p q := by
  dsimp [weightedGridBilinear]
  have hx : ∀ i : Fin (Nx - 1), ∀ j : Fin Ny, ∀ k : Fin Nz,
      wx i j k * (c * p (⟨i.1 + 1, by omega⟩, j, k) - c * p (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k)) =
      c * (wx i j k * (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) := fun _ _ _ ↦ by ring
  have hy : ∀ i : Fin Nx, ∀ j : Fin (Ny - 1), ∀ k : Fin Nz,
      wy i j k * (c * p (i, ⟨j.1 + 1, by omega⟩, k) - c * p (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k)) =
      c * (wy i j k * (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) := fun _ _ _ ↦ by ring
  have hz : ∀ i : Fin Nx, ∀ j : Fin Ny, ∀ k : Fin (Nz - 1),
      wz i j k * (c * p (i, j, ⟨k.1 + 1, by omega⟩) - c * p (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)) =
      c * (wz i j k * (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩))) := fun _ _ _ ↦ by ring
  simp_rw [hx, hy, hz, ← Finset.mul_sum]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte]
    have hin : ∀ i : Fin Nx, ∀ j : Fin Ny,
        2 * wIn i j * (c * p (i, j, ⟨0, hNz⟩)) * q (i, j, ⟨0, hNz⟩) =
        c * (2 * wIn i j * p (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)) := fun _ _ ↦ by ring
    have hout : ∀ i : Fin Nx, ∀ j : Fin Ny,
        2 * wOut i j * (c * p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)) *
          q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) =
        c * (2 * wOut i j * p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
          q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)) := fun _ _ ↦ by ring
    simp_rw [hin, hout, ← Finset.mul_sum]
    ring
  · simp only [hNz, ↓reduceDIte]
    ring

private lemma weightedGridBilinear_pos {Nx Ny Nz : ℕ}
    {wx : Fin (Nx - 1) → Fin Ny → Fin Nz → ℝ}
    {wy : Fin Nx → Fin (Ny - 1) → Fin Nz → ℝ}
    {wz : Fin Nx → Fin Ny → Fin (Nz - 1) → ℝ}
    {wIn wOut : Fin Nx → Fin Ny → ℝ}
    (hwx : ∀ i j k, 0 < wx i j k)
    (hwy : ∀ i j k, 0 < wy i j k)
    (hwz : ∀ i j k, 0 < wz i j k)
    (hwIn : ∀ i j, 0 < wIn i j)
    (hwOut : ∀ i j, 0 < wOut i j)
    {p : GridIndex Nx Ny Nz → ℝ} (hp : p ≠ 0) :
    0 < weightedGridBilinear wx wy wz wIn wOut p p := by
  have hterm_nn : ∀ {c x : ℝ}, 0 < c → 0 ≤ c * x * x := fun {c x} hc ↦ by
    have : c * x * x = c * x ^ 2 := by ring
    rw [this]; positivity
  have hterm_eq0 : ∀ {c x : ℝ}, 0 < c → c * x * x = 0 → x = 0 := fun {c x} hc h0 ↦ by
    have hsq : c * x ^ 2 = 0 := by linarith [show c * x ^ 2 = c * x * x by ring]
    rcases mul_eq_zero.mp hsq with hc0 | hx2
    · linarith
    · exact sq_eq_zero_iff.mp hx2
  have hx_nn : 0 ≤ ∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
      wx i j k * (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
        (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      hterm_nn (hwx i j k)
  have hy_nn : 0 ≤ ∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
      wy i j k * (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
        (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      hterm_nn (hwy i j k)
  have hz_nn : 0 ≤ ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
      wz i j k * (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
        (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      hterm_nn (hwz i j k)
  by_cases hNz : 0 < Nz
  · have hin_nn : 0 ≤ ∑ i : Fin Nx, ∑ j : Fin Ny,
        2 * wIn i j * p (i, j, ⟨0, hNz⟩) * p (i, j, ⟨0, hNz⟩) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        hterm_nn (mul_pos two_pos (hwIn i j))
    have hout_nn : 0 ≤ ∑ i : Fin Nx, ∑ j : Fin Ny,
        2 * wOut i j * p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
          p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        hterm_nn (mul_pos two_pos (hwOut i j))
    by_contra hnot
    have htot_nn : 0 ≤ weightedGridBilinear wx wy wz wIn wOut p p := by
      dsimp [weightedGridBilinear]; simp only [hNz, ↓reduceDIte]; linarith
    have hzero : weightedGridBilinear wx wy wz wIn wOut p p = 0 :=
      le_antisymm (not_lt.mp hnot) htot_nn
    dsimp [weightedGridBilinear] at hzero
    simp only [hNz, ↓reduceDIte] at hzero
    have hin0 : (∑ i : Fin Nx, ∑ j : Fin Ny,
        2 * wIn i j * p (i, j, ⟨0, hNz⟩) * p (i, j, ⟨0, hNz⟩)) = 0 := by linarith
    have hz0 : (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
        wz i j k * (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
          (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩))) = 0 := by linarith
    apply hp
    ext ⟨i, j, k⟩
    have hp0 : p (i, j, ⟨0, hNz⟩) = 0 := by
      have hs1 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hterm_nn (mul_pos two_pos (hwIn i' j'))).mp
        hin0 i (Finset.mem_univ i)
      have hs2 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        hterm_nn (mul_pos two_pos (hwIn i j'))).mp hs1 j (Finset.mem_univ j)
      exact hterm_eq0 (mul_pos two_pos (hwIn i j)) hs2
    have hstep : ∀ m : ℕ, (hm : m < Nz) → p (i, j, ⟨m, hm⟩) = 0 := by
      intro m
      induction m with
      | zero => intro _; exact hp0
      | succ m ih =>
        intro hm
        let k' : Fin (Nz - 1) := ⟨m, by omega⟩
        have hs1 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k'' _ ↦
            hterm_nn (hwz i' j' k'')).mp hz0 i (Finset.mem_univ i)
        have hs2 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          Finset.sum_nonneg fun k'' _ ↦ hterm_nn (hwz i j' k'')).mp
          hs1 j (Finset.mem_univ j)
        have hs3 := (Finset.sum_eq_zero_iff_of_nonneg fun k'' _ ↦
          hterm_nn (hwz i j k'')).mp hs2 k' (Finset.mem_univ k')
        have hdiff : p (i, j, ⟨m + 1, hm⟩) - p (i, j, ⟨m, by omega⟩) = 0 :=
          hterm_eq0 (hwz i j k') hs3
        linarith [ih (by omega)]
    exact hstep k.1 k.isLt
  · exfalso
    apply hp
    ext ⟨_, _, k⟩
    exact (hNz (Nat.zero_lt_of_lt k.isLt)).elim

private lemma sum_bilinear_single {I : Type*} [Fintype I] [DecidableEq I]
    {B : (I → ℝ) → (I → ℝ) → ℝ}
    (h0l : ∀ q, B 0 q = 0)
    (haddl : ∀ p₁ p₂ q, B (p₁ + p₂) q = B p₁ q + B p₂ q)
    (hsmull : ∀ c p q, B (c • p) q = c * B p q)
    (h0r : ∀ p, B p 0 = 0)
    (haddr : ∀ p q₁ q₂, B p (q₁ + q₂) = B p q₁ + B p q₂)
    (hsmulr : ∀ c p q, B p (c • q) = c * B p q)
    (p q : I → ℝ) :
    dotProduct p ((Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)) *ᵥ q) = B p q := by
  have hlin_l : ∀ (s : Finset I) (f : I → I → ℝ) (w : I → ℝ),
      B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
    intro s f w
    induction s using Finset.cons_induction with
    | empty => simp [h0l]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddl, ih]
  have hlin_r : ∀ (v : I → ℝ) (s : Finset I) (f : I → I → ℝ),
      B v (∑ j ∈ s, f j) = ∑ j ∈ s, B v (f j) := by
    intro v s f
    induction s using Finset.cons_induction with
    | empty => simp [h0r]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddr, ih]
  have hp : p = ∑ i : I, p i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hq : q = ∑ j : I, q j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hp, hq, hlin_l]
  simp only [dotProduct, mulVec, of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmull, hlin_r]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hsmulr]; ring

/-! ### 3. Scaled TPFA Bilinear Forms, System Matrix, and Boundary Fluxes -/

/-- Internal-face TPFA bilinear form `a^*(p_h, q_h)` in terms of scaled conductivities
`\tilde{\kappa}^x, \tilde{\kappa}^y, \tilde{\kappa}^z`. -/
noncomputable def tpfaBilinearStar {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
    harmonicFaceX κx i j k *
      (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
      (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) +
  (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
    harmonicFaceY κy i j k *
      (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
      (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) +
  (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
    harmonicFaceZ κz i j k *
      (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
      (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)))

theorem tpfaBilinearStar_def {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinearStar κx κy κz p q =
      (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
        harmonicFaceX κx i j k *
          (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
          (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) +
      (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
        harmonicFaceY κy i j k *
          (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
          (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) +
      (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
        harmonicFaceZ κz i j k *
          (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
          (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩))) := by rfl

/-- Inlet Dirichlet-face TPFA bilinear form `a^{\mathrm{in}}(p_h, q_h)` at `k = 0`. -/
noncomputable def tpfaBilinearIn {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  if hNz : 0 < Nz then
    ∑ i : Fin Nx, ∑ j : Fin Ny,
      2 * κz (i, j, ⟨0, hNz⟩) * p (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)
  else 0

theorem tpfaBilinearIn_def {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinearIn κz p q =
      if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          2 * κz (i, j, ⟨0, hNz⟩) * p (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)
      else 0 := by rfl

@[simp, grind =]
theorem tpfaBilinearIn_of_neZero {Nx Ny Nz : ℕ} [NeZero Nz]
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinearIn κz p q =
      ∑ i : Fin Nx, ∑ j : Fin Ny,
        2 * κz (i, j, ⟨0, NeZero.pos Nz⟩) *
          p (i, j, ⟨0, NeZero.pos Nz⟩) * q (i, j, ⟨0, NeZero.pos Nz⟩) := by
  simp [tpfaBilinearIn_def, NeZero.pos Nz]

/-- Outlet Dirichlet-face TPFA bilinear form `a^{\mathrm{out}}(p_h, q_h)` at `k = Nz - 1`. -/
noncomputable def tpfaBilinearOut {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  if hNz : 0 < Nz then
    ∑ i : Fin Nx, ∑ j : Fin Ny,
      2 * κz (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
        p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
        q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
  else 0

theorem tpfaBilinearOut_def {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinearOut κz p q =
      if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          2 * κz (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            p (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
      else 0 := by rfl

@[simp, grind =]
theorem tpfaBilinearOut_of_neZero {Nx Ny Nz : ℕ} [NeZero Nz]
    (κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinearOut κz p q =
      ∑ i : Fin Nx, ∑ j : Fin Ny,
        2 * κz (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) *
          p (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) *
          q (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) := by
  simp [tpfaBilinearOut_def, NeZero.pos Nz]

/-- Total scaled TPFA bilinear form
`a(p_h, q_h) = a^*(p_h, q_h) + a^{\mathrm{in}}(p_h, q_h) + a^{\mathrm{out}}(p_h, q_h)`. -/
noncomputable def tpfaBilinear {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  tpfaBilinearStar κx κy κz p q + tpfaBilinearIn κz p q + tpfaBilinearOut κz p q

theorem tpfaBilinear_def {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p q =
      tpfaBilinearStar κx κy κz p q + tpfaBilinearIn κz p q + tpfaBilinearOut κz p q := by rfl

private lemma tpfaBilinear_eq_weighted {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p q =
      weightedGridBilinear (harmonicFaceX κx) (harmonicFaceY κy) (harmonicFaceZ κz)
        (fun i j ↦ if hNz : 0 < Nz then κz (i, j, ⟨0, hNz⟩) else 1)
        (fun i j ↦ if hNz : 0 < Nz then κz (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) else 1)
        p q := by
  simp only [tpfaBilinear_def, tpfaBilinearStar_def, tpfaBilinearIn_def, tpfaBilinearOut_def,
    weightedGridBilinear]
  by_cases hNz : 0 < Nz <;> simp [hNz]

theorem tpfaBilinear_comm {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p q = tpfaBilinear κx κy κz q p := by
  rw [tpfaBilinear_eq_weighted, tpfaBilinear_eq_weighted, weightedGridBilinear_comm]

theorem tpfaBilinear_add_left {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p₁ p₂ q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz (p₁ + p₂) q =
      tpfaBilinear κx κy κz p₁ q + tpfaBilinear κx κy κz p₂ q := by
  simp only [tpfaBilinear_eq_weighted, weightedGridBilinear_add_left]

theorem tpfaBilinear_smul_left {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz (c • p) q = c * tpfaBilinear κx κy κz p q := by
  simp only [tpfaBilinear_eq_weighted, weightedGridBilinear_smul_left]

@[simp, grind =]
theorem tpfaBilinear_zero_left {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz 0 q = 0 := by
  simpa using tpfaBilinear_smul_left κx κy κz 0 0 q

@[simp, grind =]
theorem tpfaBilinear_zero_right {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p 0 = 0 := by
  rw [tpfaBilinear_comm, tpfaBilinear_zero_left]

theorem tpfaBilinear_add_right {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q₁ q₂ : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p (q₁ + q₂) =
      tpfaBilinear κx κy κz p q₁ + tpfaBilinear κx κy κz p q₂ := by
  rw [tpfaBilinear_comm, tpfaBilinear_add_left,
    tpfaBilinear_comm κx κy κz q₁ p, tpfaBilinear_comm κx κy κz q₂ p]

theorem tpfaBilinear_smul_right {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz p (c • q) = c * tpfaBilinear κx κy κz p q := by
  rw [tpfaBilinear_comm, tpfaBilinear_smul_left, tpfaBilinear_comm]

/-- Algebraic TPFA system matrix `A` associated with the scaled bilinear form `tpfaBilinear`. -/
noncomputable def tpfaMatrix {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    Matrix (GridIndex Nx Ny Nz) (GridIndex Nx Ny Nz) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ tpfaBilinear κx κy κz (Pi.single idx₁ 1) (Pi.single idx₂ 1)

theorem tpfaMatrix_def {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    tpfaMatrix κx κy κz =
      Matrix.of fun idx₁ idx₂ ↦ tpfaBilinear κx κy κz (Pi.single idx₁ 1) (Pi.single idx₂ 1) := by
  rfl

@[simp, grind =]
theorem tpfaMatrix_apply {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (idx₁ idx₂ : GridIndex Nx Ny Nz) :
    tpfaMatrix κx κy κz idx₁ idx₂ =
      tpfaBilinear κx κy κz (Pi.single idx₁ 1) (Pi.single idx₂ 1) := by rfl

/-- Bilinear-form representation `p ⬝ᵥ (tpfaMatrix *ᵥ q) = tpfaBilinear p q`. -/
@[simp]
theorem dotProduct_tpfaMatrix_mulVec {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p q : GridIndex Nx Ny Nz → ℝ) :
    dotProduct p (tpfaMatrix κx κy κz *ᵥ q) = tpfaBilinear κx κy κz p q := by
  exact sum_bilinear_single (tpfaBilinear_zero_left κx κy κz) (tpfaBilinear_add_left κx κy κz)
    (tpfaBilinear_smul_left κx κy κz) (tpfaBilinear_zero_right κx κy κz)
    (tpfaBilinear_add_right κx κy κz) (tpfaBilinear_smul_right κx κy κz) p q

/-- Coordinate evaluation `(tpfaMatrix *ᵥ p) idx = tpfaBilinear p (Pi.single idx 1)`. -/
theorem tpfaMatrix_mulVec_apply {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (idx : GridIndex Nx Ny Nz) :
    (tpfaMatrix κx κy κz *ᵥ p) idx = tpfaBilinear κx κy κz p (Pi.single idx 1) := by
  have h := dotProduct_tpfaMatrix_mulVec κx κy κz (Pi.single idx 1) p
  rw [single_dotProduct, one_mul, tpfaBilinear_comm] at h
  exact h

/-- `tpfaMatrix` is symmetric for arbitrary conductivity profiles. -/
theorem isSymm_tpfaMatrix {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    (tpfaMatrix κx κy κz).IsSymm := by
  exact IsSymm.ext fun idx₁ idx₂ ↦ by
    simp only [tpfaMatrix_apply]
    exact tpfaBilinear_comm κx κy κz _ _

/-- `tpfaMatrix` is positive definite whenever all scaled conductivities are strictly positive. -/
theorem posDef_tpfaMatrix {Nx Ny Nz : ℕ} {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    (tpfaMatrix κx κy κz).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_tpfaMatrix κx κy κz), fun p hp ↦ ?_⟩
  simp only [star_trivial, dotProduct_tpfaMatrix_mulVec, tpfaBilinear_eq_weighted]
  refine weightedGridBilinear_pos ?_ ?_ ?_ ?_ ?_ hp
  · intro i j k; rw [harmonicFaceX_def]; exact harmonicMean_pos (hκx _) (hκx _)
  · intro i j k; rw [harmonicFaceY_def]; exact harmonicMean_pos (hκy _) (hκy _)
  · intro i j k; rw [harmonicFaceZ_def]; exact harmonicMean_pos (hκz _) (hκz _)
  · intro i j; by_cases hNz : 0 < Nz <;> simp [hNz, hκz]
  · intro i j; by_cases hNz : 0 < Nz <;> simp [hNz, hκz]

/-- Scaled TPFA right-hand vector `b` induced by Dirichlet boundary values `pIn` at `k = 0`
and `pOut` at `k = Nz - 1`, parameterized by scaled `z`-conductivity `\tilde{\kappa}^z`. -/
noncomputable def tpfaRhs {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (pIn pOut : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  (if idx.2.2.1 = 0 then 2 * κz idx * pIn else 0) +
  (if idx.2.2.1 + 1 = Nz then 2 * κz idx * pOut else 0)

theorem tpfaRhs_def {Nx Ny Nz : ℕ} (κz : GridIndex Nx Ny Nz → ℝ) (pIn pOut : ℝ) :
    tpfaRhs κz pIn pOut = fun idx ↦
      (if idx.2.2.1 = 0 then 2 * κz idx * pIn else 0) +
      (if idx.2.2.1 + 1 = Nz then 2 * κz idx * pOut else 0) := by rfl

@[simp, grind =]
theorem tpfaRhs_apply {Nx Ny Nz : ℕ} (κz : GridIndex Nx Ny Nz → ℝ) (pIn pOut : ℝ)
    (idx : GridIndex Nx Ny Nz) :
    tpfaRhs κz pIn pOut idx =
      (if idx.2.2.1 = 0 then 2 * κz idx * pIn else 0) +
      (if idx.2.2.1 + 1 = Nz then 2 * κz idx * pOut else 0) := by rfl

/-- Pairing of `tpfaRhs` with any test vector `q` equals the sum of Dirichlet boundary pairings. -/
theorem dotProduct_tpfaRhs {Nx Ny Nz : ℕ}
    (κz : GridIndex Nx Ny Nz → ℝ) (pIn pOut : ℝ) (q : GridIndex Nx Ny Nz → ℝ) :
    dotProduct (tpfaRhs κz pIn pOut) q =
      (if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny, 2 * κz (i, j, ⟨0, hNz⟩) * pIn * q (i, j, ⟨0, hNz⟩)
      else 0) +
      (if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny,
          2 * κz (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) * pOut *
            q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
      else 0) := by
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte, dotProduct, tpfaRhs_apply, add_mul, Finset.sum_add_distrib,
      Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single ⟨0, hNz⟩]
      · simp [mul_assoc]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [hk0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩]
      · have hlast : Nz - 1 + 1 = Nz := Nat.sub_add_cancel hNz
        simp [hlast, mul_assoc]
      · intro k _ hk
        have hkl : k.1 + 1 ≠ Nz := fun h ↦ hk (Fin.ext (by dsimp; omega))
        simp [hkl]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · have hEmpty : IsEmpty (GridIndex Nx Ny Nz) :=
      ⟨fun ⟨_, _, k⟩ ↦ hNz (Nat.zero_lt_of_lt k.isLt)⟩
    simp [hNz, dotProduct]

/-- When `pIn = pOut = c`, the constant pressure field `fun _ ↦ c` is an exact solution of the
discrete TPFA system `tpfaMatrix *ᵥ p = tpfaRhs` on any heterogeneous conductivity profile. -/
theorem tpfaMatrix_mulVec_const_eq_tpfaRhs {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    tpfaMatrix κx κy κz *ᵥ Function.const (GridIndex Nx Ny Nz) c = tpfaRhs κz c c := by
  ext idx
  rw [tpfaMatrix_mulVec_apply]
  have hstar : tpfaBilinearStar κx κy κz (Function.const _ c) (Pi.single idx 1) = 0 := by
    simp [tpfaBilinearStar_def, Function.const_apply]
  have hrhs := dotProduct_tpfaRhs κz c c (Pi.single idx 1)
  rw [dotProduct_single, mul_one] at hrhs
  rw [hrhs, tpfaBilinear_def, hstar, zero_add, tpfaBilinearIn_def, tpfaBilinearOut_def]
  simp only [Function.const_apply]

/-- Reconstructed discrete flux `v_{i,j,-1/2}` across the inlet face `z = 0` in the `+z` direction
from unscaled `z`-conductivity `\kappa^z`, mesh spacing `hz`, `pIn`, and discrete pressure `p`. -/
noncomputable def inletFaceFlux {Nx Ny Nz : ℕ} [NeZero Nz]
    (κzRaw : GridIndex Nx Ny Nz → ℝ) (hz pIn : ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  2 * κzRaw (i, j, ⟨0, NeZero.pos Nz⟩) * (pIn - p (i, j, ⟨0, NeZero.pos Nz⟩)) / hz

theorem inletFaceFlux_def {Nx Ny Nz : ℕ} [NeZero Nz]
    (κzRaw : GridIndex Nx Ny Nz → ℝ) (hz pIn : ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    inletFaceFlux κzRaw hz pIn p i j =
      2 * κzRaw (i, j, ⟨0, NeZero.pos Nz⟩) * (pIn - p (i, j, ⟨0, NeZero.pos Nz⟩)) / hz := by rfl

/-- Reconstructed discrete flux `v_{i,j,Nz-1/2}` across the outlet face `z = Lz` in the `+z`
direction from unscaled `z`-conductivity `\kappa^z`, mesh spacing `hz`, `pOut`, and pressure `p`. -/
noncomputable def outletFaceFlux {Nx Ny Nz : ℕ} [NeZero Nz]
    (κzRaw : GridIndex Nx Ny Nz → ℝ) (hz pOut : ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  let kLast : Fin Nz := ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩
  2 * κzRaw (i, j, kLast) * (p (i, j, kLast) - pOut) / hz

theorem outletFaceFlux_def {Nx Ny Nz : ℕ} [NeZero Nz]
    (κzRaw : GridIndex Nx Ny Nz → ℝ) (hz pOut : ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    outletFaceFlux κzRaw hz pOut p i j =
      2 * κzRaw (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) *
        (p (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) - pOut) / hz := by rfl

/-- Discrete effective thermal conductivity along the `z`-direction:
`\kappa^z_{\mathrm{eff}} = L^z (∑_{i,j} v_{i,j,Nz-1/2}) / (Nx Ny (pIn - pOut))`. -/
noncomputable def discreteEffectiveConductivityZ {Nx Ny : ℕ}
    (Lz pIn pOut : ℝ) (vOut : Fin Nx → Fin Ny → ℝ) : ℝ :=
  (Lz * ∑ i : Fin Nx, ∑ j : Fin Ny, vOut i j) / ((Nx : ℝ) * (Ny : ℝ) * (pIn - pOut))

theorem discreteEffectiveConductivityZ_def {Nx Ny : ℕ}
    (Lz pIn pOut : ℝ) (vOut : Fin Nx → Fin Ny → ℝ) :
    discreteEffectiveConductivityZ Lz pIn pOut vOut =
      (Lz * ∑ i : Fin Nx, ∑ j : Fin Ny, vOut i j) / ((Nx : ℝ) * (Ny : ℝ) * (pIn - pOut)) := by rfl

/-! ### 4. Spatially Homogeneous Reference Preconditioner -/

/-- Spatially homogeneous reference medium parameters
`(\kappa^x_{\mathrm{ref}}, \kappa^y_{\mathrm{ref}}, \kappa^z_{\mathrm{ref}},
  \kappa^{\mathrm{in}}_{\mathrm{ref}}, \kappa^{\mathrm{out}}_{\mathrm{ref}})`. -/
@[ext]
structure HomogeneousReference where
  /-- Reference conductivity parameter along `x`. -/
  κx : ℝ
  /-- Reference conductivity parameter along `y`. -/
  κy : ℝ
  /-- Reference conductivity parameter along `z`. -/
  κz : ℝ
  /-- Reference conductivity parameter on `\Gamma_{\mathrm{in}}`. -/
  κIn : ℝ
  /-- Reference conductivity parameter on `\Gamma_{\mathrm{out}}`. -/
  κOut : ℝ

/-- Strict positivity of all five homogeneous reference parameters. -/
def HomogeneousReference.IsPositive (ref : HomogeneousReference) : Prop :=
  0 < ref.κx ∧ 0 < ref.κy ∧ 0 < ref.κz ∧ 0 < ref.κIn ∧ 0 < ref.κOut

theorem HomogeneousReference.isPositive_def (ref : HomogeneousReference) :
    ref.IsPositive = (0 < ref.κx ∧ 0 < ref.κy ∧ 0 < ref.κz ∧ 0 < ref.κIn ∧ 0 < ref.κOut) := by
  rfl

@[simp, grind =]
theorem HomogeneousReference.isPositive_iff (ref : HomogeneousReference) :
    ref.IsPositive ↔ 0 < ref.κx ∧ 0 < ref.κy ∧ 0 < ref.κz ∧ 0 < ref.κIn ∧ 0 < ref.κOut := by
  rfl

/-- Unit homogeneous reference medium `(1, 1, 1, 1, 1)`, inducing the matrix `B` in the condition
number analysis. -/
def unitReference : HomogeneousReference where
  κx := 1
  κy := 1
  κz := 1
  κIn := 1
  κOut := 1

@[simp, grind =] theorem unitReference_κx : unitReference.κx = 1 := by rfl
@[simp, grind =] theorem unitReference_κy : unitReference.κy = 1 := by rfl
@[simp, grind =] theorem unitReference_κz : unitReference.κz = 1 := by rfl
@[simp, grind =] theorem unitReference_κIn : unitReference.κIn = 1 := by rfl
@[simp, grind =] theorem unitReference_κOut : unitReference.κOut = 1 := by rfl

/-- All five parameters of `unitReference` are strictly positive. -/
theorem isPositive_unitReference : unitReference.IsPositive := by
  simp [HomogeneousReference.isPositive_iff]

/-- Internal-face homogeneous reference bilinear form `a^*_{\mathrm{ref}}(z_h, q_h)`. -/
noncomputable def refBilinearStar {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  ref.κx * (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
    (z (⟨i.1 + 1, by omega⟩, j, k) - z (⟨i.1, by omega⟩, j, k)) *
    (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) +
  ref.κy * (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
    (z (i, ⟨j.1 + 1, by omega⟩, k) - z (i, ⟨j.1, by omega⟩, k)) *
    (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) +
  ref.κz * (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
    (z (i, j, ⟨k.1 + 1, by omega⟩) - z (i, j, ⟨k.1, by omega⟩)) *
    (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩)))

theorem refBilinearStar_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearStar ref z q =
      ref.κx * (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
        (z (⟨i.1 + 1, by omega⟩, j, k) - z (⟨i.1, by omega⟩, j, k)) *
        (q (⟨i.1 + 1, by omega⟩, j, k) - q (⟨i.1, by omega⟩, j, k))) +
      ref.κy * (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
        (z (i, ⟨j.1 + 1, by omega⟩, k) - z (i, ⟨j.1, by omega⟩, k)) *
        (q (i, ⟨j.1 + 1, by omega⟩, k) - q (i, ⟨j.1, by omega⟩, k))) +
      ref.κz * (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
        (z (i, j, ⟨k.1 + 1, by omega⟩) - z (i, j, ⟨k.1, by omega⟩)) *
        (q (i, j, ⟨k.1 + 1, by omega⟩) - q (i, j, ⟨k.1, by omega⟩))) := by rfl

/-- Inlet homogeneous reference bilinear form `a^{\mathrm{in}}_{\mathrm{ref}}(z_h, q_h)`. -/
noncomputable def refBilinearIn {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  if hNz : 0 < Nz then
    2 * ref.κIn * ∑ i : Fin Nx, ∑ j : Fin Ny, z (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)
  else 0

theorem refBilinearIn_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearIn ref z q =
      if hNz : 0 < Nz then
        2 * ref.κIn * ∑ i : Fin Nx, ∑ j : Fin Ny, z (i, j, ⟨0, hNz⟩) * q (i, j, ⟨0, hNz⟩)
      else 0 := by rfl

@[simp, grind =]
theorem refBilinearIn_of_neZero {Nx Ny Nz : ℕ} [NeZero Nz]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearIn ref z q =
      2 * ref.κIn * ∑ i : Fin Nx, ∑ j : Fin Ny,
        z (i, j, ⟨0, NeZero.pos Nz⟩) * q (i, j, ⟨0, NeZero.pos Nz⟩) := by
  simp [refBilinearIn_def, NeZero.pos Nz]

/-- Outlet homogeneous reference bilinear form `a^{\mathrm{out}}_{\mathrm{ref}}(z_h, q_h)`. -/
noncomputable def refBilinearOut {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  if hNz : 0 < Nz then
    2 * ref.κOut * ∑ i : Fin Nx, ∑ j : Fin Ny,
      z (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
        q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
  else 0

theorem refBilinearOut_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearOut ref z q =
      if hNz : 0 < Nz then
        2 * ref.κOut * ∑ i : Fin Nx, ∑ j : Fin Ny,
          z (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩) *
            q (i, j, ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩)
      else 0 := by rfl

@[simp, grind =]
theorem refBilinearOut_of_neZero {Nx Ny Nz : ℕ} [NeZero Nz]
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinearOut ref z q =
      2 * ref.κOut * ∑ i : Fin Nx, ∑ j : Fin Ny,
        z (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) *
          q (i, j, ⟨Nz - 1, Nat.sub_lt (NeZero.pos Nz) zero_lt_one⟩) := by
  simp [refBilinearOut_def, NeZero.pos Nz]

/-- Total homogeneous reference bilinear form
`a_{\mathrm{ref}}(z_h, q_h) = a^*_{\mathrm{ref}}(z_h, q_h) +
a^{\mathrm{in}}_{\mathrm{ref}}(z_h, q_h) + a^{\mathrm{out}}_{\mathrm{ref}}(z_h, q_h)`. -/
noncomputable def refBilinear {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  refBilinearStar ref z q + refBilinearIn ref z q + refBilinearOut ref z q

theorem refBilinear_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z q =
      refBilinearStar ref z q + refBilinearIn ref z q + refBilinearOut ref z q := by rfl

private lemma refBilinear_eq_weighted {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z q =
      weightedGridBilinear (fun _ _ _ ↦ ref.κx) (fun _ _ _ ↦ ref.κy) (fun _ _ _ ↦ ref.κz)
        (fun _ _ ↦ ref.κIn) (fun _ _ ↦ ref.κOut) z q := by
  simp only [refBilinear_def, refBilinearStar_def, refBilinearIn_def, refBilinearOut_def,
    weightedGridBilinear, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases hNz : 0 < Nz <;> simp only [hNz, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases hNz : 0 < Nz <;> simp only [hNz, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On spatially constant nonzero conductivities `(kx, ky, kz)`, `tpfaBilinear` equals
`refBilinear ⟨kx, ky, kz, kz, kz⟩`. -/
theorem tpfaBilinear_const_eq_refBilinear {Nx Ny Nz : ℕ}
    {kx ky kz : ℝ} (hkx : kx ≠ 0) (hky : ky ≠ 0) (hkz : kz ≠ 0)
    (z q : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear (fun _ ↦ kx) (fun _ ↦ ky) (fun _ ↦ kz) z q =
      refBilinear ⟨kx, ky, kz, kz, kz⟩ z q := by
  have hhm : ∀ {c : ℝ}, c ≠ 0 → harmonicMean c c = c := fun {c} hc ↦ by
    rw [harmonicMean_def]
    have h2c : c + c ≠ 0 := by intro h; apply hc; linarith
    field_simp; ring
  rw [tpfaBilinear_eq_weighted, refBilinear_eq_weighted]
  dsimp [weightedGridBilinear]
  simp only [harmonicFaceX_def, harmonicFaceY_def, harmonicFaceZ_def, hhm hkx, hhm hky, hhm hkz]
  by_cases hNz : 0 < Nz <;> simp [hNz]

theorem refBilinear_comm {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z q = refBilinear ref q z := by
  rw [refBilinear_eq_weighted, refBilinear_eq_weighted, weightedGridBilinear_comm]

theorem refBilinear_add_left {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z₁ z₂ q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref (z₁ + z₂) q = refBilinear ref z₁ q + refBilinear ref z₂ q := by
  simp only [refBilinear_eq_weighted, weightedGridBilinear_add_left]

theorem refBilinear_smul_left {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (c : ℝ) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref (c • z) q = c * refBilinear ref z q := by
  simp only [refBilinear_eq_weighted, weightedGridBilinear_smul_left]

@[simp, grind =]
theorem refBilinear_zero_left {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref 0 q = 0 := by
  simpa using refBilinear_smul_left ref 0 0 q

@[simp, grind =]
theorem refBilinear_zero_right {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z 0 = 0 := by
  rw [refBilinear_comm, refBilinear_zero_left]

theorem refBilinear_add_right {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q₁ q₂ : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z (q₁ + q₂) = refBilinear ref z q₁ + refBilinear ref z q₂ := by
  rw [refBilinear_comm, refBilinear_add_left,
    refBilinear_comm ref q₁ z, refBilinear_comm ref q₂ z]

theorem refBilinear_smul_right {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (c : ℝ) (z q : GridIndex Nx Ny Nz → ℝ) :
    refBilinear ref z (c • q) = c * refBilinear ref z q := by
  rw [refBilinear_comm, refBilinear_smul_left, refBilinear_comm]

/-- Homogeneous reference preconditioner matrix `A_{\mathrm{ref}}` on `GridIndex Nx Ny Nz`. -/
noncomputable def refMatrix (Nx Ny Nz : ℕ) (ref : HomogeneousReference) :
    Matrix (GridIndex Nx Ny Nz) (GridIndex Nx Ny Nz) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ refBilinear ref (Pi.single idx₁ 1) (Pi.single idx₂ 1)

theorem refMatrix_def (Nx Ny Nz : ℕ) (ref : HomogeneousReference) :
    refMatrix Nx Ny Nz ref =
      Matrix.of fun idx₁ idx₂ ↦ refBilinear ref (Pi.single idx₁ 1) (Pi.single idx₂ 1) := by rfl

@[simp, grind =]
theorem refMatrix_apply (Nx Ny Nz : ℕ) (ref : HomogeneousReference)
    (idx₁ idx₂ : GridIndex Nx Ny Nz) :
    refMatrix Nx Ny Nz ref idx₁ idx₂ =
      refBilinear ref (Pi.single idx₁ 1) (Pi.single idx₂ 1) := by rfl

/-- Bilinear-form representation `z ⬝ᵥ (refMatrix *ᵥ q) = refBilinear ref z q`. -/
@[simp]
theorem dotProduct_refMatrix_mulVec {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z q : GridIndex Nx Ny Nz → ℝ) :
    dotProduct z (refMatrix Nx Ny Nz ref *ᵥ q) = refBilinear ref z q := by
  exact sum_bilinear_single (refBilinear_zero_left ref) (refBilinear_add_left ref)
    (refBilinear_smul_left ref) (refBilinear_zero_right ref)
    (refBilinear_add_right ref) (refBilinear_smul_right ref) z q

/-- Coordinate evaluation `(refMatrix *ᵥ z) idx = refBilinear ref z (Pi.single idx 1)`. -/
theorem refMatrix_mulVec_apply {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (z : GridIndex Nx Ny Nz → ℝ) (idx : GridIndex Nx Ny Nz) :
    (refMatrix Nx Ny Nz ref *ᵥ z) idx = refBilinear ref z (Pi.single idx 1) := by
  have h := dotProduct_refMatrix_mulVec ref (Pi.single idx 1) z
  rw [single_dotProduct, one_mul, refBilinear_comm] at h
  exact h

/-- `refMatrix` is symmetric for any homogeneous reference medium. -/
theorem isSymm_refMatrix (Nx Ny Nz : ℕ) (ref : HomogeneousReference) :
    (refMatrix Nx Ny Nz ref).IsSymm := by
  exact IsSymm.ext fun idx₁ idx₂ ↦ by
    simp only [refMatrix_apply]
    exact refBilinear_comm ref _ _

/-- `refMatrix` is positive definite whenever all five reference parameters are positive. -/
theorem posDef_refMatrix (Nx Ny Nz : ℕ) {ref : HomogeneousReference} (href : ref.IsPositive) :
    (refMatrix Nx Ny Nz ref).PosDef := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_refMatrix Nx Ny Nz ref), fun p hp ↦ ?_⟩
  simp only [star_trivial, dotProduct_refMatrix_mulVec, refBilinear_eq_weighted]
  exact weightedGridBilinear_pos (fun _ _ _ ↦ hx) (fun _ _ _ ↦ hy) (fun _ _ _ ↦ hz)
    (fun _ _ ↦ hIn) (fun _ _ ↦ hOut) hp

end Papers.arxiv_2404_02433
