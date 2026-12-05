module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Yiheng Lin, Adam Wierman,
   Eric Mazumdar, "Characterizing Controllability and Observability for Systems with Locality,
   Communication, and Actuation Constraints", arXiv:2403.18956,
   https://arxiv.org/abs/2403.18956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Optimization.Conic.SProcedure

/-!
# Unit-Ball-Normalized Ellipsoid Volumes and Block Matrix Calculus

This module develops the Euclidean measure-theoretic, ellipsoid-volume, orthogonal
least-squares projection, and block-matrix foundations for constrained controllability and
observability in `arXiv:2403.18956v1`:

1. **Unit-ball-normalized Lebesgue volume (`normalizedVolume`)**: Lebesgue measure on
   `EuclideanSpace ℝ (Fin d)` divided by the Lebesgue measure of the closed unit ball
   `Metric.closedBall 0 1`, together with linear-map and matrix Jacobian scaling by `|det|`,
   vanishing on singular matrix ranges, almost-everywhere non-vanishing of coordinates, and
   invariance of `L '' S` across sets agreeing off the union of coordinate hyperplanes (even when
   `L` is singular).
2. **Euclidean ellipsoid volumes**: closed-form normalized volumes `√P.det` for centered positive
   definite quadratic ellipsoids `{y | ⟪y, P⁻¹ y⟫ ≤ 1}`, `√(D * Dᵀ).det` for Moore–Penrose
   sublevel sets `{y | ‖D⁺ y‖² ≤ 1}` of full-row-rank matrices, `1 / √(Kᵀ * K).det` for full
   column-rank norm sublevel sets `{x₀ | ‖K x₀‖² ≤ 1}`, and `|A_pow.det| / √(Kᵀ * K).det` under a
   terminal-state left-inverse relation `D * K = -A_pow` with invertible `A_pow`.
3. **Orthogonal least-squares residual minimization**: exact minimum and sublevel equivalence
   for `‖N x₀ + M y‖²` at `y = -M⁺ N x₀`, giving residual `‖(-M * M.pinv * N + N) x₀‖²`.
4. **Block-diagonal Moore–Penrose pseudoinverses and block-column scaling**: componentwise
   formulas `(blockDiagonal' M).pinv = blockDiagonal' (fun i ↦ (M i).pinv)` and
   `(blockDiagonal' M).nullSpaceProj = blockDiagonal' (fun i ↦ (M i).nullSpaceProj)`, together
   with horizontal block concatenation `colBlockConcat` and invariance of column range and rank
   under nonzero blockwise scalar weights.

## Main declarations

- `normalizedVolume`, `normalizedVolume_def`, `volume_real_closedBall_zero_one_pos`,
  `volume_real_eq_unitBall_mul_normalizedVolume`, `normalizedVolume_empty`,
  `normalizedVolume_closedBall_one`, `normalizedVolume_nonneg`, `normalizedVolume_congr_ae`,
  `normalizedVolume_image_linearMap`, `normalizedVolume_image_toEuclideanLin`,
  `normalizedVolume_eq_zero_of_subset_range_of_not_isUnit`, `ae_forall_coord_ne_zero`,
  `ae_ne_zero_of_pos`, `normalizedVolume_image_congr_off_coord_hyperplanes`.
- `normalizedVolume_quadraticEllipsoid_zero`, `normalizedVolume_pinv_sublevel_of_surjective`,
  `normalizedVolume_preimage_norm_sq_le_one_of_posDef`,
  `posDef_transpose_mul_self_and_normalizedVolume_image`.
- `residual_pinv_eq_add_mulVec`, `residual_pinv_norm_sq_le`, `sInf_dotProduct_add_mulVec_eq`,
  `exists_dotProduct_add_mulVec_le_iff`, `exists_norm_sq_add_toEuclideanLin_le_iff`.
- `pinv_blockDiagonal'`, `nullSpaceProj_blockDiagonal'`, `colBlockConcat`, `colBlockConcat_def`,
  `colBlockConcat_apply`, `range_mulVecLin_colBlockConcat_smul`, `rank_colBlockConcat_smul`.

## Source correspondence

In `output.tex` (`arXiv:2403.18956v1`):
- `\label{eq:controllability_classical}`, `\label{eq:observability_SLS}`: `normalizedVolume`,
  `volume_real_closedBall_zero_one_pos`, `volume_real_eq_unitBall_mul_normalizedVolume`,
  `normalizedVolume_image_linearMap`, `normalizedVolume_image_toEuclideanLin`,
  `normalizedVolume_eq_zero_of_subset_range_of_not_isUnit`.
- `\label{thm:reduction}`: `normalizedVolume_quadraticEllipsoid_zero`,
  `normalizedVolume_pinv_sublevel_of_surjective`.
- `\label{alg:ellipsoid-volume}`, `\label{prop:ellipsoid-algorithm}`: `ae_forall_coord_ne_zero`,
  `ae_ne_zero_of_pos`, `normalizedVolume_image_congr_off_coord_hyperplanes`,
  `normalizedVolume_preimage_norm_sq_le_one_of_posDef`,
  `posDef_transpose_mul_self_and_normalizedVolume_image`, `residual_pinv_eq_add_mulVec`,
  `residual_pinv_norm_sq_le`, `sInf_dotProduct_add_mulVec_eq`,
  `exists_dotProduct_add_mulVec_le_iff`, `exists_norm_sq_add_toEuclideanLin_le_iff`.
- `\label{lem:Tx0}`, `\label{cor:rank_condition}`:
  `pinv_blockDiagonal'`, `nullSpaceProj_blockDiagonal'`, `colBlockConcat`,
  `range_mulVecLin_colBlockConcat_smul`, `rank_colBlockConcat_smul`.

## Formalization Notes

Formalization notes on ellipsoid volume conventions in `arXiv:2403.18956v1`:
- In `\label{thm:reduction}`, and
  `\label{prop:ellipsoid-algorithm}`, ellipsoid volumes omit the dimensional unit-ball volume
  factor `vol(B_2^d(0, 1))`; this convention is captured faithfully by `normalizedVolume`.
- In `\label{alg:ellipsoid-volume}` (Step 5), the Jacobian factor of the linear map
  `x₀ ↦ A^T x₀` requires the absolute value `|(A ^ T).det|` rather than raw `det(A^T)` when
  `det(A^T) < 0`, and finiteness of the preimage ellipsoid volume requires positive definiteness
  of `Kᵀ * K` (ensured when `A^T` is invertible and the constrained SLS system admits a feasible
  solution so that `D * K = -A^T`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Unit-Ball-Normalized Lebesgue Volume on `EuclideanSpace` -/

section NormalizedVolume

/-- Lebesgue volume on `EuclideanSpace ℝ (Fin d)` normalized by the Lebesgue volume of the closed
unit Euclidean ball `Metric.closedBall 0 1`, so that the closed unit ball has volume `1`. -/
noncomputable def normalizedVolume {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  MeasureTheory.volume.real E /
    MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional unfolding of `normalizedVolume`. -/
theorem normalizedVolume_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedVolume E =
      MeasureTheory.volume.real E /
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rfl

/-- The real Lebesgue volume of the closed unit ball around `0` in `EuclideanSpace ℝ (Fin d)` is
strictly positive for every `d : ℕ` (including `d = 0`). -/
theorem volume_real_closedBall_zero_one_pos (d : ℕ) :
    0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ENNReal.toReal_pos ?_ MeasureTheory.measure_closedBall_lt_top.ne
  exact ((Metric.measure_ball_pos MeasureTheory.volume
    (0 : EuclideanSpace ℝ (Fin d)) one_pos).trans_le
    (MeasureTheory.measure_mono Metric.ball_subset_closedBall)).ne'

/-- Recovering raw real Lebesgue volume from `normalizedVolume` via multiplication by the
unit-ball volume. -/
theorem volume_real_eq_unitBall_mul_normalizedVolume {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume.real E =
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        normalizedVolume E := by
  rw [normalizedVolume_def, mul_div_cancel₀ _ (volume_real_closedBall_zero_one_pos d).ne']

/-- The empty set in `EuclideanSpace ℝ (Fin d)` has normalized volume `0`. -/
@[simp, grind =]
theorem normalizedVolume_empty (d : ℕ) :
    normalizedVolume (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [normalizedVolume_def]

/-- The closed unit ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin d)` has normalized
volume `1`. -/
@[simp, grind =]
theorem normalizedVolume_closedBall_one (d : ℕ) :
    normalizedVolume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 := by
  rw [normalizedVolume_def, div_self (volume_real_closedBall_zero_one_pos d).ne']

/-- Normalized volume on `EuclideanSpace ℝ (Fin d)` is nonnegative on every set. -/
theorem normalizedVolume_nonneg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ normalizedVolume E :=
  div_nonneg MeasureTheory.measureReal_nonneg (volume_real_closedBall_zero_one_pos d).le

/-- Sets that agree almost everywhere with respect to Lebesgue measure have equal normalized
volume. -/
theorem normalizedVolume_congr_ae {d : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : E₁ =ᵐ[MeasureTheory.volume] E₂) :
    normalizedVolume E₁ = normalizedVolume E₂ := by
  rw [normalizedVolume_def, normalizedVolume_def, MeasureTheory.measureReal_congr h]

/-- Every linear endomorphism `L` of `EuclideanSpace ℝ (Fin d)` scales normalized volume by
`|LinearMap.det L|` (including when `L` is singular or `E` has infinite measure). -/
theorem normalizedVolume_image_linearMap {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedVolume (L '' E) = |LinearMap.det L| * normalizedVolume E := by
  simp_rw [normalizedVolume_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_div_assoc]

/-- For any `d × d` real matrix `M`, the Euclidean linear map `M.toEuclideanLin` scales normalized
volume by `|M.det|`. -/
theorem normalizedVolume_image_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedVolume (M.toEuclideanLin '' E) = |M.det| * normalizedVolume E := by
  rw [normalizedVolume_image_linearMap, Matrix.toEuclideanLin, LinearMap.det_toLpLin]

/-- Any subset contained in the Euclidean range of a non-invertible `d × d` real matrix has
normalized volume zero. -/
theorem normalizedVolume_eq_zero_of_subset_range_of_not_isUnit {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : ¬ IsUnit M)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ LinearMap.range M.toEuclideanLin) :
    normalizedVolume E = 0 := by
  have hdet : LinearMap.det M.toEuclideanLin = 0 := by
    rw [Matrix.toEuclideanLin, LinearMap.det_toLpLin]
    by_contra hne
    exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne))
  have hrange : LinearMap.range M.toEuclideanLin ≠ ⊤ :=
    (LinearMap.range_lt_top_of_det_eq_zero hdet).ne
  have hvol : MeasureTheory.volume E = 0 :=
    MeasureTheory.measure_mono_null hE
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hrange)
  simp [normalizedVolume_def, MeasureTheory.measureReal_def, hvol]

private def coordProj {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

private def coordHyperplane {d : ℕ} (i : Fin d) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.ker (coordProj i)

private lemma coordHyperplane_ne_top {d : ℕ} (i : Fin d) :
    coordHyperplane i ≠ ⊤ := by
  intro htop
  have hmem : EuclideanSpace.single i (1 : ℝ) ∈ coordHyperplane i := htop ▸ Submodule.mem_top
  have h10 : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 0 := hmem
  simp at h10

private lemma map_coordHyperplane_ne_top {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Submodule.map L (coordHyperplane i) ≠ ⊤ := by
  intro htop
  have hlt : Module.finrank ℝ (coordHyperplane i) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.finrank_lt (coordHyperplane_ne_top i)
  have hle : Module.finrank ℝ (Submodule.map L (coordHyperplane i)) ≤
      Module.finrank ℝ (coordHyperplane i) :=
    Submodule.finrank_map_le L (coordHyperplane i)
  rw [htop, finrank_top] at hle
  exact lt_irrefl _ (hle.trans_lt hlt)

/-- Almost every vector in `EuclideanSpace ℝ (Fin d)` with respect to Lebesgue measure has all `d`
coordinates nonzero. -/
theorem ae_forall_coord_ne_zero (d : ℕ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, ∀ i : Fin d, x.ofLp i ≠ 0 := by
  rw [Filter.eventually_all]
  intro i
  rw [MeasureTheory.ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ x.ofLp i ≠ 0} =
      (coordHyperplane i : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [coordHyperplane, coordProj]
  rw [hset]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ (coordHyperplane_ne_top i)

/-- In positive dimension `0 < d`, almost every vector in `EuclideanSpace ℝ (Fin d)` is nonzero. -/
theorem ae_ne_zero_of_pos {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, x ≠ 0 := by
  filter_upwards [ae_forall_coord_ne_zero d] with x hx h0
  exact hx ⟨0, hd⟩ (by simp [h0])

private lemma volume_image_sdiff_eq_zero_of_off_coord_hyperplanes {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : ∀ x : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x.ofLp i ≠ 0) → x ∈ A → x ∈ B) :
    MeasureTheory.volume ((L '' A) \ (L '' B)) = 0 := by
  have hsub : (L '' A) \ (L '' B) ⊆
      ⋃ i : Fin d, (Submodule.map L (coordHyperplane i) : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro y ⟨⟨x, hxA, rfl⟩, hyB⟩
    have hxB : x ∉ B := fun h ↦ hyB ⟨x, h, rfl⟩
    have hnot : ¬ ∀ i : Fin d, x.ofLp i ≠ 0 := fun hall ↦ hxB (hAB x hall hxA)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨i, ⟨x, hi, rfl⟩⟩
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun i ↦ ?_)
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _
    (map_coordHyperplane_ne_top L i)

/-- If `S₁` and `S₂` have the same membership on all vectors in `EuclideanSpace ℝ (Fin d)` with
every coordinate nonzero, then `L '' S₁` and `L '' S₂` have equal normalized volume for any linear
map `L` (invertible or singular). -/
theorem normalizedVolume_image_congr_off_coord_hyperplanes {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x.ofLp i ≠ 0) → (x ∈ S₁ ↔ x ∈ S₂)) :
    normalizedVolume (L '' S₁) = normalizedVolume (L '' S₂) := by
  refine normalizedVolume_congr_ae (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · exact volume_image_sdiff_eq_zero_of_off_coord_hyperplanes L fun x hx ↦ (h x hx).mp
  · exact volume_image_sdiff_eq_zero_of_off_coord_hyperplanes L fun x hx ↦ (h x hx).mpr

end NormalizedVolume

/-! ### Euclidean Ellipsoid Volumes -/

section EllipsoidVolumes

/-- For a positive definite `d × d` real matrix `P`, the centered quadratic ellipsoid
`{y | ⟪y, P⁻¹ y⟫_ℝ ≤ 1}` has unit-ball-normalized volume `√P.det`. -/
theorem normalizedVolume_quadraticEllipsoid_zero {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) :
    normalizedVolume
      {y : EuclideanSpace ℝ (Fin d) | ⟪y, P⁻¹.toEuclideanLin y⟫_ℝ ≤ 1} = √P.det := by
  obtain ⟨E, -, -, hE⟩ := hP.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hset : {y : EuclideanSpace ℝ (Fin d) | ⟪y, P⁻¹.toEuclideanLin y⟫_ℝ ≤ 1} =
      E.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    have hq : {y : EuclideanSpace ℝ (Fin d) | ⟪y, P⁻¹.toEuclideanLin y⟫_ℝ ≤ 1} =
        quadraticEllipsoid 0 P := by
      ext y
      simp [quadraticEllipsoid_def]
    rw [hq, quadraticEllipsoid_eq_factorizedEllipsoid 0 hP hE, factorizedEllipsoid_def]
    simp
  have hdet : P.det = E.det ^ 2 := by
    rw [hE, det_mul, det_transpose, sq]
  rw [hset, normalizedVolume_image_toEuclideanLin, normalizedVolume_closedBall_one, mul_one,
    hdet, Real.sqrt_sq_eq_abs]

/-- If `D : Matrix (Fin d) m ℝ` has surjective `D.mulVec` (full row rank), then `D * Dᵀ` is
positive definite and the Moore–Penrose sublevel ellipsoid
`{y | ‖D.pinv.toEuclideanLin y‖ ^ 2 ≤ 1}` has normalized volume `√(D * Dᵀ).det`. -/
theorem normalizedVolume_pinv_sublevel_of_surjective {d : ℕ} {m : Type*} [Fintype m]
    {D : Matrix (Fin d) m ℝ} (hD : Function.Surjective D.mulVec) :
    (D * Dᵀ).PosDef ∧
      normalizedVolume
        {y : EuclideanSpace ℝ (Fin d) | ‖D.pinv.toEuclideanLin y‖ ^ 2 ≤ 1} = √(D * Dᵀ).det := by
  have hinj : Function.Injective D.vecMul := by
    intro v₁ v₂ hv
    change v₁ ᵥ* D = v₂ ᵥ* D at hv
    ext i
    obtain ⟨u, hu⟩ := hD (Pi.single i 1)
    have hsub : (v₁ - v₂) ᵥ* D = 0 := by rw [sub_vecMul, hv, sub_self]
    have hdot : (v₁ - v₂) ⬝ᵥ (D *ᵥ u) = 0 := by
      rw [dotProduct_mulVec, hsub, zero_dotProduct]
    rw [hu, dotProduct_single, mul_one, Pi.sub_apply, sub_eq_zero] at hdot
    exact hdot
  have hP : (D * Dᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self D hinj
  refine ⟨hP, ?_⟩
  have hpinv : D.pinv = Dᵀ * (D * Dᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hinj
  let _ : Invertible (D * Dᵀ) := hP.isUnit.invertible
  have hgram : D.pinvᵀ * D.pinv = (D * Dᵀ)⁻¹ := by
    have hsymm : ((D * Dᵀ)⁻¹)ᵀ = (D * Dᵀ)⁻¹ := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    calc D.pinvᵀ * D.pinv
        = ((D * Dᵀ)⁻¹)ᵀ * D * (Dᵀ * (D * Dᵀ)⁻¹) := by
            rw [hpinv, transpose_mul, transpose_transpose]
      _ = (D * Dᵀ)⁻¹ * (D * Dᵀ) * (D * Dᵀ)⁻¹ := by
            rw [hsymm]
            simp only [Matrix.mul_assoc]
      _ = (D * Dᵀ)⁻¹ := by rw [inv_mul_of_invertible, Matrix.one_mul]
  have hset : {y : EuclideanSpace ℝ (Fin d) | ‖D.pinv.toEuclideanLin y‖ ^ 2 ≤ 1} =
      {y : EuclideanSpace ℝ (Fin d) | ⟪y, (D * Dᵀ)⁻¹.toEuclideanLin y⟫_ℝ ≤ 1} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← inner_transpose_mul_self_toEuclideanLin, hgram]
  rw [hset, normalizedVolume_quadraticEllipsoid_zero hP]

/-- If `K : Matrix p (Fin d) ℝ` has positive definite Gram matrix `Kᵀ * K`, then the Euclidean norm
sublevel set `{x₀ | ‖K.toEuclideanLin x₀‖ ^ 2 ≤ 1}` has normalized volume `1 / √(Kᵀ * K).det`. -/
theorem normalizedVolume_preimage_norm_sq_le_one_of_posDef {d : ℕ} {p : Type*} [Fintype p]
    {K : Matrix p (Fin d) ℝ} (hK : (Kᵀ * K).PosDef) :
    normalizedVolume
      {x₀ : EuclideanSpace ℝ (Fin d) | ‖K.toEuclideanLin x₀‖ ^ 2 ≤ 1} = 1 / √(Kᵀ * K).det := by
  have hP : (Kᵀ * K)⁻¹.PosDef := hK.inv
  have hinv : (Kᵀ * K)⁻¹⁻¹ = Kᵀ * K :=
    nonsing_inv_nonsing_inv (Kᵀ * K) ((isUnit_iff_isUnit_det _).mp hK.isUnit)
  have hset : {x₀ : EuclideanSpace ℝ (Fin d) | ‖K.toEuclideanLin x₀‖ ^ 2 ≤ 1} =
      {x₀ : EuclideanSpace ℝ (Fin d) | ⟪x₀, (Kᵀ * K)⁻¹⁻¹.toEuclideanLin x₀⟫_ℝ ≤ 1} := by
    ext x₀
    simp only [Set.mem_ofPred_eq, hinv, inner_transpose_mul_self_toEuclideanLin]
  rw [hset, normalizedVolume_quadraticEllipsoid_zero hP, det_nonsing_inv, Ring.inverse_eq_inv',
    Real.sqrt_inv, one_div]

/-- If `A_pow : Matrix (Fin d) (Fin d) ℝ` is invertible and `D * K = -A_pow` for some
`D : Matrix (Fin d) p ℝ`, then `Kᵀ * K` is positive definite with positive determinant, and the
image `A_pow.toEuclideanLin '' {x₀ | ‖K.toEuclideanLin x₀‖ ^ 2 ≤ 1}` has normalized volume
`|A_pow.det| / √(Kᵀ * K).det`. -/
theorem posDef_transpose_mul_self_and_normalizedVolume_image {d : ℕ} {p : Type*} [Fintype p]
    {A_pow : Matrix (Fin d) (Fin d) ℝ} {K : Matrix p (Fin d) ℝ}
    (hA : IsUnit A_pow) (hDK : ∃ D : Matrix (Fin d) p ℝ, D * K = -A_pow) :
    (Kᵀ * K).PosDef ∧ 0 < (Kᵀ * K).det ∧
      normalizedVolume
        (A_pow.toEuclideanLin ''
          {x₀ : EuclideanSpace ℝ (Fin d) | ‖K.toEuclideanLin x₀‖ ^ 2 ≤ 1}) =
        |A_pow.det| / √(Kᵀ * K).det := by
  obtain ⟨D, hDK⟩ := hDK
  have hAinj : Function.Injective A_pow.mulVec := A_pow.mulVec_injective_iff_isUnit.mpr hA
  have hKinj : Function.Injective K.mulVec := by
    intro x₁ x₂ hx
    apply hAinj
    have hneg : (-A_pow) *ᵥ x₁ = (-A_pow) *ᵥ x₂ := by
      rw [← hDK, ← mulVec_mulVec, hx, mulVec_mulVec]
    simpa only [neg_mulVec, neg_inj] using hneg
  have hK : (Kᵀ * K).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self K hKinj
  refine ⟨hK, hK.det_pos, ?_⟩
  rw [normalizedVolume_image_toEuclideanLin,
    normalizedVolume_preimage_norm_sq_le_one_of_posDef hK, mul_one_div]

end EllipsoidVolumes

/-! ### Orthogonal Least-Squares Residual Minimization -/

section LeastSquaresResidual

/-- Substituting `y = -(M.pinv * N) *ᵥ x₀` into `N *ᵥ x₀ + M *ᵥ y` gives
`(-M * M.pinv * N + N) *ᵥ x₀`. -/
theorem residual_pinv_eq_add_mulVec {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (M : Matrix m r ℝ) (N : Matrix m d ℝ) (x₀ : d → ℝ) :
    N *ᵥ x₀ + M *ᵥ (-(M.pinv * N) *ᵥ x₀) = (-M * M.pinv * N + N) *ᵥ x₀ := by
  simp only [neg_mulVec, mulVec_neg, mulVec_mulVec, add_mulVec, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma norm_sq_toLp_eq_dotProduct {m : Type*} [Fintype m] (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- The least-squares residual vector `(-M * M.pinv * N + N) *ᵥ x₀` minimizes the squared
Euclidean norm `(N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y)` over all `y : r → ℝ`. -/
theorem residual_pinv_norm_sq_le {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (M : Matrix m r ℝ) (N : Matrix m d ℝ) (x₀ : d → ℝ) (y : r → ℝ) :
    ((-M * M.pinv * N + N) *ᵥ x₀) ⬝ᵥ ((-M * M.pinv * N + N) *ᵥ x₀) ≤
      (N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y) := by
  classical
  let x₀_lp : EuclideanSpace ℝ d := WithLp.toLp 2 x₀
  let y_lp : EuclideanSpace ℝ r := WithLp.toLp 2 y
  have hls := isLeastSquaresSol_pinv M (-N.toEuclideanLin x₀_lp) y_lp
  have hsq : ‖M.toEuclideanLin (M.pinv.toEuclideanLin (-N.toEuclideanLin x₀_lp)) -
        (-N.toEuclideanLin x₀_lp)‖ ^ 2 ≤
      ‖M.toEuclideanLin y_lp - (-N.toEuclideanLin x₀_lp)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hls
  have hlhs : M.toEuclideanLin (M.pinv.toEuclideanLin (-N.toEuclideanLin x₀_lp)) -
        (-N.toEuclideanLin x₀_lp) =
      WithLp.toLp 2 ((-M * M.pinv * N + N) *ᵥ x₀) := by
    apply (WithLp.ofLp_injective 2)
    change (M *ᵥ (M.pinv *ᵥ (-(N *ᵥ x₀)))) - (-(N *ᵥ x₀)) = (-M * M.pinv * N + N) *ᵥ x₀
    simp only [mulVec_neg, mulVec_mulVec, sub_neg_eq_add, add_mulVec, neg_mulVec,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hrhs : M.toEuclideanLin y_lp - (-N.toEuclideanLin x₀_lp) =
      WithLp.toLp 2 (N *ᵥ x₀ + M *ᵥ y) := by
    apply (WithLp.ofLp_injective 2)
    change M *ᵥ y - (-(N *ᵥ x₀)) = N *ᵥ x₀ + M *ᵥ y
    rw [sub_neg_eq_add, add_comm]
  rw [hlhs, hrhs, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct] at hsq
  exact hsq

/-- Infimum of the constrained squared norm `(N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y)` over
`y : r → ℝ`. -/
theorem sInf_dotProduct_add_mulVec_eq {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (M : Matrix m r ℝ) (N : Matrix m d ℝ) (x₀ : d → ℝ) :
    sInf {v : ℝ | ∃ y : r → ℝ, v = (N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y)} =
      ((-M * M.pinv * N + N) *ᵥ x₀) ⬝ᵥ ((-M * M.pinv * N + N) *ᵥ x₀) := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun v ⟨y, hv⟩ ↦ hv ▸ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _⟩ ?_
    exact ⟨-(M.pinv * N) *ᵥ x₀, by rw [residual_pinv_eq_add_mulVec]⟩
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact residual_pinv_norm_sq_le M N x₀ y

/-- Existence of `y : r → ℝ` with `(N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y) ≤ c` holds iff the
minimal residual satisfies `((-M * M.pinv * N + N) *ᵥ x₀) ⬝ᵥ ((-M * M.pinv * N + N) *ᵥ x₀) ≤ c`.
-/
theorem exists_dotProduct_add_mulVec_le_iff {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (M : Matrix m r ℝ) (N : Matrix m d ℝ) (x₀ : d → ℝ) (c : ℝ) :
    (∃ y : r → ℝ, (N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y) ≤ c) ↔
      ((-M * M.pinv * N + N) *ᵥ x₀) ⬝ᵥ ((-M * M.pinv * N + N) *ᵥ x₀) ≤ c := by
  refine ⟨fun ⟨y, hy⟩ ↦ (residual_pinv_norm_sq_le M N x₀ y).trans hy, fun hc ↦ ?_⟩
  refine ⟨-(M.pinv * N) *ᵥ x₀, ?_⟩
  rwa [residual_pinv_eq_add_mulVec]

/-- Euclidean-space version of `exists_dotProduct_add_mulVec_le_iff`. -/
theorem exists_norm_sq_add_toEuclideanLin_le_iff {m r d : Type*} [Fintype m] [Fintype r]
    [Fintype d] [DecidableEq r] [DecidableEq d]
    (M : Matrix m r ℝ) (N : Matrix m d ℝ) (x₀ : EuclideanSpace ℝ d) (c : ℝ) :
    (∃ y : EuclideanSpace ℝ r, ‖N.toEuclideanLin x₀ + M.toEuclideanLin y‖ ^ 2 ≤ c) ↔
      ‖(-M * M.pinv * N + N).toEuclideanLin x₀‖ ^ 2 ≤ c := by
  have h1 : ∀ y : EuclideanSpace ℝ r,
      ‖N.toEuclideanLin x₀ + M.toEuclideanLin y‖ ^ 2 =
        (N *ᵥ x₀.ofLp + M *ᵥ y.ofLp) ⬝ᵥ (N *ᵥ x₀.ofLp + M *ᵥ y.ofLp) := fun y ↦ by
    rw [show N.toEuclideanLin x₀ + M.toEuclideanLin y =
        WithLp.toLp 2 (N *ᵥ x₀.ofLp + M *ᵥ y.ofLp) from (WithLp.ofLp_injective 2) rfl,
      norm_sq_toLp_eq_dotProduct]
  have h2 : ‖(-M * M.pinv * N + N).toEuclideanLin x₀‖ ^ 2 =
      ((-M * M.pinv * N + N) *ᵥ x₀.ofLp) ⬝ᵥ ((-M * M.pinv * N + N) *ᵥ x₀.ofLp) := by
    rw [show (-M * M.pinv * N + N).toEuclideanLin x₀ =
        WithLp.toLp 2 ((-M * M.pinv * N + N) *ᵥ x₀.ofLp) from (WithLp.ofLp_injective 2) rfl,
      norm_sq_toLp_eq_dotProduct]
  simp_rw [h1, h2]
  rw [← exists_dotProduct_add_mulVec_le_iff M N x₀.ofLp c]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, hy⟩, fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 y, hy⟩⟩

end LeastSquaresResidual

/-! ### Block-Diagonal Moore–Penrose Pseudoinverses and Block-Column Scaling -/

section BlockMatrices

/-- The Moore–Penrose pseudoinverse of a block-diagonal real matrix `Matrix.blockDiagonal' M` is
the block-diagonal matrix of componentwise Moore–Penrose pseudoinverses. -/
theorem pinv_blockDiagonal' {ι : Type*} {r c : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, Fintype (c i)] (M : ∀ i, Matrix (r i) (c i) ℝ) :
    (Matrix.blockDiagonal' M).pinv = Matrix.blockDiagonal' (fun i ↦ (M i).pinv) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    congr 1
    ext i : 1
    exact mul_pinv_mul_self (M i)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    congr 1
    ext i : 1
    exact pinv_mul_self_mul_pinv (M i)
  · rw [← blockDiagonal'_mul, IsHermitian, blockDiagonal'_conjTranspose]
    congr 1
    ext i : 1
    exact (isHermitian_mul_pinv (M i)).eq
  · rw [← blockDiagonal'_mul, IsHermitian, blockDiagonal'_conjTranspose]
    congr 1
    ext i : 1
    exact (isHermitian_pinv_mul (M i)).eq

/-- The null-space orthogonal projector of `Matrix.blockDiagonal' M` is the block-diagonal matrix
of the componentwise null-space projectors `(M i).nullSpaceProj`. -/
theorem nullSpaceProj_blockDiagonal' {ι : Type*} {r c : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (r i)] [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
    (M : ∀ i, Matrix (r i) (c i) ℝ) :
    (Matrix.blockDiagonal' M).nullSpaceProj =
      Matrix.blockDiagonal' (fun i ↦ (M i).nullSpaceProj) := by
  rw [nullSpaceProj_def, pinv_blockDiagonal', ← blockDiagonal'_mul, ← blockDiagonal'_one,
    ← blockDiagonal'_sub]
  rfl

/-- Horizontal concatenation `[G i]_{i : ι}` of an `ι`-indexed family of `m × q` real matrices into
a single `m × (ι × q)` matrix. -/
def colBlockConcat {ι m q : Type*} (G : ι → Matrix m q ℝ) : Matrix m (ι × q) ℝ :=
  Matrix.of fun a ik ↦ G ik.1 a ik.2

/-- Definitional unfolding of `colBlockConcat`. -/
theorem colBlockConcat_def {ι m q : Type*} (G : ι → Matrix m q ℝ) :
    colBlockConcat G = Matrix.of fun a ik ↦ G ik.1 a ik.2 := by
  rfl

/-- Entrywise evaluation of `colBlockConcat`. -/
@[simp, grind =]
theorem colBlockConcat_apply {ι m q : Type*} (G : ι → Matrix m q ℝ) (a : m) (ik : ι × q) :
    colBlockConcat G a ik = G ik.1 a ik.2 := by
  rfl

/-- Scaling each block `G i` by a nonzero scalar `w i ≠ 0` preserves the column space
`LinearMap.range (colBlockConcat ...).mulVecLin`. -/
theorem range_mulVecLin_colBlockConcat_smul {ι m q : Type*} [Fintype ι] [Fintype q]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (G : ι → Matrix m q ℝ) :
    LinearMap.range (colBlockConcat (fun i ↦ w i • G i)).mulVecLin =
      LinearMap.range (colBlockConcat G).mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun ik ↦ w ik.1 * v ik, funext fun a ↦ ?_⟩
    simp only [mulVec, dotProduct, colBlockConcat_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    ring
  · rintro ⟨u, rfl⟩
    refine ⟨fun ik ↦ (w ik.1)⁻¹ * u ik, funext fun a ↦ ?_⟩
    simp only [mulVec, dotProduct, colBlockConcat_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    rw [mul_assoc, mul_left_comm (G ik.1 a ik.2), mul_inv_cancel_left₀ (hw ik.1)]

/-- Scaling each block `G i` by a nonzero scalar `w i ≠ 0` preserves the matrix rank of
`colBlockConcat`. -/
theorem rank_colBlockConcat_smul {ι m q : Type*} [Fintype ι] [Fintype q]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (G : ι → Matrix m q ℝ) :
    (colBlockConcat (fun i ↦ w i • G i)).rank = (colBlockConcat G).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_colBlockConcat_smul hw G]

end BlockMatrices

end Papers.arxiv_2403_18956
