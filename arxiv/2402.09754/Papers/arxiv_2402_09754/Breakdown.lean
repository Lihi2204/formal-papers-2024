module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Finset.Card

/-!
# Canonical Subspace Angles, Matrix Corruptions, and Breakdown Points

This module formalizes the finite-sample breakdown framework for Grassmannian-valued matrix
statistics from Han, Kim, and Jung, *"Robust SVD Made Easy: A fast and reliable algorithm for
large-scale data analysis"* (`arXiv:2402.09754v1`).

## Main declarations

* `Papers.«arxiv-2402.09754».subspaceAngle`: largest canonical angle
  `θ(V, W) = arcsin (gapDist V W)` between equal-rank subspaces in
  `TauCeti.finiteGrassmannian ℝ R k`, together with nonnegativity, `π / 2` upper bound, symmetry,
  definiteness, orthogonal-complement characterization of `θ(V, W) = π / 2`, rank-one inner-product
  formula, orthonormal-matrix smallest-singular-value formula, inner-product lower bound, and
  attainment on unit vectors.
* `Papers.«arxiv-2402.09754».RowCorrupted`, `ColCorrupted`, `BlockCorrupted`: row-wise,
  column-wise, and block-wise matrix contamination predicates and their monotonicity, transposition,
  inclusion, and exact-cardinality equivalences.
* `Papers.«arxiv-2402.09754».BreaksDownAtRows`, `BreaksDownAtCols`, `BreaksDownAtBlock`,
  `bpRow`, `bpCol`, `blockLe`, `blockLt`, `IsBlockBreakdownPoint`, `blockBreakdownPoints`:
  breakdown at row, column, and block contamination levels, scalar row/column breakdown points in
  `ℕ∞`, componentwise partial order on block sizes, block-wise breakdown points, and existence of a
  minimal block-wise breakdown point below any breaking block size.
* `Papers.«arxiv-2402.09754».bpRow_eq_coe_iff`, `bpCol_eq_coe_iff`,
  `bpCol_eq_one_of_mem_blockBreakdownPoints`, `bpRow_eq_one_of_mem_blockBreakdownPoints`,
  `bpRow_transpose`, `bpCol_transpose`, `mem_blockBreakdownPoints_transpose`: exact relation
  between row/column breakdown points and block-wise breakdown points.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open TauCeti.finiteGrassmannian

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Canonical Subspace Angle -/

section SubspaceAngle

/-- The largest canonical angle `θ(V, W) = arcsin (gapDist V W)` between two equal-rank subspaces
`V, W : TauCeti.finiteGrassmannian ℝ R k`. -/
def subspaceAngle {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) : ℝ :=
  Real.arcsin (gapDist V W)

/-- Definitional expansion of `subspaceAngle`. -/
theorem subspaceAngle_def {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W = Real.arcsin (gapDist V W) := (rfl)

/-- Every canonical subspace angle is nonnegative. -/
theorem subspaceAngle_nonneg {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    0 ≤ subspaceAngle V W :=
  Real.arcsin_nonneg.2 (gapDist_nonneg V W)

/-- Every canonical subspace angle is at most `π / 2`. -/
theorem subspaceAngle_le_pi_div_two {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- The sine of `subspaceAngle V W` equals `gapDist V W`. -/
@[simp] theorem sin_subspaceAngle {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    Real.sin (subspaceAngle V W) = gapDist V W :=
  Real.sin_arcsin (by linarith [gapDist_nonneg V W]) (gapDist_le_one V W)

/-- The canonical angle from any subspace to itself is `0`. -/
@[simp, grind =] theorem subspaceAngle_self {R k : ℕ} (V : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V V = 0 := by
  rw [subspaceAngle_def, gapDist_self, Real.arcsin_zero]

/-- Symmetry of `subspaceAngle`. -/
theorem subspaceAngle_comm {R k : ℕ} (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W = subspaceAngle W V := by
  rw [subspaceAngle_def, subspaceAngle_def, gapDist_comm]

/-- `subspaceAngle V W` vanishes if and only if `V = W`. -/
@[simp, grind =] theorem subspaceAngle_eq_zero_iff {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W = 0 ↔ V = W := by
  refine ⟨fun h ↦ gapDist_eq_zero_iff.1 ?_, fun h ↦ by subst h; exact subspaceAngle_self V⟩
  rw [← sin_subspaceAngle V W, h, Real.sin_zero]

/-- `subspaceAngle V W` is strictly positive if and only if `V ≠ W`. -/
theorem subspaceAngle_pos_iff {R k : ℕ} {V W : TauCeti.finiteGrassmannian ℝ R k} :
    0 < subspaceAngle V W ↔ V ≠ W := by
  rw [lt_iff_le_and_ne, and_iff_right (subspaceAngle_nonneg V W), ne_comm, ne_eq,
    subspaceAngle_eq_zero_iff]

/-- `subspaceAngle V W = π / 2` if and only if `gapDist V W = 1`. -/
theorem subspaceAngle_eq_pi_div_two_iff_gapDist_eq_one {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W = Real.pi / 2 ↔ gapDist V W = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sin_subspaceAngle V W, h, Real.sin_pi_div_two]
  · rw [subspaceAngle_def, h, Real.arcsin_one]

/-- `subspaceAngle V W < π / 2` if and only if `gapDist V W < 1`. -/
theorem subspaceAngle_lt_pi_div_two_iff_gapDist_lt_one {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W < Real.pi / 2 ↔ gapDist V W < 1 := by
  rw [(subspaceAngle_le_pi_div_two V W).lt_iff_ne, (gapDist_le_one V W).lt_iff_ne,
    not_iff_not, subspaceAngle_eq_pi_div_two_iff_gapDist_eq_one]

/-- `subspaceAngle V W = π / 2` if and only if `V.toEuclidean` and `W.toEuclideanᗮ` are not
disjoint. -/
theorem subspaceAngle_eq_pi_div_two_iff_not_disjoint_orthogonal {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W = Real.pi / 2 ↔ ¬ Disjoint V.toEuclidean W.toEuclideanᗮ := by
  rw [subspaceAngle_eq_pi_div_two_iff_gapDist_eq_one, gapDist_eq_one_iff_not_disjoint_orthogonal]

/-- `subspaceAngle V W = π / 2` if and only if some nonzero vector of `V.toEuclidean` is
orthogonal to `W.toEuclidean`. -/
theorem subspaceAngle_eq_pi_div_two_iff_exists_orthogonal {R k : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ R k} :
    subspaceAngle V W = Real.pi / 2 ↔ ∃ v ∈ V.toEuclidean, v ≠ 0 ∧ v ∈ W.toEuclideanᗮ := by
  rw [subspaceAngle_eq_pi_div_two_iff_not_disjoint_orthogonal, Submodule.disjoint_def]
  push Not
  exact exists_congr fun v ↦ ⟨fun ⟨hvV, hvW, hv0⟩ ↦ ⟨hvV, hv0, hvW⟩,
    fun ⟨hvV, hv0, hvW⟩ ↦ ⟨hvV, hvW, hv0⟩⟩

/-- Rank congruence preserves `subspaceAngle`. -/
@[simp, grind =] theorem subspaceAngle_rankCongr {r₁ r₂ k : ℕ} (h : r₁ = r₂)
    (V W : TauCeti.finiteGrassmannian ℝ r₁ k) :
    subspaceAngle (rankCongr h V) (rankCongr h W) = subspaceAngle V W := by
  rw [subspaceAngle_def, subspaceAngle_def, gapDist_rankCongr]

/-- Passing to orthogonal complements preserves `subspaceAngle`. -/
@[simp, grind =] theorem subspaceAngle_orthogonal {R k : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V.orthogonal W.orthogonal = subspaceAngle V W := by
  rw [subspaceAngle_def, subspaceAngle_def, gapDist_orthogonal]

/-- Linear isometries preserve `subspaceAngle`. -/
@[simp, grind =] theorem subspaceAngle_mapLinearIsometry {R k m : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle (mapLinearIsometry L V) (mapLinearIsometry L W) = subspaceAngle V W := by
  rw [subspaceAngle_def, subspaceAngle_def, gapDist_mapLinearIsometry]

/-- Rank-one canonical angle formula: `subspaceAngle (ofUnitVec u hu) (ofUnitVec v hv)` equals
`arccos |⟪u, v⟫|`. -/
theorem subspaceAngle_ofUnitVec_eq_arccos {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    subspaceAngle (ofUnitVec u hu) (ofUnitVec v hv) = Real.arccos |⟪u, v⟫_ℝ| := by
  have hgap : gapDist (ofUnitVec u hu) (ofUnitVec v hv) =
      chordalDist (ofUnitVec u hu) (ofUnitVec v hv) := by
    refine le_antisymm (gapDist_le_chordalDist _ _) ?_
    simpa using chordalDist_le_sqrt_rank_mul_gapDist (ofUnitVec u hu) (ofUnitVec v hv)
  rw [subspaceAngle_def, hgap, chordalDist_ofUnitVec_eq_sin_arccos hu hv, Real.norm_eq_abs]
  exact Real.arcsin_sin (by linarith [Real.arccos_nonneg |⟪u, v⟫_ℝ|, Real.pi_pos])
    (Real.arccos_le_pi_div_two.2 (abs_nonneg _))

private theorem range_toEuclideanLin_eq_toEuclidean {k R : ℕ}
    (Vm : Matrix (Fin k) (Fin R) ℝ) (hVm : Vmᴴ * Vm = 1) :
    LinearMap.range Vm.toEuclideanLin = (ofOrthonormalCols Vm hVm).toEuclidean := by
  rw [toEuclidean_ofOrthonormalCols]
  have hcol : ∀ j : Fin R,
      Vm.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 (Vm.col j) := by
    intro j
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  refine Submodule.ext fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    have hx : x = ∑ j : Fin R, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [show Vm.toEuclideanLin x =
        Vm.toEuclideanLin (∑ j : Fin R, x.ofLp j • EuclideanSpace.single j (1 : ℝ)) from
      congrArg Vm.toEuclideanLin hx, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hcol j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hy
    refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
      ⟨a + b, by rw [map_add, ha, hb]⟩) (fun c _ _ ⟨a, ha⟩ ↦
      ⟨c • a, by rw [map_smul, ha]⟩) hy
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.single j 1, hcol j⟩

/-- Orthonormal-column matrix formula for `subspaceAngle`: for `1 ≤ R` and orthonormal-column
matrices `Vm, Wm : Matrix (Fin k) (Fin R) ℝ`, the canonical angle between their column spaces
equals `arccos ((Vmᵀ * Wm).singularValue (R - 1))`. -/
theorem subspaceAngle_eq_arccos_minSingularValue {R k : ℕ} (hR : 1 ≤ R)
    {Vm Wm : Matrix (Fin k) (Fin R) ℝ} (hVm : Vmᵀ * Vm = 1) (hWm : Wmᵀ * Wm = 1) :
    subspaceAngle (ofOrthonormalCols Vm hVm) (ofOrthonormalCols Wm hWm) =
      Real.arccos ((Vmᵀ * Wm).singularValue (R - 1)) := by
  set V := ofOrthonormalCols Vm hVm
  set W := ofOrthonormalCols Wm hWm
  set M : Matrix (Fin R) (Fin R) ℝ := Wmᵀ * Vm
  have hVm_orth : Vm.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.2 hVm
  have hWm_orth : Wm.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.2 hWm
  have hσ_eq : M.singularValue (R - 1) = (Vmᵀ * Wm).singularValue (R - 1) := by
    rw [← Matrix.singularValue_transpose M]
    simp [M, Matrix.transpose_mul]
  set σ : ℝ := M.singularValue (R - 1)
  have hσ_nonneg : 0 ≤ σ := Matrix.singularValue_nonneg M (R - 1)
  have hσ_le_one : σ ≤ 1 := by
    calc σ ≤ M.singularValue 0 := M.singularValue_antitone (Nat.zero_le _)
      _ = Matrix.spectralNorm M := Matrix.singularValue_zero_eq_spectralNorm M
      _ ≤ Matrix.spectralNorm Wmᵀ * Matrix.spectralNorm Vm := Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm Wm * Matrix.spectralNorm Vm := by
          rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul hWm_orth.spectralNorm_le_one hVm_orth.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hσ_sq_le : σ ^ 2 ≤ 1 := by nlinarith
  let X : EuclideanSpace ℝ (Fin R) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap Vm.toEuclideanLin
  have hX_iso : Isometry X :=
    (AddMonoidHomClass.isometry_iff_norm X).2 fun x ↦ hVm_orth.norm_toEuclideanLin x
  have hX_range : X.range = V.toEuclidean := range_toEuclideanLin_eq_toEuclidean Vm hVm
  have hgap_op : gapDist V W = ‖W.toEuclideanᗮ.starProjection ∘L X‖ := by
    rw [gapDist_eq_directedProjectionGap, ← hX_range]
    exact (Submodule.norm_starProjection_orthogonal_comp W.toEuclidean hX_iso).symm
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin R),
      ‖W.toEuclideanᗮ.starProjection (X x)‖ ^ 2 = ‖x‖ ^ 2 - ‖M.toEuclideanLin x‖ ^ 2 := by
    intro x
    have hpy := W.toEuclidean.norm_sq_eq_add_norm_sq_starProjection (X x)
    have hXx : ‖X x‖ = ‖x‖ := hVm_orth.norm_toEuclideanLin x
    have hproj : W.toEuclidean.starProjection (X x) = Wm.toEuclideanLin (M.toEuclideanLin x) := by
      have h1 := ContinuousLinearMap.ext_iff.1
        (starProjectionMap_ofOrthonormalCols Wm hWm) (X x)
      rw [starProjectionMap_def, Matrix.toEuclideanCLM_apply] at h1
      rw [h1]
      ext i
      simp [X, M, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have hWm_norm : ‖W.toEuclidean.starProjection (X x)‖ = ‖M.toEuclideanLin x‖ := by
      rw [hproj, hWm_orth.norm_toEuclideanLin]
    rw [hXx, hWm_norm] at hpy
    linarith
  have hgap_eq : gapDist V W = √(1 - σ ^ 2) := by
    refine le_antisymm ?_ ?_
    · rw [hgap_op]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
      rw [ContinuousLinearMap.comp_apply, hnorm_sq x, mul_pow,
        Real.sq_sqrt (sub_nonneg.2 hσ_sq_le)]
      have hmin : σ * ‖x‖ ≤ ‖M.toEuclideanLin x‖ :=
        Matrix.singularValue_min_mul_norm_le_norm_apply hR M x
      have hmin_sq : σ ^ 2 * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 := by
        simpa [mul_pow] using
          pow_le_pow_left₀ (mul_nonneg hσ_nonneg (norm_nonneg x)) hmin 2
      linarith
    · have hfin : R - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin R)) := by
        rw [finrank_euclideanSpace_fin]
        omega
      let x₀ := M.toEuclideanLin.rightSingularBasis ⟨R - 1, hfin⟩
      have hx₀_norm : ‖x₀‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨R - 1, hfin⟩
      have hx₀_apply : ‖M.toEuclideanLin x₀‖ = σ :=
        M.toEuclideanLin.norm_apply_rightSingularBasis ⟨R - 1, hfin⟩
      have hsq0 : ‖W.toEuclideanᗮ.starProjection (X x₀)‖ ^ 2 = √(1 - σ ^ 2) ^ 2 := by
        rw [hnorm_sq x₀, hx₀_norm, hx₀_apply, one_pow, Real.sq_sqrt (sub_nonneg.2 hσ_sq_le)]
      have hnorm0 : √(1 - σ ^ 2) = ‖(W.toEuclideanᗮ.starProjection ∘L X) x₀‖ :=
        ((sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hsq0).symm
      rw [hgap_op, hnorm0]
      exact (ContinuousLinearMap.le_opNorm _ x₀).trans_eq (by rw [hx₀_norm, mul_one])
  rw [subspaceAngle_def, hgap_eq, ← hσ_eq, ← Real.sin_arccos σ]
  exact Real.arcsin_sin (by linarith [Real.arccos_nonneg σ, Real.pi_pos])
    (Real.arccos_le_pi_div_two.2 hσ_nonneg)

/-- When `R = k`, any two subspaces in `TauCeti.finiteGrassmannian ℝ R k` coincide and have
canonical angle `0`. -/
theorem subspaceAngle_eq_zero_of_rank_eq {R k : ℕ} (hRk : R = k)
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W = 0 := by
  subst hRk
  have hVW : V = W := Subtype.ext
    ((Submodule.eq_top_of_finrank_eq (by simpa using V.2)).trans
      (Submodule.eq_top_of_finrank_eq (by simpa using W.2)).symm)
  rw [hVW, subspaceAngle_self]

/-- When `R = k`, the canonical angle between any two subspaces in
`TauCeti.finiteGrassmannian ℝ R k` never equals `π / 2`. -/
theorem subspaceAngle_ne_pi_div_two_of_rank_eq {R k : ℕ} (hRk : R = k)
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    subspaceAngle V W ≠ Real.pi / 2 := by
  rw [subspaceAngle_eq_zero_of_rank_eq hRk V W]
  linarith [Real.pi_pos]

/-- Lower bound on `subspaceAngle V W` from a unit vector `w ∈ V.toEuclidean` whose inner products
with an orthonormal basis `u` of `W.toEuclidean` are bounded by `ε`. -/
theorem subspaceAngle_ge_arcsin_of_unit_mem {R k : ℕ} {V W : TauCeti.finiteGrassmannian ℝ R k}
    {w : EuclideanSpace ℝ (Fin k)} (hwV : w ∈ V.toEuclidean) (hw : ‖w‖ = 1)
    {u : Fin R → EuclideanSpace ℝ (Fin k)} (hu : Orthonormal ℝ u)
    (hW : Submodule.span ℝ (Set.range u) = W.toEuclidean) {ε : ℝ}
    (hinner : ∀ r, |⟪w, u r⟫_ℝ| ≤ ε) :
    Real.arcsin √(1 - (R : ℝ) * ε ^ 2) ≤ subspaceAngle V W := by
  rw [subspaceAngle_def]
  refine Real.arcsin_le_arcsin (Real.sqrt_le_iff.2 ⟨gapDist_nonneg V W, ?_⟩)
  have hdir : ‖W.toEuclideanᗮ.starProjection w‖ ≤ gapDist V W := by
    have hle := (Submodule.directedProjectionGap_le_iff V.toEuclidean W.toEuclidean
      (gapDist_nonneg V W)).1 (gapDist_eq_directedProjectionGap V W).ge w hwV
    simpa [hw] using hle
  have hproj_sq : ‖W.toEuclidean.starProjection w‖ ^ 2 ≤ (R : ℝ) * ε ^ 2 := by
    rw [hu.norm_starProjection_sq_eq_sum hW]
    calc ∑ r : Fin R, ‖⟪u r, w⟫_ℝ‖ ^ 2
        = ∑ r : Fin R, |⟪w, u r⟫_ℝ| ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [real_inner_comm, Real.norm_eq_abs]
      _ ≤ ∑ _r : Fin R, ε ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hinner r) 2
      _ = (R : ℝ) * ε ^ 2 := by simp
  have hpy := W.toEuclidean.norm_sq_eq_add_norm_sq_starProjection w
  rw [hw, one_pow] at hpy
  have hdir_sq : ‖W.toEuclideanᗮ.starProjection w‖ ^ 2 ≤ gapDist V W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdir 2
  linarith

/-- For `1 ≤ R` and any two planes `V, W : TauCeti.finiteGrassmannian ℝ R k`, there exists a unit
vector `v ∈ V.toEuclidean` attaining `‖W.toEuclideanᗮ.starProjection v‖ = gapDist V W`. -/
theorem exists_unit_mem_norm_starProjection_orthogonal_eq_gapDist {R k : ℕ} (hR : 1 ≤ R)
    (V W : TauCeti.finiteGrassmannian ℝ R k) :
    ∃ v ∈ V.toEuclidean, ‖v‖ = 1 ∧ ‖W.toEuclideanᗮ.starProjection v‖ = gapDist V W := by
  let T : V.toEuclidean →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (V.toEuclidean.sinThetaEmbedding W.toEuclidean :
      V.toEuclidean →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
  have hdim : 0 < Module.finrank ℝ V.toEuclidean := by
    rw [finrank_toEuclidean V]
    exact hR
  let x₀ := T.rightSingularBasis ⟨0, hdim⟩
  refine ⟨(x₀ : EuclideanSpace ℝ (Fin k)), x₀.2, ?_, ?_⟩
  · exact T.rightSingularBasis.norm_eq_one ⟨0, hdim⟩
  · have h1 : ‖W.toEuclideanᗮ.starProjection (x₀ : EuclideanSpace ℝ (Fin k))‖ = ‖T x₀‖ :=
      (V.toEuclidean.sinThetaEmbedding_apply W.toEuclidean x₀).symm ▸ rfl
    rw [h1, T.norm_apply_rightSingularBasis ⟨0, hdim⟩, Fin.val_mk]
    have h2 : T.singularValues 0 = V.toEuclidean.principalSines W.toEuclidean 0 :=
      congrArg (fun f : ℕ →₀ ℝ ↦ f 0)
        (V.toEuclidean.singularValues_sinThetaEmbedding W.toEuclidean)
    rw [h2, Submodule.principalSines_zero, ← gapDist_eq_directedProjectionGap V W]

/-- Approximate version of `exists_unit_mem_norm_starProjection_orthogonal_eq_gapDist` for `ε > 0`.
-/
theorem exists_unit_mem_gapDist_sub_lt_norm_starProjection_orthogonal {R k : ℕ} (hR : 1 ≤ R)
    (V W : TauCeti.finiteGrassmannian ℝ R k) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ V.toEuclidean, ‖v‖ = 1 ∧
      gapDist V W - ε < ‖W.toEuclideanᗮ.starProjection v‖ := by
  obtain ⟨v, hv, hv1, hnorm⟩ :=
    exists_unit_mem_norm_starProjection_orthogonal_eq_gapDist hR V W
  exact ⟨v, hv, hv1, by linarith⟩

end SubspaceAngle

/-! ### 2. Matrix Corruptions -/

section MatrixCorruptions

/-- `Z` is obtained from `X` by corrupting at most `l` rows. -/
def RowCorrupted {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ l ∧ ∀ i ∉ S, ∀ j, Z i j = X i j

/-- `Z` is obtained from `X` by corrupting at most `l` columns. -/
def ColCorrupted {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ l ∧ ∀ i, ∀ j ∉ T, Z i j = X i j

/-- `Z` is obtained from `X` by corrupting entries inside a `k × l` submatrix block. -/
def BlockCorrupted {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) : Prop :=
  ∃ (S : Finset (Fin n)) (T : Finset (Fin p)),
    S.card ≤ k ∧ T.card ≤ l ∧ ∀ i j, (i ∉ S ∨ j ∉ T) → Z i j = X i j

/-- Definitional characterization of `RowCorrupted`. -/
theorem rowCorrupted_def {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    RowCorrupted X Z l ↔ ∃ S : Finset (Fin n), S.card ≤ l ∧ ∀ i ∉ S, ∀ j, Z i j = X i j :=
  Iff.rfl

/-- Definitional characterization of `ColCorrupted`. -/
theorem colCorrupted_def {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    ColCorrupted X Z l ↔ ∃ T : Finset (Fin p), T.card ≤ l ∧ ∀ i, ∀ j ∉ T, Z i j = X i j :=
  Iff.rfl

/-- Definitional characterization of `BlockCorrupted`. -/
theorem blockCorrupted_def {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BlockCorrupted X Z k l ↔ ∃ (S : Finset (Fin n)) (T : Finset (Fin p)),
      S.card ≤ k ∧ T.card ≤ l ∧ ∀ i j, (i ∉ S ∨ j ∉ T) → Z i j = X i j :=
  Iff.rfl

/-- Every matrix is `l`-row-corrupted from itself. -/
@[simp] theorem rowCorrupted_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    RowCorrupted X X l :=
  ⟨∅, by simp, fun _ _ _ ↦ rfl⟩

/-- Every matrix is `l`-column-corrupted from itself. -/
@[simp] theorem colCorrupted_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    ColCorrupted X X l :=
  ⟨∅, by simp, fun _ _ _ ↦ rfl⟩

/-- Every matrix is `(k, l)`-block-corrupted from itself. -/
@[simp] theorem blockCorrupted_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BlockCorrupted X X k l :=
  ⟨∅, ∅, by simp, by simp, fun _ _ _ ↦ rfl⟩

/-- Monotonicity of `RowCorrupted` in the corruption bound `l`. -/
theorem rowCorrupted_mono {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : RowCorrupted X Z l₁) : RowCorrupted X Z l₂ := by
  obtain ⟨S, hS, hZ⟩ := h
  exact ⟨S, hS.trans hl, hZ⟩

/-- Monotonicity of `ColCorrupted` in the corruption bound `l`. -/
theorem colCorrupted_mono {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : ColCorrupted X Z l₁) : ColCorrupted X Z l₂ := by
  obtain ⟨T, hT, hZ⟩ := h
  exact ⟨T, hT.trans hl, hZ⟩

/-- Monotonicity of `BlockCorrupted` in both block dimensions. -/
theorem blockCorrupted_mono {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ} {k₁ k₂ l₁ l₂ : ℕ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (h : BlockCorrupted X Z k₁ l₁) :
    BlockCorrupted X Z k₂ l₂ := by
  obtain ⟨S, T, hS, hT, hZ⟩ := h
  exact ⟨S, T, hS.trans hk, hT.trans hl, hZ⟩

/-- Zero-row corruption forces `Z = X`. -/
@[simp] theorem rowCorrupted_zero_iff {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ} :
    RowCorrupted X Z 0 ↔ Z = X := by
  refine ⟨fun ⟨S, hS, hZ⟩ ↦ ?_, fun h ↦ h ▸ rowCorrupted_self X 0⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
  ext i j
  exact hZ i (by simp [hS0]) j

/-- Zero-column corruption forces `Z = X`. -/
@[simp] theorem colCorrupted_zero_iff {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ} :
    ColCorrupted X Z 0 ↔ Z = X := by
  refine ⟨fun ⟨T, hT, hZ⟩ ↦ ?_, fun h ↦ h ▸ colCorrupted_self X 0⟩
  have hT0 : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hT)
  ext i j
  exact hZ i j (by simp [hT0])

/-- `(0, l)`-block corruption forces `Z = X`. -/
@[simp] theorem blockCorrupted_zero_left_iff {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ}
    (l : ℕ) : BlockCorrupted X Z 0 l ↔ Z = X := by
  refine ⟨fun ⟨S, _, hS, _, hZ⟩ ↦ ?_, fun h ↦ h ▸ blockCorrupted_self X 0 l⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
  ext i j
  exact hZ i j (Or.inl (by simp [hS0]))

/-- `(k, 0)`-block corruption forces `Z = X`. -/
@[simp] theorem blockCorrupted_zero_right_iff {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ}
    (k : ℕ) : BlockCorrupted X Z k 0 ↔ Z = X := by
  refine ⟨fun ⟨_, T, _, hT, hZ⟩ ↦ ?_, fun h ↦ h ▸ blockCorrupted_self X k 0⟩
  have hT0 : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hT)
  ext i j
  exact hZ i j (Or.inr (by simp [hT0]))

/-- Column corruption of `X` to `Z` is equivalent to row corruption of `Xᵀ` to `Zᵀ`. -/
theorem colCorrupted_iff_rowCorrupted_transpose {n p : ℕ}
    (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    ColCorrupted X Z l ↔ RowCorrupted Xᵀ Zᵀ l := by
  refine ⟨fun ⟨T, hT, hZ⟩ ↦ ⟨T, hT, fun j hj i ↦ hZ i j hj⟩,
    fun ⟨S, hS, hZ⟩ ↦ ⟨S, hS, fun i j hj ↦ hZ j hj i⟩⟩

/-- Row corruption of `X` to `Z` is equivalent to column corruption of `Xᵀ` to `Zᵀ`. -/
theorem rowCorrupted_iff_colCorrupted_transpose {n p : ℕ}
    (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    RowCorrupted X Z l ↔ ColCorrupted Xᵀ Zᵀ l := by
  rw [colCorrupted_iff_rowCorrupted_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose]

/-- Block corruption commutes with matrix transposition up to swapping block dimensions. -/
theorem blockCorrupted_transpose_iff {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BlockCorrupted Xᵀ Zᵀ l k ↔ BlockCorrupted X Z k l := by
  refine ⟨fun ⟨T, S, hT, hS, hZ⟩ ↦ ⟨S, T, hS, hT, fun i j hij ↦ hZ j i hij.symm⟩,
    fun ⟨S, T, hS, hT, hZ⟩ ↦ ⟨T, S, hT, hS, fun j i hji ↦ hZ i j hji.symm⟩⟩

/-- Row corruption at level `l` coincides with `(l, p)`-block corruption. -/
theorem rowCorrupted_iff_blockCorrupted {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    RowCorrupted X Z l ↔ BlockCorrupted X Z l p := by
  refine ⟨fun ⟨S, hS, hZ⟩ ↦ ⟨S, Finset.univ, hS, by simp, fun i j hij ↦ ?_⟩,
    fun ⟨S, _, hS, _, hZ⟩ ↦ ⟨S, hS, fun i hi j ↦ hZ i j (Or.inl hi)⟩⟩
  rcases hij with hi | hj
  · exact hZ i hi j
  · exact False.elim (hj (Finset.mem_univ j))

/-- Column corruption at level `l` coincides with `(n, l)`-block corruption. -/
theorem colCorrupted_iff_blockCorrupted {n p : ℕ} (X Z : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    ColCorrupted X Z l ↔ BlockCorrupted X Z n l := by
  refine ⟨fun ⟨T, hT, hZ⟩ ↦ ⟨Finset.univ, T, by simp, hT, fun i j hij ↦ ?_⟩,
    fun ⟨_, T, _, hT, hZ⟩ ↦ ⟨T, hT, fun i j hj ↦ hZ i j (Or.inr hj)⟩⟩
  rcases hij with hi | hj
  · exact False.elim (hi (Finset.mem_univ i))
  · exact hZ i j hj

/-- For `k ≤ n` and `l ≤ p`, `(k, l)`-block corruption is equivalent to corruption inside a block
of exact size `k × l`. -/
theorem blockCorrupted_iff_exists_card_eq {n p : ℕ} {X Z : Matrix (Fin n) (Fin p) ℝ}
    {k l : ℕ} (hk : k ≤ n) (hl : l ≤ p) :
    BlockCorrupted X Z k l ↔ ∃ (S : Finset (Fin n)) (T : Finset (Fin p)),
      S.card = k ∧ T.card = l ∧ ∀ i j, (i ∉ S ∨ j ∉ T) → Z i j = X i j := by
  refine ⟨fun ⟨S, T, hS, hT, hZ⟩ ↦ ?_,
    fun ⟨S, T, hS, hT, hZ⟩ ↦ ⟨S, T, hS.le, hT.le, hZ⟩⟩
  obtain ⟨S', hSS', _, hS'card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hk)
  obtain ⟨T', hTT', _, hT'card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT (by simpa using hl)
  refine ⟨S', T', hS'card, hT'card, fun i j hij ↦ hZ i j ?_⟩
  rcases hij with hi | hj
  · exact Or.inl fun hiS ↦ hi (hSS' hiS)
  · exact Or.inr fun hjT ↦ hj (hTT' hjT)

end MatrixCorruptions

/-! ### 3. Breakdown Definitions and Block-Wise Breakdown Points -/

section BreakdownDefinitions

/-- A Grassmannian-valued matrix statistic `f` breaks down at row corruption level `l` at `X`
if the supremum of `subspaceAngle (f Z) (f X)` over all `l`-row-corrupted matrices `Z` equals
`π / 2`. -/
def BreaksDownAtRows {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) : Prop :=
  sSup {θ | ∃ Z, RowCorrupted X Z l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2

/-- A Grassmannian-valued matrix statistic `f` breaks down at column corruption level `l` at `X`
if the supremum of `subspaceAngle (f Z) (f X)` over all `l`-column-corrupted matrices `Z` equals
`π / 2`. -/
def BreaksDownAtCols {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) : Prop :=
  sSup {θ | ∃ Z, ColCorrupted X Z l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2

/-- A Grassmannian-valued matrix statistic `f` breaks down at block corruption size `(k, l)` at
`X` if the supremum of `subspaceAngle (f Z) (f X)` over all `(k, l)`-block-corrupted matrices `Z`
equals `π / 2`. -/
def BreaksDownAtBlock {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) : Prop :=
  sSup {θ | ∃ Z, BlockCorrupted X Z k l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2

/-- Definitional characterization of `BreaksDownAtRows`. -/
theorem breaksDownAtRows_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtRows f X l ↔
      sSup {θ | ∃ Z, RowCorrupted X Z l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2 :=
  Iff.rfl

/-- Definitional characterization of `BreaksDownAtCols`. -/
theorem breaksDownAtCols_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtCols f X l ↔
      sSup {θ | ∃ Z, ColCorrupted X Z l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2 :=
  Iff.rfl

/-- Definitional characterization of `BreaksDownAtBlock`. -/
theorem breaksDownAtBlock_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BreaksDownAtBlock f X k l ↔
      sSup {θ | ∃ Z, BlockCorrupted X Z k l ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2 :=
  Iff.rfl

private theorem sSup_subspaceAngle_eq_pi_div_two_iff {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) {P : Matrix (Fin n) (Fin p) ℝ → Prop} (hPX : P X) :
    sSup {θ | ∃ Z, P Z ∧ subspaceAngle (f Z) (f X) = θ} = Real.pi / 2 ↔
      ∀ ε > 0, ∃ Z, P Z ∧ Real.pi / 2 - ε < subspaceAngle (f Z) (f X) := by
  let S : Set ℝ := {θ | ∃ Z, P Z ∧ subspaceAngle (f Z) (f X) = θ}
  have hne : S.Nonempty := ⟨0, X, hPX, subspaceAngle_self (f X)⟩
  have hbdd : BddAbove S :=
    ⟨Real.pi / 2, by rintro θ ⟨Z, _, rfl⟩; exact subspaceAngle_le_pi_div_two _ _⟩
  rw [le_antisymm_iff, and_iff_right (csSup_le hne fun θ ⟨Z, _, hθ⟩ ↦
    hθ ▸ subspaceAngle_le_pi_div_two _ _)]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hno
    have hle : sSup S ≤ Real.pi / 2 - ε := csSup_le hne fun θ ⟨Z, hPZ, hθ⟩ ↦ hθ ▸ hno Z hPZ
    linarith
  · by_contra! hlt
    obtain ⟨Z, hPZ, hZ⟩ := h (Real.pi / 2 - sSup S) (sub_pos.2 hlt)
    have hle : subspaceAngle (f Z) (f X) ≤ sSup S := le_csSup hbdd ⟨Z, hPZ, rfl⟩
    linarith

private theorem forall_subspaceAngle_gt_iff_forall_gapDist_gt {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (P : Matrix (Fin n) (Fin p) ℝ → Prop) :
    (∀ ε > 0, ∃ Z, P Z ∧ Real.pi / 2 - ε < subspaceAngle (f Z) (f X)) ↔
      (∀ ε > 0, ∃ Z, P Z ∧ 1 - ε < gapDist (f Z) (f X)) := by
  refine ⟨fun h δ hδ ↦ ?_, fun h ε hε ↦ ?_⟩
  · let c : ℝ := max 0 (1 - δ / 2)
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c < 1 := max_lt zero_lt_one (by linarith)
    have harcsin : Real.arcsin c < Real.pi / 2 := by
      rw [← Real.arcsin_one]
      exact Real.arcsin_lt_arcsin (by linarith) hc1 le_rfl
    obtain ⟨Z, hPZ, hlt⟩ := h (Real.pi / 2 - Real.arcsin c) (sub_pos.2 harcsin)
    refine ⟨Z, hPZ, ?_⟩
    have hlt' : Real.arcsin c < Real.arcsin (gapDist (f Z) (f X)) := by
      rw [← subspaceAngle_def]
      linarith
    have hc_lt : c < gapDist (f Z) (f X) := by
      by_contra! hle
      exact hlt'.not_ge (Real.arcsin_le_arcsin hle)
    have h1δ : 1 - δ < c := lt_of_lt_of_le (by linarith) (le_max_right (0 : ℝ) (1 - δ / 2))
    exact h1δ.trans hc_lt
  · let η : ℝ := min ε (Real.pi / 2)
    have hη_pos : 0 < η := lt_min hε (by linarith [Real.pi_pos])
    have hη_le : η ≤ Real.pi / 2 := min_le_right _ _
    let θ₀ : ℝ := Real.pi / 2 - η
    have hθ₀_ge : -(Real.pi / 2) ≤ θ₀ := by dsimp [θ₀]; linarith [Real.pi_pos]
    have hθ₀_lt : θ₀ < Real.pi / 2 := by dsimp [θ₀]; linarith
    have hsin_lt_one : Real.sin θ₀ < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ₀_ge le_rfl hθ₀_lt
    obtain ⟨Z, hPZ, hlt⟩ := h (1 - Real.sin θ₀) (sub_pos.2 hsin_lt_one)
    refine ⟨Z, hPZ, ?_⟩
    have hsin_lt : Real.sin θ₀ < Real.sin (subspaceAngle (f Z) (f X)) := by
      rw [sin_subspaceAngle]
      linarith
    have hθ₀_lt_ang : θ₀ < subspaceAngle (f Z) (f X) :=
      (Real.strictMonoOn_sin.lt_iff_lt ⟨hθ₀_ge, hθ₀_lt.le⟩
        ⟨by linarith [subspaceAngle_nonneg (f Z) (f X), Real.pi_pos],
          subspaceAngle_le_pi_div_two _ _⟩).1 hsin_lt
    have hle_ε : Real.pi / 2 - ε ≤ θ₀ := by
      dsimp [θ₀, η]
      linarith [min_le_left ε (Real.pi / 2)]
    exact lt_of_le_of_lt hle_ε hθ₀_lt_ang

/-- `BreaksDownAtRows f X l` holds iff `subspaceAngle (f Z) (f X)` comes arbitrarily close to
`π / 2` over `l`-row-corrupted matrices `Z`. -/
theorem breaksDownAtRows_iff_forall {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtRows f X l ↔
      ∀ ε > 0, ∃ Z, RowCorrupted X Z l ∧ Real.pi / 2 - ε < subspaceAngle (f Z) (f X) :=
  sSup_subspaceAngle_eq_pi_div_two_iff f X (rowCorrupted_self X l)

/-- `BreaksDownAtRows f X l` holds iff `gapDist (f Z) (f X)` comes arbitrarily close to `1` over
`l`-row-corrupted matrices `Z`. -/
theorem breaksDownAtRows_iff_forall_gapDist {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtRows f X l ↔
      ∀ ε > 0, ∃ Z, RowCorrupted X Z l ∧ 1 - ε < gapDist (f Z) (f X) :=
  (breaksDownAtRows_iff_forall f X l).trans
    (forall_subspaceAngle_gt_iff_forall_gapDist_gt f X (RowCorrupted X · l))

/-- `BreaksDownAtCols f X l` holds iff `subspaceAngle (f Z) (f X)` comes arbitrarily close to
`π / 2` over `l`-column-corrupted matrices `Z`. -/
theorem breaksDownAtCols_iff_forall {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtCols f X l ↔
      ∀ ε > 0, ∃ Z, ColCorrupted X Z l ∧ Real.pi / 2 - ε < subspaceAngle (f Z) (f X) :=
  sSup_subspaceAngle_eq_pi_div_two_iff f X (colCorrupted_self X l)

/-- `BreaksDownAtCols f X l` holds iff `gapDist (f Z) (f X)` comes arbitrarily close to `1` over
`l`-column-corrupted matrices `Z`. -/
theorem breaksDownAtCols_iff_forall_gapDist {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtCols f X l ↔
      ∀ ε > 0, ∃ Z, ColCorrupted X Z l ∧ 1 - ε < gapDist (f Z) (f X) :=
  (breaksDownAtCols_iff_forall f X l).trans
    (forall_subspaceAngle_gt_iff_forall_gapDist_gt f X (ColCorrupted X · l))

/-- `BreaksDownAtBlock f X k l` holds iff `subspaceAngle (f Z) (f X)` comes arbitrarily close to
`π / 2` over `(k, l)`-block-corrupted matrices `Z`. -/
theorem breaksDownAtBlock_iff_forall {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BreaksDownAtBlock f X k l ↔
      ∀ ε > 0, ∃ Z, BlockCorrupted X Z k l ∧ Real.pi / 2 - ε < subspaceAngle (f Z) (f X) :=
  sSup_subspaceAngle_eq_pi_div_two_iff f X (blockCorrupted_self X k l)

/-- `BreaksDownAtBlock f X k l` holds iff `gapDist (f Z) (f X)` comes arbitrarily close to `1`
over `(k, l)`-block-corrupted matrices `Z`. -/
theorem breaksDownAtBlock_iff_forall_gapDist {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BreaksDownAtBlock f X k l ↔
      ∀ ε > 0, ∃ Z, BlockCorrupted X Z k l ∧ 1 - ε < gapDist (f Z) (f X) :=
  (breaksDownAtBlock_iff_forall f X k l).trans
    (forall_subspaceAngle_gt_iff_forall_gapDist_gt f X (BlockCorrupted X · k l))

/-- No statistic breaks down under `(0, l)`-block corruption. -/
@[simp] theorem not_breaksDownAtBlock_zero_left {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    ¬ BreaksDownAtBlock f X 0 l := by
  rw [breaksDownAtBlock_iff_forall_gapDist]
  push Not
  refine ⟨1, zero_lt_one, fun Z hZ ↦ ?_⟩
  rw [blockCorrupted_zero_left_iff] at hZ
  subst hZ
  simp

/-- No statistic breaks down under `(k, 0)`-block corruption. -/
@[simp] theorem not_breaksDownAtBlock_zero_right {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    ¬ BreaksDownAtBlock f X k 0 := by
  rw [breaksDownAtBlock_iff_forall_gapDist]
  push Not
  refine ⟨1, zero_lt_one, fun Z hZ ↦ ?_⟩
  rw [blockCorrupted_zero_right_iff] at hZ
  subst hZ
  simp

/-- No statistic breaks down under `0`-row corruption. -/
@[simp] theorem not_breaksDownAtRows_zero {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ¬ BreaksDownAtRows f X 0 := by
  rw [breaksDownAtRows_iff_forall_gapDist]
  push Not
  refine ⟨1, zero_lt_one, fun Z hZ ↦ ?_⟩
  rw [rowCorrupted_zero_iff] at hZ
  subst hZ
  simp

/-- No statistic breaks down under `0`-column corruption. -/
@[simp] theorem not_breaksDownAtCols_zero {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ¬ BreaksDownAtCols f X 0 := by
  rw [breaksDownAtCols_iff_forall_gapDist]
  push Not
  refine ⟨1, zero_lt_one, fun Z hZ ↦ ?_⟩
  rw [colCorrupted_zero_iff] at hZ
  subst hZ
  simp

/-- Monotonicity of `BreaksDownAtBlock` in both block dimensions. -/
theorem breaksDownAtBlock_mono {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ} {k₁ k₂ l₁ l₂ : ℕ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (h : BreaksDownAtBlock f X k₁ l₁) :
    BreaksDownAtBlock f X k₂ l₂ := by
  rw [breaksDownAtBlock_iff_forall] at h ⊢
  intro ε hε
  obtain ⟨Z, hZ, hlt⟩ := h ε hε
  exact ⟨Z, blockCorrupted_mono hk hl hZ, hlt⟩

/-- Monotonicity of `BreaksDownAtRows` in the row corruption bound. -/
theorem breaksDownAtRows_mono {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : BreaksDownAtRows f X l₁) :
    BreaksDownAtRows f X l₂ := by
  rw [breaksDownAtRows_iff_forall] at h ⊢
  intro ε hε
  obtain ⟨Z, hZ, hlt⟩ := h ε hε
  exact ⟨Z, rowCorrupted_mono hl hZ, hlt⟩

/-- Monotonicity of `BreaksDownAtCols` in the column corruption bound. -/
theorem breaksDownAtCols_mono {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : BreaksDownAtCols f X l₁) :
    BreaksDownAtCols f X l₂ := by
  rw [breaksDownAtCols_iff_forall] at h ⊢
  intro ε hε
  obtain ⟨Z, hZ, hlt⟩ := h ε hε
  exact ⟨Z, colCorrupted_mono hl hZ, hlt⟩

/-- Breakdown at `l` rows coincides with breakdown at `(l, p)`-block size. -/
theorem breaksDownAtRows_iff_block {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtRows f X l ↔ BreaksDownAtBlock f X l p := by
  simp only [BreaksDownAtRows, BreaksDownAtBlock, rowCorrupted_iff_blockCorrupted]

/-- Breakdown at `l` columns coincides with breakdown at `(n, l)`-block size. -/
theorem breaksDownAtCols_iff_block {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtCols f X l ↔ BreaksDownAtBlock f X n l := by
  simp only [BreaksDownAtCols, BreaksDownAtBlock, colCorrupted_iff_blockCorrupted]

/-- Finite-sample row-wise breakdown point of `f` at `X`, in `ℕ∞` (`⊤` when `f` never breaks
down for `1 ≤ l ≤ n`). -/
def bpRow {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ l ≤ n ∧ BreaksDownAtRows f X l})

/-- Finite-sample column-wise breakdown point of `f` at `X`, in `ℕ∞` (`⊤` when `f` never breaks
down for `1 ≤ l ≤ p`). -/
def bpCol {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ l ≤ p ∧ BreaksDownAtCols f X l})

/-- Definitional expansion of `bpRow`. -/
theorem bpRow_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    bpRow f X =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ l ≤ n ∧ BreaksDownAtRows f X l}) :=
  (rfl)

/-- Definitional expansion of `bpCol`. -/
theorem bpCol_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    bpCol f X =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {l : ℕ | 1 ≤ l ∧ l ≤ p ∧ BreaksDownAtCols f X l}) :=
  (rfl)

/-- Componentwise partial order `(a.1 ≤ b.1 ∧ a.2 ≤ b.2)` on block sizes in `ℕ × ℕ`. -/
def blockLe (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- Strict componentwise partial order `(blockLe a b ∧ a ≠ b)` on block sizes in `ℕ × ℕ`. -/
def blockLt (a b : ℕ × ℕ) : Prop :=
  blockLe a b ∧ a ≠ b

/-- Definitional expansion of `blockLe`. -/
theorem blockLe_def (a b : ℕ × ℕ) : blockLe a b ↔ a.1 ≤ b.1 ∧ a.2 ≤ b.2 := Iff.rfl

/-- Definitional expansion of `blockLt`. -/
theorem blockLt_def (a b : ℕ × ℕ) : blockLt a b ↔ blockLe a b ∧ a ≠ b := Iff.rfl

/-- Reflexivity of `blockLe`. -/
@[simp] theorem blockLe_refl (a : ℕ × ℕ) : blockLe a a :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `blockLe`. -/
theorem blockLe_trans {a b c : ℕ × ℕ} (hab : blockLe a b) (hbc : blockLe b c) :
    blockLe a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Antisymmetry of `blockLe`. -/
theorem blockLe_antisymm {a b : ℕ × ℕ} (hab : blockLe a b) (hba : blockLe b a) :
    a = b :=
  Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2)

/-- Characterization of `blockLt` via componentwise inequalities and one strict inequality. -/
theorem blockLt_iff_le_and_lt (a b : ℕ × ℕ) :
    blockLt a b ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧ (a.1 < b.1 ∨ a.2 < b.2) := by
  rw [blockLt_def, blockLe_def]
  refine and_congr_right fun ⟨h1, h2⟩ ↦ ?_
  rw [ne_eq, Prod.ext_iff, not_and_or, lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp [h1, h2]

/-- A pair `q = (i, j) : ℕ × ℕ` is a block-wise breakdown point of `f` at `X` if
`1 ≤ i ≤ n`, `1 ≤ j ≤ p`, `f` breaks down at every block size `(k, l) ⪰ q`, and `f` does not
break down at any strictly smaller block size `(k', l') ≺ q`. -/
def IsBlockBreakdownPoint {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (q : ℕ × ℕ) : Prop :=
  (1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ p) ∧
    (∀ k l, q.1 ≤ k → q.2 ≤ l → BreaksDownAtBlock f X k l) ∧
    (∀ k' l', blockLt (k', l') q → ¬ BreaksDownAtBlock f X k' l')

/-- Definitional expansion of `IsBlockBreakdownPoint`. -/
theorem isBlockBreakdownPoint_def {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (q : ℕ × ℕ) :
    IsBlockBreakdownPoint f X q ↔
      (1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ p) ∧
        (∀ k l, q.1 ≤ k → q.2 ≤ l → BreaksDownAtBlock f X k l) ∧
        (∀ k' l', blockLt (k', l') q → ¬ BreaksDownAtBlock f X k' l') :=
  Iff.rfl

/-- The set of all block-wise breakdown points of `f` at `X`. -/
def blockBreakdownPoints {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Set (ℕ × ℕ) :=
  {q | IsBlockBreakdownPoint f X q}

/-- Membership characterization for `blockBreakdownPoints`. -/
@[simp, grind =] theorem mem_blockBreakdownPoints_iff {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (q : ℕ × ℕ) :
    q ∈ blockBreakdownPoints f X ↔ IsBlockBreakdownPoint f X q :=
  Iff.rfl

/-- Every block size `(k, l)` in `{1, ..., n} × {1, ..., p}` at which `f` breaks down lies above
at least one block-wise breakdown point `q ∈ blockBreakdownPoints f X`. -/
theorem exists_isBlockBreakdownPoint_le_of_breaksDownAtBlock {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ} {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hl1 : 1 ≤ l) (hlp : l ≤ p)
    (hbd : BreaksDownAtBlock f X k l) :
    ∃ q ∈ blockBreakdownPoints f X, blockLe q (k, l) := by
  suffices h : ∀ s k l, k + l = s → 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ p →
      BreaksDownAtBlock f X k l → ∃ q ∈ blockBreakdownPoints f X, blockLe q (k, l) from
    h (k + l) k l rfl hk1 hkn hl1 hlp hbd
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hsum hk1 hkn hl1 hlp hbd
    by_cases hmin : ∀ k' l', blockLt (k', l') (k, l) → ¬ BreaksDownAtBlock f X k' l'
    · exact ⟨(k, l), ⟨⟨hk1, hkn, hl1, hlp⟩,
        fun k₂ l₂ hk₂ hl₂ ↦ breaksDownAtBlock_mono hk₂ hl₂ hbd, hmin⟩, blockLe_refl _⟩
    · push Not at hmin
      obtain ⟨k', l', hlt, hbd'⟩ := hmin
      have hk'pos : 1 ≤ k' := Nat.pos_of_ne_zero fun hk'0 ↦ by
        rw [hk'0] at hbd'
        exact not_breaksDownAtBlock_zero_left f X l' hbd'
      have hl'pos : 1 ≤ l' := Nat.pos_of_ne_zero fun hl'0 ↦ by
        rw [hl'0] at hbd'
        exact not_breaksDownAtBlock_zero_right f X k' hbd'
      have hlt_parts := (blockLt_iff_le_and_lt (k', l') (k, l)).1 hlt
      have hsum_lt : k' + l' < s := by omega
      obtain ⟨q, hq_mem, hq_le⟩ := ih (k' + l') hsum_lt k' l' rfl
        hk'pos (hlt_parts.1.1.trans hkn) hl'pos (hlt_parts.1.2.trans hlp) hbd'
      exact ⟨q, hq_mem, blockLe_trans hq_le hlt.1⟩

end BreakdownDefinitions

/-! ### 4. Relations Between Row, Column, and Block Breakdown Points -/

section BreakdownRelations

private theorem sInf_natCast_image_eq_coe_iff {S : Set ℕ} {k : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) = (k : ℕ∞) ↔ k ∈ S ∧ ∀ j ∈ S, k ≤ j := by
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ Nat.cast_le.1 (h ▸ sInf_le (Set.mem_image_of_mem _ hj))⟩,
    fun ⟨hk, hmin⟩ ↦ le_antisymm (sInf_le (Set.mem_image_of_mem _ hk))
      (le_sInf fun x ⟨j, hj, hx⟩ ↦ hx ▸ Nat.cast_le.2 (hmin j hj))⟩
  by_contra hk
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' S) := by
    refine le_sInf fun x ⟨j, hj, hx⟩ ↦ ?_
    rw [← hx, Nat.cast_le]
    have hkj : k ≤ j := Nat.cast_le.1 (h ▸ sInf_le (Set.mem_image_of_mem _ hj))
    have hne : j ≠ k := fun hjk ↦ hk (hjk ▸ hj)
    omega
  rw [h, Nat.cast_le] at hle
  omega

/-- Minimal-witness characterization of `bpRow f X = (k : ℕ∞)`. -/
theorem bpRow_eq_coe_iff_minimal {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    bpRow f X = (k : ℕ∞) ↔
      (1 ≤ k ∧ k ≤ n ∧ BreaksDownAtRows f X k) ∧
        (∀ j, 1 ≤ j → j ≤ n → BreaksDownAtRows f X j → k ≤ j) := by
  rw [bpRow_def, sInf_natCast_image_eq_coe_iff]
  simp [and_imp]

/-- Minimal-witness characterization of `bpCol f X = (l : ℕ∞)`. -/
theorem bpCol_eq_coe_iff_minimal {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    bpCol f X = (l : ℕ∞) ↔
      (1 ≤ l ∧ l ≤ p ∧ BreaksDownAtCols f X l) ∧
        (∀ j, 1 ≤ j → j ≤ p → BreaksDownAtCols f X j → l ≤ j) := by
  rw [bpCol_def, sInf_natCast_image_eq_coe_iff]
  simp [and_imp]

/-- Transposition relates row breakdown of `g` at `Xᵀ` to column breakdown of `f` at `X`
whenever `g Yᵀ = f Y` for all `Y`. -/
theorem breaksDownAtRows_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtRows g Xᵀ l ↔ BreaksDownAtCols f X l := by
  have hset : {θ | ∃ Z, RowCorrupted Xᵀ Z l ∧ subspaceAngle (g Z) (g Xᵀ) = θ} =
      {θ | ∃ W, ColCorrupted X W l ∧ subspaceAngle (f W) (f X) = θ} := by
    ext θ
    refine ⟨fun ⟨Z, hZ, hθ⟩ ↦ ⟨Zᵀ, ?_, ?_⟩, fun ⟨W, hW, hθ⟩ ↦ ⟨Wᵀ, ?_, ?_⟩⟩
    · rwa [colCorrupted_iff_rowCorrupted_transpose, Matrix.transpose_transpose]
    · rw [← hfg Zᵀ, Matrix.transpose_transpose, ← hfg X, hθ]
    · exact (colCorrupted_iff_rowCorrupted_transpose X W l).1 hW
    · rw [hfg W, hfg X, hθ]
  rw [BreaksDownAtRows, BreaksDownAtCols, hset]

/-- Transposition relates column breakdown of `g` at `Xᵀ` to row breakdown of `f` at `X`
whenever `g Yᵀ = f Y` for all `Y`. -/
theorem breaksDownAtCols_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    BreaksDownAtCols g Xᵀ l ↔ BreaksDownAtRows f X l := by
  have hgf : ∀ Z, f Zᵀ = g Z := fun Z ↦ by rw [← hfg Zᵀ, Matrix.transpose_transpose]
  simpa using (breaksDownAtRows_transpose hgf Xᵀ l).symm

/-- Transposition relates `(l, k)`-block breakdown of `g` at `Xᵀ` to `(k, l)`-block breakdown of
`f` at `X` whenever `g Yᵀ = f Y` for all `Y`. -/
theorem breaksDownAtBlock_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    BreaksDownAtBlock g Xᵀ l k ↔ BreaksDownAtBlock f X k l := by
  have hset : {θ | ∃ Z, BlockCorrupted Xᵀ Z l k ∧ subspaceAngle (g Z) (g Xᵀ) = θ} =
      {θ | ∃ W, BlockCorrupted X W k l ∧ subspaceAngle (f W) (f X) = θ} := by
    ext θ
    refine ⟨fun ⟨Z, hZ, hθ⟩ ↦ ⟨Zᵀ, ?_, ?_⟩, fun ⟨W, hW, hθ⟩ ↦ ⟨Wᵀ, ?_, ?_⟩⟩
    · rwa [← blockCorrupted_transpose_iff X Zᵀ k l, Matrix.transpose_transpose]
    · rw [← hfg Zᵀ, Matrix.transpose_transpose, ← hfg X, hθ]
    · exact (blockCorrupted_transpose_iff X W k l).2 hW
    · rw [hfg W, hfg X, hθ]
  rw [BreaksDownAtBlock, BreaksDownAtBlock, hset]

/-- Transposition relates `bpRow g Xᵀ` to `bpCol f X` whenever `g Yᵀ = f Y` for all `Y`. -/
theorem bpRow_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) :
    bpRow g Xᵀ = bpCol f X := by
  simp only [bpRow, bpCol, breaksDownAtRows_transpose hfg X]

/-- Transposition relates `bpCol g Xᵀ` to `bpRow f X` whenever `g Yᵀ = f Y` for all `Y`. -/
theorem bpCol_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) :
    bpCol g Xᵀ = bpRow f X := by
  simp only [bpRow, bpCol, breaksDownAtCols_transpose hfg X]

/-- Transposition relates `(l, k) ∈ blockBreakdownPoints g Xᵀ` to
`(k, l) ∈ blockBreakdownPoints f X` whenever `g Yᵀ = f Y` for all `Y`. -/
theorem mem_blockBreakdownPoints_transpose {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    (hfg : ∀ Y, g Yᵀ = f Y) (X : Matrix (Fin n) (Fin p) ℝ) (k l : ℕ) :
    (l, k) ∈ blockBreakdownPoints g Xᵀ ↔ (k, l) ∈ blockBreakdownPoints f X := by
  simp only [mem_blockBreakdownPoints_iff, IsBlockBreakdownPoint]
  refine and_congr (by tauto) (and_congr ?_ ?_)
  · refine ⟨fun h a b ha hb ↦ (breaksDownAtBlock_transpose hfg X a b).1 (h b a hb ha),
      fun h b a hb ha ↦ (breaksDownAtBlock_transpose hfg X a b).2 (h a b ha hb)⟩
  · have hlt_swap : ∀ a b : ℕ, blockLt (b, a) (l, k) ↔ blockLt (a, b) (k, l) := fun a b ↦ by
      simp [blockLt, blockLe, Prod.ext_iff, and_comm, eq_comm]
    refine ⟨fun h a b hab ↦ ?_, fun h b a hba ↦ ?_⟩
    · rw [← breaksDownAtBlock_transpose hfg X a b]
      exact h b a ((hlt_swap a b).2 hab)
    · rw [breaksDownAtBlock_transpose hfg X a b]
      exact h a b ((hlt_swap a b).1 hba)

/-- Exact characterization of `bpRow f X = (k : ℕ∞)`: there is some `1 ≤ l ≤ p` such that
`(k, l) ∈ blockBreakdownPoints f X`, and no `(i, j) ⪯ (k - 1, p)` lies in
`blockBreakdownPoints f X`. -/
theorem bpRow_eq_coe_iff {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    bpRow f X = (k : ℕ∞) ↔
      (∃ l, 1 ≤ l ∧ l ≤ p ∧ (k, l) ∈ blockBreakdownPoints f X) ∧
        (∀ i j, blockLe (i, j) (k - 1, p) → (i, j) ∉ blockBreakdownPoints f X) := by
  rw [bpRow_eq_coe_iff_minimal]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hk1, hkn, hbd_row⟩, hmin⟩
    have hbd_blk : BreaksDownAtBlock f X k p := (breaksDownAtRows_iff_block f X k).1 hbd_row
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun hp0 ↦ by
      subst hp0
      exact not_breaksDownAtBlock_zero_right f X k hbd_blk
    obtain ⟨⟨k₀, l₀⟩, hmem, hle⟩ :=
      exists_isBlockBreakdownPoint_le_of_breaksDownAtBlock hk1 hkn hp1 le_rfl hbd_blk
    rcases hmem with ⟨⟨hk₀1, hk₀n, hl₀1, hl₀p⟩, hup, hlow⟩
    have hk₀_row : BreaksDownAtRows f X k₀ :=
      (breaksDownAtRows_iff_block f X k₀).2
        (breaksDownAtBlock_mono le_rfl hl₀p (hup k₀ l₀ le_rfl le_rfl))
    have hk₀_eq : k₀ = k := le_antisymm hle.1 (hmin k₀ hk₀1 hk₀n hk₀_row)
    rw [hk₀_eq] at hk₀1 hk₀n hup hlow
    refine ⟨⟨l₀, hl₀1, hl₀p, ⟨⟨hk₀1, hk₀n, hl₀1, hl₀p⟩, hup, hlow⟩⟩, fun i j hij hmem' ↦ ?_⟩
    rcases hmem' with ⟨⟨hi1, hin, _, hjp⟩, hup', _⟩
    have hi_row : BreaksDownAtRows f X i :=
      (breaksDownAtRows_iff_block f X i).2
        (breaksDownAtBlock_mono le_rfl hjp (hup' i j le_rfl le_rfl))
    have hki : k ≤ i := hmin i hi1 hin hi_row
    have hik : i ≤ k - 1 := hij.1
    omega
  · rintro ⟨⟨l, hl1, hlp, ⟨⟨hk1, hkn, _, _⟩, hup, _⟩⟩, hno⟩
    have hbd_row : BreaksDownAtRows f X k :=
      (breaksDownAtRows_iff_block f X k).2
        (breaksDownAtBlock_mono le_rfl hlp (hup k l le_rfl le_rfl))
    refine ⟨⟨hk1, hkn, hbd_row⟩, fun j hj1 hjn hj_row ↦ ?_⟩
    by_contra hlt
    have hj_le : j ≤ k - 1 := by omega
    have hj_blk : BreaksDownAtBlock f X j p := (breaksDownAtRows_iff_block f X j).1 hj_row
    obtain ⟨⟨i₀, j₀⟩, hmem₀, hle₀⟩ := exists_isBlockBreakdownPoint_le_of_breaksDownAtBlock
      hj1 hjn (hl1.trans hlp) le_rfl hj_blk
    exact hno i₀ j₀ ⟨hle₀.1.trans hj_le, hle₀.2⟩ hmem₀

/-- Exact characterization of `bpCol f X = (l : ℕ∞)`: there is some `1 ≤ k ≤ n` such that
`(k, l) ∈ blockBreakdownPoints f X`, and no `(i, j) ⪯ (n, l - 1)` lies in
`blockBreakdownPoints f X`. -/
theorem bpCol_eq_coe_iff {n p R m : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m)
    (X : Matrix (Fin n) (Fin p) ℝ) (l : ℕ) :
    bpCol f X = (l : ℕ∞) ↔
      (∃ k, 1 ≤ k ∧ k ≤ n ∧ (k, l) ∈ blockBreakdownPoints f X) ∧
        (∀ i j, blockLe (i, j) (n, l - 1) → (i, j) ∉ blockBreakdownPoints f X) := by
  let g : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R m := fun Y ↦ f Yᵀ
  have hfg : ∀ Y, g Yᵀ = f Y := fun Y ↦ by simp [g]
  rw [← bpRow_transpose hfg X, bpRow_eq_coe_iff g Xᵀ l]
  refine and_congr ?_ ?_
  · exact exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      mem_blockBreakdownPoints_transpose hfg X k l
  · refine ⟨fun h i j hij hmem ↦ h j i ⟨hij.2, hij.1⟩
        ((mem_blockBreakdownPoints_transpose hfg X i j).2 hmem),
      fun h j i hji hmem ↦ h i j ⟨hji.2, hji.1⟩
        ((mem_blockBreakdownPoints_transpose hfg X i j).1 hmem)⟩

/-- If `(1, l) ∈ blockBreakdownPoints f X` for some `1 ≤ l ≤ p`, then `bpRow f X = 1`. -/
theorem bpRow_eq_one_of_mem_blockBreakdownPoints {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ}
    (h : ∃ l, 1 ≤ l ∧ l ≤ p ∧ (1, l) ∈ blockBreakdownPoints f X) :
    bpRow f X = 1 := by
  change bpRow f X = ((1 : ℕ) : ℕ∞)
  rw [bpRow_eq_coe_iff]
  refine ⟨h, fun i j hij hmem ↦ ?_⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij.1
  rcases hmem with ⟨⟨hi1, _⟩, _⟩
  omega

/-- If `(k, 1) ∈ blockBreakdownPoints f X` for some `1 ≤ k ≤ n`, then `bpCol f X = 1`. -/
theorem bpCol_eq_one_of_mem_blockBreakdownPoints {n p R m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R m}
    {X : Matrix (Fin n) (Fin p) ℝ}
    (h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ (k, 1) ∈ blockBreakdownPoints f X) :
    bpCol f X = 1 := by
  change bpCol f X = ((1 : ℕ) : ℕ∞)
  rw [bpCol_eq_coe_iff]
  refine ⟨h, fun i j hij hmem ↦ ?_⟩
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero hij.2
  rcases hmem with ⟨⟨_, _, hj1, _⟩, _⟩
  omega

end BreakdownRelations

/-! ### 5. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Benchmark `2 × 2` matrix statistic jumping from the first coordinate axis at `0` to the
second coordinate axis elsewhere. -/
def witnessJumpStat (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    TauCeti.finiteGrassmannian ℝ 1 2 :=
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  if Z = 0 then
    ofUnitVec e0 (by rw [EuclideanSpace.norm_eq]; simp [e0])
  else
    ofUnitVec e1 (by rw [EuclideanSpace.norm_eq]; simp [e1])

/-- Non-vacuity benchmark witness on `2 × 2` matrices: the jump statistic `witnessJumpStat`
has `(1, 1)` as a block-wise breakdown point at `0`, and `bpRow = 1`, `bpCol = 1`. -/
theorem witnessJumpStat_breakdown_at_zero :
    (1, 1) ∈ blockBreakdownPoints witnessJumpStat 0 ∧
      bpRow witnessJumpStat 0 = 1 ∧ bpCol witnessJumpStat 0 = 1 := by
  have hmem : (1, 1) ∈ blockBreakdownPoints witnessJumpStat 0 := by
    rw [mem_blockBreakdownPoints_iff, isBlockBreakdownPoint_def]
    refine ⟨⟨le_rfl, (by decide : 1 ≤ 2), le_rfl, (by decide : 1 ≤ 2)⟩,
      fun k l hk hl ↦ ?_, fun k' l' hlt ↦ ?_⟩
    · rw [breaksDownAtBlock_iff_forall]
      intro ε hε
      let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)
      have hZ0 : Z ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℝ) ≠ 0)
          (by simpa [Z] using congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2))
      have hblk : BlockCorrupted (0 : Matrix (Fin 2) (Fin 2) ℝ) Z k l := by
        refine ⟨{0}, {0}, by simpa using hk, by simpa using hl, fun i j hij ↦ ?_⟩
        rcases hij with hi | hj
        · simp [Z, Ne.symm (Finset.mem_singleton.not.1 hi)]
        · simp [Z, Ne.symm (Finset.mem_singleton.not.1 hj)]
      have hang : subspaceAngle (witnessJumpStat Z) (witnessJumpStat 0) = Real.pi / 2 := by
        rw [witnessJumpStat, witnessJumpStat, ite_eq_right hZ0, ite_eq_left rfl,
          subspaceAngle_ofUnitVec_eq_arccos]
        have hinner : ⟪(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)),
            WithLp.toLp 2 ![1, 0]⟫_ℝ = 0 := by
          simp [PiLp.inner_apply]
        rw [hinner, abs_zero, Real.arccos_zero]
      exact ⟨Z, hblk, by rw [hang]; linarith⟩
    · rcases (blockLt_iff_le_and_lt (k', l') (1, 1)).1 hlt with ⟨⟨hk', hl'⟩, hk'lt | hl'lt⟩
      · have hk'0 : k' = 0 := by omega
        subst hk'0
        exact not_breaksDownAtBlock_zero_left _ _ _
      · have hl'0 : l' = 0 := by omega
        subst hl'0
        exact not_breaksDownAtBlock_zero_right _ _ _
  exact ⟨hmem, bpRow_eq_one_of_mem_blockBreakdownPoints ⟨1, le_rfl, (by decide : 1 ≤ 2), hmem⟩,
    bpCol_eq_one_of_mem_blockBreakdownPoints ⟨1, le_rfl, (by decide : 1 ≤ 2), hmem⟩⟩

end BenchmarkWitness

end

end Papers.arxiv_2402_09754
