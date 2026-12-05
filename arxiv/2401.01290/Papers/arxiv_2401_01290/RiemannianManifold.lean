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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2401_01290.GrassmannSymmetry
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Topology.Grassmannian.Orthonormal

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Riemannian Metrics, Horizontal Subspaces, and Thin-QR Retractions on Stiefel and Grassmannian

Formalizes the Riemannian optimization geometry of Non-intrusive Trajectory-based Optimization
of Reduced-Order Models (NiTROM) from Section 2.3 of `manuscript.tex`
(`arXiv:2401.01290v1`, Padovan, Vollmer, and Bodony) under standard Lean axioms.

## Main declarations

- **Stiefel manifold bridge, trace metric, and Riesz gradient**: `stiefelTupleToMatrix`,
  `matrixToStiefelTuple`, `stiefelManifoldToMatrix`, `stiefelManifoldHomeomorphMatrix`,
  `mem_range_mfderiv_coe_stiefel_iff`, `stiefelEmbeddedTangentEquivMatrix`,
  `stiefelTangentSpaceEquivMatrix`, `stiefelMetric`, `stiefelMetric_eq_frobenius_inner`,
  `stiefelMetric_stiefelTangentProj_left`, `eq_stiefelTangentProj_of_forall_stiefelMetric_eq`.
- **Non-orthogonal Stiefel metric, horizontal/vertical spaces, and `GL_r` invariance**:
  `grassmannAmbientMetric`, `grassmannAmbientMetric_of_mem_stiefelMatrixSet`,
  `posDef_transpose_mul_self`, `grassmannAmbientMetric_self_nonneg`,
  `grassmannAmbientMetric_self_eq_zero_iff`, `grassmannVerticalSubspace`,
  `grassmannHorizontalSubspace`, `mem_grassmannHorizontalSubspace_iff_forall_vertical_ortho`,
  `grassmannHorizontalProj`, `isCompl_grassmannVertical_horizontal`,
  `mem_grassmannHorizontalSubspace_mul_right_iff`, `grassmannHorizontalProj_mul_right`,
  `grassmannAmbientMetric_mul_right`.
- **Thin-QR factorization and Stiefel / Grassmannian QR retraction**: `thinQRFactor`,
  `thinQRUpper`, `isUpperTriangular_thinQRUpper`, `thinQRUpper_diag_pos`,
  `thinQRFactor_mem_stiefelMatrixSet`, `thinQRFactor_mul_thinQRUpper`, `frameSpan_thinQRFactor`,
  `stiefelQRRetraction`, `stiefelQRRetraction_zero`, `stiefelQRRetraction_mem_stiefelMatrixSet`,
  `hasDerivAt_stiefelQRRetraction`, `frameSpan_stiefelQRRetraction`,
  `hasDerivAt_stiefelQRRetraction_of_mem_grassmannHorizontalSubspace`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - Section 2.3 Stiefel manifold metric and Riemannian gradient (lines 241–259):
    `stiefelManifoldHomeomorphMatrix`, `stiefelTangentSpaceEquivMatrix`, `stiefelMetric`,
    `stiefelMetric_stiefelTangentProj_left`, `eq_stiefelTangentProj_of_forall_stiefelMetric_eq`.
  - Section 2.3 `\eqref{eq:Phi_metric}`, `\eqref{eq:metric_grass}` non-orthogonal Stiefel metric
    and Grassmannian horizontal space (lines 260–276): `grassmannAmbientMetric`,
    `grassmannVerticalSubspace`, `grassmannHorizontalSubspace`,
    `mem_grassmannHorizontalSubspace_iff_forall_vertical_ortho`, `grassmannHorizontalProj`,
    `isCompl_grassmannVertical_horizontal`, `grassmannAmbientMetric_mul_right`.
  - Section 2.3 Stiefel and Grassmannian QR retractions (lines 279–285): `thinQRFactor`,
    `thinQRUpper`, `thinQRFactor_mul_thinQRUpper`, `stiefelQRRetraction`,
    `stiefelQRRetraction_zero`, `stiefelQRRetraction_mem_stiefelMatrixSet`,
    `hasDerivAt_stiefelQRRetraction`, `frameSpan_stiefelQRRetraction`,
    `hasDerivAt_stiefelQRRetraction_of_mem_grassmannHorizontalSubspace`.
-/

public section

open scoped Matrix RealInnerProductSpace Manifold

namespace Papers.arxiv_2401_01290

/-! ### 1. Smooth Stiefel Manifold Bridge, Euclidean Trace Metric, and Riesz Gradient -/

section StiefelManifoldBridge
variable {n r : ℕ}

/-- Columnwise assembly mapping an `r`-tuple in `EuclideanSpace ℝ (Fin n)` to its `n × r` matrix. -/
def stiefelTupleToMatrix (v : Fin r → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ WithLp.ofLp (v j) i
theorem stiefelTupleToMatrix_def (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    stiefelTupleToMatrix v = Matrix.of fun i j ↦ WithLp.ofLp (v j) i := by rfl
@[simp, grind =] theorem stiefelTupleToMatrix_apply (v : Fin r → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin r) : stiefelTupleToMatrix v i j = WithLp.ofLp (v j) i := by rfl

/-- Column extraction mapping an `n × r` matrix to an `r`-tuple in `EuclideanSpace ℝ (Fin n)`. -/
def matrixToStiefelTuple (M : Matrix (Fin n) (Fin r) ℝ) : Fin r → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ WithLp.toLp 2 (Mᵀ j)
theorem matrixToStiefelTuple_def (M : Matrix (Fin n) (Fin r) ℝ) :
    matrixToStiefelTuple M = fun j ↦ WithLp.toLp 2 (Mᵀ j) := by rfl
@[simp, grind =] theorem matrixToStiefelTuple_apply (M : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    matrixToStiefelTuple M j = WithLp.toLp 2 (Mᵀ j) := by rfl

@[simp, grind =] theorem stiefelTupleToMatrix_matrixToStiefelTuple (M : Matrix (Fin n) (Fin r) ℝ) :
    stiefelTupleToMatrix (matrixToStiefelTuple M) = M := by ext i j; rfl
@[simp, grind =] theorem matrixToStiefelTuple_stiefelTupleToMatrix
    (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    matrixToStiefelTuple (stiefelTupleToMatrix v) = v := by ext j i; rfl

private lemma transpose_stiefelTupleToMatrix_mul_apply (u v : Fin r → EuclideanSpace ℝ (Fin n))
    (j k : Fin r) : ((stiefelTupleToMatrix u)ᵀ * stiefelTupleToMatrix v) j k = ⟪u j, v k⟫ := by
  simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem mem_stiefel_iff_stiefelTupleToMatrix_mem {v : Fin r → EuclideanSpace ℝ (Fin n)} :
    v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r ↔
      stiefelTupleToMatrix v ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := by
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite, Matrix.mem_stiefelMatrixSet_iff,
    Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun j k ↦ by rw [transpose_stiefelTupleToMatrix_mul_apply, Matrix.one_apply]

/-- Matrix representative of a point on `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r`. -/
def stiefelManifoldToMatrix (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    Matrix (Fin n) (Fin r) ℝ := stiefelTupleToMatrix v.1
theorem stiefelManifoldToMatrix_def (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    stiefelManifoldToMatrix v = stiefelTupleToMatrix v.1 := by rfl
@[simp, grind =] theorem stiefelManifoldToMatrix_apply
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) (i : Fin n) (j : Fin r) :
    stiefelManifoldToMatrix v i j = WithLp.ofLp (v.1 j) i := by rfl
theorem stiefelManifoldToMatrix_mem (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    stiefelManifoldToMatrix v ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) :=
  mem_stiefel_iff_stiefelTupleToMatrix_mem.mp v.2

private lemma continuous_stiefelTupleToMatrix :
    Continuous (stiefelTupleToMatrix (n := n) (r := r)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply j))

private lemma continuous_matrixToStiefelTuple :
    Continuous (matrixToStiefelTuple (n := n) (r := r)) :=
  continuous_pi fun j ↦ (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)

/-- Homeomorphism between `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r` and
`Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
def stiefelManifoldHomeomorphMatrix {n r : ℕ} :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r ≃ₜ Matrix.stiefelMatrixSet (Fin n) (Fin r) where
  toFun v := ⟨stiefelManifoldToMatrix v, stiefelManifoldToMatrix_mem v⟩
  invFun M := ⟨matrixToStiefelTuple M.1, by
    rw [mem_stiefel_iff_stiefelTupleToMatrix_mem, stiefelTupleToMatrix_matrixToStiefelTuple]
    exact M.2⟩
  left_inv v := Subtype.ext (matrixToStiefelTuple_stiefelTupleToMatrix v.1)
  right_inv M := Subtype.ext (stiefelTupleToMatrix_matrixToStiefelTuple M.1)
  continuous_toFun := (continuous_stiefelTupleToMatrix.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_matrixToStiefelTuple.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem coe_stiefelManifoldHomeomorphMatrix
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    (stiefelManifoldHomeomorphMatrix v : Matrix (Fin n) (Fin r) ℝ) =
      stiefelManifoldToMatrix v := by rfl

theorem mem_ker_gramSym2Deriv_iff_mem_stiefelTangentSubspace
    (v a : Fin r → EuclideanSpace ℝ (Fin n)) :
    a ∈ (TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin n)) r v).ker ↔
      stiefelTupleToMatrix a ∈ Matrix.stiefelTangentSubspace (stiefelTupleToMatrix v) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff, Sym2.forall,
    Matrix.mem_stiefelTangentSubspace_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun j k ↦ by
    rw [TauCeti.gramSym2Deriv_apply_mk, Pi.zero_apply, Matrix.add_apply, Matrix.zero_apply,
      transpose_stiefelTupleToMatrix_mul_apply, transpose_stiefelTupleToMatrix_mul_apply, add_comm]

theorem mem_range_mfderiv_coe_stiefel_iff (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r)
    (a : Fin r → EuclideanSpace ℝ (Fin n)) :
    a ∈ LinearMap.range
      (mfderiv 𝓘(ℝ, Fin (r * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin n))
        ((↑) : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r →
          Fin r → EuclideanSpace ℝ (Fin n)) v).toLinearMap ↔
      stiefelTupleToMatrix a ∈ Matrix.stiefelTangentSubspace (stiefelManifoldToMatrix v) := by
  rw [TauCeti.range_mfderiv_coe_stiefel v]
  exact mem_ker_gramSym2Deriv_iff_mem_stiefelTangentSubspace v.1 a

/-- Bijection between the embedded tangent space of `TauCeti.stiefel` at `v` and
`Matrix.stiefelTangentSubspace (stiefelManifoldToMatrix v)`. -/
noncomputable def stiefelEmbeddedTangentEquivMatrix
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    ↥(LinearMap.range
      (mfderiv 𝓘(ℝ, Fin (r * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin n))
        ((↑) : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r →
          Fin r → EuclideanSpace ℝ (Fin n)) v).toLinearMap) ≃
      ↥(Matrix.stiefelTangentSubspace (stiefelManifoldToMatrix v)) where
  toFun a := ⟨stiefelTupleToMatrix a.1, (mem_range_mfderiv_coe_stiefel_iff v a.1).mp a.2⟩
  invFun ξ := ⟨matrixToStiefelTuple ξ.1, (mem_range_mfderiv_coe_stiefel_iff v _).mpr <| by
    simpa only [stiefelTupleToMatrix_matrixToStiefelTuple] using ξ.2⟩
  left_inv a := Subtype.ext (matrixToStiefelTuple_stiefelTupleToMatrix a.1)
  right_inv ξ := Subtype.ext (stiefelTupleToMatrix_matrixToStiefelTuple ξ.1)

/-- Bijection from the abstract `TangentSpace` of `TauCeti.stiefel` at `v` onto
`Matrix.stiefelTangentSubspace (stiefelManifoldToMatrix v)`. -/
noncomputable def stiefelTangentSpaceEquivMatrix
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r) :
    TangentSpace
      𝓘(ℝ, Fin (r * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (r + 1).choose 2) → ℝ) v ≃
      ↥(Matrix.stiefelTangentSubspace (stiefelManifoldToMatrix v)) :=
  (Equiv.ofInjective _ (TauCeti.injective_mfderiv_coe_stiefel v)).trans
    (stiefelEmbeddedTangentEquivMatrix v)

end StiefelManifoldBridge

section StiefelMetric
open Matrix
variable {n r : Type*} [Fintype n] [Fintype r]

/-- Euclidean trace Riemannian metric $\mathrm{Tr}(\xi^{\mathsf{T}} \eta)$ on `Matrix n r ℝ`. -/
def stiefelMetric (ξ η : Matrix n r ℝ) : ℝ := (ξᵀ * η).trace
theorem stiefelMetric_def (ξ η : Matrix n r ℝ) : stiefelMetric ξ η = (ξᵀ * η).trace := by rfl

theorem stiefelMetric_eq_frobenius_inner (ξ η : Matrix n r ℝ) :
    stiefelMetric ξ η = @inner ℝ (Matrix n r ℝ) Matrix.frobeniusInnerProductSpace.toInner ξ η := by
  simpa only [conjTranspose_eq_transpose_of_trivial, stiefelMetric_def] using
    (@Matrix.frobenius_inner_eq_trace_conjTranspose_mul ℝ n r _ _ _ ξ η).symm

@[simp, grind =] theorem stiefelMetric_zero_left (η : Matrix n r ℝ) :
    stiefelMetric (0 : Matrix n r ℝ) η = 0 := by
  simp only [stiefelMetric_def, transpose_zero, Matrix.zero_mul, trace_zero]
@[simp, grind =] theorem stiefelMetric_zero_right (ξ : Matrix n r ℝ) :
    stiefelMetric ξ (0 : Matrix n r ℝ) = 0 := by
  simp only [stiefelMetric_def, Matrix.mul_zero, trace_zero]
theorem stiefelMetric_comm (ξ η : Matrix n r ℝ) : stiefelMetric ξ η = stiefelMetric η ξ := by
  rw [stiefelMetric_def, stiefelMetric_def, ← trace_transpose (ξᵀ * η), transpose_mul,
    transpose_transpose]
theorem stiefelMetric_add_left (ξ₁ ξ₂ η : Matrix n r ℝ) :
    stiefelMetric (ξ₁ + ξ₂) η = stiefelMetric ξ₁ η + stiefelMetric ξ₂ η := by
  simp only [stiefelMetric_def, transpose_add, Matrix.add_mul, trace_add]
theorem stiefelMetric_add_right (ξ η₁ η₂ : Matrix n r ℝ) :
    stiefelMetric ξ (η₁ + η₂) = stiefelMetric ξ η₁ + stiefelMetric ξ η₂ := by
  simp only [stiefelMetric_def, Matrix.mul_add, trace_add]
theorem stiefelMetric_smul_left (c : ℝ) (ξ η : Matrix n r ℝ) :
    stiefelMetric (c • ξ) η = c * stiefelMetric ξ η := by
  simp only [stiefelMetric_def, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
theorem stiefelMetric_smul_right (c : ℝ) (ξ η : Matrix n r ℝ) :
    stiefelMetric ξ (c • η) = c * stiefelMetric ξ η := by
  rw [stiefelMetric_comm, stiefelMetric_smul_left, stiefelMetric_comm]

private lemma stiefelMetric_self_eq_sum_sq (ξ : Matrix n r ℝ) :
    stiefelMetric ξ ξ = ∑ i : n, ∑ j : r, (ξ i j) ^ 2 := by
  rw [stiefelMetric_def, trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

theorem stiefelMetric_self_nonneg (ξ : Matrix n r ℝ) : 0 ≤ stiefelMetric ξ ξ := by
  rw [stiefelMetric_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem stiefelMetric_self_eq_zero_iff {ξ : Matrix n r ℝ} :
    stiefelMetric ξ ξ = 0 ↔ ξ = 0 := by
  rw [stiefelMetric_self_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (ξ i j))]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (ξ _ j)), sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by rw [h]; rfl⟩

/-- Riesz gradient representation on `Matrix.stiefelTangentSubspace Ψ`. -/
theorem stiefelMetric_stiefelTangentProj_left [DecidableEq n] {Ψ : Matrix n r ℝ}
    (G : Matrix n r ℝ) {η : Matrix n r ℝ} (hη : η ∈ stiefelTangentSubspace Ψ) :
    stiefelMetric (stiefelTangentProj Ψ G) η = (Gᵀ * η).trace := by
  have hortho : stiefelMetric η (G - stiefelTangentProj Ψ G) = 0 := by
    rw [stiefelMetric_eq_frobenius_inner]
    exact inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace hη
      (sub_stiefelTangentProj_mem_stiefelNormalSubspace Ψ G)
  have hsub : stiefelMetric η (G - stiefelTangentProj Ψ G) =
      stiefelMetric η G - stiefelMetric η (stiefelTangentProj Ψ G) := by
    rw [show G - stiefelTangentProj Ψ G = G + (-1 : ℝ) • stiefelTangentProj Ψ G by
      simp [sub_eq_add_neg], stiefelMetric_add_right, stiefelMetric_smul_right]; ring
  rw [hsub, sub_eq_zero] at hortho
  rw [stiefelMetric_comm, ← hortho, stiefelMetric_comm, stiefelMetric_def]

/-- Uniqueness of the Stiefel Riemannian gradient on `Matrix.stiefelTangentSubspace Ψ`. -/
theorem eq_stiefelTangentProj_of_forall_stiefelMetric_eq [DecidableEq n] [DecidableEq r]
    {Ψ ξ G : Matrix n r ℝ} (hΨ : Ψ ∈ stiefelMatrixSet n r) (hξ : ξ ∈ stiefelTangentSubspace Ψ)
    (hgrad : ∀ η ∈ stiefelTangentSubspace Ψ, stiefelMetric ξ η = (Gᵀ * η).trace) :
    ξ = stiefelTangentProj Ψ G := by
  have hmem : ξ - stiefelTangentProj Ψ G ∈ stiefelTangentSubspace Ψ := by
    rw [mem_stiefelTangentSubspace_iff] at hξ ⊢
    have hp :=
      mem_stiefelTangentSubspace_iff.mp (stiefelTangentProj_mem_stiefelTangentSubspace hΨ G)
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    calc ξᵀ * Ψ - (stiefelTangentProj Ψ G)ᵀ * Ψ + (Ψᵀ * ξ - Ψᵀ * stiefelTangentProj Ψ G)
        = (ξᵀ * Ψ + Ψᵀ * ξ) - ((stiefelTangentProj Ψ G)ᵀ * Ψ + Ψᵀ * stiefelTangentProj Ψ G) := by
            abel
      _ = 0 := by rw [hξ, hp, sub_zero]
  let D := ξ - stiefelTangentProj Ψ G
  have hdiff : stiefelMetric D D = 0 := by
    have hD : stiefelMetric D D = stiefelMetric ξ D - stiefelMetric (stiefelTangentProj Ψ G) D := by
      rw [show D = ξ + (-1 : ℝ) • stiefelTangentProj Ψ G by simp [D, sub_eq_add_neg],
        stiefelMetric_add_left, stiefelMetric_smul_left]; ring
    rw [hD, hgrad D hmem, stiefelMetric_stiefelTangentProj_left G hmem, sub_self]
  exact sub_eq_zero.mp (stiefelMetric_self_eq_zero_iff.mp hdiff)

end StiefelMetric

/-! ### 2. Non-Orthogonal Stiefel Metric, Grassmannian Horizontal Space, and `GL_r` Invariance -/

section GrassmannMetricAndHorizontalSpace
open Matrix
variable {n r : Type*}

/-- Ambient Riemannian metric $\mathrm{Tr}((\Phi^{\mathsf{T}}\Phi)^{-1}\xi^{\mathsf{T}}\eta)$ on
the non-orthogonal Stiefel manifold at `Φ : Matrix n r ℝ`. -/
noncomputable def grassmannAmbientMetric [Fintype n] [Fintype r] [DecidableEq r]
    (Φ ξ η : Matrix n r ℝ) : ℝ := ((Φᵀ * Φ)⁻¹ * (ξᵀ * η)).trace
theorem grassmannAmbientMetric_def [Fintype n] [Fintype r] [DecidableEq r] (Φ ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ η = ((Φᵀ * Φ)⁻¹ * (ξᵀ * η)).trace := by rfl

theorem posDef_transpose_mul_self [Fintype n] [Finite r] {Φ : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) : (Φᵀ * Φ).PosDef := by
  have : Fintype r := Fintype.ofFinite r
  have hinj : Function.Injective Φ.mulVec := fun u v huv ↦ by
    have hsub : Φ *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have hsum : ∑ j : r, (u - v) j • Φᵀ j = 0 := by
      ext i; simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, mulVec,
        dotProduct, mul_comm, Pi.zero_apply] using congr_fun hsub i
    ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hΦ (u - v) hsum j)
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self Φ hinj

/-- Vertical subspace `{Φ * Ω | Ω : Matrix r r ℝ}` tangent to the right `GL_r` fiber through `Φ`. -/
def grassmannVerticalSubspace [Fintype r] (Φ : Matrix n r ℝ) : Submodule ℝ (Matrix n r ℝ) where
  carrier := {ξ : Matrix n r ℝ | ∃ Ω : Matrix r r ℝ, ξ = Φ * Ω}
  add_mem' := by rintro _ _ ⟨Ω₁, rfl⟩ ⟨Ω₂, rfl⟩; exact ⟨Ω₁ + Ω₂, (Matrix.mul_add Φ Ω₁ Ω₂).symm⟩
  zero_mem' := ⟨0, (Matrix.mul_zero Φ).symm⟩
  smul_mem' := by rintro c _ ⟨Ω, rfl⟩; exact ⟨c • Ω, (Matrix.mul_smul Φ c Ω).symm⟩
theorem grassmannVerticalSubspace_def [Fintype r] (Φ : Matrix n r ℝ) :
    (grassmannVerticalSubspace Φ : Set (Matrix n r ℝ)) =
      {ξ : Matrix n r ℝ | ∃ Ω : Matrix r r ℝ, ξ = Φ * Ω} := by rfl
@[simp, grind =] theorem mem_grassmannVerticalSubspace_iff [Fintype r] {Φ ξ : Matrix n r ℝ} :
    ξ ∈ grassmannVerticalSubspace Φ ↔ ∃ Ω : Matrix r r ℝ, ξ = Φ * Ω := by rfl

/-- Horizontal subspace `{ξ : Matrix n r ℝ | Φᵀ * ξ = 0}` complementary to the `GL_r` fiber. -/
def grassmannHorizontalSubspace [Fintype n] (Φ : Matrix n r ℝ) : Submodule ℝ (Matrix n r ℝ) where
  carrier := {ξ : Matrix n r ℝ | Φᵀ * ξ = 0}
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq, Matrix.mul_add, hA, hB, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, Matrix.mul_zero]
  smul_mem' c {A} hA := by rw [Set.mem_ofPred_eq, Matrix.mul_smul, hA, smul_zero]
theorem grassmannHorizontalSubspace_def [Fintype n] (Φ : Matrix n r ℝ) :
    (grassmannHorizontalSubspace Φ : Set (Matrix n r ℝ)) = {ξ : Matrix n r ℝ | Φᵀ * ξ = 0} := by
  rfl
@[simp, grind =] theorem mem_grassmannHorizontalSubspace_iff [Fintype n] {Φ ξ : Matrix n r ℝ} :
    ξ ∈ grassmannHorizontalSubspace Φ ↔ Φᵀ * ξ = 0 := by rfl

theorem mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace [Fintype n] [Fintype r]
    {Φ ξ : Matrix n r ℝ} (hξ : ξ ∈ grassmannHorizontalSubspace Φ) :
    ξ ∈ stiefelTangentSubspace Φ := by
  rw [mem_grassmannHorizontalSubspace_iff] at hξ
  rw [mem_stiefelTangentSubspace_iff,
    show ξᵀ * Φ = (Φᵀ * ξ)ᵀ by rw [transpose_mul, transpose_transpose], hξ, transpose_zero,
    add_zero]

section GrassmannMetricProps
variable [Fintype n] [Fintype r] [DecidableEq r]

@[simp, grind =] theorem grassmannAmbientMetric_zero_left (Φ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ (0 : Matrix n r ℝ) η = 0 := by
  simp only [grassmannAmbientMetric_def, transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
    trace_zero]
@[simp, grind =] theorem grassmannAmbientMetric_zero_right (Φ ξ : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ (0 : Matrix n r ℝ) = 0 := by
  simp only [grassmannAmbientMetric_def, Matrix.mul_zero, trace_zero]
theorem grassmannAmbientMetric_comm (Φ ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ η = grassmannAmbientMetric Φ η ξ := by
  have hsymm : ((Φᵀ * Φ)⁻¹)ᵀ = (Φᵀ * Φ)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  calc ((Φᵀ * Φ)⁻¹ * (ξᵀ * η)).trace
      = ((((Φᵀ * Φ)⁻¹ * (ξᵀ * η))ᵀ)).trace := (trace_transpose _).symm
    _ = ((ηᵀ * ξ) * (Φᵀ * Φ)⁻¹).trace := by
          rw [transpose_mul, transpose_mul, transpose_transpose, hsymm]
    _ = ((Φᵀ * Φ)⁻¹ * (ηᵀ * ξ)).trace := trace_mul_comm _ _
theorem grassmannAmbientMetric_add_left (Φ ξ₁ ξ₂ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ (ξ₁ + ξ₂) η =
      grassmannAmbientMetric Φ ξ₁ η + grassmannAmbientMetric Φ ξ₂ η := by
  simp only [grassmannAmbientMetric_def, transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add]
theorem grassmannAmbientMetric_add_right (Φ ξ η₁ η₂ : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ (η₁ + η₂) =
      grassmannAmbientMetric Φ ξ η₁ + grassmannAmbientMetric Φ ξ η₂ := by
  simp only [grassmannAmbientMetric_def, Matrix.mul_add, trace_add]
theorem grassmannAmbientMetric_smul_left (c : ℝ) (Φ ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ (c • ξ) η = c * grassmannAmbientMetric Φ ξ η := by
  simp only [grassmannAmbientMetric_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
theorem grassmannAmbientMetric_smul_right (c : ℝ) (Φ ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ (c • η) = c * grassmannAmbientMetric Φ ξ η := by
  rw [grassmannAmbientMetric_comm, grassmannAmbientMetric_smul_left, grassmannAmbientMetric_comm]
theorem grassmannAmbientMetric_of_mem_stiefelMatrixSet {Φ : Matrix n r ℝ}
    (hΦ : Φ ∈ stiefelMatrixSet n r) (ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ η = stiefelMetric ξ η := by
  rw [grassmannAmbientMetric_def, isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hΦ),
    inv_one, Matrix.one_mul, stiefelMetric_def]
theorem posDef_inv_transpose_mul_self {Φ : Matrix n r ℝ} (hΦ : LinearIndependent ℝ Φᵀ) :
    (Φᵀ * Φ)⁻¹.PosDef := (posDef_transpose_mul_self hΦ).inv

private lemma grassmannAmbientMetric_self_eq_sum_qNormSq (Φ ξ : Matrix n r ℝ) :
    grassmannAmbientMetric Φ ξ ξ = ∑ i : n, qNormSq (Φᵀ * Φ)⁻¹ (ξ i) := by
  let M : Matrix r r ℝ := (Φᵀ * Φ)⁻¹
  have h1 : grassmannAmbientMetric Φ ξ ξ = ∑ j : r, ∑ k : r, ∑ i : n, M j k * (ξ i k * ξ i j) := by
    simp only [grassmannAmbientMetric_def, M, trace, diag_apply, Matrix.mul_apply, transpose_apply,
      Finset.mul_sum]
  have h2 : (∑ i : n, qNormSq M (ξ i)) = ∑ i : n, ∑ j : r, ∑ k : r, ξ i j * (M j k * ξ i k) := by
    simp only [qNormSq_def, qInner_def, dotProduct, mulVec, Finset.mul_sum]
  rw [h1, h2, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem grassmannAmbientMetric_self_nonneg {Φ : Matrix n r ℝ} (hΦ : LinearIndependent ℝ Φᵀ)
    (ξ : Matrix n r ℝ) : 0 ≤ grassmannAmbientMetric Φ ξ ξ := by
  rw [grassmannAmbientMetric_self_eq_sum_qNormSq]
  exact Finset.sum_nonneg fun i _ ↦
    qNormSq_nonneg (posDef_inv_transpose_mul_self hΦ).posSemidef (ξ i)

theorem grassmannAmbientMetric_self_eq_zero_iff {Φ ξ : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) : grassmannAmbientMetric Φ ξ ξ = 0 ↔ ξ = 0 := by
  have hpos := posDef_inv_transpose_mul_self hΦ
  rw [grassmannAmbientMetric_self_eq_sum_qNormSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ qNormSq_nonneg hpos.posSemidef (ξ i))]
  simp_rw [Finset.mem_univ, forall_true_left, qNormSq_eq_zero_iff hpos]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congr_fun (h i) j, fun h i ↦ by rw [h]; rfl⟩

/-- Exact `grassmannAmbientMetric Φ`-orthogonality characterization of the horizontal space. -/
theorem mem_grassmannHorizontalSubspace_iff_forall_vertical_ortho {Φ ξ : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) :
    ξ ∈ grassmannHorizontalSubspace Φ ↔
      ∀ ν ∈ grassmannVerticalSubspace Φ, grassmannAmbientMetric Φ ξ ν = 0 := by
  refine ⟨fun hξ ν hν ↦ ?_, fun hortho ↦ ?_⟩
  · rcases mem_grassmannVerticalSubspace_iff.mp hν with ⟨Ω, rfl⟩
    rw [grassmannAmbientMetric_comm, grassmannAmbientMetric_def, transpose_mul,
      Matrix.mul_assoc Ωᵀ Φᵀ ξ, mem_grassmannHorizontalSubspace_iff.mp hξ, Matrix.mul_zero,
      Matrix.mul_zero, trace_zero]
  · have hMdet : IsUnit (Φᵀ * Φ).det :=
      (isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self hΦ).isUnit
    have htest := hortho (Φ * (Φᵀ * ξ * (Φᵀ * Φ))) (mem_grassmannVerticalSubspace_iff.mpr ⟨_, rfl⟩)
    have htrace : grassmannAmbientMetric Φ ξ (Φ * (Φᵀ * ξ * (Φᵀ * Φ))) =
        stiefelMetric (Φᵀ * ξ) (Φᵀ * ξ) := by
      calc ((Φᵀ * Φ)⁻¹ * (ξᵀ * (Φ * (Φᵀ * ξ * (Φᵀ * Φ))))).trace
          = ((ξᵀ * (Φ * (Φᵀ * ξ * (Φᵀ * Φ)))) * (Φᵀ * Φ)⁻¹).trace := trace_mul_comm _ _
        _ = (((Φᵀ * ξ)ᵀ * (Φᵀ * ξ)) * ((Φᵀ * Φ) * (Φᵀ * Φ)⁻¹)).trace := by
              rw [show (Φᵀ * ξ)ᵀ = ξᵀ * Φ by rw [transpose_mul, transpose_transpose]]
              simp only [Matrix.mul_assoc]
        _ = stiefelMetric (Φᵀ * ξ) (Φᵀ * ξ) := by
              rw [mul_nonsing_inv _ hMdet, Matrix.mul_one, stiefelMetric_def]
    rw [htrace, stiefelMetric_self_eq_zero_iff] at htest
    exact mem_grassmannHorizontalSubspace_iff.mpr htest

/-- Right `GL_r` equivariance of `grassmannHorizontalSubspace`. -/
theorem mem_grassmannHorizontalSubspace_mul_right_iff {Φ ξ : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hR : IsUnit R) :
    ξ ∈ grassmannHorizontalSubspace Φ ↔ ξ * R ∈ grassmannHorizontalSubspace (Φ * R) := by
  rw [mem_grassmannHorizontalSubspace_iff, mem_grassmannHorizontalSubspace_iff, transpose_mul]
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR
  have hRTdet : IsUnit Rᵀ.det := by rw [det_transpose]; exact hRdet
  refine ⟨fun h ↦ by rw [Matrix.mul_assoc Rᵀ Φᵀ (ξ * R), ← Matrix.mul_assoc Φᵀ ξ R, h,
    Matrix.zero_mul, Matrix.mul_zero], fun h ↦ ?_⟩
  calc Φᵀ * ξ
      = ((Rᵀ)⁻¹ * Rᵀ) * (Φᵀ * ξ) * (R * R⁻¹) := by
          rw [nonsing_inv_mul _ hRTdet, mul_nonsing_inv _ hRdet, Matrix.one_mul, Matrix.mul_one]
    _ = (Rᵀ)⁻¹ * ((Rᵀ * Φᵀ) * (ξ * R)) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Right `GL_r` quotient metric invariance of `grassmannAmbientMetric`. -/
theorem grassmannAmbientMetric_mul_right {Φ : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) (hR : IsUnit R) (ξ η : Matrix n r ℝ) :
    grassmannAmbientMetric (Φ * R) (ξ * R) (η * R) = grassmannAmbientMetric Φ ξ η := by
  have hMdet : IsUnit (Φᵀ * Φ).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self hΦ).isUnit
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR
  have hRTdet : IsUnit Rᵀ.det := by rw [det_transpose]; exact hRdet
  have hinv : ((Φ * R)ᵀ * (Φ * R))⁻¹ = R⁻¹ * (Φᵀ * Φ)⁻¹ * (Rᵀ)⁻¹ := inv_eq_left_inv <| by
    calc (R⁻¹ * (Φᵀ * Φ)⁻¹ * (Rᵀ)⁻¹) * ((Φ * R)ᵀ * (Φ * R))
        = R⁻¹ * (Φᵀ * Φ)⁻¹ * ((Rᵀ)⁻¹ * Rᵀ) * (Φᵀ * Φ) * R := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) * R := by
            rw [nonsing_inv_mul _ hRTdet, Matrix.mul_one, Matrix.mul_assoc R⁻¹]
      _ = 1 := by rw [nonsing_inv_mul _ hMdet, Matrix.mul_one, nonsing_inv_mul _ hRdet]
  rw [grassmannAmbientMetric_def, grassmannAmbientMetric_def, hinv]
  calc (R⁻¹ * (Φᵀ * Φ)⁻¹ * (Rᵀ)⁻¹ * ((ξ * R)ᵀ * (η * R))).trace
      = (R⁻¹ * ((Φᵀ * Φ)⁻¹ * ((Rᵀ)⁻¹ * Rᵀ) * (ξᵀ * η) * R)).trace := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (R⁻¹ * ((Φᵀ * Φ)⁻¹ * (ξᵀ * η) * R)).trace := by
          rw [nonsing_inv_mul _ hRTdet, Matrix.mul_one]
    _ = (((Φᵀ * Φ)⁻¹ * (ξᵀ * η) * R) * R⁻¹).trace := trace_mul_comm _ _
    _ = ((Φᵀ * Φ)⁻¹ * (ξᵀ * η)).trace := by
          rw [Matrix.mul_assoc _ R R⁻¹, mul_nonsing_inv _ hRdet, Matrix.mul_one]

section GrassmannHorizontalProj
variable [DecidableEq n]

/-- Horizontal projection `(1 - petrovGalerkinProj Φ Φ) * ξ` onto `grassmannHorizontalSubspace Φ`
along `grassmannVerticalSubspace Φ`. -/
noncomputable def grassmannHorizontalProj (Φ ξ : Matrix n r ℝ) : Matrix n r ℝ :=
  (1 - petrovGalerkinProj Φ Φ) * ξ
theorem grassmannHorizontalProj_def (Φ ξ : Matrix n r ℝ) :
    grassmannHorizontalProj Φ ξ = (1 - petrovGalerkinProj Φ Φ) * ξ := by rfl
theorem grassmannHorizontalProj_eq_sub (Φ ξ : Matrix n r ℝ) :
    grassmannHorizontalProj Φ ξ = ξ - Φ * (Φᵀ * Φ)⁻¹ * (Φᵀ * ξ) := by
  rw [grassmannHorizontalProj_def, Matrix.sub_mul, Matrix.one_mul, petrovGalerkinProj_eq_mul,
    Matrix.mul_assoc (Φ * (Φᵀ * Φ)⁻¹) Φᵀ ξ]
@[simp, grind =] theorem grassmannHorizontalProj_zero_right (Φ : Matrix n r ℝ) :
    grassmannHorizontalProj Φ (0 : Matrix n r ℝ) = 0 := by
  rw [grassmannHorizontalProj_def, Matrix.mul_zero]
theorem sub_grassmannHorizontalProj_mem_vertical (Φ ξ : Matrix n r ℝ) :
    ξ - grassmannHorizontalProj Φ ξ ∈ grassmannVerticalSubspace Φ :=
  mem_grassmannVerticalSubspace_iff.mpr ⟨(Φᵀ * Φ)⁻¹ * (Φᵀ * ξ), by
    rw [grassmannHorizontalProj_eq_sub, sub_sub_cancel, Matrix.mul_assoc]⟩
theorem grassmannHorizontalProj_mem_horizontal {Φ : Matrix n r ℝ} (hΦ : LinearIndependent ℝ Φᵀ)
    (ξ : Matrix n r ℝ) : grassmannHorizontalProj Φ ξ ∈ grassmannHorizontalSubspace Φ := by
  rw [mem_grassmannHorizontalSubspace_iff, grassmannHorizontalProj_def, ← Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one,
    transpose_mul_petrovGalerkinProj (posDef_transpose_mul_self hΦ).isUnit, sub_self,
    Matrix.zero_mul]
theorem grassmannHorizontalProj_eq_self_of_mem {Φ ξ : Matrix n r ℝ}
    (hξ : ξ ∈ grassmannHorizontalSubspace Φ) : grassmannHorizontalProj Φ ξ = ξ := by
  rw [grassmannHorizontalProj_eq_sub, mem_grassmannHorizontalSubspace_iff.mp hξ, Matrix.mul_zero,
    sub_zero]
theorem grassmannHorizontalProj_eq_zero_of_mem_vertical {Φ ν : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) (hν : ν ∈ grassmannVerticalSubspace Φ) :
    grassmannHorizontalProj Φ ν = 0 := by
  rcases mem_grassmannVerticalSubspace_iff.mp hν with ⟨Ω, rfl⟩
  rw [grassmannHorizontalProj_def, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    petrovGalerkinProj_mul_left (posDef_transpose_mul_self hΦ).isUnit, sub_self]
theorem grassmannHorizontalProj_idempotent {Φ : Matrix n r ℝ} (hΦ : LinearIndependent ℝ Φᵀ)
    (ξ : Matrix n r ℝ) :
    grassmannHorizontalProj Φ (grassmannHorizontalProj Φ ξ) = grassmannHorizontalProj Φ ξ :=
  grassmannHorizontalProj_eq_self_of_mem (grassmannHorizontalProj_mem_horizontal hΦ ξ)
/-- Right `GL_r` equivariance of `grassmannHorizontalProj`. -/
theorem grassmannHorizontalProj_mul_right {Φ : Matrix n r ℝ} {R : Matrix r r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) (hR : IsUnit R) (ξ : Matrix n r ℝ) :
    grassmannHorizontalProj (Φ * R) (ξ * R) = grassmannHorizontalProj Φ ξ * R := by
  rw [grassmannHorizontalProj_def,
    petrovGalerkinProj_mul_left_mul_right (posDef_transpose_mul_self hΦ).isUnit hR hR,
    ← Matrix.mul_assoc, grassmannHorizontalProj_def]

end GrassmannHorizontalProj
end GrassmannMetricProps

/-- Direct-sum complementarity between vertical and horizontal subspaces at full-rank `Φ`. -/
theorem isCompl_grassmannVertical_horizontal [Fintype n] [Fintype r] {Φ : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) :
    IsCompl (grassmannVerticalSubspace Φ) (grassmannHorizontalSubspace Φ) := by
  classical
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ξ ⟨hν, hη⟩ ↦ by
    rw [Submodule.mem_bot, ← grassmannHorizontalProj_eq_self_of_mem hη,
      grassmannHorizontalProj_eq_zero_of_mem_vertical hΦ hν]),
    codisjoint_iff.mpr (eq_top_iff.mpr fun ξ _ ↦ by
      rw [show ξ = (ξ - grassmannHorizontalProj Φ ξ) + grassmannHorizontalProj Φ ξ from
        (sub_add_cancel ξ _).symm]
      exact Submodule.add_mem_sup (sub_grassmannHorizontalProj_mem_vertical Φ ξ)
        (grassmannHorizontalProj_mem_horizontal hΦ ξ))⟩

end GrassmannMetricAndHorizontalSpace

/-! ### 3. Thin-QR Factorization and Stiefel / Grassmannian QR Retraction -/

section ThinQRAndRetraction
open Matrix InnerProductSpace
variable {n r : ℕ}

/-- Thin-QR orthonormal factor via normalized Gram–Schmidt orthonormalization of columns. -/
noncomputable def thinQRFactor (A : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  stiefelTupleToMatrix (gramSchmidtNormed ℝ (matrixToStiefelTuple A))
theorem thinQRFactor_def (A : Matrix (Fin n) (Fin r) ℝ) :
    thinQRFactor A = stiefelTupleToMatrix (gramSchmidtNormed ℝ (matrixToStiefelTuple A)) := by rfl
@[simp, grind =] theorem thinQRFactor_apply (A : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (j : Fin r) :
    thinQRFactor A i j = WithLp.ofLp (gramSchmidtNormed ℝ (matrixToStiefelTuple A) j) i := by rfl

/-- Thin-QR upper-triangular factor `(thinQRFactor A)ᵀ * A`. -/
noncomputable def thinQRUpper (A : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (thinQRFactor A)ᵀ * A
theorem thinQRUpper_def (A : Matrix (Fin n) (Fin r) ℝ) :
    thinQRUpper A = (thinQRFactor A)ᵀ * A := by rfl

private lemma thinQRUpper_apply_eq_inner (A : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    thinQRUpper A i j =
      ⟪gramSchmidtNormed ℝ (matrixToStiefelTuple A) i, matrixToStiefelTuple A j⟫ := by
  rw [thinQRUpper_def, thinQRFactor_def, ← stiefelTupleToMatrix_matrixToStiefelTuple A,
    transpose_stiefelTupleToMatrix_mul_apply, matrixToStiefelTuple_stiefelTupleToMatrix]

theorem isUpperTriangular_thinQRUpper (A : Matrix (Fin n) (Fin r) ℝ) :
    (thinQRUpper A).IsUpperTriangular := fun _ _ hij ↦ by
  rw [thinQRUpper_apply_eq_inner, gramSchmidtNormed, real_inner_smul_left,
    gramSchmidt_inv_triangular ℝ (matrixToStiefelTuple A) (by exact hij), mul_zero]

private lemma linearIndependent_matrixToStiefelTuple {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : LinearIndependent ℝ Aᵀ) : LinearIndependent ℝ (matrixToStiefelTuple A) :=
  TauCeti.finiteFullRankFrame.linearIndependent_toLp ⟨Aᵀ, hA⟩

theorem thinQRUpper_diag_pos {A : Matrix (Fin n) (Fin r) ℝ} (hA : LinearIndependent ℝ Aᵀ)
    (j : Fin r) : 0 < thinQRUpper A j j := by
  rw [thinQRUpper_apply_eq_inner, inner_gramSchmidtNormed_eq_norm]
  exact norm_pos_iff.mpr (gramSchmidt_ne_zero j (linearIndependent_matrixToStiefelTuple hA))

theorem thinQRFactor_mem_stiefelMatrixSet {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : LinearIndependent ℝ Aᵀ) : thinQRFactor A ∈ stiefelMatrixSet (Fin n) (Fin r) := by
  rw [thinQRFactor_def, ← mem_stiefel_iff_stiefelTupleToMatrix_mem, TauCeti.mem_stiefel_iff]
  exact gramSchmidtNormed_orthonormal (linearIndependent_matrixToStiefelTuple hA)

/-- Exact thin-QR factorization `thinQRFactor A * thinQRUpper A = A` for full-column-rank `A`. -/
theorem thinQRFactor_mul_thinQRUpper {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : LinearIndependent ℝ Aᵀ) : thinQRFactor A * thinQRUpper A = A := by
  have hli := linearIndependent_matrixToStiefelTuple hA
  let f := matrixToStiefelTuple A
  have hcol (j : Fin r) : f j = ∑ k : Fin r, thinQRUpper A k j • gramSchmidtNormed ℝ f k := by
    have hsub : ∑ k : Fin r, thinQRUpper A k j • gramSchmidtNormed ℝ f k =
        ∑ k ∈ insert j (Finset.Iio j), thinQRUpper A k j • gramSchmidtNormed ℝ f k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_insert, Finset.mem_Iio, not_or] at hk
      rw [isUpperTriangular_thinQRUpper A (lt_of_le_of_ne (not_lt.mp hk.2) (Ne.symm hk.1)),
        zero_smul]
    rw [hsub, Finset.sum_insert Finset.notMem_Iio_self, gramSchmidt_def'' ℝ f j]
    congr 1
    · have hne : ‖gramSchmidt ℝ f j‖ ≠ 0 := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hli)
      rw [thinQRUpper_apply_eq_inner, inner_gramSchmidtNormed_eq_norm, gramSchmidtNormed,
        RCLike.ofReal_real_eq_id, id_eq, smul_inv_smul₀ hne]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [thinQRUpper_apply_eq_inner, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_left, smul_smul]; congr 1; ring
  ext i j
  simpa only [f, matrixToStiefelTuple_apply, WithLp.ofLp_toLp, transpose_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
    thinQRFactor_apply, mul_comm] using
      (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp x i) (hcol j)).symm

theorem isUnit_thinQRUpper {A : Matrix (Fin n) (Fin r) ℝ} (hA : LinearIndependent ℝ Aᵀ) :
    IsUnit (thinQRUpper A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_of_isUpperTriangular (isUpperTriangular_thinQRUpper A)]
  exact ne_of_gt (Finset.prod_pos fun j _ ↦ thinQRUpper_diag_pos hA j)

theorem frameSpan_thinQRFactor {A : Matrix (Fin n) (Fin r) ℝ} (hA : LinearIndependent ℝ Aᵀ) :
    TauCeti.finiteGrassmannian.frameSpan
      ⟨(thinQRFactor A)ᵀ, (linearIndependent_and_rank_of_mem_stiefelMatrixSet
        (thinQRFactor_mem_stiefelMatrixSet hA)).1⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨Aᵀ, hA⟩ := by
  rw [frameSpan_transpose_eq_iff_exists_isUnit_mul]
  exact ⟨thinQRUpper A, isUnit_thinQRUpper hA, (thinQRFactor_mul_thinQRUpper hA).symm⟩

theorem thinQRFactor_eq_self_of_mem_stiefelMatrixSet {Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) : thinQRFactor Ψ = Ψ := by
  have hortho : Orthonormal ℝ (matrixToStiefelTuple Ψ) := by
    rw [← TauCeti.mem_stiefel_iff, mem_stiefel_iff_stiefelTupleToMatrix_mem,
      stiefelTupleToMatrix_matrixToStiefelTuple]; exact hΨ
  have hgs : gramSchmidtNormed ℝ (matrixToStiefelTuple Ψ) = matrixToStiefelTuple Ψ := by
    ext j : 1
    exact gramSchmidtNormed_eq_self_of_inner_eq_zero (fun k hkj ↦ hortho.2 hkj.ne) (hortho.1 j)
  rw [thinQRFactor_def, hgs, stiefelTupleToMatrix_matrixToStiefelTuple]

theorem thinQRUpper_of_mem {Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) : thinQRUpper Ψ = 1 := by
  rw [thinQRUpper_def, thinQRFactor_eq_self_of_mem_stiefelMatrixSet hΨ]
  exact isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hΨ)

/-- Thin-QR retraction `R_Ψ(ξ) = thinQRFactor (Ψ + ξ)` on Stiefel and Grassmannian tangent
spaces. -/
noncomputable def stiefelQRRetraction (Ψ ξ : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ := thinQRFactor (Ψ + ξ)
theorem stiefelQRRetraction_def (Ψ ξ : Matrix (Fin n) (Fin r) ℝ) :
    stiefelQRRetraction Ψ ξ = thinQRFactor (Ψ + ξ) := by rfl
@[simp, grind =] theorem stiefelQRRetraction_apply (Ψ ξ : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) (j : Fin r) : stiefelQRRetraction Ψ ξ i j =
      WithLp.ofLp (gramSchmidtNormed ℝ (matrixToStiefelTuple (Ψ + ξ)) j) i := by rfl
@[simp, grind =] theorem stiefelQRRetraction_zero {Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) : stiefelQRRetraction Ψ 0 = Ψ := by
  rw [stiefelQRRetraction_def, add_zero, thinQRFactor_eq_self_of_mem_stiefelMatrixSet hΨ]

theorem linearIndependent_add_of_mem_stiefelTangentSubspace {Ψ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ stiefelTangentSubspace Ψ) :
    LinearIndependent ℝ (Ψ + ξ)ᵀ := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hmul : (Ψ + ξ) *ᵥ c = 0 := by
    ext i; simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, mulVec,
      dotProduct, mul_comm, Pi.zero_apply] using congr_fun hc i
  have hgram : c ⬝ᵥ (((Ψ + ξ)ᵀ * (Ψ + ξ)) *ᵥ c) = 0 := by
    rw [← mulVec_mulVec, hmul, mulVec_zero, dotProduct_zero]
  rw [transpose_add_mul_add_of_mem_stiefelTangentSubspace hΨ hξ, add_mulVec, one_mulVec,
    dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hgram
  have hnonneg : 0 ≤ (ξ *ᵥ c) ⬝ᵥ (ξ *ᵥ c) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcc : c ⬝ᵥ c = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  exact fun j ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp hcc j (Finset.mem_univ j))

theorem stiefelQRRetraction_mem_stiefelMatrixSet {Ψ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ stiefelTangentSubspace Ψ) :
    stiefelQRRetraction Ψ ξ ∈ stiefelMatrixSet (Fin n) (Fin r) :=
  thinQRFactor_mem_stiefelMatrixSet (linearIndependent_add_of_mem_stiefelTangentSubspace hΨ hξ)

private lemma smul_mem_stiefelTangentSubspace {Ψ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hξ : ξ ∈ stiefelTangentSubspace Ψ) (t : ℝ) : t • ξ ∈ stiefelTangentSubspace Ψ := by
  rw [mem_stiefelTangentSubspace_iff] at hξ ⊢
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hξ, smul_zero]

private lemma contDiff_stiefelQRRetraction_entry {Ψ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ stiefelTangentSubspace Ψ)
    (i : Fin n) (j : Fin r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ stiefelQRRetraction Ψ (t • ξ) i j) := by
  have hv : ∀ k : Fin r,
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ matrixToStiefelTuple (Ψ + t • ξ) k) := fun k ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp <|
      contDiff_pi.mpr fun _ ↦ contDiff_const.add (contDiff_id.smul contDiff_const)
  have hli : ∀ t : ℝ, LinearIndependent ℝ (fun k : Fin r ↦ matrixToStiefelTuple (Ψ + t • ξ) k) :=
    fun t ↦ linearIndependent_matrixToStiefelTuple
      (linearIndependent_add_of_mem_stiefelTangentSubspace hΨ
        (smul_mem_stiefelTangentSubspace hξ t))
  exact ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap).contDiff.comp
    (ContDiff.gramSchmidtNormed j (fun k _ ↦ hv k)
      (fun t ↦ (hli t).linearIndepOn (Set.Iic j)))

private lemma hasDerivAt_entries_mul {α β γ : Type*} [Fintype β] {A : ℝ → Matrix α β ℝ}
    {B : ℝ → Matrix β γ ℝ} {A' : Matrix α β ℝ} {B' : Matrix β γ ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hB : ∀ j k, HasDerivAt (fun t ↦ B t j k) (B' j k) t₀) (i : α) (k : γ) :
    HasDerivAt (fun t ↦ (A t * B t) i k) ((A' * B t₀ + A t₀ * B') i k) t₀ :=
  (HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul (hB j k)).congr_deriv
    (by simp only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib])

/-- First-order retraction rigidity on the Stiefel manifold: `D R_Ψ(0)[ξ] = ξ`. -/
theorem hasDerivAt_stiefelQRRetraction {Ψ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΨ : Ψ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ stiefelTangentSubspace Ψ) :
    HasDerivAt (fun t : ℝ ↦ stiefelQRRetraction Ψ (t • ξ)) ξ 0 := by
  let Q : ℝ → Matrix (Fin n) (Fin r) ℝ := fun t ↦ stiefelQRRetraction Ψ (t • ξ)
  let R : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ thinQRUpper (Ψ + t • ξ)
  let Q' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ deriv (fun t ↦ Q t i j) 0
  have hQ : ∀ i j, HasDerivAt (fun t ↦ Q t i j) (Q' i j) 0 := fun i j ↦
    ((contDiff_stiefelQRRetraction_entry hΨ hξ i j).differentiable (by simp) 0).hasDerivAt
  have hQ0 : Q 0 = Ψ := by simp [Q, hΨ]
  have hR0 : R 0 = 1 := by simp [R, thinQRUpper_of_mem hΨ]
  have hlin : ∀ i j, HasDerivAt (fun t : ℝ ↦ (Ψ + t • ξ) i j) (ξ i j) 0 := fun i j ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const (ξ i j)).const_add (Ψ i j)).congr_deriv (one_mul _)
  let R' : Matrix (Fin r) (Fin r) ℝ := Q'ᵀ * Ψ + Ψᵀ * ξ
  have hR : ∀ i j, HasDerivAt (fun t ↦ R t i j) (R' i j) 0 := fun i j ↦
    (hasDerivAt_entries_mul (A := fun t ↦ (Q t)ᵀ) (B := fun t ↦ Ψ + t • ξ) (A' := Q'ᵀ) (B' := ξ)
      (fun a b ↦ hQ b a) hlin i j).congr_deriv (by simp only [zero_smul, add_zero, hQ0, R'])
  have hQtQ_deriv : Q'ᵀ * Ψ + Ψᵀ * Q' = 0 := by
    ext i j
    have h1 := hasDerivAt_entries_mul (A := fun t ↦ (Q t)ᵀ) (B := Q) (A' := Q'ᵀ) (B' := Q')
      (fun a b ↦ hQ b a) hQ i j
    rw [hQ0] at h1; refine h1.unique ?_
    rw [show (fun t : ℝ ↦ ((Q t)ᵀ * Q t) i j) = fun _ ↦ (1 : Matrix (Fin r) (Fin r) ℝ) i j from
      funext fun t ↦ congr_fun (congr_fun (isOrthonormalCols_iff.mp <| mem_stiefelMatrixSet_iff.mp
        <| stiefelQRRetraction_mem_stiefelMatrixSet hΨ (smul_mem_stiefelTangentSubspace hξ t)) i) j]
    exact hasDerivAt_const 0 _
  have hR'_skew : R'ᵀ + R' = 0 := by
    calc R'ᵀ + R' = (Ψᵀ * Q' + ξᵀ * Ψ) + (Q'ᵀ * Ψ + Ψᵀ * ξ) := by
            simp only [R', transpose_add, transpose_mul, transpose_transpose]
      _ = (Q'ᵀ * Ψ + Ψᵀ * Q') + (ξᵀ * Ψ + Ψᵀ * ξ) := by abel
      _ = 0 := by rw [hQtQ_deriv, mem_stiefelTangentSubspace_iff.mp hξ, add_zero]
  have hR'_lower : ∀ {i j : Fin r}, j < i → R' i j = 0 := fun {i j} hij ↦ (hR i j).unique <| by
    rw [show (fun t : ℝ ↦ R t i j) = fun _ ↦ 0 from
      funext fun t ↦ isUpperTriangular_thinQRUpper (Ψ + t • ξ) hij]
    exact hasDerivAt_const 0 0
  have hR'_zero : R' = 0 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · simpa only [Matrix.add_apply, transpose_apply, Matrix.zero_apply, hR'_lower hij,
        zero_add] using congr_fun (congr_fun hR'_skew i) j
    · have hs : R' i i + R' i i = 0 := by
        simpa only [Matrix.add_apply, transpose_apply, Matrix.zero_apply] using
          congr_fun (congr_fun hR'_skew i) i
      change R' i i = 0; linarith
    · exact hR'_lower hji
  have hQR_deriv : Q' * (1 : Matrix (Fin r) (Fin r) ℝ) + Ψ * R' = ξ := by
    ext i j; have h1 := hasDerivAt_entries_mul hQ hR i j; rw [hQ0, hR0] at h1; refine h1.unique ?_
    rw [show (fun t : ℝ ↦ (Q t * R t) i j) = fun t ↦ (Ψ + t • ξ) i j from funext fun t ↦
      congr_fun (congr_fun (thinQRFactor_mul_thinQRUpper
        (linearIndependent_add_of_mem_stiefelTangentSubspace hΨ
          (smul_mem_stiefelTangentSubspace hξ t))) i) j]
    exact hlin i j
  rw [hR'_zero, Matrix.mul_zero, add_zero, Matrix.mul_one] at hQR_deriv
  suffices HasDerivAt Q Q' 0 by rwa [hQR_deriv] at this
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at hQ ⊢
  exact Asymptotics.isLittleOTVS_pi.mpr fun i ↦ Asymptotics.isLittleOTVS_pi.mpr fun j ↦ hQ i j

theorem stiefelQRRetraction_mem_of_mem_grassmannHorizontalSubspace {Φ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ : Φ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ grassmannHorizontalSubspace Φ) :
    stiefelQRRetraction Φ ξ ∈ stiefelMatrixSet (Fin n) (Fin r) :=
  stiefelQRRetraction_mem_stiefelMatrixSet hΦ
    (mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace hξ)

theorem frameSpan_stiefelQRRetraction {Φ ξ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ : Φ ∈ stiefelMatrixSet (Fin n) (Fin r)) (hξ : ξ ∈ grassmannHorizontalSubspace Φ) :
    TauCeti.finiteGrassmannian.frameSpan
      ⟨(stiefelQRRetraction Φ ξ)ᵀ, (linearIndependent_and_rank_of_mem_stiefelMatrixSet
        (stiefelQRRetraction_mem_of_mem_grassmannHorizontalSubspace hΦ hξ)).1⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨(Φ + ξ)ᵀ,
        linearIndependent_add_of_mem_stiefelTangentSubspace hΦ
          (mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace hξ)⟩ :=
  frameSpan_thinQRFactor <| linearIndependent_add_of_mem_stiefelTangentSubspace hΦ
    (mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace hξ)

theorem hasDerivAt_stiefelQRRetraction_of_mem_grassmannHorizontalSubspace
    {Φ ξ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φ ∈ stiefelMatrixSet (Fin n) (Fin r))
    (hξ : ξ ∈ grassmannHorizontalSubspace Φ) :
    HasDerivAt (fun t : ℝ ↦ stiefelQRRetraction Φ (t • ξ)) ξ 0 :=
  hasDerivAt_stiefelQRRetraction hΦ
    (mem_stiefelTangentSubspace_of_mem_grassmannHorizontalSubspace hξ)

end ThinQRAndRetraction

end Papers.arxiv_2401_01290
