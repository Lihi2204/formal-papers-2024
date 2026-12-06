module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Zhang, Shangyou Zhang, "Convergent
   finite elements on arbitrary meshes, the WG method", arXiv:2407.19382,
   https://arxiv.org/abs/2407.19382. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19382.SpaceAndWeakGrad
public import Papers.arxiv_2407_19382.ReferenceElement
public import Papers.arxiv_2407_19382.AffineSimplexBridge
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Gradient Control and Unique Solvability of the Discrete WG System (Lemmas 2.1 and 2.2)

This module formalizes Lemma 2.1 and Lemma 2.2 (unique solvability of the finite
element equation `(2.5)`) from Section 2 of Ran Zhang and Shangyou Zhang,
*Convergent finite elements on arbitrary meshes, the WG method* (`arXiv:2407.19382`).

## Main declarations

* `Papers.arxiv_2407_19382.HasLocalWeakGradControl`,
  `Papers.arxiv_2407_19382.hasLocalWeakGradControl_of_subspace_scs`,
  `Papers.arxiv_2407_19382.refSimplex_hasLocalWeakGradControl`,
  `Papers.arxiv_2407_19382.HasWeakGradGradientBound`,
  `Papers.arxiv_2407_19382.lemma_2_1_grad_bound_of_uniform_local`:
  subspace strengthened Cauchy–Schwarz bridge from `ReferenceElement.lean` (`(2.7)`) and
  elementwise-to-global gradient control `‖∇ v_0‖_0 ≤ C ‖∇_w v_h‖_0` (`(2.6)`).
* `Papers.arxiv_2407_19382.boundary_eq_scalarTrace_of_weakGrad_eq_zero`,
  `Papers.arxiv_2407_19382.CellFaceWalk`,
  `Papers.arxiv_2407_19382.eq_zero_of_weakGrad_eq_zero`:
  kernel injectivity `∇_w u_h = 0 → u_h = 0` chained directly from Lemma 2.1, local normal-trace
  test functions (`(2.3)`), piecewise constancy, and boundary vanishing.
* `Papers.arxiv_2407_19382.wgBilinOperator`,
  `Papers.arxiv_2407_19382.lemma_2_2_existsUnique_isWGSolution`:
  unique solvability `∃! u_h ∈ V_h, IsWGSolution ... f u_h` of the square finite-dimensional WG
  linear system `(2.5)` (Lemma 2.2).
* `Papers.arxiv_2407_19382.hasLocalWeakGradControl_of_affine_simplex_mesh`,
  `Papers.arxiv_2407_19382.lemma_2_1_grad_bound_of_affine_simplex_mesh`,
  `Papers.arxiv_2407_19382.lemma_2_1_uniform_grad_bound_of_affine_simplex_meshes`,
  `Papers.arxiv_2407_19382.lemma_2_2_existsUnique_of_affine_simplex_mesh`:
  genuine affine-simplex change-of-variables bridge (`AffineSimplexBridge.lean`) from
  `refSimplexSCSConst_affine_matrix_bound` to `HasLocalWeakGradControl` and Lemma 2.1 with
  explicit mesh-size-independent `(d, k, κ₀)` constants on shape-regular affine simplex meshes,
  and unconditional Lemma 2.2 unique solvability on every finite non-degenerate affine simplex
  mesh (instantiated in `TwoTriangleMesh.lean`).

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 2):
  * Lemma 2.1, equations `(2.6)`–`(2.9)` (`max_angle.tex:222-271`): `HasLocalWeakGradControl`,
    `hasLocalWeakGradControl_of_subspace_scs`, `refSimplex_hasLocalWeakGradControl`,
    `HasWeakGradGradientBound`, `lemma_2_1_grad_bound_of_uniform_local`,
    `hasLocalWeakGradControl_of_affine_simplex_mesh`,
    `lemma_2_1_grad_bound_of_affine_simplex_mesh`,
    `lemma_2_1_uniform_grad_bound_of_affine_simplex_meshes`.
  * Lemma 2.2 (`max_angle.tex:273-293`): `boundary_eq_scalarTrace_of_weakGrad_eq_zero`,
    `eq_zero_of_weakGrad_eq_zero`, `lemma_2_2_existsUnique_isWGSolution`,
    `lemma_2_2_existsUnique_of_affine_simplex_mesh`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the elementwise inequality `(2.9)` in the
proof of Lemma 2.1 on degenerate simplices and its shape-regular condition-number repair.
-/

public section

noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2407_19382

/-! ### 1. Gradient Control by the Weak Gradient (Lemma 2.1, `(2.6)`) -/

section Lemma21

variable {Cell Face : Type*} [Fintype Face] [DecidableEq Face]
variable {L2Cell : Cell → Type*} [∀ T, NormedAddCommGroup (L2Cell T)]
  [∀ T, InnerProductSpace ℝ (L2Cell T)]
variable {L2Vec : Cell → Type*} [∀ T, NormedAddCommGroup (L2Vec T)]
  [∀ T, InnerProductSpace ℝ (L2Vec T)]
variable {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
  [∀ e, InnerProductSpace ℝ (L2Face e)]
variable {PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T)}
variable {PK1Vec : ∀ T : Cell, Submodule ℝ (L2Vec T)}
variable {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}

/-- Elementwise strengthened Cauchy–Schwarz control
`(1 - γ) * ‖∇ v_0‖_T^2 ≤ ‖∇_w v_h‖_T^2` (`(2.7)` / `(2.9)`). -/
def HasLocalWeakGradControl [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (γ : ℝ) : Prop :=
  ∀ (v : WGSpace M PKCell PK1Face) (T : Cell),
    (1 - γ) * ‖gradOp T (v.1 T)‖ ^ 2 ≤
      ‖(weakGradLM M divOp normalTrace v T : L2Vec T)‖ ^ 2

theorem hasLocalWeakGradControl_iff [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {γ : ℝ} :
    HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
        M gradOp divOp normalTrace γ ↔
      ∀ (v : WGSpace M PKCell PK1Face) (T : Cell),
        (1 - γ) * ‖gradOp T (v.1 T)‖ ^ 2 ≤
          ‖(weakGradLM M divOp normalTrace v T : L2Vec T)‖ ^ 2 :=
  Iff.rfl

/-- **Subspace strengthened Cauchy–Schwarz bridge**: if on every cell `T`,
`∇ v_0|_T ∈ V_1(T)` and `∇_w v_h|_T - ∇ v_0|_T ∈ V_2(T)` satisfy
`(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` uniformly over `T`, then
`HasLocalWeakGradControl` holds with constant `γ`. -/
theorem hasLocalWeakGradControl_of_subspace_scs [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (V1 V2 : ∀ T : Cell, Submodule ℝ (L2Vec T))
    (hV1 : ∀ (v : WGSpace M PKCell PK1Face) (T : Cell), gradOp T (v.1 T) ∈ V1 T)
    (hV2 : ∀ (v : WGSpace M PKCell PK1Face) (T : Cell),
      (localWeakGrad M divOp normalTrace v T : L2Vec T) - gradOp T (v.1 T) ∈ V2 T)
    {γ : ℝ}
    (hSCS : ∀ (T : Cell) (p : L2Vec T), p ∈ V1 T → ∀ (w : L2Vec T), w ∈ V2 T →
      (1 - γ) * ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2) :
    HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace γ := by
  intro v T
  have hsum :
      gradOp T (v.1 T) +
        ((localWeakGrad M divOp normalTrace v T : L2Vec T) - gradOp T (v.1 T)) =
      (weakGradLM M divOp normalTrace v T : L2Vec T) := by
    rw [weakGradLM_apply]
    abel
  have hbound := hSCS T (gradOp T (v.1 T)) (hV1 v T)
    ((localWeakGrad M divOp normalTrace v T : L2Vec T) - gradOp T (v.1 T)) (hV2 v T)
  rwa [hsum] at hbound

/-- Single-cell mesh representing the unit reference simplex `\hat T_d` with `d + 1` faces. -/
def refSimplexMesh (d : ℕ) : HybridHighOrder.PolytopalMesh Unit (Fin (d + 1)) where
  interiorFaces := ∅
  cellFaces _ := Finset.univ
  cellDiam _ := 1
  faceDiam _ := 1
  cellDiam_pos _ := zero_lt_one
  faceDiam_pos _ := zero_lt_one

/-- **Reference-simplex local weak-gradient control (`(2.7)`)**: on the unit reference
simplex `\hat T_d` with vector space `RefSimplexPolyVec d k`,
`exists_refSimplex_strengthened_cauchy_schwarz` from `ReferenceElement.lean` immediately yields
`HasLocalWeakGradControl` for some `γ ∈ [0, 1)`. -/
theorem refSimplex_hasLocalWeakGradControl (d k : ℕ)
    {L2Cell : Unit → Type*} [∀ T, NormedAddCommGroup (L2Cell T)]
    [∀ T, InnerProductSpace ℝ (L2Cell T)]
    {L2Face : Fin (d + 1) → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
    [∀ e, InnerProductSpace ℝ (L2Face e)]
    {PKCell : ∀ T : Unit, Submodule ℝ (L2Cell T)}
    {PK1Face : ∀ e : Fin (d + 1), Submodule ℝ (L2Face e)}
    (gradOp : ∀ T : Unit, PKCell T →ₗ[ℝ] RefSimplexPolyVec d k)
    (divOp : ∀ T : Unit, (⊤ : Submodule ℝ (RefSimplexPolyVec d k)) →ₗ[ℝ] L2Cell T)
    (normalTrace : Unit → ∀ e : Fin (d + 1),
      (⊤ : Submodule ℝ (RefSimplexPolyVec d k)) →ₗ[ℝ] L2Face e)
    (hV1 : ∀ v : WGSpace (refSimplexMesh d) PKCell PK1Face,
      gradOp () (v.1 ()) ∈ refGradSubspace d k)
    (hV2 : ∀ v : WGSpace (refSimplexMesh d) PKCell PK1Face,
      (localWeakGrad (refSimplexMesh d) divOp normalTrace v () : RefSimplexPolyVec d k) -
        gradOp () (v.1 ()) ∈ refJumpWeakGradSubspace d k) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
        (refSimplexMesh d) gradOp divOp normalTrace γ := by
  obtain ⟨γ, h0, h1, hscs⟩ := exists_refSimplex_strengthened_cauchy_schwarz d k
  refine ⟨γ, h0, h1, ?_⟩
  exact hasLocalWeakGradControl_of_subspace_scs (refSimplexMesh d) gradOp divOp normalTrace
    (fun _ ↦ refGradSubspace d k) (fun _ ↦ refJumpWeakGradSubspace d k)
    (fun v _ ↦ hV1 v) (fun v _ ↦ hV2 v) (fun _ p hp w hw ↦ hscs p hp w hw)

/-- Global weak-gradient control `‖∇ v_0‖_0 ≤ C ‖∇_w v_h‖_0` from Lemma 2.1
(`(2.6)`). -/
def HasWeakGradGradientBound [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (C : ℝ) : Prop :=
  0 < C ∧ ∀ v : WGSpace M PKCell PK1Face,
    FiniteElement.brokenNorm (fun T ↦ gradOp T (v.1 T)) ≤
      C * FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T))

theorem hasWeakGradGradientBound_iff [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {C : ℝ} :
    HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
        M gradOp divOp normalTrace C ↔
      0 < C ∧ ∀ v : WGSpace M PKCell PK1Face,
        FiniteElement.brokenNorm (fun T ↦ gradOp T (v.1 T)) ≤
          C * FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) :=
  Iff.rfl

theorem HasWeakGradGradientBound.pos [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {C : ℝ}
    (h : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C) :
    0 < C := h.1

theorem HasWeakGradGradientBound.le [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {C : ℝ}
    (h : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C)
    (v : WGSpace M PKCell PK1Face) :
    FiniteElement.brokenNorm (fun T ↦ gradOp T (v.1 T)) ≤
      C * FiniteElement.brokenNorm (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) :=
  h.2 v

/-- **Lemma 2.1 (`(2.6)`)** (global summation step): if the elementwise inequality
`(1 - γ) * ‖∇ v_0‖_T^2 ≤ ‖∇_w v_h‖_T^2` holds with `γ < 1`, then summing over all
`T ∈ \mathcal{T}_h` yields `‖∇ v_0‖_0 ≤ (1 - γ)^{-1/2} ‖∇_w v_h‖_0`. -/
theorem lemma_2_1_grad_bound_of_uniform_local [Fintype Cell]
    [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    {γ : ℝ} (hγ : γ < 1)
    (hloc : HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace γ) :
    HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace (1 / Real.sqrt (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hsqrt_pos : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  refine ⟨one_div_pos.mpr hsqrt_pos, fun v ↦ ?_⟩
  have hsum :
      (1 - γ) * FiniteElement.brokenNormSq (fun T ↦ gradOp T (v.1 T)) ≤
        FiniteElement.brokenNormSq
          (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T)) := by
    rw [FiniteElement.brokenNormSq_def, FiniteElement.brokenNormSq_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ ↦ hloc v T
  have hsq_le :
      FiniteElement.brokenNormSq (fun T ↦ gradOp T (v.1 T)) ≤
        (1 / Real.sqrt (1 - γ) *
          FiniteElement.brokenNorm
            (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T))) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt h1γ.le, FiniteElement.sq_brokenNorm,
      inv_mul_eq_div, le_div_iff₀ h1γ, mul_comm]
    exact hsum
  rw [FiniteElement.brokenNorm_def]
  exact (Real.sqrt_le_sqrt hsq_le).trans
    (le_of_eq (Real.sqrt_sq (mul_nonneg (one_div_nonneg.mpr hsqrt_pos.le)
      (FiniteElement.brokenNorm_nonneg _))))

/-- Corollary of Lemma 2.1: if `‖∇ v_0‖_0 ≤ C ‖∇_w v_h‖_0` holds and
`∇_w v_h = 0`, then `∇ v_0 = 0` on every element `T`. -/
theorem gradOp_eq_zero_of_weakGrad_eq_zero [Fintype Cell]
    [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    {C : ℝ}
    (hBound : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C)
    {v : WGSpace M PKCell PK1Face}
    (hw : weakGradLM M divOp normalTrace v = 0) (T : Cell) :
    gradOp T (v.1 T) = 0 := by
  have hzero_vec : (fun T' ↦ (weakGradLM M divOp normalTrace v T' : L2Vec T')) = 0 := by
    ext T'
    rw [hw]
    rfl
  have hle : FiniteElement.brokenNorm (fun T' ↦ gradOp T' (v.1 T')) ≤ 0 := by
    have h1 := hBound.2 v
    rw [hzero_vec, FiniteElement.brokenNorm_zero, mul_zero] at h1
    exact h1
  have hnorm0 : FiniteElement.brokenNorm (fun T' ↦ gradOp T' (v.1 T')) = 0 :=
    le_antisymm hle (FiniteElement.brokenNorm_nonneg _)
  exact congrFun (FiniteElement.brokenNorm_eq_zero_iff.mp hnorm0) T

end Lemma21

/-! ### 2. Kernel Injectivity of `∇_w` and Unique Solvability (Lemma 2.2) -/

section Lemma22

variable {Cell Face : Type*} [Fintype Face] [DecidableEq Face]
variable {L2Cell : Cell → Type*} [∀ T, NormedAddCommGroup (L2Cell T)]
  [∀ T, InnerProductSpace ℝ (L2Cell T)]
variable {L2Vec : Cell → Type*} [∀ T, NormedAddCommGroup (L2Vec T)]
  [∀ T, InnerProductSpace ℝ (L2Vec T)]
variable {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
  [∀ e, InnerProductSpace ℝ (L2Face e)]
variable {PKCell : ∀ T : Cell, Submodule ℝ (L2Cell T)}
variable {PK1Vec : ∀ T : Cell, Submodule ℝ (L2Vec T)}
variable {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}

/-- Face-sharing adjacency walk between mesh cells `T₁` and `T₂`. -/
inductive CellFaceWalk (M : HybridHighOrder.PolytopalMesh Cell Face) : Cell → Cell → Prop
  | refl (T : Cell) : CellFaceWalk M T T
  | step {T₁ T₂ T₃ : Cell} {e : Face}
      (he₁ : e ∈ M.cellFaces T₁) (he₂ : e ∈ M.cellFaces T₂)
      (rest : CellFaceWalk M T₂ T₃) : CellFaceWalk M T₁ T₃

/-- Face-jump vanishing in the proof of Lemma 2.2 (lines 282–288 of `max_angle.tex`):
if `∇_w u_h = 0` and `∇ u_0 = 0` on `T`, testing `(2.3)` with `q ∈ [P_{k+1}(T)]^d`
whose normal trace equals `u_b - u_0` on `e` and `0` on `∂T \ {e}` yields `u_b = u_0` on `e`. -/
theorem boundary_eq_scalarTrace_of_weakGrad_eq_zero [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hNormalLift : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ g : L2Face e,
      g ∈ PK1Face e → ∃ q : PK1Vec T,
        normalTrace T e q = g ∧ ∀ e' ∈ M.cellFaces T, e' ≠ e → normalTrace T e' q = 0)
    {u : WGSpace M PKCell PK1Face}
    (hw : weakGradLM M divOp normalTrace u = 0)
    (hgrad : ∀ T : Cell, gradOp T (u.1 T) = 0)
    (T : Cell) {e : Face} (he : e ∈ M.cellFaces T) :
    (u.2.1 e : L2Face e) = scalarTrace T e (u.1 T) := by
  let diff : L2Face e := (u.2.1 e : L2Face e) - scalarTrace T e (u.1 T)
  have hdiff_mem : diff ∈ PK1Face e :=
    Submodule.sub_mem (PK1Face e) (u.2.1 e).2 (hScalarMem T e he (u.1 T))
  obtain ⟨q, hqe, hqother⟩ := hNormalLift T e he diff hdiff_mem
  have hibp := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace hIBP u T q
  have hwg0 : (localWeakGrad M divOp normalTrace u T : L2Vec T) = 0 := by
    have h1 := congrFun hw T
    simp only [weakGradLM_apply, Pi.zero_apply] at h1
    simp [h1]
  rw [hwg0, hgrad T, sub_self, inner_zero_left] at hibp
  have hsum :
      ∑ e' ∈ M.cellFaces T,
        ⟪(u.2.1 e' : L2Face e') - scalarTrace T e' (u.1 T), normalTrace T e' q⟫_ℝ =
      ⟪diff, diff⟫_ℝ := by
    rw [Finset.sum_eq_single e]
    · simp [diff, hqe]
    · intro e' he' hne
      rw [hqother e' he' hne, inner_zero_right]
    · intro hnot
      exact absurd he hnot
  rw [hsum, eq_comm, inner_self_eq_zero] at hibp
  exact sub_eq_zero.mp hibp

/-- Global kernel injectivity `∇_w u_h = 0 → u_h = 0` from Lemma 2.2 (lines 280–292 of
`max_angle.tex`): chained directly from Lemma 2.1 (`gradOp_eq_zero_of_weakGrad_eq_zero`),
face-jump vanishing (`boundary_eq_scalarTrace_of_weakGrad_eq_zero`), piecewise constancy,
domain face-adjacency connectivity to `∂Ω`, and `u_b|_{∂Ω} = 0`. -/
theorem eq_zero_of_weakGrad_eq_zero [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    {C : ℝ}
    (hBound : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hNormalLift : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ g : L2Face e,
      g ∈ PK1Face e → ∃ q : PK1Vec T,
        normalTrace T e q = g ∧ ∀ e' ∈ M.cellFaces T, e' ≠ e → normalTrace T e' q = 0)
    (oneCell : ∀ T : Cell, L2Cell T)
    (oneFace : ∀ e : Face, L2Face e)
    (honeFace_ne : ∀ e : Face, oneFace e ≠ 0)
    (hGradConst : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = 0 → ∃ c : ℝ, (p : L2Cell T) = c • oneCell T)
    (hTraceConst : ∀ (T : Cell) (e : Face) (p : PKCell T) (c : ℝ),
      e ∈ M.cellFaces T → (p : L2Cell T) = c • oneCell T →
      scalarTrace T e p = c • oneFace e)
    (hReachBdry : ∀ T : Cell,
      ∃ (T_end : Cell) (e_b : Face),
        CellFaceWalk M T T_end ∧ e_b ∈ M.cellFaces T_end ∧ e_b ∈ M.boundaryFaces)
    (hFaceCover : ∀ e : Face, e ∉ M.boundaryFaces → ∃ T : Cell, e ∈ M.cellFaces T)
    {u : WGSpace M PKCell PK1Face}
    (hw : weakGradLM M divOp normalTrace u = 0) :
    u = 0 := by
  have hGradZero : ∀ T : Cell, gradOp T (u.1 T) = 0 :=
    gradOp_eq_zero_of_weakGrad_eq_zero hBound hw
  have hJump : ∀ (T : Cell), ∀ e ∈ M.cellFaces T,
      (u.2.1 e : L2Face e) = scalarTrace T e (u.1 T) :=
    fun T _ he ↦ boundary_eq_scalarTrace_of_weakGrad_eq_zero M gradOp divOp scalarTrace
      normalTrace hIBP hScalarMem hNormalLift hw hGradZero T he
  have hcell_const : ∀ T : Cell, ∃ c : ℝ, (u.1 T : L2Cell T) = c • oneCell T :=
    fun T ↦ hGradConst T (u.1 T) (hGradZero T)
  have hadj_eq : ∀ (T₁ T₂ : Cell) (e : Face),
      e ∈ M.cellFaces T₁ → e ∈ M.cellFaces T₂ →
      (u.1 T₂ : L2Cell T₂) = 0 → (u.1 T₁ : L2Cell T₁) = 0 := by
    intro T₁ T₂ e he₁ he₂ hT₂
    obtain ⟨c₁, hc₁⟩ := hcell_const T₁
    have htr₂ : scalarTrace T₂ e (u.1 T₂) = 0 := by
      have h0 := hTraceConst T₂ e (u.1 T₂) 0 he₂ (by simpa using hT₂)
      simpa using h0
    have htr₁ : scalarTrace T₁ e (u.1 T₁) = c₁ • oneFace e :=
      hTraceConst T₁ e (u.1 T₁) c₁ he₁ hc₁
    have heq_b : scalarTrace T₁ e (u.1 T₁) = scalarTrace T₂ e (u.1 T₂) := by
      rw [← hJump T₁ e he₁, ← hJump T₂ e he₂]
    rw [htr₁, htr₂, smul_eq_zero] at heq_b
    rcases heq_b with rfl | h0
    · simpa using hc₁
    · exact absurd h0 (honeFace_ne e)
  have hwalk_zero : ∀ {T₁ T₂ : Cell},
      CellFaceWalk M T₁ T₂ → (u.1 T₂ : L2Cell T₂) = 0 →
        (u.1 T₁ : L2Cell T₁) = 0 := by
    intro T₁ T₂ hwalk
    induction hwalk with
    | refl _ => exact id
    | step he₁ he₂ _ ih => exact fun hT₃ ↦ hadj_eq _ _ _ he₁ he₂ (ih hT₃)
  have hu1_zero : ∀ T : Cell, u.1 T = 0 := by
    intro T
    apply Subtype.ext
    obtain ⟨T_end, e_b, hwalk, heb_face, heb_bdry⟩ := hReachBdry T
    have hend_zero : (u.1 T_end : L2Cell T_end) = 0 := by
      obtain ⟨c_end, hc_end⟩ := hcell_const T_end
      have htr_end := hTraceConst T_end e_b (u.1 T_end) c_end heb_face hc_end
      have hb0 : (u.2.1 e_b : L2Face e_b) = 0 :=
        congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp u.2.property) e_b heb_bdry)
      rw [← hJump T_end e_b heb_face, hb0, eq_comm, smul_eq_zero] at htr_end
      rcases htr_end with rfl | h0
      · simpa using hc_end
      · exact absurd h0 (honeFace_ne e_b)
    exact hwalk_zero hwalk hend_zero
  have hu2_zero : u.2 = 0 := by
    apply Subtype.ext
    funext e
    apply Subtype.ext
    by_cases heb : e ∈ M.boundaryFaces
    · exact congrArg Subtype.val ((mem_wgBoundarySubmodule_iff.mp u.2.property) e heb)
    · obtain ⟨T, heT⟩ := hFaceCover e heb
      rw [hJump T e heT, hu1_zero T, map_zero]
      rfl
  ext <;> simp [hu1_zero, hu2_zero]

theorem wgBilinForm_add_right [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u v₁ v₂ : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace u (v₁ + v₂) =
      wgBilinForm M divOp normalTrace u v₁ + wgBilinForm M divOp normalTrace u v₂ := by
  simp only [wgBilinForm_def, map_add, Pi.add_apply, Submodule.coe_add]
  exact FiniteElement.brokenInner_add_right
    (fun T ↦ (weakGradLM M divOp normalTrace u T : L2Vec T))
    (fun T ↦ (weakGradLM M divOp normalTrace v₁ T : L2Vec T))
    (fun T ↦ (weakGradLM M divOp normalTrace v₂ T : L2Vec T))

theorem wgBilinForm_smul_right [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (c : ℝ) (u v : WGSpace M PKCell PK1Face) :
    wgBilinForm M divOp normalTrace u (c • v) =
      c * wgBilinForm M divOp normalTrace u v := by
  simp only [wgBilinForm_def, map_smul, Pi.smul_apply, SetLike.val_smul]
  exact FiniteElement.brokenInner_smul_right c
    (fun T ↦ (weakGradLM M divOp normalTrace u T : L2Vec T))
    (fun T ↦ (weakGradLM M divOp normalTrace v T : L2Vec T))

/-- Linear operator `A : V_h →ₗ[ℝ] (V_h →ₗ[ℝ] ℝ)` representing the symmetric bilinear
form `a_h(u_h, v_h) = (∇_w u_h, ∇_w v_h)_0` of `(2.5)`. -/
def wgBilinOperator [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e) :
    WGSpace M PKCell PK1Face →ₗ[ℝ] (WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun v ↦ wgBilinForm M divOp normalTrace u v
      map_add' := fun v₁ v₂ ↦ wgBilinForm_add_right M divOp normalTrace u v₁ v₂
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        exact wgBilinForm_smul_right M divOp normalTrace c u v }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    exact wgBilinForm_add_left M divOp normalTrace u₁ u₂ v
  map_smul' c u := by
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact wgBilinForm_smul_left M divOp normalTrace c u v

@[simp]
theorem wgBilinOperator_apply [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    (u v : WGSpace M PKCell PK1Face) :
    wgBilinOperator (PKCell := PKCell) (PK1Face := PK1Face) M divOp normalTrace u v =
      wgBilinForm M divOp normalTrace u v := by rfl

/-- Injectivity of `wgBilinOperator` from `ker(∇_w) = {0}`. -/
theorem wgBilinOperator_injective [Fintype Cell] [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    {M : HybridHighOrder.PolytopalMesh Cell Face}
    {divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T}
    {normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e}
    (hKer : ∀ u : WGSpace M PKCell PK1Face, weakGradLM M divOp normalTrace u = 0 → u = 0) :
    Function.Injective (wgBilinOperator (PKCell := PKCell) (PK1Face := PK1Face)
      M divOp normalTrace) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have huu : wgBilinForm M divOp normalTrace u u = 0 := by
    have h0 := congrArg (fun g : WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ ↦ g u) hu
    simpa using h0
  exact hKer u ((wgBilinForm_self_eq_zero_iff M divOp normalTrace u).mp huu)

/-- **Lemma 2.2 (Unique solvability of `(2.5)`)**: chained directly from Lemma 2.1
(`HasWeakGradGradientBound`, `(2.6)`), kernel injectivity (`eq_zero_of_weakGrad_eq_zero`),
and finite-dimensional rank-nullity, the discrete Poisson system
`(∇_w u_h, ∇_w v_h)_0 = (f, v_h)_0` (`IsWGSolution`) has a unique solution `u_h ∈ V_h` for
every right-hand side `f`. -/
theorem lemma_2_2_existsUnique_isWGSolution [Fintype Cell]
    [∀ T, FiniteDimensional ℝ (PKCell T)]
    [∀ e, FiniteDimensional ℝ (PK1Face e)]
    [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    {C : ℝ}
    (hBound : HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace C)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hNormalLift : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ g : L2Face e,
      g ∈ PK1Face e → ∃ q : PK1Vec T,
        normalTrace T e q = g ∧ ∀ e' ∈ M.cellFaces T, e' ≠ e → normalTrace T e' q = 0)
    (oneCell : ∀ T : Cell, L2Cell T)
    (oneFace : ∀ e : Face, L2Face e)
    (honeFace_ne : ∀ e : Face, oneFace e ≠ 0)
    (hGradConst : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = 0 → ∃ c : ℝ, (p : L2Cell T) = c • oneCell T)
    (hTraceConst : ∀ (T : Cell) (e : Face) (p : PKCell T) (c : ℝ),
      e ∈ M.cellFaces T → (p : L2Cell T) = c • oneCell T →
      scalarTrace T e p = c • oneFace e)
    (hReachBdry : ∀ T : Cell,
      ∃ (T_end : Cell) (e_b : Face),
        CellFaceWalk M T T_end ∧ e_b ∈ M.cellFaces T_end ∧ e_b ∈ M.boundaryFaces)
    (hFaceCover : ∀ e : Face, e ∉ M.boundaryFaces → ∃ T : Cell, e ∈ M.cellFaces T)
    (f : ∀ T : Cell, L2Cell T) :
    ∃! u_h : WGSpace M PKCell PK1Face, IsWGSolution M divOp normalTrace f u_h := by
  have hKer : ∀ u : WGSpace M PKCell PK1Face, weakGradLM M divOp normalTrace u = 0 → u = 0 :=
    fun _ hw ↦ eq_zero_of_weakGrad_eq_zero M gradOp divOp scalarTrace normalTrace
      hBound hIBP hScalarMem hNormalLift oneCell oneFace honeFace_ne
      hGradConst hTraceConst hReachBdry hFaceCover hw
  let A := wgBilinOperator (PKCell := PKCell) (PK1Face := PK1Face) M divOp normalTrace
  have hinj : Function.Injective A := wgBilinOperator_injective hKer
  have hfin_range : Module.finrank ℝ (LinearMap.range A) =
      Module.finrank ℝ (WGSpace M PKCell PK1Face) :=
    LinearMap.finrank_range_of_inj hinj
  have hfin_dual : Module.finrank ℝ (WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ) =
      Module.finrank ℝ (WGSpace M PKCell PK1Face) :=
    Subspace.dual_finrank_eq
  have htop : LinearMap.range A = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hfin_range.trans hfin_dual.symm)
  let rhs : WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ wgRhs M PKCell PK1Face f v
      map_add' := fun v₁ v₂ ↦ by
        simp only [wgRhs_def, Prod.fst_add, Pi.add_apply, Submodule.coe_add]
        exact FiniteElement.brokenInner_add_right f
          (fun T ↦ (v₁.1 T : L2Cell T)) (fun T ↦ (v₂.1 T : L2Cell T))
      map_smul' := fun c v ↦ by
        simp only [wgRhs_def, Prod.smul_fst, Pi.smul_apply, SetLike.val_smul,
          RingHom.id_apply, smul_eq_mul]
        exact FiniteElement.brokenInner_smul_right c f (fun T ↦ (v.1 T : L2Cell T)) }
  have hmem : rhs ∈ LinearMap.range A := htop ▸ Submodule.mem_top
  obtain ⟨u_h, hu_h⟩ := hmem
  refine ⟨u_h, ?_, ?_⟩
  · dsimp only
    rw [isWGSolution_iff]
    intro v
    have hv := congrArg (fun g : WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ ↦ g v) hu_h
    simpa [A, rhs] using hv
  · intro u' hu'
    rw [isWGSolution_iff] at hu'
    apply hinj
    refine LinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun g : WGSpace M PKCell PK1Face →ₗ[ℝ] ℝ ↦ g v) hu_h
    have hv' : wgBilinForm M divOp normalTrace u_h v = wgRhs M PKCell PK1Face f v := by
      simpa [A, rhs] using hv
    simp only [A, wgBilinOperator_apply, hu' v, hv']

/-- Corollary of Lemma 2.1 and Lemma 2.2 under uniform elementwise weak-gradient control
`HasLocalWeakGradControl`. -/
theorem lemma_2_2_existsUnique_of_uniform_local [Fintype Cell]
    [∀ T, FiniteDimensional ℝ (PKCell T)]
    [∀ e, FiniteDimensional ℝ (PK1Face e)]
    [∀ T, FiniteDimensional ℝ (PK1Vec T)]
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] L2Vec T)
    (divOp : ∀ T : Cell, PK1Vec T →ₗ[ℝ] L2Cell T)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face, PK1Vec T →ₗ[ℝ] L2Face e)
    {γ : ℝ} (hγ : γ < 1)
    (hloc : HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace γ)
    (hIBP : ∀ (T : Cell) (p : PKCell T) (q : PK1Vec T),
      ⟪gradOp T p, (q : L2Vec T)⟫_ℝ + ⟪(p : L2Cell T), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hNormalLift : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ g : L2Face e,
      g ∈ PK1Face e → ∃ q : PK1Vec T,
        normalTrace T e q = g ∧ ∀ e' ∈ M.cellFaces T, e' ≠ e → normalTrace T e' q = 0)
    (oneCell : ∀ T : Cell, L2Cell T)
    (oneFace : ∀ e : Face, L2Face e)
    (honeFace_ne : ∀ e : Face, oneFace e ≠ 0)
    (hGradConst : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = 0 → ∃ c : ℝ, (p : L2Cell T) = c • oneCell T)
    (hTraceConst : ∀ (T : Cell) (e : Face) (p : PKCell T) (c : ℝ),
      e ∈ M.cellFaces T → (p : L2Cell T) = c • oneCell T →
      scalarTrace T e p = c • oneFace e)
    (hReachBdry : ∀ T : Cell,
      ∃ (T_end : Cell) (e_b : Face),
        CellFaceWalk M T T_end ∧ e_b ∈ M.cellFaces T_end ∧ e_b ∈ M.boundaryFaces)
    (hFaceCover : ∀ e : Face, e ∉ M.boundaryFaces → ∃ T : Cell, e ∈ M.cellFaces T)
    (f : ∀ T : Cell, L2Cell T) :
    ∃! u_h : WGSpace M PKCell PK1Face, IsWGSolution M divOp normalTrace f u_h :=
  lemma_2_2_existsUnique_isWGSolution M gradOp divOp scalarTrace normalTrace
    (lemma_2_1_grad_bound_of_uniform_local M gradOp divOp normalTrace hγ hloc)
    hIBP hScalarMem hNormalLift oneCell oneFace honeFace_ne hGradConst hTraceConst
    hReachBdry hFaceCover f

end Lemma22

/-! ### 3. Affine Simplex Mesh Bridge (`(2.7)`–`(2.9)`) -/

section AffineSimplexBridge

/-- Lower bound `0 ≤ 1 - (1 - γ₀) / (max κ₀ 1)^2` for the mesh-size-independent local
weak-gradient control constant on shape-regular affine simplex meshes. -/
theorem affineSimplexLocalGamma_nonneg (d k : ℕ) (κ₀ : ℝ) :
    0 ≤ 1 - (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2 := by
  have h1γ₀_le : 1 - refSimplexSCSConst d k ≤ 1 := by
    linarith [refSimplexSCSConst_nonneg d k]
  have hK1 : 1 ≤ max κ₀ 1 := le_max_right κ₀ 1
  have hK2 : 1 ≤ (max κ₀ 1) ^ 2 := by nlinarith
  have hfrac_le : (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h1γ₀_le.trans hK2
  linarith

/-- Strict upper bound `1 - (1 - γ₀) / (max κ₀ 1)^2 < 1` for the mesh-size-independent
local weak-gradient control constant on shape-regular affine simplex meshes. -/
theorem affineSimplexLocalGamma_lt_one (d k : ℕ) (κ₀ : ℝ) :
    1 - (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2 < 1 := by
  have h1γ₀_pos : 0 < 1 - refSimplexSCSConst d k :=
    sub_pos.mpr (refSimplexSCSConst_lt_one d k)
  have hKpos : 0 < max κ₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right κ₀ 1)
  have hfrac_pos : 0 < (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2 :=
    div_pos h1γ₀_pos (pow_pos hKpos 2)
  linarith

/-- **Affine-simplex bridge to `HasLocalWeakGradControl`**: on any mesh of affine simplices
`T = B_T(\hat T_d) + b_T` satisfying a uniform condition-number bound
`‖(B_Tᵀ)⁻¹‖ ‖B_Tᵀ‖ ≤ κ₀` and Piola normal-trace preservation,
`refSimplexSCSConst_affine_matrix_bound` combined with Lebesgue change-of-variables proves
`HasLocalWeakGradControl` for the explicit mesh-size-independent constant
`γ(d, k, κ₀) = 1 - (1 - refSimplexSCSConst d k) / (max κ₀ 1)^2 < 1`. -/
theorem hasLocalWeakGradControl_of_affine_simplex_mesh
    {Cell Face : Type*} [Fintype Face] [DecidableEq Face]
    {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
    [∀ e, InnerProductSpace ℝ (L2Face e)]
    {d k : ℕ}
    (B : Cell → (EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (b : Cell → (Fin d → ℝ))
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    {PKCell : ∀ T : Cell, Submodule ℝ (PhysicalSimplexPolyScalar (B T) (b T) k)}
    {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] PhysicalSimplexPolyVec (B T) (b T) k)
    (divOp : ∀ T : Cell,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ]
        PhysicalSimplexPolyScalar (B T) (b T) k)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ] L2Face e)
    (hGrad : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = physSimplexGrad (B T) (b T) p.1)
    (hIBP : ∀ (T : Cell) (p : PKCell T)
      (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k))),
      ⟪gradOp T p, (q : PhysicalSimplexPolyVec (B T) (b T) k)⟫_ℝ +
          ⟪(p.1 : PhysicalSimplexPolyScalar (B T) (b T) k), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hNormalVanish : ∀ (T : Cell) (q_hat : RefSimplexPolyVec d k),
      q_hat ∈ refFaceNormalVanishingSubspace d k →
      ∀ e ∈ M.cellFaces T,
        normalTrace T e
          ⟨pushforwardVec (B T) (b T) k (refPolyVecLinearEquiv (B T) q_hat), trivial⟩ = 0)
    {κ₀ : ℝ} (_hκ₀ : 0 < κ₀)
    (hCond : ∀ T : Cell,
      ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
        ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖ ≤ κ₀) :
    HasLocalWeakGradControl (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace
      (1 - (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2) := by
  let γ₀ : ℝ := refSimplexSCSConst d k
  let K : ℝ := max κ₀ 1
  have hK1 : 1 ≤ K := le_max_right κ₀ 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have h1γ₀_pos : 0 < 1 - γ₀ := sub_pos.mpr (refSimplexSCSConst_lt_one d k)
  have hfrac_pos : 0 < (1 - γ₀) / K ^ 2 := div_pos h1γ₀_pos (pow_pos hKpos 2)
  intro v T
  let A_T := bTransposeEquiv (B T)
  let u_grad := gradOp T (v.1 T)
  let u_wg : PhysicalSimplexPolyVec (B T) (b T) k :=
    (localWeakGrad M divOp normalTrace v T : PhysicalSimplexPolyVec (B T) (b T) k)
  let p_hat : RefSimplexPolyVec d k :=
    refPolyVecLinearEquiv A_T (pullbackVec (B T) (b T) k u_grad)
  let w_hat : RefSimplexPolyVec d k :=
    refPolyVecLinearEquiv A_T (pullbackVec (B T) (b T) k (u_wg - u_grad))
  have hp_mem : p_hat ∈ refGradSubspace d k := by
    rw [mem_refGradSubspace_iff]
    refine ⟨affinePullbackMvPoly (B T) (b T) (v.1 T).1.poly.1,
      affinePullbackMvPoly_mem_restrictTotalDegree (B T) (b T) (v.1 T).1.poly.2, ?_⟩
    dsimp only [p_hat, A_T, u_grad]
    rw [hGrad T (v.1 T)]
    exact refPolyVecLinearEquiv_bTranspose_pullback_physSimplexGrad (B T) (b T) (v.1 T).1
  have hw_mem : w_hat ∈ refJumpWeakGradSubspace d k := by
    rw [mem_refJumpWeakGradSubspace_iff]
    intro q_hat hq_hat
    rw [inner_refPolyVecLinearEquiv_bTranspose]
    let q_T : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) :=
      ⟨pushforwardVec (B T) (b T) k (refPolyVecLinearEquiv (B T) q_hat), trivial⟩
    have hpull_q : refPolyVecLinearEquiv (B T) q_hat = pullbackVec (B T) (b T) k q_T.1 := by
      dsimp only [q_T]
      exact (pullbackVec_pushforwardVec (B T) (b T) k _).symm
    rw [hpull_q]
    have hdet_pos := abs_det_pos_of_linearEquiv (B T)
    have hinner := physicalVec_inner_eq_det_mul (B T) (b T) q_T.1 (u_wg - u_grad)
    have hibp := inner_localWeakGrad_sub_grad_eq M gradOp divOp scalarTrace normalTrace
      hIBP v T q_T
    have hibp0 : ⟪q_T.1, u_wg - u_grad⟫_ℝ = 0 := by
      rw [real_inner_comm]
      change ⟪(localWeakGrad M divOp normalTrace v T :
          PhysicalSimplexPolyVec (B T) (b T) k) - gradOp T (v.1 T), q_T.1⟫_ℝ = 0
      rw [hibp]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [hNormalVanish T q_hat hq_hat e he, inner_zero_right]
    rw [hibp0, eq_comm, mul_eq_zero] at hinner
    rcases hinner with hdet0 | h0
    · exact absurd hdet0 hdet_pos.ne'
    · exact h0
  have hbound := refSimplexSCSConst_affine_matrix_bound d k A_T.symm hp_mem hw_mem
  have hsum : p_hat + w_hat = refPolyVecLinearEquiv A_T (pullbackVec (B T) (b T) k u_wg) := by
    dsimp only [p_hat, w_hat]
    rw [← map_add, ← map_add, add_sub_cancel]
  have hp_canc : refPolyVecLinearEquiv A_T.symm p_hat = pullbackVec (B T) (b T) k u_grad := by
    rw [← symm_refPolyVecLinearEquiv]
    exact (refPolyVecLinearEquiv A_T).symm_apply_apply _
  have hpw_canc : refPolyVecLinearEquiv A_T.symm (p_hat + w_hat) =
      pullbackVec (B T) (b T) k u_wg := by
    rw [hsum, ← symm_refPolyVecLinearEquiv]
    exact (refPolyVecLinearEquiv A_T).symm_apply_apply _
  rw [hp_canc, hpw_canc] at hbound
  have hnorm_cond :
      ‖A_T.symm.toContinuousLinearMap‖ ^ 2 * ‖A_T.symm.symm.toContinuousLinearMap‖ ^ 2 ≤
        K ^ 2 := by
    have hc := (hCond T).trans (le_max_left κ₀ 1)
    have hmul : ‖A_T.symm.toContinuousLinearMap‖ * ‖A_T.toContinuousLinearMap‖ ≤ K := hc
    have hsq :
        (‖A_T.symm.toContinuousLinearMap‖ * ‖A_T.toContinuousLinearMap‖) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul 2
    simpa [mul_pow] using hsq
  have hconst_le :
      ‖A_T.symm.toContinuousLinearMap‖ ^ 2 * ‖A_T.symm.symm.toContinuousLinearMap‖ ^ 2 /
          (1 - γ₀) ≤ K ^ 2 / (1 - γ₀) :=
    div_le_div_of_nonneg_right hnorm_cond h1γ₀_pos.le
  have hbound2 :
      ‖pullbackVec (B T) (b T) k u_grad‖ ^ 2 ≤
        (K ^ 2 / (1 - γ₀)) * ‖pullbackVec (B T) (b T) k u_wg‖ ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg _))
  have hdet_nonneg :
      0 ≤ |LinearMap.det
        (B T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| :=
    abs_nonneg _
  have hmul_det := mul_le_mul_of_nonneg_left hbound2 hdet_nonneg
  rw [← norm_sq_physicalVec_eq_det_mul (B T) (b T) u_grad,
    show |LinearMap.det (B T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        ((K ^ 2 / (1 - γ₀)) * ‖pullbackVec (B T) (b T) k u_wg‖ ^ 2) =
      (K ^ 2 / (1 - γ₀)) *
        (|LinearMap.det (B T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
          ‖pullbackVec (B T) (b T) k u_wg‖ ^ 2) by ring,
    ← norm_sq_physicalVec_eq_det_mul (B T) (b T) u_wg] at hmul_det
  rw [sub_sub_cancel, weakGradLM_apply]
  change ((1 - γ₀) / K ^ 2) * ‖u_grad‖ ^ 2 ≤ ‖u_wg‖ ^ 2
  have hinv_le := mul_le_mul_of_nonneg_left hmul_det hfrac_pos.le
  have hcancel : (1 - γ₀) / K ^ 2 * (K ^ 2 / (1 - γ₀)) = 1 := by field_simp
  rwa [← mul_assoc, hcancel, one_mul] at hinv_le

/-- **Lemma 2.1 (`(2.6)`) on shape-regular affine simplex meshes**: chains
`hasLocalWeakGradControl_of_affine_simplex_mesh` with `lemma_2_1_grad_bound_of_uniform_local`
to obtain the explicit mesh-size-independent bound constant
`C(d, k, κ₀) = max κ₀ 1 / Real.sqrt (1 - refSimplexSCSConst d k)`. -/
theorem lemma_2_1_grad_bound_of_affine_simplex_mesh
    {Cell : Type*} [Fintype Cell] {Face : Type*} [Fintype Face] [DecidableEq Face]
    {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
    [∀ e, InnerProductSpace ℝ (L2Face e)]
    {d k : ℕ}
    (B : Cell → (EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (b : Cell → (Fin d → ℝ))
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    {PKCell : ∀ T : Cell, Submodule ℝ (PhysicalSimplexPolyScalar (B T) (b T) k)}
    {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] PhysicalSimplexPolyVec (B T) (b T) k)
    (divOp : ∀ T : Cell,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ]
        PhysicalSimplexPolyScalar (B T) (b T) k)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ] L2Face e)
    (hGrad : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = physSimplexGrad (B T) (b T) p.1)
    (hIBP : ∀ (T : Cell) (p : PKCell T)
      (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k))),
      ⟪gradOp T p, (q : PhysicalSimplexPolyVec (B T) (b T) k)⟫_ℝ +
          ⟪(p.1 : PhysicalSimplexPolyScalar (B T) (b T) k), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hNormalVanish : ∀ (T : Cell) (q_hat : RefSimplexPolyVec d k),
      q_hat ∈ refFaceNormalVanishingSubspace d k →
      ∀ e ∈ M.cellFaces T,
        normalTrace T e
          ⟨pushforwardVec (B T) (b T) k (refPolyVecLinearEquiv (B T) q_hat), trivial⟩ = 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hCond : ∀ T : Cell,
      ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
        ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖ ≤ κ₀) :
    HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
      M gradOp divOp normalTrace
      (max κ₀ 1 / Real.sqrt (1 - refSimplexSCSConst d k)) := by
  have hloc :=
    hasLocalWeakGradControl_of_affine_simplex_mesh (PK1Face := PK1Face)
      B b M gradOp divOp scalarTrace normalTrace hGrad hIBP hNormalVanish hκ₀ hCond
  have hb := lemma_2_1_grad_bound_of_uniform_local M gradOp divOp normalTrace
    (affineSimplexLocalGamma_lt_one d k κ₀) hloc
  have hKpos : 0 < max κ₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right κ₀ 1)
  have h1γ₀_pos : 0 < 1 - refSimplexSCSConst d k :=
    sub_pos.mpr (refSimplexSCSConst_lt_one d k)
  have hconst :
      1 / Real.sqrt (1 - (1 - (1 - refSimplexSCSConst d k) / (max κ₀ 1) ^ 2)) =
        max κ₀ 1 / Real.sqrt (1 - refSimplexSCSConst d k) := by
    rw [sub_sub_cancel, Real.sqrt_div h1γ₀_pos.le, Real.sqrt_sq hKpos.le, one_div_div]
  rwa [hconst] at hb

/-- **Uniform Lemma 2.1 across all shape-regular affine simplex meshes**: for fixed `(d, k, κ₀)`,
there exists a single constant `C > 0` independent of the mesh `M`, cell count, and mesh size
that satisfies `HasWeakGradGradientBound` simultaneously for every finite affine simplex mesh with
condition-number bound `κ₀`. -/
theorem lemma_2_1_uniform_grad_bound_of_affine_simplex_meshes.{u, v, w}
    (d k : ℕ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Cell : Type u} [Fintype Cell] {Face : Type v} [Fintype Face] [DecidableEq Face]
        {L2Face : Face → Type w} [∀ e, NormedAddCommGroup (L2Face e)]
        [∀ e, InnerProductSpace ℝ (L2Face e)]
        (B : Cell → (EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
        (b : Cell → (Fin d → ℝ))
        (M : HybridHighOrder.PolytopalMesh Cell Face)
        {PKCell : ∀ T : Cell, Submodule ℝ (PhysicalSimplexPolyScalar (B T) (b T) k)}
        {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}
        (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] PhysicalSimplexPolyVec (B T) (b T) k)
        (divOp : ∀ T : Cell,
          (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ]
            PhysicalSimplexPolyScalar (B T) (b T) k)
        (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
        (normalTrace : ∀ T : Cell, ∀ e : Face,
          (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ] L2Face e),
        (∀ (T : Cell) (p : PKCell T),
          gradOp T p = physSimplexGrad (B T) (b T) p.1) →
        (∀ (T : Cell) (p : PKCell T)
          (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k))),
          ⟪gradOp T p, (q : PhysicalSimplexPolyVec (B T) (b T) k)⟫_ℝ +
              ⟪(p.1 : PhysicalSimplexPolyScalar (B T) (b T) k), divOp T q⟫_ℝ =
            ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ) →
        (∀ (T : Cell) (q_hat : RefSimplexPolyVec d k),
          q_hat ∈ refFaceNormalVanishingSubspace d k →
          ∀ e ∈ M.cellFaces T,
            normalTrace T e
              ⟨pushforwardVec (B T) (b T) k (refPolyVecLinearEquiv (B T) q_hat), trivial⟩ = 0) →
        (∀ T : Cell,
          ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
            ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖ ≤ κ₀) →
        HasWeakGradGradientBound (PKCell := PKCell) (PK1Face := PK1Face)
          M gradOp divOp normalTrace C := by
  have hKpos : 0 < max κ₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right κ₀ 1)
  have h1γ₀_pos : 0 < 1 - refSimplexSCSConst d k :=
    sub_pos.mpr (refSimplexSCSConst_lt_one d k)
  refine ⟨max κ₀ 1 / Real.sqrt (1 - refSimplexSCSConst d k),
    div_pos hKpos (Real.sqrt_pos.mpr h1γ₀_pos), ?_⟩
  intro Cell _ Face _ _ L2Face _ _ B b M PKCell PK1Face gradOp divOp scalarTrace normalTrace
    hGrad hIBP hNormalVanish hCond
  exact lemma_2_1_grad_bound_of_affine_simplex_mesh B b M gradOp divOp scalarTrace normalTrace
    hGrad hIBP hNormalVanish hκ₀ hCond

/-- **Lemma 2.2 on every finite non-degenerate affine simplex mesh**: since `Cell` is finite,
every mesh satisfies an internal condition-number bound `κ₀`, so
`lemma_2_1_grad_bound_of_affine_simplex_mesh` and `lemma_2_2_existsUnique_isWGSolution` prove
unique solvability without any shape-regularity assumption. -/
theorem lemma_2_2_existsUnique_of_affine_simplex_mesh
    {Cell : Type*} [Fintype Cell] {Face : Type*} [Fintype Face] [DecidableEq Face]
    {L2Face : Face → Type*} [∀ e, NormedAddCommGroup (L2Face e)]
    [∀ e, InnerProductSpace ℝ (L2Face e)]
    {d k : ℕ}
    (B : Cell → (EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (b : Cell → (Fin d → ℝ))
    (M : HybridHighOrder.PolytopalMesh Cell Face)
    {PKCell : ∀ T : Cell, Submodule ℝ (PhysicalSimplexPolyScalar (B T) (b T) k)}
    {PK1Face : ∀ e : Face, Submodule ℝ (L2Face e)}
    [∀ T, FiniteDimensional ℝ (PKCell T)]
    [∀ e, FiniteDimensional ℝ (PK1Face e)]
    (gradOp : ∀ T : Cell, PKCell T →ₗ[ℝ] PhysicalSimplexPolyVec (B T) (b T) k)
    (divOp : ∀ T : Cell,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ]
        PhysicalSimplexPolyScalar (B T) (b T) k)
    (scalarTrace : ∀ T : Cell, ∀ e : Face, PKCell T →ₗ[ℝ] L2Face e)
    (normalTrace : ∀ T : Cell, ∀ e : Face,
      (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)) →ₗ[ℝ] L2Face e)
    (hGrad : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = physSimplexGrad (B T) (b T) p.1)
    (hIBP : ∀ (T : Cell) (p : PKCell T)
      (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k))),
      ⟪gradOp T p, (q : PhysicalSimplexPolyVec (B T) (b T) k)⟫_ℝ +
          ⟪(p.1 : PhysicalSimplexPolyScalar (B T) (b T) k), divOp T q⟫_ℝ =
        ∑ e ∈ M.cellFaces T, ⟪scalarTrace T e p, normalTrace T e q⟫_ℝ)
    (hNormalVanish : ∀ (T : Cell) (q_hat : RefSimplexPolyVec d k),
      q_hat ∈ refFaceNormalVanishingSubspace d k →
      ∀ e ∈ M.cellFaces T,
        normalTrace T e
          ⟨pushforwardVec (B T) (b T) k (refPolyVecLinearEquiv (B T) q_hat), trivial⟩ = 0)
    (hScalarMem : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ p : PKCell T,
      scalarTrace T e p ∈ PK1Face e)
    (hNormalLift : ∀ (T : Cell) (e : Face), e ∈ M.cellFaces T → ∀ g : L2Face e,
      g ∈ PK1Face e → ∃ q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (B T) (b T) k)),
        normalTrace T e q = g ∧ ∀ e' ∈ M.cellFaces T, e' ≠ e → normalTrace T e' q = 0)
    (oneCell : ∀ T : Cell, PhysicalSimplexPolyScalar (B T) (b T) k)
    (oneFace : ∀ e : Face, L2Face e)
    (honeFace_ne : ∀ e : Face, oneFace e ≠ 0)
    (hGradConst : ∀ (T : Cell) (p : PKCell T),
      gradOp T p = 0 →
        ∃ c : ℝ, (p : PhysicalSimplexPolyScalar (B T) (b T) k) = c • oneCell T)
    (hTraceConst : ∀ (T : Cell) (e : Face) (p : PKCell T) (c : ℝ),
      e ∈ M.cellFaces T → (p : PhysicalSimplexPolyScalar (B T) (b T) k) = c • oneCell T →
      scalarTrace T e p = c • oneFace e)
    (hReachBdry : ∀ T : Cell,
      ∃ (T_end : Cell) (e_b : Face),
        CellFaceWalk M T T_end ∧ e_b ∈ M.cellFaces T_end ∧ e_b ∈ M.boundaryFaces)
    (hFaceCover : ∀ e : Face, e ∉ M.boundaryFaces → ∃ T : Cell, e ∈ M.cellFaces T)
    (f : ∀ T : Cell, PhysicalSimplexPolyScalar (B T) (b T) k) :
    ∃! u_h : WGSpace M PKCell PK1Face, IsWGSolution M divOp normalTrace f u_h := by
  let κ₀ : ℝ := 1 + ∑ T : Cell,
    ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
      ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖
  have hκ₀ : 0 < κ₀ := by
    have hsum : 0 ≤ ∑ T : Cell,
        ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
          ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hCond : ∀ T : Cell,
      ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
        ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖ ≤ κ₀ := fun T ↦ by
    have hle := Finset.single_le_sum
      (f := fun T : Cell ↦
        ‖(bTransposeEquiv (B T)).symm.toContinuousLinearMap‖ *
          ‖(bTransposeEquiv (B T)).toContinuousLinearMap‖)
      (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ T)
    linarith
  have hGradBound :=
    lemma_2_1_grad_bound_of_affine_simplex_mesh (PK1Face := PK1Face)
      B b M gradOp divOp scalarTrace normalTrace hGrad hIBP hNormalVanish hκ₀ hCond
  exact lemma_2_2_existsUnique_isWGSolution M gradOp divOp scalarTrace normalTrace
    hGradBound hIBP hScalarMem hNormalLift oneCell oneFace honeFace_ne hGradConst hTraceConst
    hReachBdry hFaceCover f

end AffineSimplexBridge

end Papers.arxiv_2407_19382
