/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15436.WedgeProduct
public import Papers.arxiv_2401_15436.Examples

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Hodge Star Operators on General Polygonal Meshes

Primal-to-primal discrete Hodge star operators $\star_k : C^k(M) \to C^{2-k}(M)$ ($k = 0, 1, 2$)
for general $p$-gonal surface meshes without dual meshes, exactness on constant planar forms
($\star\mu = 1$, $\star 1 = \mu$, and $\star_1(u^\flat) = (J u)^\flat$), algebraic equivalence of
the face-local $1$-form Hodge matrix $W_1 = |f|^{-1} E_f E_f^\top$ with the Alexa--Wardetzky
$L^2$ inner product matrix $M_f = |f|^{-1} B_f B_f^\top$, and concrete benchmark verifications
inside `namespace Papers.arxiv_2401_15436`.

## Main declarations

* `hodgeStar2`, `hodgeStar2_apply`, `hodgeStar2_apply_eq_sum`, `hodgeStar2_faceArea`: discrete
  Hodge star $\star_2 : C^2(M) \to_{\mathbb{R}} C^0(M)$ (`eq:DerivedHodge2`) satisfying
  $\star_2 \mu = 1$.
* `hodgeStar0`, `hodgeStar0_apply`, `hodgeStar0_apply_eq_sum`, `hodgeStar0_eq_fvMat`,
  `hodgeStar0_one`, `hodgeStar0_const`, `hodgeStar2_hodgeStar0_const`: discrete Hodge star
  $\star_0 : C^0(M) \to_{\mathbb{R}} C^2(M)$ (`eq:DerivedHodge0`) satisfying $\star_0 1 = \mu$ and
  $\star_2(\star_0 c) = c$.
* `w1Matrix`, `w1Matrix_apply`, `w1Matrix_symm`, `halfStar1`, `halfStar1_apply`,
  `dotProduct_rMatrix_transpose_mulVec_w1Matrix`, `dotProduct_faceProlong_halfStar1`,
  `halfStar1_apply_of_sides_eq_four`: face-local $1$-form Hodge matrix $W_1$, halfedge operator
  $W_1 R^\top \beta|_f$ (`eq:DerivedHodge1`), quadrilateral expansion (`fig:Hodge1`), and the
  bridge identity $R W_1 R^\top = M_f$.
* `hodgeStar1`, `hodgeStar1_apply`, `hodgeStar1_apply_of_isBoundaryEdge_unique`,
  `hodgeStar1_apply_of_interior`, `hodgeStar1_apply_eq_half_sub`: assembled $1$-form Hodge star
  $\star_1 : C^1(M) \to_{\mathbb{R}} C^1(M)$ with boundary and interior edge characterizations
  (`fig:Hodge1`).
* `halfStar1_discretize1_planarCovector`, `hodgeStar1_discretize1_planarCovector`,
  `hodgeStar1_dx`, `hodgeStar1_dy`, `hodgeStar1_hodgeStar1_planarCovector`: exactness of $\star_1$
  on constant planar $1$-forms and $\star_1^2(u^\flat) = -u^\flat$.
* `hodgeStar0_unitSquareMesh_alternating_eq_zero`, `hodgeStar2_hodgeStar0_pentagonMesh`,
  `hodgeStar1_dx_pentagonMesh`, `hodgeStar1_dx_nonConvexHexagonMesh`, `hodgeStar1_dx_twoRectMesh`,
  `hodgeStar1_hodgeStar1_pentagonMesh_ne`, `hodgeStar0_hodgeStar2_twoRectMesh_ne`,
  `hodgeStar2_faceArea_unitCubeMesh`: non-vacuity, planar exactness, and non-invertibility
  witnesses across concrete polygonal meshes.

## Source correspondence

* Section `subsec:HodgeStar` (`eq:DerivedHodge2`, `eq:DerivedHodge1`, `eq:DerivedHodge0`,
  `fig:Hodge02`, and `fig:Hodge1`) of Ptáčková--Velho, *A Simple and Complete Discrete Exterior
  Calculus on General Polygonal Meshes*, `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
  See `README.md#formalization-notes` for formalization notes.
-/

public section

noncomputable section

open Matrix
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2401_15436

section HodgeStarOperators

variable (M : PolygonalMesh)

/-! ### Discrete Hodge star on 2-forms and 0-forms (`eq:DerivedHodge2`, `eq:DerivedHodge0`) -/

/-- Discrete Hodge star $\star_2 : C^2(M) \to_{\mathbb{R}} C^0(M)$ sending a $2$-form $\omega$ to
$(\star_2 \omega)(v) = \left(\sum_{f \succ v} \frac{|f|}{p_f}\right)^{-1}
\sum_{f \succ v} \frac{\omega(f)}{p_f}$ (`eq:DerivedHodge2`). -/
def hodgeStar2 : Cochain2 M →ₗ[ℝ] Cochain0 M where
  toFun ω v := (M.vertexWeight v)⁻¹ * ∑ᶠ f : M.F, fvMat M f v * ω f
  map_add' ω₁ ω₂ := by
    ext v
    classical
    have hf := Fintype.ofFinite M.F
    simp only [Pi.add_apply, mul_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext v
    classical
    have hf := Fintype.ofFinite M.F
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
      finsum_eq_sum_of_fintype, ← Finset.mul_sum]

@[simp] theorem hodgeStar2_apply (ω : Cochain2 M) (v : M.V) :
    hodgeStar2 M ω v = (M.vertexWeight v)⁻¹ * ∑ᶠ f : M.F, fvMat M f v * ω f :=
  (rfl)

/-- Finite-sum form of `hodgeStar2_apply` when `M.F` carries a `Fintype` instance. -/
theorem hodgeStar2_apply_eq_sum [Fintype M.F] (ω : Cochain2 M) (v : M.V) :
    hodgeStar2 M ω v = (M.vertexWeight v)⁻¹ * ∑ f : M.F, fvMat M f v * ω f := by
  rw [hodgeStar2_apply, finsum_eq_sum_of_fintype]

/-- Exactness on the discrete area $2$-form $\mu$: $\star_2 \mu = 1$ whenever all vertex dual
weights are strictly positive. -/
theorem hodgeStar2_faceArea (hw : M.NonzeroVertexWeights) :
    hodgeStar2 M M.faceArea = fun _ ↦ 1 := by
  ext v
  rw [hodgeStar2_apply]
  have hsum : ∑ᶠ f : M.F, fvMat M f v * M.faceArea f = M.vertexWeight v := by
    rw [PolygonalMesh.vertexWeight_def]
    refine finsum_congr fun f ↦ ?_
    exact mul_comm _ _
  rw [hsum, inv_mul_cancel₀ (hw.pos v).ne']

/-- Discrete Hodge star $\star_0 : C^0(M) \to_{\mathbb{R}} C^2(M)$ sending a $0$-form $\alpha$ to
$(\star_0 \alpha)(f) = \frac{|f|}{p_f} \sum_{v_i \succ f} \alpha(v_i)$ (`eq:DerivedHodge0`). -/
def hodgeStar0 : Cochain0 M →ₗ[ℝ] Cochain2 M where
  toFun α f := M.faceArea f * wedge02 M α (fun _ ↦ 1) f
  map_add' α₁ α₂ := by
    ext f
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, mul_add]
  map_smul' c α := by
    ext f
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem hodgeStar0_apply (α : Cochain0 M) (f : M.F) :
    hodgeStar0 M α f = M.faceArea f * wedge02 M α (fun _ ↦ 1) f :=
  (rfl)

/-- Explicit vertex-sum expansion of `hodgeStar0` around face `f` (`eq:DerivedHodge0`). -/
theorem hodgeStar0_apply_eq_sum (α : Cochain0 M) (f : M.F) :
    hodgeStar0 M α f =
      (M.faceArea f / (M.surface.sides f : ℝ)) *
        ∑ i : Fin (M.surface.sides f), α (M.halfDartSrc f i) := by
  rw [hodgeStar0_apply, wedge02_apply, mul_one, div_eq_mul_inv, mul_assoc]

/-- Matrix form $\star_0 = W_F \mathrm{fv}$ of `hodgeStar0`. -/
theorem hodgeStar0_eq_fvMat (α : Cochain0 M) (f : M.F) :
    hodgeStar0 M α f = M.faceArea f * ∑ᶠ v : M.V, fvMat M f v * α v := by
  rw [hodgeStar0_apply, wedge02_eq_fvMat, mul_one]

/-- Scaling behavior of `hodgeStar0` on constant $0$-forms: $\star_0 c = c \cdot \mu$. -/
@[simp] theorem hodgeStar0_const (c : ℝ) :
    hodgeStar0 M (fun _ ↦ c) = c • M.faceArea := by
  ext f
  rw [hodgeStar0_apply, wedge02_const_left, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

/-- Exactness on the constant unit $0$-form: $\star_0 1 = \mu$. -/
theorem hodgeStar0_one : hodgeStar0 M (fun _ ↦ 1) = M.faceArea := by
  rw [hodgeStar0_const, one_smul]

/-- Round-trip exactness $\star_2(\star_0 c) = c$ on constant $0$-forms. -/
theorem hodgeStar2_hodgeStar0_const (hw : M.NonzeroVertexWeights) (c : ℝ) :
    hodgeStar2 M (hodgeStar0 M (fun _ ↦ c)) = fun _ ↦ c := by
  rw [hodgeStar0_const, map_smul, hodgeStar2_faceArea M hw]
  ext v
  simp

/-! ### Face-local $1$-form Hodge matrix `W₁` and halfedge Hodge star (`eq:DerivedHodge1`) -/

/-- Face-local $p \times p$ symmetric Hodge matrix $W_1[i, j] = |f|^{-1} \langle e_i, e_j \rangle$
on the oriented boundary halfedges of face `f`. -/
def w1Matrix (f : M.F) : Matrix (Fin (M.surface.sides f)) (Fin (M.surface.sides f)) ℝ :=
  fun i j ↦ (M.faceArea f)⁻¹ * @inner ℝ _ _ (M.halfDartVec f i) (M.halfDartVec f j)

theorem w1Matrix_apply (f : M.F) (i j : Fin (M.surface.sides f)) :
    w1Matrix M f i j = (M.faceArea f)⁻¹ * @inner ℝ _ _ (M.halfDartVec f i) (M.halfDartVec f j) :=
  (rfl)

theorem w1Matrix_symm (f : M.F) : (w1Matrix M f)ᵀ = w1Matrix M f := by
  ext i j
  simp only [transpose_apply, w1Matrix_apply, real_inner_comm]

/-- Face-local halfedge $1$-form Hodge star $W_1 R^\top \beta|_f$ (`eq:DerivedHodge1`). -/
def halfStar1 (f : M.F) : Cochain1 M →ₗ[ℝ] (Fin (M.surface.sides f) → ℝ) where
  toFun β := w1Matrix M f *ᵥ ((rMatrix (M.surface.sides f))ᵀ *ᵥ faceProlong M f β)
  map_add' β₁ β₂ := by simp only [map_add, mulVec_add]
  map_smul' c β := by simp only [map_smul, mulVec_smul, RingHom.id_apply]

@[simp] theorem halfStar1_apply (f : M.F) (β : Cochain1 M) :
    halfStar1 M f β = w1Matrix M f *ᵥ ((rMatrix (M.surface.sides f))ᵀ *ᵥ faceProlong M f β) :=
  (rfl)

private lemma dotProduct_gramMatrix_eq_mul_inner {p : ℕ} (c : ℝ)
    (vec : Fin p → EuclideanSpace ℝ (Fin 3)) (x y : Fin p → ℝ) :
    dotProduct x ((Matrix.of fun i j ↦ c * ⟪vec i, vec j⟫) *ᵥ y) =
      c * ⟪∑ i : Fin p, x i • vec i, ∑ j : Fin p, y j • vec j⟫ := by
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Algebraic bridge between the local Hodge matrix $W_1$ and the Alexa--Wardetzky inner product
matrix $M_f$: $(R^\top u)^\top W_1 (R^\top v) = u^\top M_f v$. -/
theorem dotProduct_rMatrix_transpose_mulVec_w1Matrix (f : M.F)
    (u v : Fin (M.surface.sides f) → ℝ) :
    dotProduct ((rMatrix (M.surface.sides f))ᵀ *ᵥ u)
        (w1Matrix M f *ᵥ ((rMatrix (M.surface.sides f))ᵀ *ᵥ v)) =
      dotProduct u (awFaceMatrix M f *ᵥ v) := by
  have hw1 : w1Matrix M f = Matrix.of fun i j ↦
      (M.faceArea f)⁻¹ * ⟪M.halfDartVec f i, M.halfDartVec f j⟫ := by
    ext i j; rfl
  have haw : awFaceMatrix M f = Matrix.of fun i j ↦
      (M.faceArea f)⁻¹ * ⟪M.edgeMidpointRel f i, M.edgeMidpointRel f j⟫ := by
    ext i j; rw [awFaceMatrix_apply, Matrix.of_apply]
  rw [hw1, haw, dotProduct_gramMatrix_eq_mul_inner, dotProduct_gramMatrix_eq_mul_inner,
    sum_rMatrix_transpose_mulVec_smul_halfDartVec, sum_rMatrix_transpose_mulVec_smul_halfDartVec,
    inner_neg_neg]

/-- Local $L^2$ pairing identity $\alpha|_f^\top R\, (\mathrm{halfStar1}\, M\, f\, \beta) =
\alpha|_f^\top M_f \beta|_f$ on every face `f`. -/
theorem dotProduct_faceProlong_halfStar1 (α β : Cochain1 M) (f : M.F) :
    dotProduct (faceProlong M f α) (rMatrix (M.surface.sides f) *ᵥ halfStar1 M f β) =
      dotProduct (faceProlong M f α) (awFaceMatrix M f *ᵥ faceProlong M f β) := by
  rw [← dotProduct_transpose_mulVec, halfStar1_apply, dotProduct_comm]
  exact dotProduct_rMatrix_transpose_mulVec_w1Matrix M f (faceProlong M f α) (faceProlong M f β)

private lemma finRotate_finCast {p q : ℕ} (hpq : p = q) (i : Fin q) :
    finRotate p (Fin.cast hpq.symm i) = Fin.cast hpq.symm (finRotate q i) := by
  subst hpq; rfl

private lemma finRotate_symm_finCast {p q : ℕ} (hpq : p = q) (i : Fin q) :
    (finRotate p).symm (Fin.cast hpq.symm i) = Fin.cast hpq.symm ((finRotate q).symm i) := by
  subst hpq; rfl

/-- Quadrilateral local halfedge Hodge star formula at an arbitrary boundary side `i`
(`fig:Hodge1`). -/
theorem halfStar1_apply_of_sides_eq_four_at (β : Cochain1 M) (f : M.F)
    (hf : M.surface.sides f = 4) (i : Fin (M.surface.sides f)) :
    let r := finRotate (M.surface.sides f)
    halfStar1 M f β i = (4 * M.faceArea f)⁻¹ * (
      (⟪M.halfDartVec f i, M.halfDartVec f (r i)⟫ -
          ⟪M.halfDartVec f i, M.halfDartVec f (r.symm i)⟫) *
        (halfEval M β f i - halfEval M β f ((r ^ 2) i)) +
      (⟪M.halfDartVec f i, M.halfDartVec f i⟫ -
          ⟪M.halfDartVec f i, M.halfDartVec f ((r ^ 2) i)⟫) *
        (halfEval M β f (r.symm i) - halfEval M β f (r i))) := by
  dsimp only
  rw [halfStar1_apply, mulVec, dotProduct]
  let e : Fin 4 ≃ Fin (M.surface.sides f) := finCongr hf.symm
  rw [← Equiv.sum_comp e]
  have hcast_r : ∀ k : Fin 4, finRotate (M.surface.sides f) (e k) = e (finRotate 4 k) :=
    fun k ↦ finRotate_finCast hf k
  have hcast_symm : ∀ k : Fin 4,
      (finRotate (M.surface.sides f)).symm (e k) = e ((finRotate 4).symm k) :=
    fun k ↦ finRotate_symm_finCast hf k
  have hcast_r2 : ∀ k : Fin 4,
      (finRotate (M.surface.sides f) ^ 2) (e k) = e ((finRotate 4 ^ 2) k) := fun k ↦ by
    rw [pow_two, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcast_r, hcast_r]
  have hrt : ∀ k : Fin 4,
      ((rMatrix (M.surface.sides f))ᵀ *ᵥ faceProlong M f β) (e k) =
        (4 : ℝ)⁻¹ * (halfEval M β f (e ((finRotate 4).symm k)) -
          halfEval M β f (e (finRotate 4 k))) := by
    intro k
    have hIcc : Finset.Icc 1 ((M.surface.sides f - 1) / 2) = {1} := by rw [hf]; decide
    have hp : (M.surface.sides f : ℝ) = 4 := by exact_mod_cast hf
    rw [rMatrix_transpose_mulVec_apply, hIcc, Finset.sum_singleton, pow_one, hp]
    simp only [faceProlong_apply, hcast_r, hcast_symm]
    norm_num
  simp_rw [w1Matrix_apply, hrt, Fin.sum_univ_four]
  obtain ⟨k, rfl⟩ := e.surjective i
  rw [hcast_r k, hcast_symm k, hcast_r2 k]
  have h01 : finRotate 4 0 = 1 := by decide
  have h03 : (finRotate 4).symm 0 = 3 := by decide
  have h12 : finRotate 4 1 = 2 := by decide
  have h10 : (finRotate 4).symm 1 = 0 := by decide
  have h23 : finRotate 4 2 = 3 := by decide
  have h21 : (finRotate 4).symm 2 = 1 := by decide
  have h30 : finRotate 4 3 = 0 := by decide
  have h32 : (finRotate 4).symm 3 = 2 := by decide
  have hpow2 : ∀ j : Fin 4, (finRotate 4 ^ 2) j = finRotate 4 (finRotate 4 j) := fun _ ↦ rfl
  fin_cases k <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hpow2, h01, h03, h12, h10, h23, h21,
        h30, h32]
      rw [mul_inv]
      ring

/-- Quadrilateral local halfedge Hodge star formula at side `0` matching `fig:Hodge1`. -/
theorem halfStar1_apply_of_sides_eq_four (β : Cochain1 M) (f : M.F)
    (hf : M.surface.sides f = 4) :
    halfStar1 M f β ⟨0, by omega⟩ = (4 * M.faceArea f)⁻¹ * (
      (⟪M.halfDartVec f ⟨0, by omega⟩, M.halfDartVec f ⟨1, by omega⟩⟫ -
          ⟪M.halfDartVec f ⟨0, by omega⟩, M.halfDartVec f ⟨3, by omega⟩⟫) *
        (halfEval M β f ⟨0, by omega⟩ - halfEval M β f ⟨2, by omega⟩) +
      (⟪M.halfDartVec f ⟨0, by omega⟩, M.halfDartVec f ⟨0, by omega⟩⟫ -
          ⟪M.halfDartVec f ⟨0, by omega⟩, M.halfDartVec f ⟨2, by omega⟩⟫) *
        (halfEval M β f ⟨3, by omega⟩ - halfEval M β f ⟨1, by omega⟩)) := by
  have h := halfStar1_apply_of_sides_eq_four_at M β f hf ⟨0, by omega⟩
  dsimp only at h
  have h0 : (⟨0, by omega⟩ : Fin (M.surface.sides f)) = Fin.cast hf.symm 0 := Fin.ext rfl
  have h1 : (⟨1, by omega⟩ : Fin (M.surface.sides f)) = Fin.cast hf.symm 1 := Fin.ext rfl
  have h2 : (⟨2, by omega⟩ : Fin (M.surface.sides f)) = Fin.cast hf.symm 2 := Fin.ext rfl
  have h3 : (⟨3, by omega⟩ : Fin (M.surface.sides f)) = Fin.cast hf.symm 3 := Fin.ext rfl
  have hr1 : finRotate (M.surface.sides f) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [h0, finRotate_finCast hf, (by decide : finRotate 4 0 = 1), ← h1]
  have hr2 : (finRotate (M.surface.sides f) ^ 2) ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    rw [h0, pow_two, Equiv.Perm.mul_apply, finRotate_finCast hf, finRotate_finCast hf,
      (by decide : finRotate 4 (finRotate 4 0) = 2), ← h2]
  have hrs : (finRotate (M.surface.sides f)).symm ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
    rw [h0, finRotate_symm_finCast hf, (by decide : (finRotate 4).symm 0 = 3), ← h3]
  rwa [hr1, hr2, hrs] at h

/-! ### Global 1-form Hodge star assembly -/

/-- Discrete Hodge star $\star_1 : C^1(M) \to_{\mathbb{R}} C^1(M)$ assembling face-local halfedge
duals onto geometric edges with boundary weight $1$ and interior averaging weight $1/2$
(`eq:DerivedHodge1`, `fig:Hodge1`). -/
def hodgeStar1 : Cochain1 M →ₗ[ℝ] Cochain1 M where
  toFun β e :=
    ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {p | M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e}
        (fun p ↦ M.dartSign (M.halfDart p.1 p.2) * (M.edgeSideCount e)⁻¹ *
          halfStar1 M p.1 β p.2) p
  map_add' β₁ β₂ := by
    ext e
    classical
    have hp := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    simp only [Pi.add_apply, map_add, finsum_eq_sum_of_fintype]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hmem : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem, ↓reduceIte]
      ring
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem, ↓reduceIte, add_zero]
  map_smul' c β := by
    ext e
    classical
    have hp := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hmem : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem, ↓reduceIte]
      ring
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem, ↓reduceIte, mul_zero]

@[simp] theorem hodgeStar1_apply (β : Cochain1 M) (e : M.E) :
    hodgeStar1 M β e =
      ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
        Set.indicator {p | M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e}
          (fun p ↦ M.dartSign (M.halfDart p.1 p.2) * (M.edgeSideCount e)⁻¹ *
            halfStar1 M p.1 β p.2) p :=
  (rfl)

/-- On any boundary edge `e` hit by halfedge `(f, i)`, only that halfedge contributes to
`hodgeStar1`, with unit averaging weight `1`. -/
theorem hodgeStar1_apply_of_isBoundaryEdge_unique {e : M.E} (hb : M.isBoundaryEdge e)
    {f : M.F} {i : Fin (M.surface.sides f)}
    (hfi : M.surface.graph.toGeomEdge (M.halfDart f i) = e) (β : Cochain1 M) :
    hodgeStar1 M β e = M.dartSign (M.halfDart f i) * halfStar1 M f β i := by
  classical
  have hp := Fintype.ofFinite (Σ g : M.F, Fin (M.surface.sides g))
  have hcard := M.card_halfIndex_toGeomEdge_of_isBoundaryEdge hb
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.1 hcard
  have huniq : ∀ p : Σ g : M.F, Fin (M.surface.sides g),
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e ↔ p = ⟨f, i⟩ := fun p ↦
    ⟨fun hp' ↦ by
      have hp1 : (⟨p, hp'⟩ : {q : Σ g : M.F, Fin (M.surface.sides g) //
          M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}) = ⟨⟨f, i⟩, hfi⟩ :=
        (hx ⟨p, hp'⟩).trans (hx ⟨⟨f, i⟩, hfi⟩).symm
      exact congrArg Subtype.val hp1,
    fun heq ↦ heq ▸ hfi⟩
  rw [hodgeStar1_apply, finsum_eq_sum_of_fintype]
  have hterm : ∀ p : Σ g : M.F, Fin (M.surface.sides g),
      Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
        (fun q ↦ M.dartSign (M.halfDart q.1 q.2) * (M.edgeSideCount e)⁻¹ *
          halfStar1 M q.1 β q.2) p =
      if p = ⟨f, i⟩ then
        M.dartSign (M.halfDart f i) * (M.edgeSideCount e)⁻¹ * halfStar1 M f β i
      else 0 := fun p ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, huniq p]
    split_ifs with heq
    · subst heq; rfl
    · rfl
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    M.edgeSideCount_of_isBoundaryEdge hb, inv_one, mul_one]

/-- On an interior edge `e` shared by two distinct halfedges `(f₁, i₁)` and `(f₂, i₂)`,
`hodgeStar1` averages their signed local duals with factor `1/2`. -/
theorem hodgeStar1_apply_of_interior {e : M.E} {f₁ f₂ : M.F}
    {i₁ : Fin (M.surface.sides f₁)} {i₂ : Fin (M.surface.sides f₂)}
    (hne : (⟨f₁, i₁⟩ : Σ f : M.F, Fin (M.surface.sides f)) ≠ ⟨f₂, i₂⟩)
    (h₁ : M.surface.graph.toGeomEdge (M.halfDart f₁ i₁) = e)
    (h₂ : M.surface.graph.toGeomEdge (M.halfDart f₂ i₂) = e) (β : Cochain1 M) :
    hodgeStar1 M β e =
      (2 : ℝ)⁻¹ * (M.dartSign (M.halfDart f₁ i₁) * halfStar1 M f₁ β i₁ +
        M.dartSign (M.halfDart f₂ i₂) * halfStar1 M f₂ β i₂) := by
  classical
  have hp := Fintype.ofFinite (Σ g : M.F, Fin (M.surface.sides g))
  have hnb : ¬M.isBoundaryEdge e := by
    intro hb
    obtain ⟨x, hx⟩ :=
      Nat.card_eq_one_iff_exists.1 (M.card_halfIndex_toGeomEdge_of_isBoundaryEdge hb)
    have heq : (⟨⟨f₁, i₁⟩, h₁⟩ : {q : Σ g : M.F, Fin (M.surface.sides g) //
        M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}) = ⟨⟨f₂, i₂⟩, h₂⟩ :=
      (hx _).trans (hx _).symm
    exact hne (congrArg Subtype.val heq)
  have hcard := M.card_halfIndex_toGeomEdge_of_not_isBoundaryEdge hnb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  let S : Finset (Σ g : M.F, Fin (M.surface.sides g)) :=
    Finset.univ.filter (fun p ↦ M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e)
  have hS_eq : S = {⟨f₁, i₁⟩, ⟨f₂, i₂⟩} := by
    refine (Finset.eq_of_subset_of_card_le (fun p hp' ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl
      · simpa [S] using h₁
      · simpa [S] using h₂
    · rw [Finset.card_pair hne]
      exact le_of_eq hcard
  rw [hodgeStar1_apply, finsum_eq_sum_of_fintype]
  have hsum_filter : (∑ p : Σ g : M.F, Fin (M.surface.sides g),
      Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
        (fun q ↦ M.dartSign (M.halfDart q.1 q.2) * (M.edgeSideCount e)⁻¹ *
          halfStar1 M q.1 β q.2) p) =
      ∑ p ∈ S, M.dartSign (M.halfDart p.1 p.2) * (M.edgeSideCount e)⁻¹ *
        halfStar1 M p.1 β p.2 := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Set.indicator_apply]
  rw [hsum_filter, hS_eq, Finset.sum_pair hne, M.edgeSideCount_of_not_isBoundaryEdge hnb]
  ring

/-- Interior edge averaging formula `★β(e) = (★β(e_pos) - ★β(e_neg)) / 2` matching
`fig:Hodge1` on consistently oriented, edge-oriented meshes. -/
theorem hodgeStar1_apply_eq_half_sub (hM : M.ConsistentOrient) (hE : M.HasEdgeOrientation)
    {e : M.E} {f₁ f₂ : M.F} {i₁ : Fin (M.surface.sides f₁)} {i₂ : Fin (M.surface.sides f₂)}
    (hne : (⟨f₁, i₁⟩ : Σ f : M.F, Fin (M.surface.sides f)) ≠ ⟨f₂, i₂⟩)
    (h₁ : M.surface.graph.toGeomEdge (M.halfDart f₁ i₁) = e)
    (h₂ : M.surface.graph.toGeomEdge (M.halfDart f₂ i₂) = e)
    (hpos : M.halfDart f₁ i₁ ∈ M.edgeOrient) (β : Cochain1 M) :
    hodgeStar1 M β e = (halfStar1 M f₁ β i₁ - halfStar1 M f₂ β i₂) / 2 := by
  have hcne : M.orientedCorner f₁ i₁ ≠ M.orientedCorner f₂ i₂ := by
    intro hc
    rw [PolygonalMesh.orientedCorner_def, PolygonalMesh.orientedCorner_def] at hc
    have hf : f₁ = f₂ := (Sigma.ext_iff.1 hc).1
    subst hf
    rw [← PolygonalMesh.orientedCorner_def, ← PolygonalMesh.orientedCorner_def] at hc
    exact hne (Sigma.ext rfl (heq_of_eq (M.orientedCorner_injOn f₁ hc)))
  have hgeom : ∀ (f : M.F) (i : Fin (M.surface.sides f)),
      M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner f i)) =
        M.surface.graph.toGeomEdge (M.halfDart f i) := fun f i ↦ by
    cases hb : M.orient f
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_false M hb,
        M.surface.orientedSide_of_eq_false (c := ⟨f, i.rev⟩) hb,
        M.surface.graph.toGeomEdge_rev]
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_true M hb,
        M.surface.orientedSide_of_eq_true (c := ⟨f, i⟩) hb]
  have hrev := (M.consistentOrient_iff).1 hM (M.orientedCorner f₁ i₁) (M.orientedCorner f₂ i₂)
    hcne (by rw [hgeom, hgeom, h₁, h₂])
  rw [← PolygonalMesh.halfDart_def, ← PolygonalMesh.halfDart_def] at hrev
  rw [hodgeStar1_apply_of_interior M hne h₁ h₂ β, hrev, M.dartSign_rev hE,
    M.dartSign_of_mem hpos]
  ring

end HodgeStarOperators

/-! ### Exactness on constant planar 1-forms -/

section PlanarExactness

/-- On any edge-oriented planar face with strictly positive signed area, the local halfedge Hodge
star of the constant covector $u^\flat$ equals $(J u)^\flat$ along every boundary halfedge. -/
theorem halfStar1_discretize1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (f : M.F)
    (harea : 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) (i : Fin (M.surface.sides f)) :
    halfStar1 M f (discretize1 M (fun _ ↦ planarCovector u)) i =
      ⟪planarLift (rot90 u), M.halfDartVec f i⟫ := by
  let q : Fin (M.surface.sides f) → EuclideanSpace ℝ (Fin 2) := fun j ↦ pos2 (M.halfDartSrc f j)
  have hprolong : faceProlong M f (discretize1 M (fun _ ↦ planarCovector u)) =
      fun j ↦ ⟪u, q (finRotate (M.surface.sides f) j)⟫ - ⟪u, q j⟫ := by
    ext j
    rw [faceProlong_apply, halfEval_discretize1_planarCovector M hE u f j,
      PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate,
      hpos, ← planarLift_sub, inner_planarLift, inner_sub_right]
  rw [halfStar1_apply, mulVec, dotProduct, hprolong,
    rMatrix_transpose_mulVec_diff (M.surface.sides_pos f) (fun j ↦ ⟪u, q j⟫)]
  have hrt : ∀ j : Fin (M.surface.sides f),
      (2 : ℝ)⁻¹ * (⟪u, q j⟫ + ⟪u, q (finRotate (M.surface.sides f) j)⟫) -
          (M.surface.sides f : ℝ)⁻¹ * ∑ r : Fin (M.surface.sides f), ⟪u, q r⟫ =
        ⟪u, (2 : ℝ)⁻¹ • (q j + q (finRotate (M.surface.sides f) j)) -
          (M.surface.sides f : ℝ)⁻¹ • ∑ r : Fin (M.surface.sides f), q r⟫ := fun j ↦ by
    rw [inner_sub_right, inner_smul_right, inner_add_right, inner_smul_right, inner_sum]
  simp_rw [hrt, w1Matrix_apply]
  have hd : ∀ j : Fin (M.surface.sides f),
      M.halfDartVec f j = planarLift (q (finRotate (M.surface.sides f) j) - q j) := fun j ↦ by
    rw [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate,
      hpos, ← planarLift_sub]
  have hterm : ∀ j : Fin (M.surface.sides f),
      (M.faceArea f)⁻¹ * ⟪M.halfDartVec f i, M.halfDartVec f j⟫ *
          ⟪u, (2 : ℝ)⁻¹ • (q j + q (finRotate (M.surface.sides f) j)) -
            (M.surface.sides f : ℝ)⁻¹ • ∑ r : Fin (M.surface.sides f), q r⟫ =
        (M.faceArea f)⁻¹ *
          ⟪q (finRotate (M.surface.sides f) i) - q i,
            ⟪u, (2 : ℝ)⁻¹ • (q j + q (finRotate (M.surface.sides f) j)) -
              (M.surface.sides f : ℝ)⁻¹ • ∑ r : Fin (M.surface.sides f), q r⟫ •
              (q (finRotate (M.surface.sides f) j) - q j)⟫ := fun j ↦ by
    rw [hd i, hd j, inner_planarLift, inner_smul_right]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← inner_sum]
  rw [sum_inner_edgeMidpointRel2D_smul_diff q u]
  have hpoly : Polygon.mk q = M.facePolygon2D pos2 f :=
    congrArg Polygon.mk (funext fun j ↦ (M.facePolygon2D_apply pos2 f j).symm)
  have hA : M.faceArea f =
      (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation := by
    rw [M.faceArea_planar pos2 hpos f, abs_of_pos harea]
  have hA_ne : M.faceArea f ≠ 0 := hA ▸ harea.ne'
  rw [hpoly, ← hA, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hA_ne,
    one_mul, real_inner_comm, ← inner_planarLift, ← hd i]

/-- **Planar constant 1-form exactness**: on any edge-oriented planar mesh with positively
oriented faces, $\star_1(u^\flat) = (J u)^\flat$. -/
theorem hodgeStar1_discretize1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hodgeStar1 M (discretize1 M (fun _ ↦ planarCovector u)) =
      discretize1 M (fun _ ↦ planarCovector (rot90 u)) := by
  ext e
  rw [hodgeStar1_apply, discretize1_const, planarCovector_apply]
  have hcongr : ∀ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
        (fun q ↦ M.dartSign (M.halfDart q.1 q.2) * (M.edgeSideCount e)⁻¹ *
          halfStar1 M q.1 (discretize1 M (fun _ ↦ planarCovector u)) q.2) p =
      ((M.edgeSideCount e)⁻¹ * ⟪planarLift (rot90 u), M.edgeVec e⟫) *
        Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
          (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    by_cases hp : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        halfStar1_discretize1_planarCovector M hE pos2 hpos p.1 (harea p.1) u p.2,
        M.halfDartVec_eq_dartSign_smul_edgeVec hE p.1 p.2, hp, inner_smul_right]
      have hsq : M.dartSign (M.halfDart p.1 p.2) ^ 2 = 1 := M.dartSign_sq _
      calc
        M.dartSign (M.halfDart p.1 p.2) * (M.edgeSideCount e)⁻¹ *
            (M.dartSign (M.halfDart p.1 p.2) * ⟪planarLift (rot90 u), M.edgeVec e⟫) =
          (M.dartSign (M.halfDart p.1 p.2) ^ 2) *
            ((M.edgeSideCount e)⁻¹ * ⟪planarLift (rot90 u), M.edgeVec e⟫) := by ring
        _ = (M.edgeSideCount e)⁻¹ * ⟪planarLift (rot90 u), M.edgeVec e⟫ * 1 := by
          rw [hsq, one_mul, mul_one]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
  simp_rw [hcongr]
  classical
  have hp := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
  rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
    M.sum_halfIndex_toGeomEdge_eq_edgeSideCount e, mul_right_comm,
    inv_mul_cancel₀ (M.edgeSideCount_pos e).ne', one_mul]

/-- Exact Hodge dual of the coordinate $1$-form $dx$ on planar meshes: $\star_1(dx) = dy$. -/
theorem hodgeStar1_dx (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation) :
    hodgeStar1 M (discretize1 M (fun _ ↦ planarCovector !₂[1, 0])) =
      discretize1 M (fun _ ↦ planarCovector !₂[0, 1]) := by
  rw [hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea !₂[1, 0]]
  have hrot : rot90 !₂[1, 0] = !₂[0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hrot]

/-- Exact Hodge dual of the coordinate $1$-form $dy$ on planar meshes: $\star_1(dy) = -dx$. -/
theorem hodgeStar1_dy (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation) :
    hodgeStar1 M (discretize1 M (fun _ ↦ planarCovector !₂[0, 1])) =
      -discretize1 M (fun _ ↦ planarCovector !₂[1, 0]) := by
  rw [hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea !₂[0, 1]]
  have hrot : rot90 !₂[0, 1] = -!₂[1, 0] := by
    ext i; fin_cases i <;> simp
  ext e
  rw [discretize1_const, hrot, planarCovector_apply, ← neg_one_smul ℝ !₂[1, 0], planarLift_smul,
    real_inner_smul_left, Pi.neg_apply, discretize1_const, planarCovector_apply]
  ring

/-- Involution identity $\star_1(\star_1(u^\flat)) = -u^\flat$ on constant planar $1$-forms. -/
theorem hodgeStar1_hodgeStar1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hodgeStar1 M (hodgeStar1 M (discretize1 M (fun _ ↦ planarCovector u))) =
      -discretize1 M (fun _ ↦ planarCovector u) := by
  rw [hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea u,
    hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea (rot90 u)]
  have hrot : rot90 (rot90 u) = -u := by
    ext i; fin_cases i <;> simp
  ext e
  rw [discretize1_const, hrot, planarCovector_apply, ← neg_one_smul ℝ u, planarLift_smul,
    real_inner_smul_left, Pi.neg_apply, discretize1_const, planarCovector_apply]
  ring

end PlanarExactness

/-! ### Concrete mesh benchmarks and non-invertibility witnesses -/

section Benchmarks

/-- On `unitSquareMesh`, the alternating $0$-form `![1, -1, 1, -1]` is nonzero yet lies in the
kernel of `hodgeStar0`. -/
theorem hodgeStar0_unitSquareMesh_alternating_eq_zero :
    ![(1 : ℝ), -1, 1, -1] ≠ 0 ∧ hodgeStar0 unitSquareMesh ![(1 : ℝ), -1, 1, -1] = 0 := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
  ext f
  rw [hodgeStar0_apply_eq_sum]
  change (unitSquareMesh.faceArea f / (4 : ℝ)) *
      ∑ i : Fin 4, ![(1 : ℝ), -1, 1, -1] (unitSquareMesh.halfDartSrc f i) = 0
  rw [Fin.sum_univ_four]
  simp [simplePolygonMesh_halfDartSrc]

/-- `hodgeStar0` on `unitSquareMesh` is not injective. -/
theorem not_injective_hodgeStar0_unitSquareMesh :
    ¬Function.Injective (hodgeStar0 unitSquareMesh) := by
  intro hinj
  obtain ⟨hne, h0⟩ := hodgeStar0_unitSquareMesh_alternating_eq_zero
  exact hne (hinj (h0.trans (map_zero _).symm))

/-- Round-trip exactness $\star_2(\star_0 c) = c$ on `pentagonMesh`. -/
theorem hodgeStar2_hodgeStar0_pentagonMesh (c : ℝ) :
    hodgeStar2 pentagonMesh (hodgeStar0 pentagonMesh (fun _ ↦ c)) = fun _ ↦ c :=
  hodgeStar2_hodgeStar0_const pentagonMesh nonzeroVertexWeights_pentagonMesh c

private lemma pentagonMesh_signedArea_pos (f : pentagonMesh.F) :
    0 < (pentagonMesh.facePolygon2D
      ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
  have hpoly : pentagonMesh.facePolygon2D
        ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] f =
      ⟨![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]]⟩ :=
    congrArg Polygon.mk (funext fun i ↦ by
      simp [PolygonalMesh.facePolygon2D_apply, simplePolygonMesh_halfDartSrc])
  rw [hpoly, Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_five]
  simp [finRotate_apply]
  norm_num

/-- Exactness $\star_1(dx) = dy$ on the non-triangular convex `pentagonMesh`. -/
theorem hodgeStar1_dx_pentagonMesh :
    hodgeStar1 pentagonMesh (discretize1 pentagonMesh (fun _ ↦ planarCovector !₂[1, 0])) =
      discretize1 pentagonMesh (fun _ ↦ planarCovector !₂[0, 1]) :=
  hodgeStar1_dx pentagonMesh hasEdgeOrientation_pentagonMesh
    ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] rfl
    pentagonMesh_signedArea_pos

private lemma nonConvexHexagonMesh_signedArea_pos (f : nonConvexHexagonMesh.F) :
    0 < (nonConvexHexagonMesh.facePolygon2D
      ![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]] f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
  have hpoly : nonConvexHexagonMesh.facePolygon2D
        ![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]] f =
      ⟨![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]]⟩ :=
    congrArg Polygon.mk (funext fun i ↦ by
      simp [PolygonalMesh.facePolygon2D_apply, simplePolygonMesh_halfDartSrc])
  rw [hpoly, Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_six]
  simp [finRotate_apply]
  norm_num

/-- Exactness $\star_1(dx) = dy$ on the non-convex L-shaped `nonConvexHexagonMesh`. -/
theorem hodgeStar1_dx_nonConvexHexagonMesh :
    hodgeStar1 nonConvexHexagonMesh
        (discretize1 nonConvexHexagonMesh (fun _ ↦ planarCovector !₂[1, 0])) =
      discretize1 nonConvexHexagonMesh (fun _ ↦ planarCovector !₂[0, 1]) :=
  hodgeStar1_dx nonConvexHexagonMesh hasEdgeOrientation_nonConvexHexagonMesh
    ![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]] rfl
    nonConvexHexagonMesh_signedArea_pos

private lemma twoRectMesh_signedArea_pos {L : ℝ} (hL : 0 < L) (f : (twoRectMesh L).F) :
    0 < ((twoRectMesh L).facePolygon2D (twoRectPos2 L) f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
  have hpoly : (twoRectMesh L).facePolygon2D (twoRectPos2 L) f =
      ⟨fun i : Fin 4 ↦ twoRectPos2 L ((twoRectMesh L).halfDartSrc f i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  rw [hpoly, Polygon.signedArea_four_eq_diag]
  fin_cases f
  · simp [twoRectSides_def, twoRectEnds_def, twoRectPos2_def,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  · simp [twoRectSides_def, twoRectEnds_def, twoRectPos2_def,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    linarith

/-- Exactness $\star_1(dx) = dy$ on the multi-face planar mesh `twoRectMesh L` (`0 < L`) with an
interior shared edge. -/
theorem hodgeStar1_dx_twoRectMesh {L : ℝ} (hL : 0 < L) :
    hodgeStar1 (twoRectMesh L)
        (discretize1 (twoRectMesh L) (fun _ ↦ planarCovector !₂[1, 0])) =
      discretize1 (twoRectMesh L) (fun _ ↦ planarCovector !₂[0, 1]) :=
  hodgeStar1_dx (twoRectMesh L) (hasEdgeOrientation_twoRectMesh L) (twoRectPos2 L) rfl
    (twoRectMesh_signedArea_pos hL)

private lemma hodgeStar1_simplePolygonMesh_apply (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (β : Cochain1 (simplePolygonMesh p hp pos2))
    (k : Fin p) :
    hodgeStar1 (simplePolygonMesh p hp pos2) β
        ((finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k) =
      halfStar1 (simplePolygonMesh p hp pos2) 0 β k := by
  have hfi : (simplePolygonMesh p hp pos2).surface.graph.toGeomEdge
        ((simplePolygonMesh p hp pos2).halfDart 0 k) =
      (finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k := by
    rw [simplePolygonMesh_halfDart, simplePolygonMesh_toGeomEdge_eq_symm_iff]
  rw [hodgeStar1_apply_of_isBoundaryEdge_unique _
    (isBoundaryEdge_simplePolygonMesh p hp pos2 k) hfi β, simplePolygonMesh_halfDart,
    simplePolygonMesh_dartSign_true, one_mul]

/-- The constant $1$-form `fun _ ↦ 1` lies in the kernel of `hodgeStar1` on every single-polygon
mesh `simplePolygonMesh p hp pos2`. -/
theorem hodgeStar1_simplePolygonMesh_one (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) :
    hodgeStar1 (simplePolygonMesh p hp pos2) (fun _ ↦ 1) = 0 := by
  ext e
  obtain ⟨k, rfl⟩ := (finGeomEdgeEquiv p p (simplePolygonEnds p)).symm.surjective e
  rw [hodgeStar1_simplePolygonMesh_apply, halfStar1_apply]
  have hfp : faceProlong (simplePolygonMesh p hp pos2) 0 (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext j
    rw [faceProlong_apply, halfEval_def, simplePolygonMesh_halfDart,
      simplePolygonMesh_dartSign_true, one_mul]
  have hzero : (rMatrix ((simplePolygonMesh p hp pos2).surface.sides 0))ᵀ *ᵥ
      faceProlong (simplePolygonMesh p hp pos2) 0 (fun _ ↦ 1) = 0 := by
    rw [hfp]
    ext i
    rw [rMatrix_transpose_mulVec_apply]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  rw [hzero, mulVec_zero]
  rfl

/-- `hodgeStar1` on `pentagonMesh` is not injective. -/
theorem not_injective_hodgeStar1_pentagonMesh :
    ¬Function.Injective (hodgeStar1 pentagonMesh) := by
  intro hinj
  have h0 : (fun _ : pentagonMesh.E ↦ (1 : ℝ)) = 0 := hinj (by
    rw [hodgeStar1_simplePolygonMesh_one 5 (by decide), map_zero])
  have h1 := congrFun h0 ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm 0)
  norm_num at h1

private lemma pentagonMesh_halfDartVec (k : Fin 5) :
    pentagonMesh.halfDartVec 0 k =
      planarLift ((![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] :
          Fin 5 → EuclideanSpace ℝ (Fin 2)) (finRotate 5 k) -
        (![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] :
          Fin 5 → EuclideanSpace ℝ (Fin 2)) k) := by
  rw [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate]
  change (simplePolygonMesh 5 (by decide) _).pos _ -
      (simplePolygonMesh 5 (by decide) _).pos _ = _
  rw [simplePolygonMesh_pos, simplePolygonMesh_pos,
    simplePolygonMesh_halfDartSrc, simplePolygonMesh_halfDartSrc, planarLift_sub]

/-- Non-involution witness on `pentagonMesh`: for the indicator $1$-form $\beta$ on edge `0`,
$\star_1(\star_1 \beta) \neq -\beta$. -/
theorem hodgeStar1_hodgeStar1_pentagonMesh_ne :
    let β : Cochain1 pentagonMesh :=
      (![(1 : ℝ), 0, 0, 0, 0] : Fin 5 → ℝ) ∘ finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)
    hodgeStar1 pentagonMesh (hodgeStar1 pentagonMesh β) ≠ -β := by
  intro β h
  have he := congrFun h ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm 0)
  have hstar_apply : ∀ (γ : Cochain1 pentagonMesh) (k : Fin 5),
      hodgeStar1 pentagonMesh γ ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm k) =
        halfStar1 pentagonMesh 0 γ k := fun γ k ↦
    hodgeStar1_simplePolygonMesh_apply 5 (by decide) _ γ k
  have hprolong : ∀ (γ : Cochain1 pentagonMesh) (j : Fin 5),
      faceProlong pentagonMesh 0 γ j =
        γ ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm j) := fun γ j ↦ by
    have hgeom_j : pentagonMesh.surface.graph.toGeomEdge (j, true) =
        (finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm j :=
      (simplePolygonMesh_toGeomEdge_eq_symm_iff 5 (by decide) _ (j, true) j).2 rfl
    rw [faceProlong_apply, halfEval_def,
      simplePolygonMesh_halfDart 5 (by decide) _ 0 j,
      simplePolygonMesh_dartSign_true 5 (by decide) _ j, one_mul, hgeom_j]
  have hr1 : ∀ k : Fin 5, finRotate 5 k = (![1, 2, 3, 4, 0] : Fin 5 → Fin 5) k := by decide
  have hrs : ∀ k : Fin 5, (finRotate 5).symm k = (![4, 0, 1, 2, 3] : Fin 5 → Fin 5) k := by
    decide
  have hr2 : ∀ k : Fin 5, (finRotate 5 ^ 2) k = (![2, 3, 4, 0, 1] : Fin 5 → Fin 5) k := by
    decide
  have hr2s : ∀ k : Fin 5,
      ((finRotate 5 ^ 2).symm) k = (![3, 4, 0, 1, 2] : Fin 5 → Fin 5) k := by
    decide
  have hR5 : ∀ (x : Fin 5 → ℝ) (k : Fin 5),
      ((rMatrix 5)ᵀ *ᵥ x) k =
        (3 / 10 : ℝ) * (x ((![4, 0, 1, 2, 3] : Fin 5 → Fin 5) k) -
            x ((![1, 2, 3, 4, 0] : Fin 5 → Fin 5) k)) +
          (1 / 10 : ℝ) * (x ((![3, 4, 0, 1, 2] : Fin 5 → Fin 5) k) -
            x ((![2, 3, 4, 0, 1] : Fin 5 → Fin 5) k)) := by
    intro x k
    rw [rMatrix_transpose_mulVec_apply]
    have hIcc : Finset.Icc 1 ((5 - 1) / 2) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), pow_one, hr1, hrs, hr2, hr2s]
    norm_num
  have hstar1 : ∀ k : Fin 5,
      hodgeStar1 pentagonMesh β ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm k) =
        (![(0 : ℝ), 14 / 25, 7 / 25, -7 / 25, -14 / 25]) k := by
    intro k
    rw [hstar_apply, halfStar1_apply, mulVec, dotProduct]
    change ∑ j : Fin 5, w1Matrix pentagonMesh 0 k j *
        ((rMatrix 5)ᵀ *ᵥ faceProlong pentagonMesh 0 β) j = _
    simp_rw [w1Matrix_apply, faceArea_pentagonMesh, pentagonMesh_halfDartVec, inner_planarLift,
      hR5, hprolong]
    have hβ : ∀ j : Fin 5,
        β ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm j) =
          (![(1 : ℝ), 0, 0, 0, 0]) j := fun j ↦ by
      simp [β]
    simp_rw [hβ, hr1, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    rw [Fin.sum_univ_five]
    fin_cases k <;> norm_num
  rw [hstar_apply, halfStar1_apply, mulVec, dotProduct] at he
  change ∑ j : Fin 5, w1Matrix pentagonMesh 0 0 j *
      ((rMatrix 5)ᵀ *ᵥ faceProlong pentagonMesh 0 (hodgeStar1 pentagonMesh β)) j = _ at he
  simp_rw [w1Matrix_apply, faceArea_pentagonMesh, pentagonMesh_halfDartVec, inner_planarLift,
    hR5, hprolong, hstar1, hr1, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    starRingEnd_apply, star_trivial] at he
  rw [Fin.sum_univ_five] at he
  have hrhs : (-β) ((finGeomEdgeEquiv 5 5 (simplePolygonEnds 5)).symm 0) = -1 := by
    simp [β]
  rw [hrhs] at he
  norm_num at he

/-- Non-invertibility of $\star_0 \circ \star_2$ on `twoRectMesh 2`:
$\star_0(\star_2 ![1, 0]) \neq ![1, 0]$. -/
theorem hodgeStar0_hodgeStar2_twoRectMesh_ne :
    hodgeStar0 (twoRectMesh 2) (hodgeStar2 (twoRectMesh 2) ![(1 : ℝ), 0]) ≠ ![(1 : ℝ), 0] := by
  intro h
  have h0 := congrFun h 0
  rw [hodgeStar0_apply_eq_sum, faceArea_twoRectMesh_zero] at h0
  change (1 / (4 : ℝ)) *
      ∑ i : Fin 4, hodgeStar2 (twoRectMesh 2) ![(1 : ℝ), 0] ((twoRectMesh 2).halfDartSrc 0 i) =
    ![(1 : ℝ), 0] 0 at h0
  rw [Fin.sum_univ_four] at h0
  have hwt : ∀ v : Fin 6, (twoRectMesh 2).vertexWeight v =
      (twoRectMesh 2).faceArea 0 * fvMat (twoRectMesh 2) 0 v +
        (twoRectMesh 2).faceArea 1 * fvMat (twoRectMesh 2) 1 v := fun v ↦ by
    rw [PolygonalMesh.vertexWeight_def, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  have hstar2 : ∀ v : Fin 6,
      hodgeStar2 (twoRectMesh 2) ![(1 : ℝ), 0] v =
        ((twoRectMesh 2).vertexWeight v)⁻¹ * fvMat (twoRectMesh 2) 0 v := fun v ↦ by
    rw [hodgeStar2_apply_eq_sum, Fin.sum_univ_two]
    simp
  have hfv : ∀ (f : Fin 2) (v : Fin 6), fvMat (twoRectMesh 2) f v =
      ∑ i : Fin 4, Set.indicator {j : Fin 4 |
        (finSerreGraph 6 7 twoRectEnds).src (twoRectSides f j) = v}
        (fun _ ↦ (4 : ℝ)⁻¹) i := fun f v ↦ by
    change (twoRectMesh 2).faceVertexWeight f v = _
    rw [PolygonalMesh.faceVertexWeight_def]
    simp only [twoRectMesh_halfDart]
    rfl
  have hfv0 : ∀ v : Fin 6, fvMat (twoRectMesh 2) 0 v =
      (![(4⁻¹ : ℝ), 4⁻¹, 4⁻¹, 4⁻¹, 0, 0]) v := fun v ↦ by
    rw [hfv, Fin.sum_univ_four]
    simp only [twoRectSides_def, twoRectEnds_def, Set.indicator_apply, Set.mem_ofPred_eq]
    fin_cases v <;> simp [Fin.ext_iff]
  have hfv1 : ∀ v : Fin 6, fvMat (twoRectMesh 2) 1 v =
      (![(0 : ℝ), 4⁻¹, 4⁻¹, 0, 4⁻¹, 4⁻¹]) v := fun v ↦ by
    rw [hfv, Fin.sum_univ_four]
    simp only [twoRectSides_def, twoRectEnds_def, Set.indicator_apply, Set.mem_ofPred_eq]
    fin_cases v <;> simp [Fin.ext_iff]
  simp only [twoRectMesh_halfDartSrc, twoRectSides_def, twoRectEnds_def, hstar2, hwt,
    faceArea_twoRectMesh_zero, faceArea_twoRectMesh_one, hfv0, hfv1] at h0
  norm_num at h0

/-- Exactness $\star_2 \mu = 1$ on the closed boundaryless 3D `unitCubeMesh`. -/
theorem hodgeStar2_faceArea_unitCubeMesh :
    hodgeStar2 unitCubeMesh unitCubeMesh.faceArea = fun _ ↦ 1 :=
  hodgeStar2_faceArea unitCubeMesh nonzeroVertexWeights_unitCubeMesh

end Benchmarks

end Papers.arxiv_2401_15436
