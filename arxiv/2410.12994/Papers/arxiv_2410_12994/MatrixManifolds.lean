module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.Topology.Grassmannian.Basic

/-!
# Matrix Configuration Spaces, Stiefel Manifolds, and Grassmannian / Polar Quotients

This module formalizes Section 1.4 (`Notation`, lines 207–215) and the underlying matrix-manifold
quotient identifications of Section 1.5 (`Separable Shape Tensors`) of
Zachary Grey, Nicholas Fisher, and Andrew Glaws,
*Explainable Binary Classification of Separable Shape Ensembles* (`arXiv:2410.12994v1`).

## Main declarations

* `Papers.arxiv_2410_12994.glMatrixSet`, `Papers.arxiv_2410_12994.posDetGLSet`,
  `transpose_mul_self_of_mem_orthogonalGroup`, `mul_transpose_self_of_mem_orthogonalGroup`:
  $GL(d, \mathbb{R})$, $GL_+(d, \mathbb{R})$, and real $O(d)$ transpose identities.
* `Papers.arxiv_2410_12994.spdCone`:
  the cone $S^d_{++}$ of $d \times d$ symmetric positive definite real matrices (`Matrix.PosDef`).
* `Papers.arxiv_2410_12994.noncompactStiefel`, `Papers.arxiv_2410_12994.compactStiefel`:
  the non-compact Stiefel manifold $\mathbb{R}^{n \times d}_*$ of full-column-rank matrices and the
  compact Stiefel manifold $St(d, n) = \{V \in \mathbb{R}^{n \times d} : V^{\top} V = I_d\}$.
* `Papers.arxiv_2410_12994.glRightEquiv`, `Papers.arxiv_2410_12994.GrassmannQuotient`,
  `Papers.arxiv_2410_12994.NoncompactStiefelQuotient`,
  `Papers.arxiv_2410_12994.noncompactStiefelQuotientEquivFiniteGrassmannian`,
  `Papers.arxiv_2410_12994.noncompactStiefelQuotientEquivModuleGrassmannian`:
  the right-$GL(d, \mathbb{R})$ quotient $\mathbb{R}^{n \times d}_* / GL(d, \mathbb{R})$ and its
  canonical equivalences with `TauCeti.finiteGrassmannian ℝ d n` and `Module.Grassmannian`.
* `Papers.arxiv_2410_12994.soRightEquiv`, `Papers.arxiv_2410_12994.PosDetGLQuotientSO`,
  `Papers.arxiv_2410_12994.posDetGLQuotientSOEquivSpdCone`:
  the right-$SO(d)$ quotient $GL_+(d, \mathbb{R}) / SO(d)$ and its canonical polar equivalence with
  the symmetric positive definite cone $S^d_{++}$.

## Source correspondence

* Section 1.4 (`Notation`, lines 207–215) and Section 1.5 (`\label{subsec:SST}`, lines 239, 249):
  $GL(d, \mathbb{R})$, $GL_+(d, \mathbb{R})$, $O(d)$, $SO(d)$, $S^d_{++}$,
  $\mathbb{R}^{n\times d}_*$, $St(d, n)$, $Gr(d, n) \cong \mathbb{R}^{n\times d}_* / GL(d,
  \mathbb{R})$, and $S^d_{++} \cong GL_+(d, \mathbb{R}) / SO(d)$.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2410_12994

open Matrix
open scoped MatrixOrder

attribute [local instance] Classical.propDecidable

/-! ### General Linear Spaces $GL(d, \mathbb{R})$ and $GL_+(d, \mathbb{R})$ -/

/-- The general linear matrix space $GL(d, \mathbb{R})$ of $d \times d$ real matrices with
invertible (nonzero) determinant. -/
def glMatrixSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) := {M | IsUnit M.det}

theorem glMatrixSet_def (d : ℕ) : glMatrixSet d = {M | IsUnit M.det} := rfl

@[simp, grind =]
theorem mem_glMatrixSet_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ glMatrixSet d ↔ IsUnit M.det := Iff.rfl

theorem mem_glMatrixSet_iff_det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ glMatrixSet d ↔ M.det ≠ 0 := by rw [mem_glMatrixSet_iff, isUnit_iff_ne_zero]

theorem mem_glMatrixSet_iff_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ glMatrixSet d ↔ IsUnit M := (isUnit_iff_isUnit_det M).symm

/-- Bridge between `glMatrixSet d` and Mathlib's `Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
theorem mem_glMatrixSet_iff_exists_generalLinearGroup {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ glMatrixSet d ↔ ∃ g : GL (Fin d) ℝ, (g : Matrix (Fin d) (Fin d) ℝ) = M := by
  rw [mem_glMatrixSet_iff_isUnit, IsUnit]

/-- The identity matrix lies in $GL(d, \mathbb{R})$. -/
theorem one_mem_glMatrixSet (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ glMatrixSet d := by
  simp [glMatrixSet]

theorem mul_mem_glMatrixSet {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁ ∈ glMatrixSet d) (h₂ : M₂ ∈ glMatrixSet d) :
    M₁ * M₂ ∈ glMatrixSet d := by
  rw [mem_glMatrixSet_iff, det_mul]
  exact h₁.mul h₂

theorem inv_mem_glMatrixSet {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ glMatrixSet d) : M⁻¹ ∈ glMatrixSet d := by
  rw [mem_glMatrixSet_iff, det_nonsing_inv]
  exact IsUnit.ringInverse hM

theorem transpose_mem_glMatrixSet {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ glMatrixSet d) : Mᵀ ∈ glMatrixSet d := by
  rwa [mem_glMatrixSet_iff, det_transpose]

theorem orthogonalGroup_subset_glMatrixSet (d : ℕ) :
    (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ glMatrixSet d := by
  intro U hU
  exact Matrix.UnitaryGroup.det_isUnit ⟨U, hU⟩

/-- Left orthogonal identity $U^{\top} U = I_d$ for $U \in O(d)$. -/
theorem transpose_mul_self_of_mem_orthogonalGroup {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ * U = 1 := by
  simpa [star_eq_conjTranspose] using hU.1

/-- Right orthogonal identity $U U^{\top} = I_d$ for $U \in O(d)$. -/
theorem mul_transpose_self_of_mem_orthogonalGroup {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    U * Uᵀ = 1 := by
  simpa [star_eq_conjTranspose] using hU.2

/-- The orientation-preserving general linear subgroup $GL_+(d, \mathbb{R})$ of $d \times d$ real
matrices with strictly positive determinant. -/
def posDetGLSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | 0 < M.det}

theorem posDetGLSet_def (d : ℕ) :
    posDetGLSet d = {M : Matrix (Fin d) (Fin d) ℝ | 0 < M.det} :=
  rfl

@[simp, grind =]
theorem mem_posDetGLSet_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ posDetGLSet d ↔ 0 < M.det :=
  Iff.rfl

theorem posDetGLSet_subset_glMatrixSet (d : ℕ) : posDetGLSet d ⊆ glMatrixSet d := by
  intro M hM
  rw [mem_glMatrixSet_iff_det_ne_zero]
  exact ne_of_gt hM

/-- The identity matrix lies in $GL_+(d, \mathbb{R})$. -/
theorem one_mem_posDetGLSet (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ posDetGLSet d := by
  simp [posDetGLSet]

theorem mul_mem_posDetGLSet {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁ ∈ posDetGLSet d) (h₂ : M₂ ∈ posDetGLSet d) :
    M₁ * M₂ ∈ posDetGLSet d := by
  rw [mem_posDetGLSet_iff, det_mul]
  exact mul_pos h₁ h₂

theorem inv_mem_posDetGLSet {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ posDetGLSet d) : M⁻¹ ∈ posDetGLSet d := by
  rw [mem_posDetGLSet_iff, det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_pos.mpr hM

theorem transpose_mem_posDetGLSet {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ posDetGLSet d) : Mᵀ ∈ posDetGLSet d := by
  rwa [mem_posDetGLSet_iff, det_transpose]

theorem specialOrthogonalGroup_subset_posDetGLSet (d : ℕ) :
    (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ posDetGLSet d := by
  intro R hR
  rw [SetLike.mem_coe, mem_specialOrthogonalGroup_iff] at hR
  rw [mem_posDetGLSet_iff, hR.2]
  exact zero_lt_one

/-! ### Symmetric Positive Definite Cone $S^d_{++}$ and Stiefel Manifolds -/

/-- The cone $S^d_{++}$ of $d \times d$ symmetric positive definite real matrices. -/
def spdCone (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {P | P.PosDef}

theorem spdCone_def (d : ℕ) :
    spdCone d = {P : Matrix (Fin d) (Fin d) ℝ | P.PosDef} :=
  rfl

@[simp, grind =]
theorem mem_spdCone_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} :
    P ∈ spdCone d ↔ P.PosDef :=
  Iff.rfl

theorem isSymm_of_mem_spdCone {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ spdCone d) : P.IsSymm := by
  simpa [isHermitian_iff_isSymm] using hP.isHermitian

theorem posSemidef_of_mem_spdCone {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ spdCone d) : P.PosSemidef :=
  hP.posSemidef

theorem spdCone_subset_posDetGLSet (d : ℕ) : spdCone d ⊆ posDetGLSet d := by
  intro P hP
  exact hP.det_pos

theorem spdCone_subset_glMatrixSet (d : ℕ) : spdCone d ⊆ glMatrixSet d :=
  (spdCone_subset_posDetGLSet d).trans (posDetGLSet_subset_glMatrixSet d)

/-- The identity matrix lies in $S^d_{++}$. -/
theorem one_mem_spdCone (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ spdCone d :=
  PosDef.one

theorem diagonal_mem_spdCone {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) :
    Matrix.diagonal σ ∈ spdCone d :=
  PosDef.diagonal hσ

theorem congruence_mem_spdCone {d : ℕ} {P M : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ spdCone d) (hM : M ∈ glMatrixSet d) :
    Mᵀ * P * M ∈ spdCone d := by
  have hUnit : IsUnit M := (isUnit_iff_isUnit_det M).mpr hM
  simpa using hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hUnit)

theorem orthogonal_conj_mem_spdCone {d : ℕ} {P U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hP : P ∈ spdCone d) :
    U * P * Uᵀ ∈ spdCone d := by
  have hUt : Uᵀ ∈ glMatrixSet d :=
    transpose_mem_glMatrixSet (orthogonalGroup_subset_glMatrixSet d hU)
  simpa using congruence_mem_spdCone hP hUt

/-- The non-compact Stiefel manifold $\mathbb{R}^{n \times d}_*$ of $n \times d$ real matrices with
full column rank (injective linear action on $\mathbb{R}^d$, equivalently linearly independent
component columns). -/
def noncompactStiefel (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | Function.Injective X.mulVec}

theorem noncompactStiefel_def (n d : ℕ) :
    noncompactStiefel n d = {X : Matrix (Fin n) (Fin d) ℝ | Function.Injective X.mulVec} :=
  rfl

@[simp, grind =]
theorem mem_noncompactStiefel_iff {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ noncompactStiefel n d ↔ Function.Injective X.mulVec :=
  Iff.rfl

/-- A matrix lies in $\mathbb{R}^{n \times d}_*$ if and only if its $d$ column vectors are linearly
independent over $\mathbb{R}$. -/
theorem mem_noncompactStiefel_iff_linearIndependent_cols {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ noncompactStiefel n d ↔ LinearIndependent ℝ (fun j i ↦ X i j) := by
  rw [mem_noncompactStiefel_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hmul : X *ᵥ g = X *ᵥ 0 := by
      ext i
      simpa [mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hg i
    exact congr_fun (h hmul)
  · have hsub : ∑ j : Fin d, (u - v) j • (fun i ↦ X i j) = 0 := by
      ext i
      have hi := congr_fun huv i
      simp only [mulVec, dotProduct] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_comm,
        mul_sub, Finset.sum_sub_distrib, hi, sub_self, Pi.zero_apply]
    ext j
    exact sub_eq_zero.mp (h (u - v) hsub j)

/-- The compact Stiefel manifold $St(d, n) = \{V \in \mathbb{R}^{n \times d} : V^{\top} V = I_d\}$
of $n \times d$ real matrices with orthonormal columns. -/
def compactStiefel (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {V | Vᵀ * V = 1}

theorem compactStiefel_def (n d : ℕ) :
    compactStiefel n d = {V : Matrix (Fin n) (Fin d) ℝ | Vᵀ * V = 1} :=
  rfl

@[simp, grind =]
theorem mem_compactStiefel_iff {n d : ℕ} {V : Matrix (Fin n) (Fin d) ℝ} :
    V ∈ compactStiefel n d ↔ Vᵀ * V = 1 :=
  Iff.rfl

theorem compactStiefel_subset_noncompactStiefel (n d : ℕ) :
    compactStiefel n d ⊆ noncompactStiefel n d := by
  intro V hV u v huv
  have h1 : (Vᵀ * V) *ᵥ u = (Vᵀ * V) *ᵥ v := by
    simp [← mulVec_mulVec, huv]
  rwa [mem_compactStiefel_iff.mp hV, one_mulVec, one_mulVec] at h1

theorem mem_noncompactStiefel_iff_transpose_mul_self_posDef {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ noncompactStiefel n d ↔ (Xᵀ * X).PosDef := by
  refine ⟨fun hX ↦ ?_, fun hPos ↦ ?_⟩
  · simpa using PosDef.conjTranspose_mul_self X hX
  · intro u v huv
    have hmul : (Xᵀ * X) *ᵥ u = (Xᵀ * X) *ᵥ v := by
      simp [← mulVec_mulVec, huv]
    exact hPos.mulVec_injective hmul

theorem mem_noncompactStiefel_iff_transpose_mul_self_mem_spdCone {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} :
    X ∈ noncompactStiefel n d ↔ Xᵀ * X ∈ spdCone d :=
  mem_noncompactStiefel_iff_transpose_mul_self_posDef

theorem finrank_range_mulVecLin_of_mem_noncompactStiefel {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ noncompactStiefel n d) :
    Module.finrank ℝ (LinearMap.range X.mulVecLin) = d := by
  have hinj : Function.Injective X.mulVecLin := hX
  have hEquiv := (LinearEquiv.ofInjective X.mulVecLin hinj).symm.finrank_eq
  rw [hEquiv, Module.finrank_fin_fun]

theorem mul_mem_noncompactStiefel_of_mem_glMatrixSet {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ noncompactStiefel n d) (hM : M ∈ glMatrixSet d) :
    X * M ∈ noncompactStiefel n d := by
  rw [mem_noncompactStiefel_iff]
  have hM_inj : Function.Injective M.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det M).mpr hM)
  intro u v huv
  simp only [← mulVec_mulVec] at huv
  exact hM_inj (hX huv)

theorem mul_mem_compactStiefel_of_mem_orthogonalGroup {n d : ℕ}
    {V : Matrix (Fin n) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hV : V ∈ compactStiefel n d) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    V * U ∈ compactStiefel n d := by
  rw [mem_compactStiefel_iff, transpose_mul]
  calc
    Uᵀ * Vᵀ * (V * U) = Uᵀ * (Vᵀ * V) * U := by simp [Matrix.mul_assoc]
    _ = Uᵀ * U := by rw [mem_compactStiefel_iff.mp hV, Matrix.mul_one]
    _ = 1 := transpose_mul_self_of_mem_orthogonalGroup hU

/-! ### Grassmannian Quotient $Gr(d, n) \cong \mathbb{R}^{n \times d}_* / GL(d, \mathbb{R})$ -/

/-- Right-$GL(d, \mathbb{R})$ orbit relation on $n \times d$ matrices: $Y = X M$ for some
$M \in GL(d, \mathbb{R})$. -/
def glRightEquiv {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∃ M ∈ glMatrixSet d, Y = X * M

theorem glRightEquiv_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    glRightEquiv X Y ↔ ∃ M ∈ glMatrixSet d, Y = X * M :=
  Iff.rfl

@[refl]
theorem glRightEquiv_refl {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    glRightEquiv X X :=
  ⟨1, one_mem_glMatrixSet d, (Matrix.mul_one X).symm⟩

@[symm]
theorem glRightEquiv_symm {n d : ℕ} {X Y : Matrix (Fin n) (Fin d) ℝ}
    (h : glRightEquiv X Y) : glRightEquiv Y X := by
  rcases h with ⟨M, hM, rfl⟩
  refine ⟨M⁻¹, inv_mem_glMatrixSet hM, ?_⟩
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]

@[trans]
theorem glRightEquiv_trans {n d : ℕ} {X Y Z : Matrix (Fin n) (Fin d) ℝ}
    (h₁ : glRightEquiv X Y) (h₂ : glRightEquiv Y Z) : glRightEquiv X Z := by
  rcases h₁ with ⟨M₁, hM₁, rfl⟩
  rcases h₂ with ⟨M₂, hM₂, rfl⟩
  exact ⟨M₁ * M₂, mul_mem_glMatrixSet hM₁ hM₂, Matrix.mul_assoc X M₁ M₂⟩

theorem glRightEquiv_equivalence (n d : ℕ) :
    Equivalence (@glRightEquiv n d) :=
  ⟨glRightEquiv_refl, glRightEquiv_symm, glRightEquiv_trans⟩

/-- The setoid on $n \times d$ real matrices induced by the right action of $GL(d, \mathbb{R})$. -/
def glRightSetoid (n d : ℕ) : Setoid (Matrix (Fin n) (Fin d) ℝ) where
  r := glRightEquiv
  iseqv := glRightEquiv_equivalence n d

/-- The ambient quotient of $n \times d$ real matrices modulo right multiplication by
$GL(d, \mathbb{R})$. -/
def GrassmannQuotient (n d : ℕ) : Type :=
  Quotient (glRightSetoid n d)

/-- The equivalence class $[X]$ of an $n \times d$ matrix modulo right action of
$GL(d, \mathbb{R})$, representing discrete shape undulation. -/
def grassmannClass {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : GrassmannQuotient n d :=
  Quotient.mk (glRightSetoid n d) X

@[simp]
theorem grassmannClass_eq_iff {n d : ℕ} {X Y : Matrix (Fin n) (Fin d) ℝ} :
    grassmannClass X = grassmannClass Y ↔ glRightEquiv X Y :=
  Quotient.eq (r := glRightSetoid n d)

/-- Right-$GL_+(d, \mathbb{R})$ orbit relation on $n \times d$ matrices: $Y = X M$ for some
$M \in GL_+(d, \mathbb{R})$. -/
def posGlRightEquiv {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∃ M ∈ posDetGLSet d, Y = X * M

theorem posGlRightEquiv_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    posGlRightEquiv X Y ↔ ∃ M ∈ posDetGLSet d, Y = X * M :=
  Iff.rfl

@[refl]
theorem posGlRightEquiv_refl {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    posGlRightEquiv X X :=
  ⟨1, one_mem_posDetGLSet d, (Matrix.mul_one X).symm⟩

@[symm]
theorem posGlRightEquiv_symm {n d : ℕ} {X Y : Matrix (Fin n) (Fin d) ℝ}
    (h : posGlRightEquiv X Y) : posGlRightEquiv Y X := by
  rcases h with ⟨M, hM, rfl⟩
  refine ⟨M⁻¹, inv_mem_posDetGLSet hM, ?_⟩
  rw [Matrix.mul_assoc, mul_nonsing_inv _ (posDetGLSet_subset_glMatrixSet d hM), Matrix.mul_one]

@[trans]
theorem posGlRightEquiv_trans {n d : ℕ} {X Y Z : Matrix (Fin n) (Fin d) ℝ}
    (h₁ : posGlRightEquiv X Y) (h₂ : posGlRightEquiv Y Z) : posGlRightEquiv X Z := by
  rcases h₁ with ⟨M₁, hM₁, rfl⟩
  rcases h₂ with ⟨M₂, hM₂, rfl⟩
  exact ⟨M₁ * M₂, mul_mem_posDetGLSet hM₁ hM₂, Matrix.mul_assoc X M₁ M₂⟩

theorem posGlRightEquiv_equivalence (n d : ℕ) :
    Equivalence (@posGlRightEquiv n d) :=
  ⟨posGlRightEquiv_refl, posGlRightEquiv_symm, posGlRightEquiv_trans⟩

/-- The setoid on $n \times d$ real matrices induced by the right action of
$GL_+(d, \mathbb{R})$. -/
def posGlRightSetoid (n d : ℕ) : Setoid (Matrix (Fin n) (Fin d) ℝ) where
  r := posGlRightEquiv
  iseqv := posGlRightEquiv_equivalence n d

theorem glRightEquiv_of_posGlRightEquiv {n d : ℕ} {X Y : Matrix (Fin n) (Fin d) ℝ}
    (h : posGlRightEquiv X Y) : glRightEquiv X Y := by
  rcases h with ⟨M, hM, rfl⟩
  exact ⟨M, posDetGLSet_subset_glMatrixSet d hM, rfl⟩

private theorem range_mulVecLin_mul_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.range (X * M).mulVecLin ≤ LinearMap.range X.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  exact ⟨M *ᵥ v, by simp [mulVec_mulVec]⟩

/-- Two full-column-rank matrices $X, Y \in \mathbb{R}^{n \times d}_*$ lie in the same right
$GL(d, \mathbb{R})$ orbit if and only if they span the same $d$-dimensional column subspace of
$\mathbb{R}^n$, establishing $Gr(d, n) \cong \mathbb{R}^{n \times d}_* / GL(d, \mathbb{R})$. -/
theorem glRightEquiv_iff_range_mulVecLin_eq {n d : ℕ}
    {X Y : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ noncompactStiefel n d) (hY : Y ∈ noncompactStiefel n d) :
    glRightEquiv X Y ↔ LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun hrange ↦ ?_⟩
  · have hsymm := glRightEquiv_symm h
    rcases h with ⟨M, _, rfl⟩
    rcases hsymm with ⟨N, _, hXeq⟩
    refine le_antisymm ?_ (range_mulVecLin_mul_le X M)
    conv_lhs => rw [hXeq]
    exact range_mulVecLin_mul_le (X * M) N
  · let eX : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range X.mulVecLin :=
      LinearEquiv.ofInjective X.mulVecLin hX
    let eY : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range Y.mulVecLin :=
      LinearEquiv.ofInjective Y.mulVecLin hY
    let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      eY.trans ((LinearEquiv.ofEq _ _ hrange.symm).trans eX.symm)
    let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' e.toLinearMap
    let Minv : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hMMinv : M * Minv = 1 := by
      dsimp [M, Minv]
      rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
    have hM_mem : M ∈ glMatrixSet d := by
      rw [mem_glMatrixSet_iff_det_ne_zero]
      intro hdet
      have h1 : (M * Minv).det = 0 := by rw [det_mul, hdet, zero_mul]
      rw [hMMinv, det_one] at h1
      exact one_ne_zero h1
    refine ⟨M, hM_mem, ?_⟩
    have hv (v : Fin d → ℝ) : (X * M) *ᵥ v = Y *ᵥ v := by
      rw [← mulVec_mulVec]
      have hMv : M *ᵥ v = e v := by simp [M]
      rw [hMv]
      have hsub : (eX (e v) : Fin n → ℝ) = (eY v : Fin n → ℝ) := by simp [e]
      exact hsub
    ext i j
    have hj := congr_fun (hv (Pi.single j 1)) i
    simpa using hj.symm

theorem grassmannClass_eq_iff_range_mulVecLin_eq {n d : ℕ}
    {X Y : Matrix (Fin n) (Fin d) ℝ}
    (hX : X ∈ noncompactStiefel n d) (hY : Y ∈ noncompactStiefel n d) :
    grassmannClass X = grassmannClass Y ↔
      LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin := by
  rw [grassmannClass_eq_iff, glRightEquiv_iff_range_mulVecLin_eq hX hY]

/-- Induced right-$GL(d, \mathbb{R})$ setoid restricted to the non-compact Stiefel manifold
$\mathbb{R}^{n \times d}_*$. -/
def noncompactStiefelSetoid (n d : ℕ) :
    Setoid {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d} where
  r X Y := glRightEquiv X.1 Y.1
  iseqv :=
    ⟨fun X ↦ glRightEquiv_refl X.1, fun h ↦ glRightEquiv_symm h,
      fun h₁ h₂ ↦ glRightEquiv_trans h₁ h₂⟩

/-- The exact Grassmannian quotient $\mathbb{R}^{n \times d}_* / GL(d, \mathbb{R})$. -/
def NoncompactStiefelQuotient (n d : ℕ) : Type :=
  Quotient (noncompactStiefelSetoid n d)

/-- Column-span map sending a full-rank matrix $X \in \mathbb{R}^{n \times d}_*$ to its
$d$-dimensional column subspace in `TauCeti.finiteGrassmannian ℝ d n`. -/
def noncompactStiefelToFiniteGrassmannian {n d : ℕ}
    (X : {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d}) :
    TauCeti.finiteGrassmannian ℝ d n :=
  ⟨LinearMap.range X.1.mulVecLin, finrank_range_mulVecLin_of_mem_noncompactStiefel X.2⟩

private theorem range_mulVecLin_eq_span_cols {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    LinearMap.range X.mulVecLin = Submodule.span ℝ (Set.range fun j i ↦ X i j) := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext i
    simpa [mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hc i
  · ext i
    simpa [mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hc i

/-- Canonical forward map $\mathbb{R}^{n \times d}_* / GL(d, \mathbb{R}) \to Gr(d, n)$ into
`TauCeti.finiteGrassmannian ℝ d n`. -/
def noncompactStiefelQuotientToFiniteGrassmannian {n d : ℕ} :
    NoncompactStiefelQuotient n d → TauCeti.finiteGrassmannian ℝ d n :=
  Quotient.lift noncompactStiefelToFiniteGrassmannian fun X Y h ↦
    Subtype.ext ((glRightEquiv_iff_range_mulVecLin_eq X.2 Y.2).mp h)

@[simp]
theorem noncompactStiefelQuotientToFiniteGrassmannian_mk {n d : ℕ}
    (X : {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d}) :
    noncompactStiefelQuotientToFiniteGrassmannian
      (Quotient.mk (noncompactStiefelSetoid n d) X) = noncompactStiefelToFiniteGrassmannian X :=
  rfl

/-- Bijectivity of the Grassmannian column-span map on $\mathbb{R}^{n \times d}_* / GL(d,
\mathbb{R})$. -/
theorem bijective_noncompactStiefelQuotientToFiniteGrassmannian (n d : ℕ) :
    Function.Bijective (@noncompactStiefelQuotientToFiniteGrassmannian n d) := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun X Y hXY ↦ ?_) hq
    exact Quotient.sound
      ((glRightEquiv_iff_range_mulVecLin_eq X.2 Y.2).mpr (congr_arg Subtype.val hXY))
  · intro V
    obtain ⟨f, rfl⟩ := TauCeti.finiteGrassmannian.frameSpan_surjective V
    let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦ f.1 j i
    have hcols : (fun j i ↦ X i j) = f.1 := rfl
    have hX : X ∈ noncompactStiefel n d := by
      rw [mem_noncompactStiefel_iff_linearIndependent_cols, hcols]
      exact f.2
    refine ⟨Quotient.mk (noncompactStiefelSetoid n d) ⟨X, hX⟩, Subtype.ext ?_⟩
    rw [noncompactStiefelQuotientToFiniteGrassmannian_mk,
      TauCeti.finiteGrassmannian.coe_frameSpan]
    exact (range_mulVecLin_eq_span_cols X).trans (by rw [hcols])

/-- Canonical bijection $\mathbb{R}^{n \times d}_* / GL(d, \mathbb{R}) \simeq Gr(d, n)$ identifying
`NoncompactStiefelQuotient n d` with `TauCeti.finiteGrassmannian ℝ d n`. -/
def noncompactStiefelQuotientEquivFiniteGrassmannian (n d : ℕ) :
    NoncompactStiefelQuotient n d ≃ TauCeti.finiteGrassmannian ℝ d n :=
  Equiv.ofBijective noncompactStiefelQuotientToFiniteGrassmannian
    (bijective_noncompactStiefelQuotientToFiniteGrassmannian n d)

@[simp]
theorem noncompactStiefelQuotientEquivFiniteGrassmannian_mk {n d : ℕ}
    (X : {X : Matrix (Fin n) (Fin d) ℝ // X ∈ noncompactStiefel n d}) :
    noncompactStiefelQuotientEquivFiniteGrassmannian n d
      (Quotient.mk (noncompactStiefelSetoid n d) X) = noncompactStiefelToFiniteGrassmannian X :=
  rfl

/-- Canonical bijection $\mathbb{R}^{n \times d}_* / GL(d, \mathbb{R}) \simeq
\mathrm{Module.Grassmannian}\,\mathbb{R}\,(\mathrm{Fin}\,n \to \mathbb{R})\,(n - d)$ for
$d \le n$. -/
def noncompactStiefelQuotientEquivModuleGrassmannian {n d : ℕ} (h : d ≤ n) :
    NoncompactStiefelQuotient n d ≃ Module.Grassmannian ℝ (Fin n → ℝ) (n - d) :=
  (noncompactStiefelQuotientEquivFiniteGrassmannian n d).trans
    (TauCeti.finiteGrassmannian.equivModuleGrassmannian ℝ h)

/-! ### Polar Scale Quotient $S^d_{++} \cong GL_+(d, \mathbb{R}) / SO(d)$ -/

/-- Right-$SO(d)$ orbit relation on $d \times d$ real matrices: $M_2 = M_1 R$ for some
$R \in SO(d)$, whose quotient on $GL_+(d, \mathbb{R})$ identifies with $S^d_{++}$. -/
def soRightEquiv {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, M₂ = M₁ * R

theorem soRightEquiv_def {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    soRightEquiv M₁ M₂ ↔ ∃ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, M₂ = M₁ * R :=
  Iff.rfl

@[refl]
theorem soRightEquiv_refl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    soRightEquiv M M :=
  ⟨1, Submonoid.one_mem _, (Matrix.mul_one M).symm⟩

@[symm]
theorem soRightEquiv_symm {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h : soRightEquiv M₁ M₂) : soRightEquiv M₂ M₁ := by
  rcases h with ⟨R, hR, rfl⟩
  let Rgrp : Matrix.specialOrthogonalGroup (Fin d) ℝ := ⟨R, hR⟩
  refine ⟨(Rgrp⁻¹).1, (Rgrp⁻¹).2, ?_⟩
  have hmul : R * (Rgrp⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel Rgrp)
  rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

@[trans]
theorem soRightEquiv_trans {d : ℕ} {M₁ M₂ M₃ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : soRightEquiv M₁ M₂) (h₂ : soRightEquiv M₂ M₃) : soRightEquiv M₁ M₃ := by
  rcases h₁ with ⟨R₁, hR₁, rfl⟩
  rcases h₂ with ⟨R₂, hR₂, rfl⟩
  exact ⟨R₁ * R₂, Submonoid.mul_mem _ hR₁ hR₂, Matrix.mul_assoc M₁ R₁ R₂⟩

theorem soRightEquiv_equivalence (d : ℕ) :
    Equivalence (@soRightEquiv d) :=
  ⟨soRightEquiv_refl, soRightEquiv_symm, soRightEquiv_trans⟩

/-- The setoid on $d \times d$ matrices induced by the right action of $SO(d)$. -/
def soRightSetoid (d : ℕ) : Setoid (Matrix (Fin d) (Fin d) ℝ) where
  r := soRightEquiv
  iseqv := soRightEquiv_equivalence d

theorem mem_posDetGLSet_of_soRightEquiv {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁ ∈ posDetGLSet d) (h : soRightEquiv M₁ M₂) : M₂ ∈ posDetGLSet d := by
  rcases h with ⟨R, hR, rfl⟩
  exact mul_mem_posDetGLSet h₁ (specialOrthogonalGroup_subset_posDetGLSet d hR)

theorem mul_transpose_self_of_mem_spdCone_of_mem_orthogonalGroup {d : ℕ}
    {P R : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ spdCone d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (P * R) * (P * R)ᵀ = P ^ 2 := by
  rw [transpose_mul]
  calc
    P * R * (Rᵀ * Pᵀ) = P * (R * Rᵀ) * Pᵀ := by simp [Matrix.mul_assoc]
    _ = P * Pᵀ := by rw [mul_transpose_self_of_mem_orthogonalGroup hR, Matrix.mul_one]
    _ = P ^ 2 := by rw [(isSymm_of_mem_spdCone hP).eq, sq]

/-- If two positive semidefinite matrices have the same square, they are equal. -/
theorem eq_of_posSemidef_of_sq_eq {d : ℕ} {P₁ P₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : P₁.PosSemidef) (h₂ : P₂.PosSemidef) (hsq : P₁ ^ 2 = P₂ ^ 2) :
    P₁ = P₂ := by
  have hsqrt₁ : CFC.sqrt (P₁ ^ 2) = P₁ :=
    (CFC.sqrt_eq_iff (P₁ ^ 2) P₁ (nonneg_iff_posSemidef.mpr (h₁.pow 2))
      (nonneg_iff_posSemidef.mpr h₁)).mpr (sq P₁).symm
  have hsqrt₂ : CFC.sqrt (P₂ ^ 2) = P₂ :=
    (CFC.sqrt_eq_iff (P₂ ^ 2) P₂ (nonneg_iff_posSemidef.mpr (h₂.pow 2))
      (nonneg_iff_posSemidef.mpr h₂)).mpr (sq P₂).symm
  rw [← hsqrt₁, hsq, hsqrt₂]

/-- Uniqueness of the SPD representative in each right-$SO(d)$ orbit: if $P_1, P_2 \in S^d_{++}$
are equivalent modulo right multiplication by $SO(d)$, then $P_1 = P_2$. -/
theorem eq_of_mem_spdCone_of_soRightEquiv {d : ℕ} {P₁ P₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : P₁ ∈ spdCone d) (h₂ : P₂ ∈ spdCone d) (h : soRightEquiv P₁ P₂) :
    P₁ = P₂ := by
  rcases h with ⟨R, hR, hP₂⟩
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (mem_specialOrthogonalGroup_iff.mp hR).1
  have hsq : P₂ ^ 2 = P₁ ^ 2 := by
    calc
      P₂ ^ 2 = P₂ * P₂ᵀ := by rw [sq, (isSymm_of_mem_spdCone h₂).eq]
      _ = (P₁ * R) * (P₁ * R)ᵀ := by rw [hP₂]
      _ = P₁ ^ 2 := mul_transpose_self_of_mem_spdCone_of_mem_orthogonalGroup h₁ hR_orth
  exact (eq_of_posSemidef_of_sq_eq h₂.posSemidef h₁.posSemidef hsq).symm

/-- Existence of the left SPD polar decomposition on $GL_+(d, \mathbb{R})$: every
$M \in GL_+(d, \mathbb{R})$ factors as $M = P R$ with $P = \sqrt{M M^{\top}} \in S^d_{++}$ and
$R \in SO(d)$. -/
theorem exists_spdCone_mul_specialOrthogonal_of_mem_posDetGLSet {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ posDetGLSet d) :
    ∃ P ∈ spdCone d, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ, M = P * R := by
  have hUnit : IsUnit M :=
    (isUnit_iff_isUnit_det M).mpr (posDetGLSet_subset_glMatrixSet d hM)
  let A : GL (Fin d) ℝ := hUnit.unit
  let P : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt ((A : Matrix (Fin d) (Fin d) ℝ) * star A)
  let U : Matrix.orthogonalGroup (Fin d) ℝ := Units.polarUnitary A
  have hP : P ∈ spdCone d := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A
  have hmul : P * U.1 = M := Units.sqrt_mul_star_mul_polarUnitary A
  have hdetU : U.1.det = 1 := by
    have hdet := Matrix.GeneralLinearGroup.det_polarUnitary A
    change U.1.det = M.det / ‖M.det‖ at hdet
    rw [hdet, Real.norm_eq_abs, abs_of_pos hM, div_self hM.ne']
  exact ⟨P, hP, U.1, mem_specialOrthogonalGroup_iff.mpr ⟨U.2, hdetU⟩, hmul.symm⟩

/-- Induced right-$SO(d)$ setoid restricted to $GL_+(d, \mathbb{R})$. -/
def posDetGLSOSetoid (d : ℕ) :
    Setoid {M : Matrix (Fin d) (Fin d) ℝ // M ∈ posDetGLSet d} where
  r M₁ M₂ := soRightEquiv M₁.1 M₂.1
  iseqv :=
    ⟨fun M ↦ soRightEquiv_refl M.1, fun h ↦ soRightEquiv_symm h,
      fun h₁ h₂ ↦ soRightEquiv_trans h₁ h₂⟩

/-- The quotient space $GL_+(d, \mathbb{R}) / SO(d)$. -/
def PosDetGLQuotientSO (d : ℕ) : Type :=
  Quotient (posDetGLSOSetoid d)

/-- Canonical left polar SPD factor $\sqrt{M M^{\top}} \in S^d_{++}$ of
$M \in GL_+(d, \mathbb{R})$. -/
def posDetGLPolarSPD {d : ℕ}
    (M : {M : Matrix (Fin d) (Fin d) ℝ // M ∈ posDetGLSet d}) :
    {P : Matrix (Fin d) (Fin d) ℝ // P ∈ spdCone d} :=
  let hUnit : IsUnit M.1 :=
    (isUnit_iff_isUnit_det M.1).mpr (posDetGLSet_subset_glMatrixSet d M.2)
  let A : GL (Fin d) ℝ := hUnit.unit
  ⟨CFC.sqrt ((A : Matrix (Fin d) (Fin d) ℝ) * star A),
    Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A⟩

theorem soRightEquiv_posDetGLPolarSPD {d : ℕ}
    (M : {M : Matrix (Fin d) (Fin d) ℝ // M ∈ posDetGLSet d}) :
    soRightEquiv (posDetGLPolarSPD M).1 M.1 := by
  let hUnit : IsUnit M.1 :=
    (isUnit_iff_isUnit_det M.1).mpr (posDetGLSet_subset_glMatrixSet d M.2)
  let A : GL (Fin d) ℝ := hUnit.unit
  let U : Matrix.orthogonalGroup (Fin d) ℝ := Units.polarUnitary A
  have hdetU : U.1.det = 1 := by
    have hdet := Matrix.GeneralLinearGroup.det_polarUnitary A
    change U.1.det = M.1.det / ‖M.1.det‖ at hdet
    rw [hdet, Real.norm_eq_abs, abs_of_pos M.2, div_self M.2.ne']
  exact ⟨U.1, mem_specialOrthogonalGroup_iff.mpr ⟨U.2, hdetU⟩,
    (Units.sqrt_mul_star_mul_polarUnitary A).symm⟩

/-- Canonical bijection $GL_+(d, \mathbb{R}) / SO(d) \simeq S^d_{++}$ identifying each right-$SO(d)$
orbit in $GL_+(d, \mathbb{R})$ with its unique symmetric positive definite polar representative. -/
def posDetGLQuotientSOEquivSpdCone (d : ℕ) :
    PosDetGLQuotientSO d ≃ {P : Matrix (Fin d) (Fin d) ℝ // P ∈ spdCone d} where
  toFun := Quotient.lift posDetGLPolarSPD fun M₁ M₂ h ↦ Subtype.ext <|
    eq_of_mem_spdCone_of_soRightEquiv (posDetGLPolarSPD M₁).2 (posDetGLPolarSPD M₂).2
      (soRightEquiv_trans (soRightEquiv_trans (soRightEquiv_posDetGLPolarSPD M₁) h)
        (soRightEquiv_symm (soRightEquiv_posDetGLPolarSPD M₂)))
  invFun P := Quotient.mk (posDetGLSOSetoid d) ⟨P.1, spdCone_subset_posDetGLSet d P.2⟩
  left_inv q := Quotient.inductionOn q fun M ↦
    Quotient.sound (soRightEquiv_posDetGLPolarSPD M)
  right_inv P := Subtype.ext <|
    eq_of_mem_spdCone_of_soRightEquiv
      (posDetGLPolarSPD ⟨P.1, spdCone_subset_posDetGLSet d P.2⟩).2 P.2
      (soRightEquiv_posDetGLPolarSPD ⟨P.1, spdCone_subset_posDetGLSet d P.2⟩)

@[simp]
theorem posDetGLQuotientSOEquivSpdCone_mk {d : ℕ}
    (M : {M : Matrix (Fin d) (Fin d) ℝ // M ∈ posDetGLSet d}) :
    posDetGLQuotientSOEquivSpdCone d (Quotient.mk (posDetGLSOSetoid d) M) =
      posDetGLPolarSPD M :=
  rfl

@[simp]
theorem posDetGLQuotientSOEquivSpdCone_symm_apply {d : ℕ}
    (P : {P : Matrix (Fin d) (Fin d) ℝ // P ∈ spdCone d}) :
    (posDetGLQuotientSOEquivSpdCone d).symm P =
      Quotient.mk (posDetGLSOSetoid d) ⟨P.1, spdCone_subset_posDetGLSet d P.2⟩ :=
  rfl

/-- Orthogonal spectral decomposition of any symmetric positive definite matrix
$G \in S^d_{++}$: $G = U \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2) U^{\top}$ with $U \in O(d)$
and strictly positive singular values $\sigma_j > 0$. -/
theorem exists_ortho_eigendecomp_of_mem_spdCone {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G ∈ spdCone d) :
    ∃ (U : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ j : Fin d, 0 < σ j) ∧
      G = U.1 * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * U.1ᵀ := by
  have hHerm : G.IsHermitian := hG.isHermitian
  let U : Matrix.orthogonalGroup (Fin d) ℝ := hHerm.eigenvectorUnitary
  let σ : Fin d → ℝ := fun j ↦ Real.sqrt (hHerm.eigenvalues j)
  have hσ_pos : ∀ j : Fin d, 0 < σ j := fun j ↦ Real.sqrt_pos.mpr (hG.eigenvalues_pos j)
  have hsq : (fun j : Fin d ↦ (σ j) ^ 2) = hHerm.eigenvalues := by
    ext j
    exact Real.sq_sqrt (hG.eigenvalues_pos j).le
  refine ⟨U, σ, hσ_pos, ?_⟩
  have hspec := hHerm.spectral_theorem
  simpa [U, hsq, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hspec

/-- Orientation-preserving spectral decomposition of any $G \in S^d_{++}$:
$G = U \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2) U^{\top}$ with $U \in SO(d)$
($\det U = 1 > 0$) and $\sigma_j > 0$. -/
theorem exists_specialOrthogonal_eigendecomp_of_mem_spdCone {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G ∈ spdCone d) :
    ∃ (U : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      U.1.det = 1 ∧ (∀ j : Fin d, 0 < σ j) ∧
      G = U.1 * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * U.1ᵀ := by
  obtain ⟨U, σ, hσ, hG_eq⟩ := exists_ortho_eigendecomp_of_mem_spdCone hG
  have hdet_sq : U.1.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det (transpose_mul_self_of_mem_orthogonalGroup U.2)
    rwa [det_mul, det_transpose, det_one, ← sq] at h1
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨U, σ, hdet1, hσ, hG_eq⟩
  · cases d with
    | zero =>
      exfalso; norm_num [Matrix.det_fin_zero] at hdet_neg1
    | succ m =>
      let sgn : Fin (m + 1) → ℝ := fun j ↦ if j = 0 then -1 else 1
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal sgn
      have hD_sq : D * D = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; ext j; simp [sgn]; split_ifs <;> norm_num
      have hD_orth : D ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
        rw [mem_unitaryGroup_iff']
        simpa [D, star_eq_conjTranspose] using hD_sq
      let U' : Matrix.orthogonalGroup (Fin (m + 1)) ℝ := ⟨U.1 * D, Submonoid.mul_mem _ U.2 hD_orth⟩
      have hD_det : D.det = -1 := by
        rw [det_diagonal, Fin.prod_univ_succ]
        simp [sgn]
      have hU'_det : U'.1.det = 1 := by
        change (U.1 * D).det = 1
        rw [det_mul, hdet_neg1, hD_det]; ring
      have hD_comm : D * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * D =
          Matrix.diagonal (fun j ↦ (σ j) ^ 2) := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; ext j; simp [sgn]; split_ifs <;> ring
      have hD_tr : Dᵀ = D := diagonal_transpose sgn
      refine ⟨U', σ, hU'_det, hσ, ?_⟩
      calc
        G = U.1 * (D * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * D) * U.1ᵀ := by rw [hD_comm, hG_eq]
        _ = U'.1 * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * U'.1ᵀ := by
          simp only [U', transpose_mul, hD_tr, Matrix.mul_assoc]

end Papers.arxiv_2410_12994
