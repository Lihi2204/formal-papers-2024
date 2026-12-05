module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18338.BoxScheme
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Symmetry and Positive Definiteness of the Extended Box-DFM Stiffness Matrix (Theorem A.1)

Formalizes the complete stiffness matrix analysis from Xu and Gläser (`arXiv:2404.18338v1`,
Remark 3.2, Remark 3.3, and Appendix A, Theorem A.1): assembly of the bulk, barrier, fracture,
`\eqref{eq:BoxB}`, and `\eqref{eq:BoxFB}` stiffness matrices, symmetry via Lemma A.1 and the
three explicit off-diagonal barrier cases (`-3/4`, `+1/8`, `-1/8`), the sum-of-squares barrier
quadratic form, positive semidefiniteness, kernel characterization (constant functions on
connected domains not enclosed by impermeable barriers), strict positive definiteness
(`Matrix.PosDef`) after imposing a Dirichlet boundary condition (both for constant coefficients
and for the piecewise-constant generalization with `κ ≥ 0`), and SPD preservation under both
fracture-barrier intersection treatments of Remark 3.3, proved entirely under standard Lean axioms.

## Main declarations

* `bulkStiffness`, `barrierStiffness`, `fractureStiffness`, `boxBStiffness`, `boxFBStiffness`,
  `reducedStiffness`.
* `bulkStiffness_isSymm`, `barrierStiffness_isSymm`, `fractureStiffness_isSymm`,
  `boxBStiffness_isSymm`, `boxFBStiffness_isSymm`.
* `sharedBarrierHalfEdgeWeight`, `barrierStiffness_sameVertex`, `barrierStiffness_sameSide_edge`,
  `barrierStiffness_oppositeSide_edge`.
* `dotProduct_mulVec_bulkStiffness_nonneg`, `dotProduct_mulVec_bulkStiffness_eq_zero_iff`,
  `dotProduct_mulVec_barrierStiffness_eq_sum_squares`,
  `dotProduct_mulVec_barrierStiffness_nonneg`, `dotProduct_mulVec_barrierStiffness_eq_zero_iff`,
  `dotProduct_mulVec_fractureStiffness_nonneg`, `boxBStiffness_posSemidef`,
  `boxFBStiffness_posSemidef`.
* `boxBStiffness_quad_eq_zero_iff_const_piecewise`, `boxBStiffness_quad_eq_zero_iff_const`,
  `boxBStiffness_reduced_posDef_piecewise`, `boxBStiffness_reduced_posDef`,
  `boxFBStiffness_reduced_posDef_piecewise`, `boxFBStiffness_reduced_posDef`,
  `boxBStiffness_dirichlet_quad_pos`, `boxFBStiffness_penetration_quad_pos`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.2, Appendix A
  (`\label{app:SPD}`, Theorem A.1 and piecewise-constant relaxation).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18338

open FiniteElement NumericalAnalysis.FiniteVolume
open scoped InnerProductSpace Matrix

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

section StiffnessMatrices

variable {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
variable (hmesh : IsConformingMesh Ω mesh σ Q) (barriers : Finset (Tri2 × Fin 3))

/-! ### 1. Stiffness Matrix Assembly and Matrix-Vector Identities -/

/-- Bulk dual-box stiffness matrix `A_bulk(i, j) = -∫_{∂B_i \ Γ} K_m ∇φ_j · n ds`. -/
def bulkStiffness (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ :=
  Matrix.of fun i j ↦ bulkBoxFlux hmesh barriers K i (lagrangeBasisVec hmesh barriers j)

@[simp] theorem bulkStiffness_apply (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i j : ExtendedNode hmesh barriers) :
    bulkStiffness hmesh barriers K i j =
      bulkBoxFlux hmesh barriers K i (lagrangeBasisVec hmesh barriers j) := by rfl

/-- Barrier stiffness matrix `A_bar(i, j) = -∫_{∂B_i ∩ Γ} κ (φ_j⁺ - φ_j⁻) ds`. -/
def barrierStiffness (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ) :
    Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ :=
  Matrix.of fun i j ↦ barrierBoxFlux hmesh barriers hbar κ i (lagrangeBasisVec hmesh barriers j)

@[simp] theorem barrierStiffness_apply (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (i j : ExtendedNode hmesh barriers) :
    barrierStiffness hmesh barriers hbar κ i j =
      barrierBoxFlux hmesh barriers hbar κ i (lagrangeBasisVec hmesh barriers j) := by rfl

/-- High-permeable fracture stiffness matrix `A_frac(i, j) = -∑_k a k_f ∂φ_j/∂ν_k(x_k^F)`. -/
def fractureStiffness (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (α : Tri2 × Fin 3 → ℝ) :
    Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ :=
  Matrix.of fun i j ↦
    fractureBoxFlux hmesh barriers fractures hfrac α i (lagrangeBasisVec hmesh barriers j)

@[simp] theorem fractureStiffness_apply (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (i j : ExtendedNode hmesh barriers) :
    fractureStiffness hmesh barriers fractures hfrac α i j =
      fractureBoxFlux hmesh barriers fractures hfrac α i (lagrangeBasisVec hmesh barriers j) := by
  rfl

/-- Total stiffness matrix of the extended Box-DFM with barriers (`eq:BoxB`). -/
def boxBStiffness (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (κ : Tri2 × Fin 3 → ℝ) :
    Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ :=
  bulkStiffness hmesh barriers K + barrierStiffness hmesh barriers hbar κ

theorem boxBStiffness_def (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (κ : Tri2 × Fin 3 → ℝ) :
    boxBStiffness hmesh barriers hbar K κ =
      bulkStiffness hmesh barriers K + barrierStiffness hmesh barriers hbar κ := by rfl

/-- Total stiffness matrix of the combined extended Box-DFM with fractures and barriers
(`eq:BoxFB`). -/
def boxFBStiffness (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α κ : Tri2 × Fin 3 → ℝ) :
    Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ :=
  bulkStiffness hmesh barriers K +
    fractureStiffness hmesh barriers fractures hfrac α +
    barrierStiffness hmesh barriers hbar κ

theorem boxFBStiffness_def (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α κ : Tri2 × Fin 3 → ℝ) :
    boxFBStiffness hmesh barriers hbar fractures hfrac K α κ =
      bulkStiffness hmesh barriers K +
        fractureStiffness hmesh barriers fractures hfrac α +
        barrierStiffness hmesh barriers hbar κ := by rfl

/-- Principal submatrix obtained by eliminating a finite set of Dirichlet nodes `dirNodes`. -/
def reducedStiffness
    (A : Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ)
    (dirNodes : Finset (ExtendedNode hmesh barriers)) :
    Matrix { i : ExtendedNode hmesh barriers // i ∉ dirNodes }
      { i : ExtendedNode hmesh barriers // i ∉ dirNodes } ℝ :=
  A.submatrix Subtype.val Subtype.val

@[simp] theorem reducedStiffness_apply
    (A : Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ)
    (dirNodes : Finset (ExtendedNode hmesh barriers))
    (i j : { i : ExtendedNode hmesh barriers // i ∉ dirNodes }) :
    reducedStiffness hmesh barriers A dirNodes i j = A i.1 j.1 := by rfl

/-- Action of `bulkStiffness` on a nodal vector reproduces `bulkBoxFlux`. -/
theorem mulVec_bulkStiffness_apply (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) (i : ExtendedNode hmesh barriers) :
    (bulkStiffness hmesh barriers K *ᵥ v) i = bulkBoxFlux hmesh barriers K i v := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ j : ExtendedNode hmesh barriers, bulkStiffness hmesh barriers K i j * v j
        = ∑ j : ExtendedNode hmesh barriers,
            bulkBoxFlux hmesh barriers K i (v j • lagrangeBasisVec hmesh barriers j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bulkStiffness_apply, bulkBoxFlux_smul, mul_comm]
    _ = bulkBoxFlux hmesh barriers K i
          (∑ j : ExtendedNode hmesh barriers, v j • lagrangeBasisVec hmesh barriers j) := by
          rw [bulkBoxFlux_sum]
    _ = bulkBoxFlux hmesh barriers K i v := by
          rw [← eq_sum_smul_lagrangeBasisVec hmesh barriers v]

/-- Action of `barrierStiffness` on a nodal vector reproduces `barrierBoxFlux`. -/
theorem mulVec_barrierStiffness_apply (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (v : ExtendedNode hmesh barriers → ℝ) (i : ExtendedNode hmesh barriers) :
    (barrierStiffness hmesh barriers hbar κ *ᵥ v) i =
      barrierBoxFlux hmesh barriers hbar κ i v := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ j : ExtendedNode hmesh barriers, barrierStiffness hmesh barriers hbar κ i j * v j
        = ∑ j : ExtendedNode hmesh barriers,
            barrierBoxFlux hmesh barriers hbar κ i (v j • lagrangeBasisVec hmesh barriers j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [barrierStiffness_apply, barrierBoxFlux_smul hmesh barriers hbar hκ, mul_comm]
    _ = barrierBoxFlux hmesh barriers hbar κ i
          (∑ j : ExtendedNode hmesh barriers, v j • lagrangeBasisVec hmesh barriers j) := by
          rw [barrierBoxFlux_sum hmesh barriers _ hbar hκ]
    _ = barrierBoxFlux hmesh barriers hbar κ i v := by
          rw [← eq_sum_smul_lagrangeBasisVec hmesh barriers v]

/-- Action of `fractureStiffness` on a nodal vector reproduces `fractureBoxFlux`. -/
theorem mulVec_fractureStiffness_apply (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) (i : ExtendedNode hmesh barriers) :
    (fractureStiffness hmesh barriers fractures hfrac α *ᵥ v) i =
      fractureBoxFlux hmesh barriers fractures hfrac α i v := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ j : ExtendedNode hmesh barriers,
        fractureStiffness hmesh barriers fractures hfrac α i j * v j
        = ∑ j : ExtendedNode hmesh barriers,
            fractureBoxFlux hmesh barriers fractures hfrac α i
              (v j • lagrangeBasisVec hmesh barriers j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fractureStiffness_apply, fractureBoxFlux_smul, mul_comm]
    _ = fractureBoxFlux hmesh barriers fractures hfrac α i
          (∑ j : ExtendedNode hmesh barriers, v j • lagrangeBasisVec hmesh barriers j) := by
          rw [fractureBoxFlux_sum]
    _ = fractureBoxFlux hmesh barriers fractures hfrac α i v := by
          rw [← eq_sum_smul_lagrangeBasisVec hmesh barriers v]

/-- Action of `boxBStiffness` equals the left-hand side of `eq:BoxB`. -/
theorem mulVec_boxBStiffness_apply (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (v : ExtendedNode hmesh barriers → ℝ) (i : ExtendedNode hmesh barriers) :
    (boxBStiffness hmesh barriers hbar K κ *ᵥ v) i =
      bulkBoxFlux hmesh barriers K i v + barrierBoxFlux hmesh barriers hbar κ i v := by
  rw [boxBStiffness_def, Matrix.add_mulVec, Pi.add_apply, mulVec_bulkStiffness_apply,
    mulVec_barrierStiffness_apply hmesh barriers hbar hκ]

/-- Action of `boxFBStiffness` equals the left-hand side of `eq:BoxFB`. -/
theorem mulVec_boxFBStiffness_apply (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Tri2 × Fin 3 → ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (v : ExtendedNode hmesh barriers → ℝ) (i : ExtendedNode hmesh barriers) :
    (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ *ᵥ v) i =
      bulkBoxFlux hmesh barriers K i v +
        fractureBoxFlux hmesh barriers fractures hfrac α i v +
        barrierBoxFlux hmesh barriers hbar κ i v := by
  rw [boxFBStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    mulVec_bulkStiffness_apply, mulVec_fractureStiffness_apply,
    mulVec_barrierStiffness_apply hmesh barriers hbar hκ]

/-- Bilinear form identity for `bulkStiffness`. -/
theorem dotProduct_mulVec_bulkStiffness (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct u (bulkStiffness hmesh barriers K *ᵥ v) = bulkFEMForm hmesh barriers K v u := by
  rw [dotProduct]
  calc
    ∑ i, u i * (bulkStiffness hmesh barriers K *ᵥ v) i
        = ∑ i, u i * bulkBoxFlux hmesh barriers K i v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mulVec_bulkStiffness_apply]
    _ = bulkFEMForm hmesh barriers K v u := sum_mul_bulkBoxFlux_eq_bulkFEMForm hmesh barriers K u v

/-- Bilinear form identity for `barrierStiffness`. -/
theorem dotProduct_mulVec_barrierStiffness (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct u (barrierStiffness hmesh barriers hbar κ *ᵥ v) =
      barrierBilinForm hmesh barriers hbar κ u v := by
  rw [dotProduct]
  calc
    ∑ i, u i * (barrierStiffness hmesh barriers hbar κ *ᵥ v) i
        = ∑ i, u i * barrierBoxFlux hmesh barriers hbar κ i v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mulVec_barrierStiffness_apply hmesh barriers hbar hκ]
    _ = barrierBilinForm hmesh barriers hbar κ u v :=
          sum_mul_barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ u v

/-- Bilinear form identity for `fractureStiffness`. -/
theorem dotProduct_mulVec_fractureStiffness (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct u (fractureStiffness hmesh barriers fractures hfrac α *ᵥ v) =
      fractureFEMForm hmesh barriers fractures hfrac α u v := by
  rw [dotProduct]
  calc
    ∑ i, u i * (fractureStiffness hmesh barriers fractures hfrac α *ᵥ v) i
        = ∑ i, u i * fractureBoxFlux hmesh barriers fractures hfrac α i v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mulVec_fractureStiffness_apply]
    _ = fractureFEMForm hmesh barriers fractures hfrac α u v :=
          sum_mul_fractureBoxFlux_eq_fractureFEMForm hmesh barriers fractures hfrac α u v

/-- Bilinear form identity for `boxBStiffness`. -/
theorem dotProduct_mulVec_boxBStiffness (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct u (boxBStiffness hmesh barriers hbar K κ *ᵥ v) =
      bulkFEMForm hmesh barriers K v u + barrierBilinForm hmesh barriers hbar κ u v := by
  rw [boxBStiffness_def, Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_bulkStiffness,
    dotProduct_mulVec_barrierStiffness hmesh barriers hbar hκ]

/-- Bilinear form identity for `boxFBStiffness`. -/
theorem dotProduct_mulVec_boxFBStiffness (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Tri2 × Fin 3 → ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct u (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ *ᵥ v) =
      bulkFEMForm hmesh barriers K v u +
        fractureFEMForm hmesh barriers fractures hfrac α u v +
        barrierBilinForm hmesh barriers hbar κ u v := by
  rw [boxFBStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_bulkStiffness, dotProduct_mulVec_fractureStiffness,
    dotProduct_mulVec_barrierStiffness hmesh barriers hbar hκ]

/-! ### 2. Symmetry and Explicit Off-Diagonal Barrier Entries (Theorem A.1, Part 1) -/

/-- Symmetry of the bulk stiffness matrix for symmetric cellwise permeability tensors. -/
theorem bulkStiffness_isSymm {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ T ∈ mesh, (K T).IsSymm) : (bulkStiffness hmesh barriers K).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bulkStiffness_apply, bulkBoxFlux_eq_bulkFEMForm]
  exact bulkFEMForm_symm hmesh barriers hK _ _

/-- Symmetry of the barrier stiffness matrix for partner-symmetric transmissibilities `κ`. -/
theorem barrierStiffness_isSymm (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p) :
    (barrierStiffness hmesh barriers hbar κ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, barrierStiffness_apply,
    barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ]
  exact barrierBilinForm_symm hmesh barriers hbar κ _ _

/-- Symmetry of the high-permeable fracture stiffness matrix (Remark 3.2). -/
theorem fractureStiffness_isSymm (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ) :
    (fractureStiffness hmesh barriers fractures hfrac α).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fractureStiffness_apply, fractureBoxFlux_eq_fractureFEMForm]
  exact fractureFEMForm_symm hmesh barriers fractures hfrac α _ _

/-- Symmetry of the `eq:BoxB` stiffness matrix (Theorem A.1, Part 1). -/
theorem boxBStiffness_isSymm (hbar : IsBarrierSet hmesh barriers)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).IsSymm)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p) :
    (boxBStiffness hmesh barriers hbar K κ).IsSymm := by
  rw [boxBStiffness_def]
  exact (bulkStiffness_isSymm hmesh barriers hK).add
    (barrierStiffness_isSymm hmesh barriers hbar hκ)

/-- Symmetry of the combined `eq:BoxFB` stiffness matrix. -/
theorem boxFBStiffness_isSymm (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).IsSymm)
    (α : Tri2 × Fin 3 → ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p) :
    (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ).IsSymm := by
  rw [boxFBStiffness_def]
  exact ((bulkStiffness_isSymm hmesh barriers hK).add
    (fractureStiffness_isSymm hmesh barriers fractures hfrac α)).add
    (barrierStiffness_isSymm hmesh barriers hbar hκ)

/-- Integrated barrier transmissibility `∫_{∂B_i ∩ ∂B_j} κ ds` along all barrier half-edges
separating distinct extended nodes `i ≠ j` located at the same primal vertex. -/
def sharedBarrierHalfEdgeWeight (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (i j : ExtendedNode hmesh barriers) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ barriers.attach,
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
    let is := insideStartNode hmesh barriers p.1 hp
    let os := outsideStartNode hmesh barriers p.1 hp
    let ie := insideEndNode hmesh barriers p.1 hp
    let oe := outsideEndNode hmesh barriers p.1 hp
    κ p.1 * (edgeLength p.1.1 p.1.2 / 2) *
      ((if (is = i ∧ os = j) ∨ (os = i ∧ is = j) then (1 : ℝ) else 0) +
       (if (ie = i ∧ oe = j) ∨ (oe = i ∧ ie = j) then (1 : ℝ) else 0))

/-- Case 1 of Theorem A.1: if `i ≠ j` lie at the same primal vertex (`nodePoint i = nodePoint j`),
then `A_bar(i, j) = -(3 / 4) * ∫_{∂B_i ∩ ∂B_j} κ ds`. -/
theorem barrierStiffness_sameVertex (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {i j : ExtendedNode hmesh barriers} (hne : i ≠ j)
    (hpt : nodePoint hmesh barriers i = nodePoint hmesh barriers j) :
    barrierStiffness hmesh barriers hbar κ i j =
      -(3 / 4 : ℝ) * sharedBarrierHalfEdgeWeight hmesh barriers hbar κ i j := by
  rw [barrierStiffness_apply, barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ,
    barrierBilinForm_def, sharedBarrierHalfEdgeWeight]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
  have hse : edgeStart p.1.1 p.1.2 ≠ edgeEnd p.1.1 p.1.2 := by
    rw [← points_startIdx, ← points_endIdx]
    exact fun h ↦ startIdx_ne_endIdx p.1.2 (p.1.1.independent.injective h)
  dsimp only
  rw [jumpStart_lagrangeBasisVec, jumpEnd_lagrangeBasisVec, jumpStart_lagrangeBasisVec,
    jumpEnd_lagrangeBasisVec]
  set is := insideStartNode hmesh barriers p.1 hp
  set os := outsideStartNode hmesh barriers p.1 hp
  set ie := insideEndNode hmesh barriers p.1 hp
  set oe := outsideEndNode hmesh barriers p.1 hp
  have hno_cross : ∀ (a b : ExtendedNode hmesh barriers),
      (a = is ∨ a = os) → (b = ie ∨ b = oe) → ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i) := by
    intro a b ha hb
    have hpa : nodePoint hmesh barriers a = edgeStart p.1.1 p.1.2 := by
      rcases ha with rfl | rfl <;> simp [is, os]
    have hpb : nodePoint hmesh barriers b = edgeEnd p.1.1 p.1.2 := by
      rcases hb with rfl | rfl <;> simp [ie, oe]
    exact ⟨fun ⟨h1, h2⟩ ↦ hse (hpa.symm.trans ((congrArg (nodePoint hmesh barriers) h1).trans
        (hpt.trans ((congrArg (nodePoint hmesh barriers) h2).symm.trans hpb)))),
      fun ⟨h1, h2⟩ ↦ hse (hpa.symm.trans ((congrArg (nodePoint hmesh barriers) h1).trans
        (hpt.symm.trans ((congrArg (nodePoint hmesh barriers) h2).symm.trans hpb))))⟩
  have hdisj_is_ie : ¬ ((is = i ∨ os = i) ∧ (ie = j ∨ oe = j)) := by
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact (hno_cross is ie (Or.inl rfl) (Or.inl rfl)).1 ⟨h1, h2⟩
    · exact (hno_cross is oe (Or.inl rfl) (Or.inr rfl)).1 ⟨h1, h2⟩
    · exact (hno_cross os ie (Or.inr rfl) (Or.inl rfl)).1 ⟨h1, h2⟩
    · exact (hno_cross os oe (Or.inr rfl) (Or.inr rfl)).1 ⟨h1, h2⟩
  have hdisj_je_is : ¬ ((is = j ∨ os = j) ∧ (ie = i ∨ oe = i)) := by
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact (hno_cross is ie (Or.inl rfl) (Or.inl rfl)).2 ⟨h1, h2⟩
    · exact (hno_cross is oe (Or.inl rfl) (Or.inr rfl)).2 ⟨h1, h2⟩
    · exact (hno_cross os ie (Or.inr rfl) (Or.inl rfl)).2 ⟨h1, h2⟩
    · exact (hno_cross os oe (Or.inr rfl) (Or.inr rfl)).2 ⟨h1, h2⟩
  have hcross1 :
      (if os = i then (1 : ℝ) else 0) - (if is = i then 1 else 0) ≠ 0 →
      (if oe = j then (1 : ℝ) else 0) - (if ie = j then 1 else 0) = 0 := by
    intro hne1
    have hi_s : is = i ∨ os = i := by
      by_contra hc; push Not at hc; simp [hc.1, hc.2] at hne1
    have hj_ne : ie ≠ j ∧ oe ≠ j :=
      ⟨fun h ↦ hdisj_is_ie ⟨hi_s, Or.inl h⟩, fun h ↦ hdisj_is_ie ⟨hi_s, Or.inr h⟩⟩
    simp [hj_ne.1, hj_ne.2]
  have hcross2 :
      (if oe = i then (1 : ℝ) else 0) - (if ie = i then 1 else 0) ≠ 0 →
      (if os = j then (1 : ℝ) else 0) - (if is = j then 1 else 0) = 0 := by
    intro hne2
    have hi_e : ie = i ∨ oe = i := by
      by_contra hc; push Not at hc; simp [hc.1, hc.2] at hne2
    have hj_ne : is ≠ j ∧ os ≠ j :=
      ⟨fun h ↦ hdisj_je_is ⟨Or.inl h, hi_e⟩, fun h ↦ hdisj_je_is ⟨Or.inr h, hi_e⟩⟩
    simp [hj_ne.1, hj_ne.2]
  have hprod1 :
      ((if os = i then (1 : ℝ) else 0) - (if is = i then 1 else 0)) *
        ((if oe = j then (1 : ℝ) else 0) - (if ie = j then 1 else 0)) = 0 := by
    by_cases h0 : (if os = i then (1 : ℝ) else 0) - (if is = i then 1 else 0) = 0
    · rw [h0, zero_mul]
    · rw [hcross1 h0, mul_zero]
  have hprod2 :
      ((if oe = i then (1 : ℝ) else 0) - (if ie = i then 1 else 0)) *
        ((if os = j then (1 : ℝ) else 0) - (if is = j then 1 else 0)) = 0 := by
    by_cases h0 : (if oe = i then (1 : ℝ) else 0) - (if ie = i then 1 else 0) = 0
    · rw [h0, zero_mul]
    · rw [hcross2 h0, mul_zero]
  have hstart :
      ((if os = i then (1 : ℝ) else 0) - (if is = i then 1 else 0)) *
        ((if os = j then (1 : ℝ) else 0) - (if is = j then 1 else 0)) =
      -(if (is = i ∧ os = j) ∨ (os = i ∧ is = j) then (1 : ℝ) else 0) := by
    by_cases hsi : is = i <;> by_cases hosi : os = i <;>
      by_cases hsj : is = j <;> by_cases hosj : os = j <;>
      simp_all
  have hend :
      ((if oe = i then (1 : ℝ) else 0) - (if ie = i then 1 else 0)) *
        ((if oe = j then (1 : ℝ) else 0) - (if ie = j then 1 else 0)) =
      -(if (ie = i ∧ oe = j) ∨ (oe = i ∧ ie = j) then (1 : ℝ) else 0) := by
    by_cases hei : ie = i <;> by_cases hoei : oe = i <;>
      by_cases hej : ie = j <;> by_cases hoej : oe = j <;>
      simp_all
  rw [hprod1, hprod2, hstart, hend]
  ring

private lemma barrierStiffness_singleEdge_eval (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {p : Tri2 × Fin 3} (hp_bar : p ∈ barriers)
    {i j : ExtendedNode hmesh barriers}
    (hpt_ne : nodePoint hmesh barriers i ≠ nodePoint hmesh barriers j)
    (hi_pt : nodePoint hmesh barriers i = edgeStart p.1 p.2)
    (hj_pt : nodePoint hmesh barriers j = edgeEnd p.1 p.2) :
    let hp : p ∈ interiorMeshFacets Ω mesh := hbar.subset_interior hp_bar
    barrierStiffness hmesh barriers hbar κ i j =
      κ p * edgeLength p.1 p.2 *
        ((1 / 8 : ℝ) *
          (jumpStart hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) *
              jumpEnd hmesh barriers p hp (lagrangeBasisVec hmesh barriers j) +
            jumpEnd hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) *
              jumpStart hmesh barriers p hp (lagrangeBasisVec hmesh barriers j))) := by
  classical
  dsimp only
  have hp : p ∈ interiorMeshFacets Ω mesh := hbar.subset_interior hp_bar
  set q := hmesh.interiorPartner p
  have hq_bar : q ∈ barriers := hbar.partner_mem hp_bar
  have hpq_ne : p ≠ q := fun heq ↦ by
    have hnorm_eq : simplexOutwardNormal q.1 q.2 = simplexOutwardNormal p.1 p.2 :=
      congrArg (fun r : Tri2 × Fin 3 ↦ simplexOutwardNormal r.1 r.2) heq.symm
    have hneg := (hmesh.interiorPartner_spec hp).2.2
    have h0 : simplexOutwardNormal p.1 p.2 = 0 := by
      have htwo : (2 : ℝ) • simplexOutwardNormal p.1 p.2 = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [← hnorm_eq, hneg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    have h1 := norm_simplexOutwardNormal p.1 p.2
    rw [h0, norm_zero] at h1; norm_num at h1
  let pSub : { r // r ∈ barriers } := ⟨p, hp_bar⟩
  let qSub : { r // r ∈ barriers } := ⟨q, hq_bar⟩
  have hne_pq : pSub ≠ qSub := fun h ↦ hpq_ne (congrArg Subtype.val h)
  let term : { r // r ∈ barriers } → ℝ := fun r ↦
    let hr : r.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior r.2
    κ r.1 * edgeLength r.1.1 r.1.2 *
      ((3 / 8 : ℝ) * (jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
            jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) +
          jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
            jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j)) +
        (1 / 8 : ℝ) * (jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
            jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) +
          jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
            jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j)))
  have hzero_other : ∀ r : { r // r ∈ barriers }, r ≠ pSub → r ≠ qSub → term r = 0 := by
    intro r hrp hrq
    have hr : r.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior r.2
    have hns_i : ∀ (a : ExtendedNode hmesh barriers), nodePoint hmesh barriers a ≠
        nodePoint hmesh barriers i → a ≠ i := fun a ha heq ↦ ha (congrArg _ heq)
    have hns_j : ∀ (a : ExtendedNode hmesh barriers), nodePoint hmesh barriers a ≠
        nodePoint hmesh barriers j → a ≠ j := fun a ha heq ↦ ha (congrArg _ heq)
    by_cases hface_eq :
        (edgeStart r.1.1 r.1.2 = edgeStart p.1 p.2 ∧ edgeEnd r.1.1 r.1.2 = edgeEnd p.1 p.2) ∨
        (edgeStart r.1.1 r.1.2 = edgeEnd p.1 p.2 ∧ edgeEnd r.1.1 r.1.2 = edgeStart p.1 p.2)
    · exfalso
      have hsf : simplexFace r.1.1 r.1.2 = simplexFace p.1 p.2 := by
        rw [simplexFace_eq_segment, simplexFace_eq_segment]
        rcases hface_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, segment_symm]
      rcases eq_or_eq_partner_of_simplexFace_eq hmesh hp hr hsf with h1 | h2
      · exact hrp (Subtype.ext h1)
      · exact hrq (Subtype.ext h2)
    · have hjs_i_j : jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
          jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) = 0 := by
        rw [jumpStart_lagrangeBasisVec, jumpStart_lagrangeBasisVec]
        by_cases h1 : edgeStart r.1.1 r.1.2 = nodePoint hmesh barriers i
        · have h2 : edgeStart r.1.1 r.1.2 ≠ nodePoint hmesh barriers j := h1 ▸ hpt_ne
          have h3 : outsideStartNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          have h4 : insideStartNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          simp [h3, h4]
        · have h3 : outsideStartNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          have h4 : insideStartNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          simp [h3, h4]
      have hje_i_j : jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
          jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) = 0 := by
        rw [jumpEnd_lagrangeBasisVec, jumpEnd_lagrangeBasisVec]
        by_cases h1 : edgeEnd r.1.1 r.1.2 = nodePoint hmesh barriers i
        · have h2 : edgeEnd r.1.1 r.1.2 ≠ nodePoint hmesh barriers j := h1 ▸ hpt_ne
          have h3 : outsideEndNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          have h4 : insideEndNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          simp [h3, h4]
        · have h3 : outsideEndNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          have h4 : insideEndNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          simp [h3, h4]
      have hcross1 : jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
          jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) = 0 := by
        rw [jumpStart_lagrangeBasisVec, jumpEnd_lagrangeBasisVec]
        by_cases h1 : edgeStart r.1.1 r.1.2 = nodePoint hmesh barriers i
        · have h2 : edgeEnd r.1.1 r.1.2 ≠ nodePoint hmesh barriers j := fun h2 ↦
            hface_eq (Or.inl ⟨h1.trans hi_pt, h2.trans hj_pt⟩)
          have h3 : outsideEndNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          have h4 : insideEndNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          simp [h3, h4]
        · have h3 : outsideStartNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          have h4 : insideStartNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          simp [h3, h4]
      have hcross2 : jumpEnd hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers i) *
          jumpStart hmesh barriers r.1 hr (lagrangeBasisVec hmesh barriers j) = 0 := by
        rw [jumpEnd_lagrangeBasisVec, jumpStart_lagrangeBasisVec]
        by_cases h1 : edgeEnd r.1.1 r.1.2 = nodePoint hmesh barriers i
        · have h2 : edgeStart r.1.1 r.1.2 ≠ nodePoint hmesh barriers j := fun h2 ↦
            hface_eq (Or.inr ⟨h2.trans hj_pt, h1.trans hi_pt⟩)
          have h3 : outsideStartNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          have h4 : insideStartNode hmesh barriers r.1 hr ≠ j := hns_j _ (by simp [h2])
          simp [h3, h4]
        · have h3 : outsideEndNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          have h4 : insideEndNode hmesh barriers r.1 hr ≠ i := hns_i _ (by simp [h1])
          simp [h3, h4]
      simp [term, hjs_i_j, hje_i_j, hcross1, hcross2]
  let pairSet : Finset { r // r ∈ barriers } := {pSub, qSub}
  have hsum_pair : ∑ r ∈ barriers.attach, term r = term pSub + term qSub := by
    rw [← Finset.sum_subset (s₁ := pairSet)
      (fun r _ ↦ Finset.mem_attach _ r)
      (fun r _ hr ↦ by
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact hzero_other r hr.1 hr.2),
      Finset.sum_pair hne_pq]
  have hterm_q : term qSub = term pSub := by
    dsimp only [term, pSub, qSub]
    rw [hκ p hp_bar, edgeLength_interiorPartner hmesh hp,
      jumpBilin_interiorPartner hmesh barriers hp]
  have hdiag_p :
      jumpStart hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) *
          jumpStart hmesh barriers p hp (lagrangeBasisVec hmesh barriers j) = 0 ∧
      jumpEnd hmesh barriers p hp (lagrangeBasisVec hmesh barriers i) *
          jumpEnd hmesh barriers p hp (lagrangeBasisVec hmesh barriers j) = 0 := by
    constructor
    · rw [jumpStart_lagrangeBasisVec, jumpStart_lagrangeBasisVec]
      have h1 : outsideStartNode hmesh barriers p hp ≠ j := fun h ↦
        hpt_ne (hi_pt.trans ((nodePoint_outsideStartNode hmesh barriers p hp).symm.trans
          (congrArg (nodePoint hmesh barriers) h)))
      have h2 : insideStartNode hmesh barriers p hp ≠ j := fun h ↦
        hpt_ne (hi_pt.trans ((nodePoint_insideStartNode hmesh barriers p hp).symm.trans
          (congrArg (nodePoint hmesh barriers) h)))
      simp [h1, h2]
    · rw [jumpEnd_lagrangeBasisVec, jumpEnd_lagrangeBasisVec]
      have h1 : outsideEndNode hmesh barriers p hp ≠ i := fun h ↦
        hpt_ne.symm (hj_pt.trans ((nodePoint_outsideEndNode hmesh barriers p hp).symm.trans
          (congrArg (nodePoint hmesh barriers) h)))
      have h2 : insideEndNode hmesh barriers p hp ≠ i := fun h ↦
        hpt_ne.symm (hj_pt.trans ((nodePoint_insideEndNode hmesh barriers p hp).symm.trans
          (congrArg (nodePoint hmesh barriers) h)))
      simp [h1, h2]
  rw [barrierStiffness_apply, barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ,
    barrierBilinForm_def]
  change (1 / 2 : ℝ) * ∑ r ∈ barriers.attach, term r = _
  rw [hsum_pair, hterm_q]
  dsimp only [term, pSub]
  rw [hdiag_p.1, hdiag_p.2]
  ring

/-- Case 2 of Theorem A.1: if `i` and `j` are the two non-tip endpoints of a barrier edge `p` on
the same side of `Γ`, then `A_bar(i, j) = (1 / 8) * ∫_e κ ds`. -/
theorem barrierStiffness_sameSide_edge (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {p : Tri2 × Fin 3} (hp_bar : p ∈ barriers)
    {i j : ExtendedNode hmesh barriers}
    (hi_in : insideStartNode hmesh barriers p (hbar.subset_interior hp_bar) = i)
    (hi_out : outsideStartNode hmesh barriers p (hbar.subset_interior hp_bar) ≠ i)
    (hj_in : insideEndNode hmesh barriers p (hbar.subset_interior hp_bar) = j)
    (hj_out : outsideEndNode hmesh barriers p (hbar.subset_interior hp_bar) ≠ j) :
    barrierStiffness hmesh barriers hbar κ i j = (1 / 8 : ℝ) * (κ p * edgeLength p.1 p.2) := by
  have hp : p ∈ interiorMeshFacets Ω mesh := hbar.subset_interior hp_bar
  have hi_pt : nodePoint hmesh barriers i = edgeStart p.1 p.2 := by rw [← hi_in]; simp
  have hj_pt : nodePoint hmesh barriers j = edgeEnd p.1 p.2 := by rw [← hj_in]; simp
  have hpt_ne : nodePoint hmesh barriers i ≠ nodePoint hmesh barriers j := by
    rw [hi_pt, hj_pt, ← points_startIdx, ← points_endIdx]
    exact fun h ↦ startIdx_ne_endIdx p.2 (p.1.independent.injective h)
  have hji : j ≠ i := fun h ↦ hpt_ne (congrArg (nodePoint hmesh barriers) h.symm)
  have hi_oe : outsideEndNode hmesh barriers p hp ≠ i := fun h ↦
    hpt_ne.symm (hj_pt.trans ((nodePoint_outsideEndNode hmesh barriers p hp).symm.trans
      (congrArg (nodePoint hmesh barriers) h)))
  rw [barrierStiffness_singleEdge_eval hmesh barriers hbar hκ hp_bar hpt_ne hi_pt hj_pt,
    jumpStart_lagrangeBasisVec, jumpEnd_lagrangeBasisVec, jumpEnd_lagrangeBasisVec,
    jumpStart_lagrangeBasisVec]
  simp [hi_in, hi_out, hj_in, hj_out, hji, hi_oe]
  ring

/-- Case 3 of Theorem A.1: if `i` and `j` are the two non-tip endpoints of a barrier edge `p` on
opposite sides of `Γ`, then `A_bar(i, j) = -(1 / 8) * ∫_e κ ds`. -/
theorem barrierStiffness_oppositeSide_edge (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {p : Tri2 × Fin 3} (hp_bar : p ∈ barriers)
    {i j : ExtendedNode hmesh barriers}
    (hi_in : insideStartNode hmesh barriers p (hbar.subset_interior hp_bar) = i)
    (hi_out : outsideStartNode hmesh barriers p (hbar.subset_interior hp_bar) ≠ i)
    (hj_out : outsideEndNode hmesh barriers p (hbar.subset_interior hp_bar) = j)
    (hj_in : insideEndNode hmesh barriers p (hbar.subset_interior hp_bar) ≠ j) :
    barrierStiffness hmesh barriers hbar κ i j = -(1 / 8 : ℝ) * (κ p * edgeLength p.1 p.2) := by
  have hp : p ∈ interiorMeshFacets Ω mesh := hbar.subset_interior hp_bar
  have hi_pt : nodePoint hmesh barriers i = edgeStart p.1 p.2 := by rw [← hi_in]; simp
  have hj_pt : nodePoint hmesh barriers j = edgeEnd p.1 p.2 := by rw [← hj_out]; simp
  have hpt_ne : nodePoint hmesh barriers i ≠ nodePoint hmesh barriers j := by
    rw [hi_pt, hj_pt, ← points_startIdx, ← points_endIdx]
    exact fun h ↦ startIdx_ne_endIdx p.2 (p.1.independent.injective h)
  have hji : j ≠ i := fun h ↦ hpt_ne (congrArg (nodePoint hmesh barriers) h.symm)
  have hi_ie : insideEndNode hmesh barriers p hp ≠ i := fun h ↦
    hpt_ne.symm (hj_pt.trans ((nodePoint_insideEndNode hmesh barriers p hp).symm.trans
      (congrArg (nodePoint hmesh barriers) h)))
  rw [barrierStiffness_singleEdge_eval hmesh barriers hbar hκ hp_bar hpt_ne hi_pt hj_pt,
    jumpStart_lagrangeBasisVec, jumpEnd_lagrangeBasisVec, jumpEnd_lagrangeBasisVec,
    jumpStart_lagrangeBasisVec]
  simp [hi_in, hi_out, hj_in, hj_out, hji, hi_ie]
  ring

/-! ### 3. Quadratic Forms and Positive Semidefiniteness (Theorem A.1, Part 2) -/

private lemma inner_toEuclideanLin_self_eq_dotProduct (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Vec2) :
    ⟪Matrix.toEuclideanLin M x, x⟫_ℝ = dotProduct x.ofLp (M *ᵥ x.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp [Matrix.toLpLin_apply, RCLike.inner_apply]

private lemma inner_toEuclideanLin_nonneg_of_posDef {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (x : Vec2) : 0 ≤ ⟪Matrix.toEuclideanLin M x, x⟫_ℝ := by
  rw [inner_toEuclideanLin_self_eq_dotProduct]
  by_cases hx : x.ofLp = 0
  · simp [hx]
  · exact le_of_lt (by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx)

private lemma inner_toEuclideanLin_eq_zero_iff_of_posDef {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (x : Vec2) : ⟪Matrix.toEuclideanLin M x, x⟫_ℝ = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  have hpos : 0 < ⟪Matrix.toEuclideanLin M x, x⟫_ℝ := by
    rw [inner_toEuclideanLin_self_eq_dotProduct]
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx'
  linarith

/-- Nonnegativity of the bulk quadratic form for SPD cellwise permeability tensors. -/
theorem dotProduct_mulVec_bulkStiffness_nonneg {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ T ∈ mesh, (K T).PosDef) (v : ExtendedNode hmesh barriers → ℝ) :
    0 ≤ dotProduct v (bulkStiffness hmesh barriers K *ᵥ v) := by
  rw [dotProduct_mulVec_bulkStiffness, bulkFEMForm_eq_sum_triArea]
  exact Finset.sum_nonneg fun T _ ↦
    mul_nonneg (triArea_pos T.1).le (inner_toEuclideanLin_nonneg_of_posDef (hK T.1 T.2) _)

/-- The bulk quadratic form vanishes iff `cellGrad v T` vanishes on every triangle `T ∈ mesh`. -/
theorem dotProduct_mulVec_bulkStiffness_eq_zero_iff {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ T ∈ mesh, (K T).PosDef) (v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct v (bulkStiffness hmesh barriers K *ᵥ v) = 0 ↔
      ∀ T (hT : T ∈ mesh), cellGrad hmesh barriers v T hT = 0 := by
  rw [dotProduct_mulVec_bulkStiffness, bulkFEMForm_eq_sum_triArea,
    Finset.sum_eq_zero_iff_of_nonneg (fun T _ ↦
      mul_nonneg (triArea_pos T.1).le (inner_toEuclideanLin_nonneg_of_posDef (hK T.1 T.2) _))]
  constructor
  · intro h T hT
    have hT0 := h ⟨T, hT⟩ (Finset.mem_attach _ _)
    have hinner : ⟪Matrix.toEuclideanLin (K T) (cellGrad hmesh barriers v T hT),
        cellGrad hmesh barriers v T hT⟫_ℝ = 0 :=
      (mul_eq_zero.mp hT0).resolve_left (triArea_pos T).ne'
    exact (inner_toEuclideanLin_eq_zero_iff_of_posDef (hK T hT) _).mp hinner
  · intro h T _
    rw [h T.1 T.2, map_zero, inner_zero_left, mul_zero]

/-- Sum-of-squares formula for the barrier stiffness quadratic form (Appendix A, Theorem A.1):
`vᵀ A_bar v = (1/16) ∑_{p ∈ barriers} κ_p |e_p| (2 ⟦v⟧_a² + 2 ⟦v⟧_b² + (⟦v⟧_a + ⟦v⟧_b)²)`
(equivalently `(1/8) ∑_{e ∈ ℰ^Γ}` over undirected barrier edges). -/
theorem dotProduct_mulVec_barrierStiffness_eq_sum_squares (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct v (barrierStiffness hmesh barriers hbar κ *ᵥ v) =
      (1 / 16 : ℝ) * ∑ p ∈ barriers.attach,
        let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
        κ p.1 * edgeLength p.1.1 p.1.2 *
          (2 * jumpStart hmesh barriers p.1 hp v ^ 2 +
            2 * jumpEnd hmesh barriers p.1 hp v ^ 2 +
            (jumpStart hmesh barriers p.1 hp v + jumpEnd hmesh barriers p.1 hp v) ^ 2) := by
  rw [dotProduct_mulVec_barrierStiffness hmesh barriers hbar hκ, barrierBilinForm_def]
  have hterm : ∀ p ∈ barriers.attach,
      let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
      κ p.1 * edgeLength p.1.1 p.1.2 *
        ((3 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp v * jumpStart hmesh barriers p.1 hp v +
            jumpEnd hmesh barriers p.1 hp v * jumpEnd hmesh barriers p.1 hp v) +
          (1 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp v * jumpEnd hmesh barriers p.1 hp v +
            jumpEnd hmesh barriers p.1 hp v * jumpStart hmesh barriers p.1 hp v)) =
      (1 / 8 : ℝ) * (κ p.1 * edgeLength p.1.1 p.1.2 *
        (2 * jumpStart hmesh barriers p.1 hp v ^ 2 +
          2 * jumpEnd hmesh barriers p.1 hp v ^ 2 +
          (jumpStart hmesh barriers p.1 hp v + jumpEnd hmesh barriers p.1 hp v) ^ 2)) := by
    intro p _; dsimp only; rw [jumpQuad_eq_sum_squares]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Nonnegativity of the barrier quadratic form when `κ ≥ 0` on all barrier facets. -/
theorem dotProduct_mulVec_barrierStiffness_nonneg (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p) (v : ExtendedNode hmesh barriers → ℝ) :
    0 ≤ dotProduct v (barrierStiffness hmesh barriers hbar κ *ᵥ v) := by
  rw [dotProduct_mulVec_barrierStiffness_eq_sum_squares hmesh barriers hbar hκ]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (hκ_nn p.1 p.2) (edgeLength_pos p.1.1 p.1.2).le) (by positivity)

/-- The barrier quadratic form vanishes iff endpoint jumps vanish across every permeable barrier
facet (`κ p > 0`). -/
theorem dotProduct_mulVec_barrierStiffness_eq_zero_iff (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p) (v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct v (barrierStiffness hmesh barriers hbar κ *ᵥ v) = 0 ↔
      ∀ p (hp : p ∈ barriers), 0 < κ p →
        jumpStart hmesh barriers p (hbar.subset_interior hp) v = 0 ∧
        jumpEnd hmesh barriers p (hbar.subset_interior hp) v = 0 := by
  rw [dotProduct_mulVec_barrierStiffness_eq_sum_squares hmesh barriers hbar hκ, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 16 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦
      mul_nonneg (mul_nonneg (hκ_nn p.1 p.2) (edgeLength_pos p.1.1 p.1.2).le) (by positivity))]
  constructor
  · intro h p hp hκp
    have hp0 := h ⟨p, hp⟩ (Finset.mem_attach _ _)
    have hsq : 2 * jumpStart hmesh barriers p (hbar.subset_interior hp) v ^ 2 +
        2 * jumpEnd hmesh barriers p (hbar.subset_interior hp) v ^ 2 +
        (jumpStart hmesh barriers p (hbar.subset_interior hp) v +
          jumpEnd hmesh barriers p (hbar.subset_interior hp) v) ^ 2 = 0 :=
      (mul_eq_zero.mp hp0).resolve_left (mul_pos hκp (edgeLength_pos p.1 p.2)).ne'
    exact ⟨by nlinarith [sq_nonneg (jumpStart hmesh barriers p (hbar.subset_interior hp) v),
        sq_nonneg (jumpEnd hmesh barriers p (hbar.subset_interior hp) v),
        sq_nonneg (jumpStart hmesh barriers p (hbar.subset_interior hp) v +
          jumpEnd hmesh barriers p (hbar.subset_interior hp) v)],
      by nlinarith [sq_nonneg (jumpStart hmesh barriers p (hbar.subset_interior hp) v),
        sq_nonneg (jumpEnd hmesh barriers p (hbar.subset_interior hp) v),
        sq_nonneg (jumpStart hmesh barriers p (hbar.subset_interior hp) v +
          jumpEnd hmesh barriers p (hbar.subset_interior hp) v)]⟩
  · intro h p _
    rcases (hκ_nn p.1 p.2).eq_or_lt with h0 | hpos
    · simp [← h0]
    · obtain ⟨h1, h2⟩ := h p.1 p.2 hpos
      simp [h1, h2]

/-- Nonnegativity of the fracture quadratic form when `α ≥ 0` on all fracture facets. -/
theorem dotProduct_mulVec_fractureStiffness_nonneg (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) {α : Tri2 × Fin 3 → ℝ}
    (hα_nn : ∀ p ∈ fractures, 0 ≤ α p) (v : ExtendedNode hmesh barriers → ℝ) :
    0 ≤ dotProduct v (fractureStiffness hmesh barriers fractures hfrac α *ᵥ v) := by
  rw [dotProduct_mulVec_fractureStiffness, fractureFEMForm_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
  have hL : 0 ≤ edgeLength p.1.1 p.1.2 := (edgeLength_pos p.1.1 p.1.2).le
  have hsq : α p.1 * ((v (insideEndNode hmesh barriers p.1 (hfrac.subset_interior p.2)) -
      v (insideStartNode hmesh barriers p.1 (hfrac.subset_interior p.2))) /
        edgeLength p.1.1 p.1.2) *
      ((v (insideEndNode hmesh barriers p.1 (hfrac.subset_interior p.2)) -
      v (insideStartNode hmesh barriers p.1 (hfrac.subset_interior p.2))) /
        edgeLength p.1.1 p.1.2) * edgeLength p.1.1 p.1.2 =
      α p.1 * ((v (insideEndNode hmesh barriers p.1 (hfrac.subset_interior p.2)) -
        v (insideStartNode hmesh barriers p.1 (hfrac.subset_interior p.2))) /
          edgeLength p.1.1 p.1.2) ^ 2 * edgeLength p.1.1 p.1.2 := by ring
  dsimp only; rw [hsq]
  exact mul_nonneg (mul_nonneg (hα_nn p.1 p.2) (sq_nonneg _)) hL

/-- Positive semidefiniteness of `boxBStiffness` (`eq:BoxB`). -/
theorem boxBStiffness_posSemidef (hbar : IsBarrierSet hmesh barriers)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p) :
    (boxBStiffness hmesh barriers hbar K κ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (boxBStiffness_isSymm hmesh barriers hbar (fun T hT ↦ (hK T hT).isHermitian.isSymm) hκ)) ?_
  intro v
  simp only [star_trivial]
  rw [boxBStiffness_def, Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (dotProduct_mulVec_bulkStiffness_nonneg hmesh barriers hK v)
    (dotProduct_mulVec_barrierStiffness_nonneg hmesh barriers hbar hκ hκ_nn v)

/-- Positive semidefiniteness of `boxFBStiffness` (`eq:BoxFB`). -/
theorem boxFBStiffness_posSemidef (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {α : Tri2 × Fin 3 → ℝ} (hα_nn : ∀ p ∈ fractures, 0 ≤ α p)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p) :
    (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (boxFBStiffness_isSymm hmesh barriers hbar fractures hfrac
        (fun T hT ↦ (hK T hT).isHermitian.isSymm) α hκ)) ?_
  intro v
  simp only [star_trivial]
  rw [boxFBStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  exact add_nonneg
    (add_nonneg (dotProduct_mulVec_bulkStiffness_nonneg hmesh barriers hK v)
      (dotProduct_mulVec_fractureStiffness_nonneg hmesh barriers fractures hfrac hα_nn v))
    (dotProduct_mulVec_barrierStiffness_nonneg hmesh barriers hbar hκ hκ_nn v)

/-! ### 4. Kernel Characterization and Positive Definiteness (Theorem A.1, Part 3) -/

private lemma isBarrierSet_impermeable (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p) :
    IsBarrierSet hmesh (barriers.filter fun p ↦ κ p = 0) := by
  refine ⟨(Finset.filter_subset _ _).trans hbar.subset_interior, fun {p} hp ↦ ?_⟩
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hbar.partner_mem hp.1, (hκ p hp.1).trans hp.2⟩

/-- Piecewise-constant kernel characterization (Appendix A relaxation): assuming cellwise SPD
`K`, partner-symmetric `κ ≥ 0`, and that impermeable barriers (`κ = 0`) do not enclose any region
(`IsPreconnected (Ω \ barrierUnion {p ∈ barriers | κ p = 0})`), the `eq:BoxB` quadratic form
vanishes iff `v` is globally constant across all extended dual nodes. -/
theorem boxBStiffness_quad_eq_zero_iff_const_piecewise (hbar : IsBarrierSet hmesh barriers)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p)
    (hconn : IsPreconnected (Ω \ barrierUnion (barriers.filter fun p ↦ κ p = 0)))
    (v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct v (boxBStiffness hmesh barriers hbar K κ *ᵥ v) = 0 ↔
      ∃ c : ℝ, ∀ i : ExtendedNode hmesh barriers, v i = c := by
  constructor
  · intro hzero
    rw [boxBStiffness_def, Matrix.add_mulVec, dotProduct_add] at hzero
    have hbulk_nn := dotProduct_mulVec_bulkStiffness_nonneg hmesh barriers hK v
    have hbar_nn := dotProduct_mulVec_barrierStiffness_nonneg hmesh barriers hbar hκ hκ_nn v
    have hbulk0 : dotProduct v (bulkStiffness hmesh barriers K *ᵥ v) = 0 := by linarith
    have hbar0 : dotProduct v (barrierStiffness hmesh barriers hbar κ *ᵥ v) = 0 := by linarith
    have hgrad := (dotProduct_mulVec_bulkStiffness_eq_zero_iff hmesh barriers hK v).mp hbulk0
    have hjump := (dotProduct_mulVec_barrierStiffness_eq_zero_iff hmesh barriers hbar hκ hκ_nn v).mp
      hbar0
    have hconst_T : ∀ T : { T : Tri2 // T ∈ mesh }, ∀ k₁ k₂ : Fin 3,
        v (cornerNode hmesh barriers ⟨(T.1, k₁), T.2⟩) =
          v (cornerNode hmesh barriers ⟨(T.1, k₂), T.2⟩) := fun T k₁ k₂ ↦ by
      obtain ⟨c, hc⟩ := (cellGrad_eq_zero_iff_const_corners hmesh barriers v T.1 T.2).mp
        (hgrad T.1 T.2)
      rw [hc k₁, hc k₂]
    set imp := barriers.filter fun p ↦ κ p = 0
    have himp : IsBarrierSet hmesh imp := isBarrierSet_impermeable hmesh barriers hbar hκ
    have hadj : ∀ T₁ T₂ : { T : Tri2 // T ∈ mesh }, MeshNonBarrierAdj hmesh imp T₁ T₂ →
        v (cornerNode hmesh barriers ⟨(T₁.1, 0), T₁.2⟩) =
          v (cornerNode hmesh barriers ⟨(T₂.1, 0), T₂.2⟩) := by
      intro T₁ T₂ hadjT
      obtain ⟨f, hf_int, hf_nimp, hT₂⟩ := (meshNonBarrierAdj_iff hmesh imp T₁ T₂).mp hadjT
      have hstart_eq : v (insideStartNode hmesh barriers (T₁.1, f) hf_int) =
          v (outsideStartNode hmesh barriers (T₁.1, f) hf_int) := by
        by_cases hbar_mem : (T₁.1, f) ∈ barriers
        · have hκ_pos : 0 < κ (T₁.1, f) :=
            lt_of_le_of_ne (hκ_nn _ hbar_mem) (fun h0 ↦ hf_nimp (Finset.mem_filter.mpr
              ⟨hbar_mem, h0.symm⟩))
          have hj0 := (hjump (T₁.1, f) hbar_mem hκ_pos).1
          rw [jumpStart_def] at hj0; linarith
        · rw [outsideStartNode_eq_insideStartNode_of_notMem hmesh barriers hf_int hbar_mem]
      have h1 : v (cornerNode hmesh barriers ⟨(T₁.1, 0), T₁.2⟩) =
          v (insideStartNode hmesh barriers (T₁.1, f) hf_int) := by
        rw [insideStartNode_def]
        exact hconst_T T₁ 0 (startIdx f)
      have h2 : v (outsideStartNode hmesh barriers (T₁.1, f) hf_int) =
          v (cornerNode hmesh barriers ⟨(T₂.1, 0), T₂.2⟩) := by
        rw [outsideStartNode_def]
        have hcorner : (⟨((hmesh.interiorPartner (T₁.1, f)).1,
            partnerVertex hmesh hf_int (startIdx f) (startIdx_ne f)),
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hf_int).1).1⟩ :
            MeshCorner mesh) =
            ⟨(T₂.1, partnerVertex hmesh hf_int (startIdx f) (startIdx_ne f)), T₂.2⟩ :=
          Subtype.ext (Prod.ext hT₂ rfl)
        rw [hcorner]
        exact hconst_T T₂ _ 0
      exact h1.trans (hstart_eq.trans h2)
    obtain ⟨T₀, hT₀⟩ := hmesh.nonempty
    refine ⟨v (cornerNode hmesh barriers ⟨(T₀, 0), hT₀⟩), fun i ↦ ?_⟩
    obtain ⟨⟨⟨T, k⟩, hT⟩, rfl⟩ := cornerNode_surjective hmesh barriers i
    let subT : { T' : Tri2 // T' ∈ mesh } := ⟨T, hT⟩
    let subT₀ : { T' : Tri2 // T' ∈ mesh } := ⟨T₀, hT₀⟩
    have hpath := meshNonBarrier_connected_of_isPreconnected hmesh imp himp hconn subT subT₀
    have heq0 : ∀ a b : { T' : Tri2 // T' ∈ mesh },
        Relation.EqvGen (MeshNonBarrierAdj hmesh imp) a b →
        v (cornerNode hmesh barriers ⟨(a.1, 0), a.2⟩) =
          v (cornerNode hmesh barriers ⟨(b.1, 0), b.2⟩) := by
      intro a b hp_ab
      induction hp_ab with
      | rel x y hxy => exact hadj x y hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hconst_T subT k 0).trans (heq0 subT subT₀ hpath)
  · rintro ⟨c, hc⟩
    have hv : v = fun _ ↦ c := funext hc
    rw [hv, dotProduct_mulVec_boxBStiffness hmesh barriers hbar _ hκ, bulkFEMForm_eq_sum_triArea,
      barrierBilinForm_def]
    simp

/-- Constant-coefficient kernel characterization (Theorem A.1): assuming `K₀` is SPD, `κ₀ > 0`,
and `Ω` is connected (`IsPreconnected Ω`), the `eq:BoxB` quadratic form vanishes iff `v` is
globally constant. -/
theorem boxBStiffness_quad_eq_zero_iff_const (hbar : IsBarrierSet hmesh barriers)
    {K₀ : Matrix (Fin 2) (Fin 2) ℝ} (hK₀ : K₀.PosDef) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hconn : IsPreconnected Ω) (v : ExtendedNode hmesh barriers → ℝ) :
    dotProduct v (boxBStiffness hmesh barriers hbar (fun _ ↦ K₀) (fun _ ↦ κ₀) *ᵥ v) = 0 ↔
      ∃ c : ℝ, ∀ i : ExtendedNode hmesh barriers, v i = c := by
  have himp : (barriers.filter fun _ ↦ κ₀ = 0) = ∅ := by
    ext p; simp [hκ₀.ne']
  have hconn' : IsPreconnected (Ω \ barrierUnion (barriers.filter fun _ ↦ κ₀ = 0)) := by
    simpa [himp] using hconn
  exact boxBStiffness_quad_eq_zero_iff_const_piecewise hmesh barriers hbar
    (fun _ _ ↦ hK₀) (fun _ _ ↦ rfl) (fun _ _ ↦ hκ₀.le) hconn' v

/-- Helper lifting a free-node vector by zero on Dirichlet nodes, preserving quadratic forms. -/
private def extendByZero (dirNodes : Finset (ExtendedNode hmesh barriers))
    (x : { i : ExtendedNode hmesh barriers // i ∉ dirNodes } → ℝ) :
    ExtendedNode hmesh barriers → ℝ :=
  fun i ↦ if hi : i ∉ dirNodes then x ⟨i, hi⟩ else 0

private lemma dotProduct_mulVec_reducedStiffness
    (A : Matrix (ExtendedNode hmesh barriers) (ExtendedNode hmesh barriers) ℝ)
    (dirNodes : Finset (ExtendedNode hmesh barriers))
    (x : { i : ExtendedNode hmesh barriers // i ∉ dirNodes } → ℝ) :
    dotProduct x (reducedStiffness hmesh barriers A dirNodes *ᵥ x) =
      dotProduct (extendByZero hmesh barriers dirNodes x)
        (A *ᵥ extendByZero hmesh barriers dirNodes x) := by
  have hmul : ∀ i : ExtendedNode hmesh barriers,
      (A *ᵥ extendByZero hmesh barriers dirNodes x) i =
        ∑ j : { j // j ∉ dirNodes }, A i j.1 * x j := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∑ j : ExtendedNode hmesh barriers,
        A i j * extendByZero hmesh barriers dirNodes x j =
        ∑ j ∈ (Finset.univ : Finset (ExtendedNode hmesh barriers)).filter (· ∉ dirNodes),
          A i j * extendByZero hmesh barriers dirNodes x j := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [extendByZero, hj]
    rw [hsplit]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj ↦ by simp [extendByZero, (Finset.mem_filter.mp hj).2])
  rw [dotProduct, dotProduct]
  have houter : ∑ i : ExtendedNode hmesh barriers,
      extendByZero hmesh barriers dirNodes x i * (A *ᵥ extendByZero hmesh barriers dirNodes x) i =
      ∑ i ∈ (Finset.univ : Finset (ExtendedNode hmesh barriers)).filter (· ∉ dirNodes),
        extendByZero hmesh barriers dirNodes x i *
          (A *ᵥ extendByZero hmesh barriers dirNodes x) i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [extendByZero, hi]
  rw [houter]
  refine (Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun i hi ↦ ?_)).symm
  have hi' : i ∉ dirNodes := (Finset.mem_filter.mp hi).2
  rw [hmul i]
  simp [extendByZero, hi', Matrix.mulVec, dotProduct]

/-- Homogeneous-Dirichlet quadratic form strict positivity for `eq:BoxB` (piecewise-constant). -/
theorem boxBStiffness_dirichlet_quad_pos (hbar : IsBarrierSet hmesh barriers)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p)
    (hconn : IsPreconnected (Ω \ barrierUnion (barriers.filter fun p ↦ κ p = 0)))
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty)
    {v : ExtendedNode hmesh barriers → ℝ} (hv_dir : ∀ i ∈ dirNodes, v i = 0) (hv_ne : v ≠ 0) :
    0 < dotProduct v (boxBStiffness hmesh barriers hbar K κ *ᵥ v) := by
  have hnn : 0 ≤ dotProduct v (boxBStiffness hmesh barriers hbar K κ *ᵥ v) := by
    rw [boxBStiffness_def, Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (dotProduct_mulVec_bulkStiffness_nonneg hmesh barriers hK v)
      (dotProduct_mulVec_barrierStiffness_nonneg hmesh barriers hbar hκ hκ_nn v)
  refine lt_of_le_of_ne hnn fun h0 ↦ hv_ne ?_
  obtain ⟨c, hc⟩ := (boxBStiffness_quad_eq_zero_iff_const_piecewise hmesh barriers hbar hK hκ hκ_nn
    hconn v).mp h0.symm
  obtain ⟨i₀, hi₀⟩ := hdir
  have hc0 : c = 0 := (hc i₀).symm.trans (hv_dir i₀ hi₀)
  ext i; exact (hc i).trans hc0

/-- Piecewise-constant Theorem A.1: with cellwise SPD `K`, partner-symmetric `κ ≥ 0`, no region
enclosed by impermeable barriers, and any nonempty finite set of Dirichlet nodes `dirNodes`, the
reduced stiffness matrix of `eq:BoxB` is symmetric positive-definite (`Matrix.PosDef`). -/
theorem boxBStiffness_reduced_posDef_piecewise (hbar : IsBarrierSet hmesh barriers)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p)
    (hconn : IsPreconnected (Ω \ barrierUnion (barriers.filter fun p ↦ κ p = 0)))
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty) :
    (reducedStiffness hmesh barriers (boxBStiffness hmesh barriers hbar K κ) dirNodes).PosDef := by
  have hsym : (reducedStiffness hmesh barriers
      (boxBStiffness hmesh barriers hbar K κ) dirNodes).IsSymm := by
    ext i j
    exact congrFun (congrFun (boxBStiffness_isSymm hmesh barriers hbar
      (fun T hT ↦ (hK T hT).isHermitian.isSymm) hκ).eq i.1) j.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro x hx
  simp only [star_trivial]
  rw [dotProduct_mulVec_reducedStiffness]
  refine boxBStiffness_dirichlet_quad_pos hmesh barriers hbar hK hκ hκ_nn hconn hdir ?_ ?_
  · intro i hi; simp [extendByZero, hi]
  · intro h0
    apply hx
    ext j
    have hj := congrFun h0 j.1
    simpa [extendByZero, j.2] using hj

/-- Theorem A.1 (`app:SPD`): assuming `K₀` is a symmetric positive-definite constant matrix,
`κ₀ = k_b / a > 0` is a positive constant scalar, `Ω` is connected, and a Dirichlet boundary
condition is specified on at least one boundary node (`dirNodes.Nonempty`), the reduced stiffness
matrix of the extended Box-DFM `eq:BoxB` is symmetric positive-definite (`Matrix.PosDef`). -/
theorem boxBStiffness_reduced_posDef (hbar : IsBarrierSet hmesh barriers)
    {K₀ : Matrix (Fin 2) (Fin 2) ℝ} (hK₀ : K₀.PosDef) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hconn : IsPreconnected Ω)
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty) :
    (reducedStiffness hmesh barriers
      (boxBStiffness hmesh barriers hbar (fun _ ↦ K₀) (fun _ ↦ κ₀)) dirNodes).PosDef := by
  have himp : (barriers.filter fun _ ↦ κ₀ = 0) = ∅ := by ext p; simp [hκ₀.ne']
  have hconn' : IsPreconnected (Ω \ barrierUnion (barriers.filter fun _ ↦ κ₀ = 0)) := by
    simpa [himp] using hconn
  exact boxBStiffness_reduced_posDef_piecewise hmesh barriers hbar
    (fun _ _ ↦ hK₀) (fun _ _ ↦ rfl) (fun _ _ ↦ hκ₀.le) hconn' hdir

/-- Combined fracture + barrier SPD theorem (piecewise-constant): adding nonnegative fracture
transmissibilities `α ≥ 0` preserves `Matrix.PosDef` of the reduced stiffness matrix of
`eq:BoxFB`. -/
theorem boxFBStiffness_reduced_posDef_piecewise (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {α : Tri2 × Fin 3 → ℝ} (hα_nn : ∀ p ∈ fractures, 0 ≤ α p)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p)
    (hconn : IsPreconnected (Ω \ barrierUnion (barriers.filter fun p ↦ κ p = 0)))
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty) :
    (reducedStiffness hmesh barriers
      (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ) dirNodes).PosDef := by
  have hB := boxBStiffness_reduced_posDef_piecewise hmesh barriers hbar hK hκ hκ_nn hconn hdir
  have hF_sym : (reducedStiffness hmesh barriers
      (fractureStiffness hmesh barriers fractures hfrac α) dirNodes).IsSymm := by
    ext i j
    exact congrFun (congrFun (fractureStiffness_isSymm hmesh barriers fractures hfrac α).eq i.1) j.1
  have hF : (reducedStiffness hmesh barriers
      (fractureStiffness hmesh barriers fractures hfrac α) dirNodes).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hF_sym) fun x ↦ ?_
    simp only [star_trivial]
    rw [dotProduct_mulVec_reducedStiffness]
    exact dotProduct_mulVec_fractureStiffness_nonneg hmesh barriers fractures hfrac hα_nn _
  have heq : reducedStiffness hmesh barriers
        (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ) dirNodes =
      reducedStiffness hmesh barriers (boxBStiffness hmesh barriers hbar K κ) dirNodes +
      reducedStiffness hmesh barriers
        (fractureStiffness hmesh barriers fractures hfrac α) dirNodes := by
    ext i j
    simp only [reducedStiffness_apply, boxFBStiffness_def, boxBStiffness_def, Matrix.add_apply]
    ring
  rw [heq]
  exact hB.add_posSemidef hF

/-- Combined fracture + barrier SPD theorem for constant coefficients `K₀`, `α₀ ≥ 0`, `κ₀ > 0`. -/
theorem boxFBStiffness_reduced_posDef (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    {K₀ : Matrix (Fin 2) (Fin 2) ℝ} (hK₀ : K₀.PosDef) {α₀ κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hκ₀ : 0 < κ₀) (hconn : IsPreconnected Ω)
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty) :
    (reducedStiffness hmesh barriers
      (boxFBStiffness hmesh barriers hbar fractures hfrac (fun _ ↦ K₀) (fun _ ↦ α₀) (fun _ ↦ κ₀))
      dirNodes).PosDef := by
  have himp : (barriers.filter fun _ ↦ κ₀ = 0) = ∅ := by ext p; simp [hκ₀.ne']
  have hconn' : IsPreconnected (Ω \ barrierUnion (barriers.filter fun _ ↦ κ₀ = 0)) := by
    simpa [himp] using hconn
  exact boxFBStiffness_reduced_posDef_piecewise hmesh barriers hbar fractures hfrac
    (fun _ _ ↦ hK₀) (fun _ _ ↦ hα₀) (fun _ _ ↦ rfl) (fun _ _ ↦ hκ₀.le) hconn' hdir

/-- Remark 3.3 (`rm:2`): imposing pressure continuity at a set of fracture-barrier penetration
vertices restricts the combined `eq:BoxFB` quadratic form to a linear subspace on which strict
positive definiteness continues to hold whenever Dirichlet data is specified on `dirNodes.Nonempty`.
-/
theorem boxFBStiffness_penetration_quad_pos (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ} (hK : ∀ T ∈ mesh, (K T).PosDef)
    {α : Tri2 × Fin 3 → ℝ} (hα_nn : ∀ p ∈ fractures, 0 ≤ α p)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (hκ_nn : ∀ p ∈ barriers, 0 ≤ κ p)
    (hconn : IsPreconnected (Ω \ barrierUnion (barriers.filter fun p ↦ κ p = 0)))
    {dirNodes : Finset (ExtendedNode hmesh barriers)} (hdir : dirNodes.Nonempty)
    {v : ExtendedNode hmesh barriers → ℝ} (hv_dir : ∀ i ∈ dirNodes, v i = 0) (hv_ne : v ≠ 0) :
    0 < dotProduct v (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ *ᵥ v) := by
  have hB := boxBStiffness_dirichlet_quad_pos hmesh barriers hbar hK hκ hκ_nn hconn hdir hv_dir
    hv_ne
  have hF := dotProduct_mulVec_fractureStiffness_nonneg hmesh barriers fractures hfrac hα_nn v
  have hadd : dotProduct v (boxFBStiffness hmesh barriers hbar fractures hfrac K α κ *ᵥ v) =
      dotProduct v (boxBStiffness hmesh barriers hbar K κ *ᵥ v) +
        dotProduct v (fractureStiffness hmesh barriers fractures hfrac α *ᵥ v) := by
    rw [boxFBStiffness_def, boxBStiffness_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
    ring
  linarith

/-- Finite set of extended dual nodes lying geometrically on a Dirichlet boundary `Γ_D`. -/
def dirichletNodeFinset (Γ_D : Set Vec2) : Finset (ExtendedNode hmesh barriers) := by
  classical
  exact Finset.univ.filter fun i ↦ nodePoint hmesh barriers i ∈ Γ_D

@[simp] theorem mem_dirichletNodeFinset_iff {Γ_D : Set Vec2}
    {i : ExtendedNode hmesh barriers} :
    i ∈ dirichletNodeFinset hmesh barriers Γ_D ↔ nodePoint hmesh barriers i ∈ Γ_D := by
  classical simp [dirichletNodeFinset]

/-- Any Dirichlet boundary `Γ_D` containing at least one vertex of a mesh triangle induces a
nonempty `dirichletNodeFinset`. -/
theorem dirichletNodeFinset_nonempty_of_vertex {Γ_D : Set Vec2} {T : Tri2} (hT : T ∈ mesh)
    {k : Fin 3} (hk : T.points k ∈ Γ_D) :
    (dirichletNodeFinset hmesh barriers Γ_D).Nonempty :=
  ⟨cornerNode hmesh barriers ⟨(T, k), hT⟩, by simpa using hk⟩

end StiffnessMatrices

end Papers.arxiv_2404_18338

end
