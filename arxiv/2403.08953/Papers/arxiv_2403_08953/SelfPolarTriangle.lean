module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08953.ConicsAndFrames
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Common Self-Polar Triangles and Quadratic Conic Intersection

Formalization of Section 3.2 of Mancini and Christian, *On the Intersection of Two Conics*,
`arXiv:2403.08953`, under standard Lean axioms: self-polar triangles and their geometric polarity
and diagonalization characterizations, the quadrangle diagonal triangle construction on four
distinct points of a conic, the generalized-eigenvector characterization and uniqueness of the
common self-polar triangle (together with the double-tangency infinite family), and simultaneous
diagonal intersection formulas (single-tangency quadratic fallback is in
`SingleTangencyFallback.lean`).

## Main declarations

* Self-polar triangles and simultaneous diagonalization: `IsSelfPolarTriangle`,
  `isSelfPolarTriangle_iff_polarLine_smul_cross`,
  `isSelfPolarTriangle_iff_frameHomography_diagonal`,
  `frameHomography_diagonal_entries_ne_zero`, `not_isOnConic_of_isSelfPolarTriangle`.
* Quadrangle diagonal triangle: `noThreeCollinear4_of_four_distinct_on_conic`,
  `quadrangleDiag0`, `quadrangleDiag1`, `quadrangleDiag2`,
  `diagonalTriangle_isSelfPolar_of_four_distinct_on_conic`,
  `diagonalTriangle_isCommonSelfPolar_of_four_distinct_on_conics`.
* Eigenvectors, uniqueness, and double tangency: `common_selfPolar_eigenvector_eq`,
  `common_selfPolar_adjugate_eigenvector_eq`, `isSelfPolarTriangle_of_eigenvectors_distinct`,
  `common_selfPolar_triangle_unique`, `doubleTangency_common_selfPolar_family`,
  `doubleTangency_infinite_common_selfPolar`.
* Simultaneous diagonal intersection: `isOnConic_diagonal_pair_z_ne_zero`,
  `isOnConic_diagonal_pair_affine_iff`, `projectiveConicSet_diagonal_pair_iff_sqrt`,
  `projectiveConicSet_commonSelfPolar_eq_algClosed`.

## Source correspondence

Corresponds to `template.tex` Section 3.2 (lines 249--356):

* Self-polar triangle definition, polarity, diagonalization (lines 266--284, 302--315):
  `IsSelfPolarTriangle`, `isSelfPolarTriangle_iff_polarLine_smul_cross`,
  `isSelfPolarTriangle_iff_frameHomography_diagonal`,
  `isSelfPolarTriangle_iff_frameHomography_conicMatrix`, `not_isOnConic_of_isSelfPolarTriangle`.
* Quadrangle diagonal triangle construction (`\label{fig:self-polar}`, lines 253--262):
  `noThreeCollinear4_of_four_distinct_on_conic`, `quadrangleDiag0`, `quadrangleDiag1`,
  `quadrangleDiag2`, `diagonalTriangle_isSelfPolar_of_four_distinct_on_conic`,
  `diagonalTriangle_isCommonSelfPolar_of_four_distinct_on_conics`.
* Eigenvector characterization and uniqueness (`\label{eq:self-eig}`, lines 253--256, 286--299):
  `common_selfPolar_eigenvector_eq`, `common_selfPolar_adjugate_eigenvector_eq`,
  `isSelfPolarTriangle_of_eigenvectors_distinct`, `common_selfPolar_triangle_unique`.
* Simultaneous diagonal intersection:
  `isOnConic_diagonal_pair_z_ne_zero`, `isOnConic_diagonal_pair_affine_iff`,
  `projectiveConicSet_diagonal_pair_iff_sqrt`, `projectiveConicSet_commonSelfPolar_eq_algClosed`.
* Double-tangency infinite family (line 356):
  `doubleTangency_common_selfPolar_family`, `doubleTangency_infinite_common_selfPolar`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Elementary 3D Cross-Product and Diagonal-Matrix Helpers -/

section Helpers

section CommRingHelpers
variable {K : Type*} [CommRing K]

private lemma cross_smul_left (c : K) (u v : Fin 3 → K) :
    (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma cross_smul_right (c : K) (u v : Fin 3 → K) :
    u ⨯₃ (c • v) = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

end CommRingHelpers

section FieldHelpers
variable {K : Type*} [Field K]

/-- Any vector orthogonal to two vectors $v, w$ with $\det[z, v, w] \ne 0$ is a scalar multiple
of $v \times_3 w$. -/
theorem exists_smul_cross_of_dotProduct_eq_zero {z v w u : Fin 3 → K}
    (hdet : Matrix.det ![z, v, w] ≠ 0) (hv : dotProduct v u = 0) (hw : dotProduct w u = 0) :
    ∃ α : K, u = α • (v ⨯₃ w) := by
  let d := Matrix.det ![z, v, w]
  have hd : d ≠ 0 := hdet
  let r := d • u - (dotProduct z u) • (v ⨯₃ w)
  have hr : (Matrix.of ![z, v, w]).mulVec r = 0 := by
    ext i; fin_cases i
    · change dotProduct z r = 0
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_cross_eq_det, d]
      ring
    · change dotProduct v r = 0
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, dot_self_cross,
        mul_zero, sub_self]
    · change dotProduct w r = 0
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hw, dot_cross_self,
        mul_zero, sub_self]
  have hr0 : r = 0 := mulVec_eq_zero_of_det_ne_zero hdet hr
  refine ⟨dotProduct z u / d, ?_⟩
  have hdu : d • u = dotProduct z u • (v ⨯₃ w) := sub_eq_zero.mp hr0
  calc u = d⁻¹ • (d • u) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = (d⁻¹ * dotProduct z u) • (v ⨯₃ w) := by rw [hdu, smul_smul]
    _ = (dotProduct z u / d) • (v ⨯₃ w) := by rw [div_eq_inv_mul]

/-- Any vector orthogonal to two vectors $v, w$ with $v \times_3 w \ne 0$ is a scalar multiple of
$v \times_3 w$. -/
theorem exists_smul_cross_of_cross_ne_zero {v w u : Fin 3 → K} (hc : v ⨯₃ w ≠ 0)
    (hv : dotProduct v u = 0) (hw : dotProduct w u = 0) :
    ∃ α : K, u = α • (v ⨯₃ w) := by
  have hi : ∃ i : Fin 3, (v ⨯₃ w) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  obtain ⟨i, hi⟩ := hi
  have hdet : Matrix.det ![Pi.single i (1 : K), v, w] ≠ 0 := by
    rw [← dot_cross_eq_det]
    simpa [dotProduct, Pi.single_apply] using hi
  exact exists_smul_cross_of_dotProduct_eq_zero hdet hv hw

/-- For a symmetric $3 \times 3$ matrix $C$, if $C u \times_3 C v = 0$ and $\det C \ne 0$, then
$u \times_3 v = 0$. -/
theorem cross_eq_zero_of_polarLine_cross_eq_zero {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (hCdet : C.det ≠ 0) {u v : Fin 3 → K} (h : polarLine C u ⨯₃ polarLine C v = 0) :
    u ⨯₃ v = 0 := by
  rw [polarLine_cross_polarLine hC, adjPolarPoint_def] at h
  have hadj : C.adjugate.det ≠ 0 := by
    rw [det_adjugate, Fintype.card_fin]
    exact pow_ne_zero 2 hCdet
  exact mulVec_eq_zero_of_det_ne_zero hadj h

/-- Two distinct nonzero points on a symmetric nonsingular conic satisfy $u \cdot (C v) \ne 0$. -/
theorem dotProduct_polarLine_ne_zero_of_isOnConic {C : Matrix (Fin 3) (Fin 3) K}
    (hC : C.IsSymm) (hCdet : C.det ≠ 0) {u v : Fin 3 → K} (huv : u ⨯₃ v ≠ 0)
    (hu : EuclideanGeometry.IsOnConic C u) (hv : EuclideanGeometry.IsOnConic C v) :
    dotProduct u (polarLine C v) ≠ 0 := by
  intro hdot
  have h1 : ∃ α : K, polarLine C u = α • (u ⨯₃ v) :=
    exists_smul_cross_of_cross_ne_zero huv
      (dotProduct_polarLine_self_iff C u |>.mpr hu)
      (by rw [dotProduct_polarLine_comm hC, hdot])
  have h2 : ∃ β : K, polarLine C v = β • (u ⨯₃ v) :=
    exists_smul_cross_of_cross_ne_zero huv hdot (dotProduct_polarLine_self_iff C v |>.mpr hv)
  obtain ⟨α, hα⟩ := h1
  obtain ⟨β, hβ⟩ := h2
  have hcr : polarLine C u ⨯₃ polarLine C v = 0 := by
    rw [hα, hβ, cross_smul_left, cross_smul_right, cross_self_eq, smul_zero, smul_zero]
  exact huv (cross_eq_zero_of_polarLine_cross_eq_zero hC hCdet hcr)

/-- A symmetric $3 \times 3$ matrix with vanishing off-diagonal upper entries equals its diagonal
matrix. -/
theorem eq_diagonal_of_isSymm {M : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    M = Matrix.diagonal (fun i ↦ M i i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h12, (hM.apply 1 0).symm, (hM.apply 2 0).symm, (hM.apply 2 1).symm]

/-- A diagonal $3 \times 3$ matrix `Matrix.diagonal ![a, c, f]` agrees with
`conicMatrix a 0 c 0 0 f` over any field. -/
theorem diagonal_eq_conicMatrix (a c f : K) :
    Matrix.diagonal ![a, c, f] = conicMatrix a 0 c 0 0 f := by
  rw [conicMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zero_div]

end FieldHelpers

end Helpers

/-! ### Self-Polar Triangles, Polarity, and Simultaneous Diagonalization -/

section SelfPolarTriangleCore

section CommRingSelfPolar
variable {K : Type*} [CommRing K]

/-- Three homogeneous points $(p_0, p_1, p_2)$ form a self-polar triangle for conic $C$ if
$\det[p_0, p_1, p_2] \ne 0$ and each vertex is conjugate to the others under $C$. -/
def IsSelfPolarTriangle (C : Matrix (Fin 3) (Fin 3) K) (p₀ p₁ p₂ : Fin 3 → K) : Prop :=
  Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ dotProduct p₀ (polarLine C p₁) = 0 ∧
    dotProduct p₀ (polarLine C p₂) = 0 ∧ dotProduct p₁ (polarLine C p₂) = 0

/-- Explicit unfolding of `IsSelfPolarTriangle`. -/
theorem isSelfPolarTriangle_def (C : Matrix (Fin 3) (Fin 3) K) (p₀ p₁ p₂ : Fin 3 → K) :
    IsSelfPolarTriangle C p₀ p₁ p₂ =
      (Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ dotProduct p₀ (polarLine C p₁) = 0 ∧
        dotProduct p₀ (polarLine C p₂) = 0 ∧ dotProduct p₁ (polarLine C p₂) = 0) := rfl

/-- Characterization of `IsSelfPolarTriangle` by nondegeneracy and mutual conjugacy. -/
@[grind =] theorem isSelfPolarTriangle_iff {C : Matrix (Fin 3) (Fin 3) K}
    {p₀ p₁ p₂ : Fin 3 → K} :
    IsSelfPolarTriangle C p₀ p₁ p₂ ↔
      Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ dotProduct p₀ (polarLine C p₁) = 0 ∧
        dotProduct p₀ (polarLine C p₂) = 0 ∧ dotProduct p₁ (polarLine C p₂) = 0 := Iff.rfl

/-- Determinant nonvanishing of a self-polar triangle. -/
theorem IsSelfPolarTriangle.det_ne_zero {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : Matrix.det ![p₀, p₁, p₂] ≠ 0 := h.1

/-- Conjugacy $p_0 \cdot (C p_1) = 0$ in a self-polar triangle. -/
theorem IsSelfPolarTriangle.dot_01 {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : dotProduct p₀ (polarLine C p₁) = 0 := h.2.1

/-- Conjugacy $p_0 \cdot (C p_2) = 0$ in a self-polar triangle. -/
theorem IsSelfPolarTriangle.dot_02 {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : dotProduct p₀ (polarLine C p₂) = 0 := h.2.2.1

/-- Conjugacy $p_1 \cdot (C p_2) = 0$ in a self-polar triangle. -/
theorem IsSelfPolarTriangle.dot_12 {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : dotProduct p₁ (polarLine C p₂) = 0 := h.2.2.2

/-- Conjugacy $p_1 \cdot (C p_0) = 0$ for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.dot_10 {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    dotProduct p₁ (polarLine C p₀) = 0 := by rw [dotProduct_polarLine_comm hC, h.dot_01]

/-- Conjugacy $p_2 \cdot (C p_0) = 0$ for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.dot_20 {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    dotProduct p₂ (polarLine C p₀) = 0 := by rw [dotProduct_polarLine_comm hC, h.dot_02]

/-- Conjugacy $p_2 \cdot (C p_1) = 0$ for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.dot_21 {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    dotProduct p₂ (polarLine C p₁) = 0 := by rw [dotProduct_polarLine_comm hC, h.dot_12]

/-- The first vertex of a self-polar triangle is nonzero. -/
theorem IsSelfPolarTriangle.ne_zero_zero {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : p₀ ≠ 0 := fun h0 ↦
  h.det_ne_zero (by rw [h0, det_vec3]; simp)

/-- The second vertex of a self-polar triangle is nonzero. -/
theorem IsSelfPolarTriangle.ne_zero_one {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : p₁ ≠ 0 := fun h1 ↦
  h.det_ne_zero (by rw [h1, det_vec3]; simp)

/-- The third vertex of a self-polar triangle is nonzero. -/
theorem IsSelfPolarTriangle.ne_zero_two {C : Matrix (Fin 3) (Fin 3) K} {p₀ p₁ p₂ : Fin 3 → K}
    (h : IsSelfPolarTriangle C p₀ p₁ p₂) : p₂ ≠ 0 := fun h2 ↦
  h.det_ne_zero (by rw [h2, det_vec3]; simp)

/-- Cyclic permutation preserves self-polarity for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.cycle {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    IsSelfPolarTriangle C p₁ p₂ p₀ :=
  ⟨fun hd ↦ h.det_ne_zero (by rw [det_vec3] at hd ⊢; linear_combination hd),
    h.dot_12, h.dot_10 hC, h.dot_20 hC⟩

/-- Swapping the first two vertices preserves self-polarity for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.swap01 {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    IsSelfPolarTriangle C p₁ p₀ p₂ :=
  ⟨fun hd ↦ h.det_ne_zero (by rw [det_vec3] at hd ⊢; linear_combination -hd),
    h.dot_10 hC, h.dot_12, h.dot_02⟩

/-- Swapping the last two vertices preserves self-polarity for a symmetric conic matrix. -/
theorem IsSelfPolarTriangle.swap12 {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    IsSelfPolarTriangle C p₀ p₂ p₁ :=
  ⟨fun hd ↦ h.det_ne_zero (by rw [det_vec3] at hd ⊢; linear_combination -hd),
    h.dot_02, h.dot_01, h.dot_21 hC⟩

/-- Applying a projective transformation `A` reflects and preserves self-polarity under
congruence $C \mapsto A^\top C A$ over an integral domain when $\det A \ne 0$. -/
theorem isSelfPolarTriangle_mulVec_iff [IsDomain K] (C : Matrix (Fin 3) (Fin 3) K)
    {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) (p₀ p₁ p₂ : Fin 3 → K) :
    IsSelfPolarTriangle C (A.mulVec p₀) (A.mulVec p₁) (A.mulVec p₂) ↔
      IsSelfPolarTriangle (Aᵀ * C * A) p₀ p₁ p₂ := by
  have hdot : ∀ x y : Fin 3 → K, dotProduct (A.mulVec x) (polarLine C (A.mulVec y)) =
      dotProduct x (polarLine (Aᵀ * C * A) y) := fun x y ↦ by
    simp only [polarLine_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  rw [isSelfPolarTriangle_iff, isSelfPolarTriangle_iff, EuclideanGeometry.det_mulVec_rows,
    mul_ne_zero_iff, and_iff_right hA, hdot, hdot, hdot]

/-- Scaling vertices by nonzero scalars preserves and reflects `IsSelfPolarTriangle` over an
integral domain. -/
theorem isSelfPolarTriangle_smul_iff [IsDomain K] (C : Matrix (Fin 3) (Fin 3) K)
    {c₀ c₁ c₂ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (p₀ p₁ p₂ : Fin 3 → K) :
    IsSelfPolarTriangle C (c₀ • p₀) (c₁ • p₁) (c₂ • p₂) ↔
      IsSelfPolarTriangle C p₀ p₁ p₂ := by
  rw [isSelfPolarTriangle_iff, isSelfPolarTriangle_iff, det_smul_rows, polarLine_smul,
    polarLine_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  simp [hc₀, hc₁, hc₂]

/-- Scaling the conic matrix by a nonzero scalar preserves and reflects `IsSelfPolarTriangle` over
an integral domain. -/
theorem isSelfPolarTriangle_smul_matrix_iff [IsDomain K] {c : K} (hc : c ≠ 0)
    (C : Matrix (Fin 3) (Fin 3) K) (p₀ p₁ p₂ : Fin 3 → K) :
    IsSelfPolarTriangle (c • C) p₀ p₁ p₂ ↔ IsSelfPolarTriangle C p₀ p₁ p₂ := by
  rw [isSelfPolarTriangle_iff, isSelfPolarTriangle_iff, polarLine_smul_matrix,
    polarLine_smul_matrix, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  simp [hc]

end CommRingSelfPolar

section FieldSelfPolar
variable {K : Type*} [Field K]

/-- Geometric polarity characterization of a self-polar triangle for a nonsingular symmetric conic:
$(p_0, p_1, p_2)$ is self-polar iff $\det[p_0, p_1, p_2] \ne 0$ and the polar line of each vertex
is a nonzero scalar multiple of the line joining the other two vertices. -/
theorem isSelfPolarTriangle_iff_polarLine_smul_cross {C : Matrix (Fin 3) (Fin 3) K}
    (hC : C.IsSymm) (hCdet : C.det ≠ 0) (p₀ p₁ p₂ : Fin 3 → K) :
    IsSelfPolarTriangle C p₀ p₁ p₂ ↔
      Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧
        (∃ α₀ : K, α₀ ≠ 0 ∧ polarLine C p₀ = α₀ • (p₁ ⨯₃ p₂)) ∧
        (∃ α₁ : K, α₁ ≠ 0 ∧ polarLine C p₁ = α₁ • (p₂ ⨯₃ p₀)) ∧
        (∃ α₂ : K, α₂ ≠ 0 ∧ polarLine C p₂ = α₂ • (p₀ ⨯₃ p₁)) := by
  constructor
  · intro h
    obtain ⟨α₀, hα₀⟩ :=
      exists_smul_cross_of_dotProduct_eq_zero h.det_ne_zero (h.dot_10 hC) (h.dot_20 hC)
    obtain ⟨α₁, hα₁⟩ :=
      exists_smul_cross_of_dotProduct_eq_zero (h.cycle hC).det_ne_zero (h.dot_21 hC) h.dot_01
    obtain ⟨α₂, hα₂⟩ :=
      exists_smul_cross_of_dotProduct_eq_zero ((h.cycle hC).cycle hC).det_ne_zero h.dot_02 h.dot_12
    have hnz₀ : α₀ ≠ 0 := fun hz ↦
      ((polarLine_ne_zero_iff hCdet).mpr h.ne_zero_zero) (by rw [hα₀, hz, zero_smul])
    have hnz₁ : α₁ ≠ 0 := fun hz ↦
      ((polarLine_ne_zero_iff hCdet).mpr h.ne_zero_one) (by rw [hα₁, hz, zero_smul])
    have hnz₂ : α₂ ≠ 0 := fun hz ↦
      ((polarLine_ne_zero_iff hCdet).mpr h.ne_zero_two) (by rw [hα₂, hz, zero_smul])
    exact ⟨h.det_ne_zero, ⟨α₀, hnz₀, hα₀⟩, ⟨α₁, hnz₁, hα₁⟩, ⟨α₂, hnz₂, hα₂⟩⟩
  · rintro ⟨hdet, _, ⟨α₁, _, hα₁⟩, ⟨α₂, _, hα₂⟩⟩
    refine ⟨hdet, ?_, ?_, ?_⟩
    · rw [hα₁, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero]
    · rw [hα₂, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero]
    · rw [hα₂, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero]

/-- No vertex of a self-polar triangle for a nonsingular symmetric conic lies on the conic. -/
theorem not_isOnConic_of_isSelfPolarTriangle {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (hCdet : C.det ≠ 0) {p₀ p₁ p₂ : Fin 3 → K} (h : IsSelfPolarTriangle C p₀ p₁ p₂) :
    ¬ EuclideanGeometry.IsOnConic C p₀ ∧ ¬ EuclideanGeometry.IsOnConic C p₁ ∧
      ¬ EuclideanGeometry.IsOnConic C p₂ := by
  have helper : ∀ q r s : Fin 3 → K, IsSelfPolarTriangle C q r s →
      ¬ EuclideanGeometry.IsOnConic C q := fun q r s hq hon ↦ by
    have hmul : (Matrix.of ![q, r, s]).mulVec (polarLine C q) = 0 := by
      ext i; fin_cases i
      · exact (dotProduct_polarLine_self_iff C q).mpr hon
      · exact hq.dot_10 hC
      · exact hq.dot_20 hC
    exact ((polarLine_ne_zero_iff hCdet).mpr hq.ne_zero_zero)
      (mulVec_eq_zero_of_det_ne_zero hq.det_ne_zero hmul)
  exact ⟨helper p₀ p₁ p₂ h, helper p₁ p₂ p₀ (h.cycle hC),
    helper p₂ p₀ p₁ ((h.cycle hC).cycle hC)⟩

private lemma conj_dot_eq (C H : Matrix (Fin 3) (Fin 3) K) (u v : Fin 3 → K) :
    dotProduct u ((Hᵀ * C * H).mulVec v) =
      dotProduct (H.mulVec u) (polarLine C (H.mulVec v)) := by
  simp only [polarLine_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Simultaneous diagonalization under `frameHomography`: for symmetric $C$ and
`NoThreeCollinear4 p₀ p₁ p₂ p₃`, $(p_0, p_1, p_2)$ is self-polar for $C$ iff
$H^\top C H$ is diagonal. -/
theorem isSelfPolarTriangle_iff_frameHomography_diagonal {C : Matrix (Fin 3) (Fin 3) K}
    (hC : C.IsSymm) {p₀ p₁ p₂ p₃ : Fin 3 → K} (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    IsSelfPolarTriangle C p₀ p₁ p₂ ↔
      (frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃ =
        Matrix.diagonal (fun i ↦
          ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) i i) := by
  let H := frameHomography p₀ p₁ p₂ p₃
  obtain ⟨h012, hz0, hz1, hz2⟩ :=
    (noThreeCollinear4_iff_homographyScalars_ne_zero p₀ p₁ p₂ p₃).mp hntc
  let lam := homographyScalars p₀ p₁ p₂ p₃
  have hC'sym : (Hᵀ * C * H).IsSymm := isSymm_frameHomography_conj hC p₀ p₁ p₂ p₃
  have hentry : ∀ {i j : Fin 3} {ei ej p q : Fin 3 → K},
      dotProduct ei ((Hᵀ * C * H).mulVec ej) = (Hᵀ * C * H) i j →
      H.mulVec ei = lam i • p → H.mulVec ej = lam j • q →
      (Hᵀ * C * H) i j = lam i * lam j * dotProduct p (polarLine C q) := by
    intro i j ei ej p q hl hi hj
    rw [← hl, conj_dot_eq, hi, hj, polarLine_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]; ring
  have h01 := hentry (i := 0) (j := 1) (ei := ![1, 0, 0]) (ej := ![0, 1, 0])
    (by simp [dotProduct, mulVec, Fin.sum_univ_three])
    (frameHomography_mulVec_e0 _ _ _ _) (frameHomography_mulVec_e1 _ _ _ _)
  have h02 := hentry (i := 0) (j := 2) (ei := ![1, 0, 0]) (ej := ![0, 0, 1])
    (by simp [dotProduct, mulVec, Fin.sum_univ_three])
    (frameHomography_mulVec_e0 _ _ _ _) (frameHomography_mulVec_e2 _ _ _ _)
  have h12 := hentry (i := 1) (j := 2) (ei := ![0, 1, 0]) (ej := ![0, 0, 1])
    (by simp [dotProduct, mulVec, Fin.sum_univ_three])
    (frameHomography_mulVec_e1 _ _ _ _) (frameHomography_mulVec_e2 _ _ _ _)
  constructor
  · intro hsp
    exact eq_diagonal_of_isSymm hC'sym (by rw [h01, hsp.dot_01, mul_zero])
      (by rw [h02, hsp.dot_02, mul_zero]) (by rw [h12, hsp.dot_12, mul_zero])
  · intro hdiag
    have he01 : (Hᵀ * C * H) 0 1 = 0 := by rw [hdiag]; simp
    have he02 : (Hᵀ * C * H) 0 2 = 0 := by rw [hdiag]; simp
    have he12 : (Hᵀ * C * H) 1 2 = 0 := by rw [hdiag]; simp
    refine ⟨h012, (mul_eq_zero.mp (h01.symm.trans he01)).resolve_left (mul_ne_zero hz0 hz1),
      (mul_eq_zero.mp (h02.symm.trans he02)).resolve_left (mul_ne_zero hz0 hz2),
      (mul_eq_zero.mp (h12.symm.trans he12)).resolve_left (mul_ne_zero hz1 hz2)⟩

/-- `conicMatrix` form of simultaneous diagonalization under `frameHomography`. -/
theorem isSelfPolarTriangle_iff_frameHomography_conicMatrix {C : Matrix (Fin 3) (Fin 3) K}
    (hC : C.IsSymm) {p₀ p₁ p₂ p₃ : Fin 3 → K} (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    IsSelfPolarTriangle C p₀ p₁ p₂ ↔
      (frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃ =
        conicMatrix (((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 0 0) 0
          (((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 1 1) 0 0
          (((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 2 2) := by
  let C' := (frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃
  rw [isSelfPolarTriangle_iff_frameHomography_diagonal hC hntc, ← diagonal_eq_conicMatrix]
  have hvec : (fun i : Fin 3 ↦ C' i i) = ![C' 0 0, C' 1 1, C' 2 2] := by
    ext i; fin_cases i <;> rfl
  change C' = Matrix.diagonal (fun i ↦ C' i i) ↔ C' = Matrix.diagonal ![C' 0 0, C' 1 1, C' 2 2]
  rw [hvec]

/-- Every diagonal entry of the transformed matrix $H^\top C H$ is nonzero when $C$ is
nonsingular symmetric and $(p_0, p_1, p_2)$ is self-polar. -/
theorem frameHomography_diagonal_entries_ne_zero {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (hCdet : C.det ≠ 0) {p₀ p₁ p₂ p₃ : Fin 3 → K} (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃)
    (hsp : IsSelfPolarTriangle C p₀ p₁ p₂) :
    ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 0 0 ≠ 0 ∧
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 1 1 ≠ 0 ∧
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) 2 2 ≠ 0 := by
  let C' := (frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃
  have hdiag := (isSelfPolarTriangle_iff_frameHomography_diagonal hC hntc).mp hsp
  have hdet : C'.det ≠ 0 := det_frameHomography_conj_ne_zero hCdet hntc
  have hdet_eq : C'.det = C' 0 0 * C' 1 1 * C' 2 2 := by
    conv_lhs => rw [show C' = Matrix.diagonal (fun i ↦ C' i i) from hdiag]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
  rw [hdet_eq] at hdet
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hdet),
    right_ne_zero_of_mul (left_ne_zero_of_mul hdet), right_ne_zero_of_mul hdet⟩

end FieldSelfPolar

end SelfPolarTriangleCore

/-! ### Quadrangle Diagonal Triangle Theorem -/

section QuadrangleDiagonalTriangle

section Defs
variable {K : Type*} [CommRing K]

/-- First diagonal point `(s₀ ×₃ s₁) ×₃ (s₂ ×₃ s₃)` of the complete quadrangle `(s₀, s₁, s₂, s₃)`.
-/
def quadrangleDiag0 (s₀ s₁ s₂ s₃ : Fin 3 → K) : Fin 3 → K := (s₀ ⨯₃ s₁) ⨯₃ (s₂ ⨯₃ s₃)

/-- Explicit unfolding of `quadrangleDiag0`. -/
theorem quadrangleDiag0_def (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag0 s₀ s₁ s₂ s₃ = (s₀ ⨯₃ s₁) ⨯₃ (s₂ ⨯₃ s₃) := rfl

/-- Second diagonal point `(s₁ ×₃ s₂) ×₃ (s₃ ×₃ s₀)` of the quadrangle `(s₀, s₁, s₂, s₃)`. -/
def quadrangleDiag1 (s₀ s₁ s₂ s₃ : Fin 3 → K) : Fin 3 → K := (s₁ ⨯₃ s₂) ⨯₃ (s₃ ⨯₃ s₀)

/-- Explicit unfolding of `quadrangleDiag1`. -/
theorem quadrangleDiag1_def (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag1 s₀ s₁ s₂ s₃ = (s₁ ⨯₃ s₂) ⨯₃ (s₃ ⨯₃ s₀) := rfl

/-- Third diagonal point `(s₀ ×₃ s₂) ×₃ (s₁ ×₃ s₃)` of the quadrangle `(s₀, s₁, s₂, s₃)`. -/
def quadrangleDiag2 (s₀ s₁ s₂ s₃ : Fin 3 → K) : Fin 3 → K := (s₀ ⨯₃ s₂) ⨯₃ (s₁ ⨯₃ s₃)

/-- Explicit unfolding of `quadrangleDiag2`. -/
theorem quadrangleDiag2_def (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag2 s₀ s₁ s₂ s₃ = (s₀ ⨯₃ s₂) ⨯₃ (s₁ ⨯₃ s₃) := rfl

private lemma quadrangleDiag0_smul (c₀ c₁ c₂ c₃ : K) (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag0 (c₀ • s₀) (c₁ • s₁) (c₂ • s₂) (c₃ • s₃) =
      (c₀ * c₁ * c₂ * c₃) • quadrangleDiag0 s₀ s₁ s₂ s₃ := by
  simp only [quadrangleDiag0_def, cross_smul_left, cross_smul_right, smul_smul]
  ring_nf

private lemma quadrangleDiag1_smul (c₀ c₁ c₂ c₃ : K) (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag1 (c₀ • s₀) (c₁ • s₁) (c₂ • s₂) (c₃ • s₃) =
      (c₀ * c₁ * c₂ * c₃) • quadrangleDiag1 s₀ s₁ s₂ s₃ := by
  simp only [quadrangleDiag1_def, cross_smul_left, cross_smul_right, smul_smul]
  ring_nf

private lemma quadrangleDiag2_smul (c₀ c₁ c₂ c₃ : K) (s₀ s₁ s₂ s₃ : Fin 3 → K) :
    quadrangleDiag2 (c₀ • s₀) (c₁ • s₁) (c₂ • s₂) (c₃ • s₃) =
      (c₀ * c₁ * c₂ * c₃) • quadrangleDiag2 s₀ s₁ s₂ s₃ := by
  simp only [quadrangleDiag2_def, cross_smul_left, cross_smul_right, smul_smul]
  ring_nf

end Defs

section FieldQuadrangle
variable {K : Type*} [Field K]

/-- Any three projectively distinct nonzero points on a nonsingular symmetric conic in
characteristic $\ne 2$ are non-collinear. -/
theorem three_distinct_on_conic_det_ne_zero (h2 : (2 : K) ≠ 0) {C : Matrix (Fin 3) (Fin 3) K}
    (hC : C.IsSymm) (hCdet : C.det ≠ 0) {u v w : Fin 3 → K} (hv0 : v ≠ 0)
    (hu : EuclideanGeometry.IsOnConic C u) (hv : EuclideanGeometry.IsOnConic C v)
    (hw : EuclideanGeometry.IsOnConic C w) (huv : u ⨯₃ v ≠ 0) (huw : u ⨯₃ w ≠ 0)
    (hvw : v ⨯₃ w ≠ 0) : Matrix.det ![u, v, w] ≠ 0 := by
  intro hdet
  have hTdet : (Matrix.of ![u, v, w])ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet
  obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hTdet
  have hlin : c 0 • u + c 1 • v + c 2 • w = 0 := by
    rw [← mulVec_transpose_of_cols u v w (c 0) (c 1) (c 2),
      show ![c 0, c 1, c 2] = c by ext i; fin_cases i <;> rfl]
    exact hcmul
  have hc2 : c 2 ≠ 0 := by
    intro h2z
    rw [h2z, zero_smul, add_zero] at hlin
    have hcr : (c 0 • u + c 1 • v) ⨯₃ v = 0 := by
      rw [hlin]; ext i; fin_cases i <;> simp
    have hcr' : (c 0 • u + c 1 • v) ⨯₃ v = c 0 • (u ⨯₃ v) := by
      ext i; fin_cases i <;> simp [cross_apply]
    rw [hcr'] at hcr
    have hc0z : c 0 = 0 := (smul_eq_zero.mp hcr).resolve_right huv
    rw [hc0z, zero_smul, zero_add] at hlin
    have hc1z : c 1 = 0 := (smul_eq_zero.mp hlin).resolve_right hv0
    exact hc0 (by ext i; fin_cases i <;> assumption)
  let α := -c 0 / c 2
  let β := -c 1 / c 2
  have hw_eq : w = α • u + β • v := by
    have hmul : c 2 • w = -(c 0 • u + c 1 • v) := eq_neg_of_add_eq_zero_right hlin
    calc w = (c 2)⁻¹ • (c 2 • w) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
      _ = (c 2)⁻¹ • (-(c 0 • u + c 1 • v)) := by rw [hmul]
      _ = α • u + β • v := by
        ext i; simp only [α, β, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
          div_eq_inv_mul]; ring
  have hα : α ≠ 0 := by
    intro hα0
    rw [hα0, zero_smul, zero_add] at hw_eq
    exact hvw (by rw [hw_eq, cross_smul_right, cross_self_eq, smul_zero])
  have hβ : β ≠ 0 := by
    intro hβ0
    rw [hβ0, zero_smul, add_zero] at hw_eq
    exact huw (by rw [hw_eq, cross_smul_right, cross_self_eq, smul_zero])
  have hpol : polarLine C (α • u + β • v) = α • polarLine C u + β • polarLine C v := by
    simp only [polarLine_def, mulVec_add, mulVec_smul]
  have hon : dotProduct w (polarLine C w) = 0 := (dotProduct_polarLine_self_iff C w).mpr hw
  rw [hw_eq, hpol, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, (dotProduct_polarLine_self_iff C u).mpr hu,
    (dotProduct_polarLine_self_iff C v).mpr hv, dotProduct_polarLine_comm hC v u] at hon
  have h2ab : 2 * α * β * dotProduct u (polarLine C v) = 0 := by
    linear_combination hon
  have hdot : dotProduct u (polarLine C v) = 0 :=
    (mul_eq_zero.mp h2ab).resolve_left (mul_ne_zero (mul_ne_zero h2 hα) hβ)
  exact dotProduct_polarLine_ne_zero_of_isOnConic hC hCdet huv hu hv hdot

/-- Four pairwise projectively distinct points (expressed via cross products) on a nonsingular
symmetric conic in characteristic $\ne 2$ have no three collinear. -/
theorem noThreeCollinear4_of_four_distinct_on_conic_cross (h2 : (2 : K) ≠ 0)
    {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) (hCdet : C.det ≠ 0)
    {s₀ s₁ s₂ s₃ : Fin 3 → K} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₀ : EuclideanGeometry.IsOnConic C s₀) (h₁ : EuclideanGeometry.IsOnConic C s₁)
    (h₂ : EuclideanGeometry.IsOnConic C s₂) (h₃ : EuclideanGeometry.IsOnConic C s₃)
    (h01 : s₀ ⨯₃ s₁ ≠ 0) (h02 : s₀ ⨯₃ s₂ ≠ 0) (h03 : s₀ ⨯₃ s₃ ≠ 0)
    (h12 : s₁ ⨯₃ s₂ ≠ 0) (h13 : s₁ ⨯₃ s₃ ≠ 0) (h23 : s₂ ⨯₃ s₃ ≠ 0) :
    NoThreeCollinear4 s₀ s₁ s₂ s₃ :=
  noThreeCollinear4_iff.mpr
    ⟨three_distinct_on_conic_det_ne_zero h2 hC hCdet hs₁ h₀ h₁ h₂ h01 h02 h12,
     three_distinct_on_conic_det_ne_zero h2 hC hCdet hs₁ h₀ h₁ h₃ h01 h03 h13,
     three_distinct_on_conic_det_ne_zero h2 hC hCdet hs₂ h₀ h₂ h₃ h02 h03 h23,
     three_distinct_on_conic_det_ne_zero h2 hC hCdet hs₂ h₁ h₂ h₃ h12 h13 h23⟩

/-- Four projectively distinct nonzero points on a nonsingular symmetric conic in characteristic
$\ne 2$ satisfy `NoThreeCollinear4`. -/
theorem noThreeCollinear4_of_four_distinct_on_conic (h2 : (2 : K) ≠ 0)
    {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) (hCdet : C.det ≠ 0)
    {s : Fin 4 → Fin 3 → K} (hs : ∀ i, s i ≠ 0)
    (hcon : ∀ i, EuclideanGeometry.IsOnConic C (s i))
    (hdist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk K (s i) (hs i) ≠ Projectivization.mk K (s j) (hs j)) :
    NoThreeCollinear4 (s 0) (s 1) (s 2) (s 3) := by
  have hcr : ∀ i j : Fin 4, i ≠ j → s i ⨯₃ s j ≠ 0 := fun i j hij ↦
    (mk_ne_mk_iff_cross_ne_zero (hs i) (hs j)).mp (hdist i j hij)
  exact noThreeCollinear4_of_four_distinct_on_conic_cross h2 hC hCdet
    (hs 1) (hs 2) (hcon 0) (hcon 1) (hcon 2) (hcon 3)
    (hcr 0 1 (by decide)) (hcr 0 2 (by decide)) (hcr 0 3 (by decide))
    (hcr 1 2 (by decide)) (hcr 1 3 (by decide)) (hcr 2 3 (by decide))

private lemma pmOne_noThreeCollinear4 (h2 : (2 : K) ≠ 0) :
    NoThreeCollinear4 (![1, 1, 1] : Fin 3 → K) ![1, -1, 1] ![-1, 1, 1] ![-1, -1, 1] := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  rw [noThreeCollinear4_iff, det_vec3, det_vec3, det_vec3, det_vec3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val]
  · rw [show (1 : K) * (-1 * 1 - 1 * 1) - 1 * (1 * 1 - 1 * -1) + 1 * (1 * 1 - -1 * -1) = -4 by
      ring]; exact neg_ne_zero.mpr h4
  · rw [show (1 : K) * (-1 * 1 - 1 * -1) - 1 * (1 * 1 - 1 * -1) + 1 * (1 * -1 - -1 * -1) = -4 by
      ring]; exact neg_ne_zero.mpr h4
  · rw [show (1 : K) * (1 * 1 - 1 * -1) - 1 * (-1 * 1 - 1 * -1) + 1 * (-1 * -1 - 1 * -1) = 4 by
      ring]; exact h4
  · rw [show (1 : K) * (1 * 1 - 1 * -1) - -1 * (-1 * 1 - 1 * -1) + 1 * (-1 * -1 - 1 * -1) = 4 by
      ring]; exact h4

private lemma pmOne_homographyScalars (h2 : (2 : K) ≠ 0) :
    homographyScalars (![1, 1, 1] : Fin 3 → K) ![1, -1, 1] ![-1, 1, 1] ![-1, -1, 1] =
      ![-1, 1, 1] := by
  refine (eq_homographyScalars_of_mulVec_eq (pmOne_noThreeCollinear4 h2).1 ?_).symm
  rw [mulVec_transpose_of_cols]; ext i; fin_cases i <;> simp

private lemma diag_of_pmOne_isOnConic (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 3) (Fin 3) K}
    (hM : M.IsSymm) (hq₀ : EuclideanGeometry.IsOnConic M ![1, 1, 1])
    (hq₁ : EuclideanGeometry.IsOnConic M ![1, -1, 1])
    (hq₂ : EuclideanGeometry.IsOnConic M ![-1, 1, 1])
    (hq₃ : EuclideanGeometry.IsOnConic M ![-1, -1, 1]) :
    M = Matrix.diagonal (fun i ↦ M i i) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  simp only [EuclideanGeometry.isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val, (hM.apply 1 0).symm, (hM.apply 2 0).symm, (hM.apply 2 1).symm]
    at hq₀ hq₁ hq₂ hq₃
  exact eq_diagonal_of_isSymm hM
    ((mul_eq_zero.mp (show 8 * M 0 1 = 0 by linear_combination hq₀ + hq₃ - hq₁ - hq₂)).resolve_left
      h8)
    ((mul_eq_zero.mp (show 8 * M 0 2 = 0 by linear_combination hq₀ + hq₁ - hq₂ - hq₃)).resolve_left
      h8)
    ((mul_eq_zero.mp (show 8 * M 1 2 = 0 by linear_combination hq₀ + hq₂ - hq₁ - hq₃)).resolve_left
      h8)

/-- For any symmetric conic $C$ over a field of characteristic $\ne 2$ and any four points
$(s_0, s_1, s_2, s_3)$ on $C$ with `NoThreeCollinear4`, the quadrangle diagonal triangle is
self-polar for $C$. -/
theorem diagonalTriangle_isSelfPolar_of_noThreeCollinear4_on_conic (h2 : (2 : K) ≠ 0)
    {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) {s₀ s₁ s₂ s₃ : Fin 3 → K}
    (hntc : NoThreeCollinear4 s₀ s₁ s₂ s₃)
    (h₀ : EuclideanGeometry.IsOnConic C s₀) (h₁ : EuclideanGeometry.IsOnConic C s₁)
    (h₂ : EuclideanGeometry.IsOnConic C s₂) (h₃ : EuclideanGeometry.IsOnConic C s₃) :
    IsSelfPolarTriangle C (quadrangleDiag0 s₀ s₁ s₂ s₃) (quadrangleDiag1 s₀ s₁ s₂ s₃)
      (quadrangleDiag2 s₀ s₁ s₂ s₃) := by
  let q₀ : Fin 3 → K := ![1, 1, 1]; let q₁ : Fin 3 → K := ![1, -1, 1]
  let q₂ : Fin 3 → K := ![-1, 1, 1]; let q₃ : Fin 3 → K := ![-1, -1, 1]
  have hq_ntc : NoThreeCollinear4 q₀ q₁ q₂ q₃ := pmOne_noThreeCollinear4 h2
  have hq_lam : homographyScalars q₀ q₁ q₂ q₃ = ![-1, 1, 1] := pmOne_homographyScalars h2
  let Hs := frameHomography s₀ s₁ s₂ s₃; let Hq := frameHomography q₀ q₁ q₂ q₃
  let lams := homographyScalars s₀ s₁ s₂ s₃
  obtain ⟨hs012, hls0, hls1, hls2⟩ :=
    (noThreeCollinear4_iff_homographyScalars_ne_zero s₀ s₁ s₂ s₃).mp hntc
  have hHqinv : Hq⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (frameHomography_det_ne_zero hq_ntc)
  let T := Hs * Hq⁻¹
  have hTdet : T.det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (frameHomography_det_ne_zero hntc) hHqinv
  have hTq_aux : ∀ v w : Fin 3 → K, Hq.mulVec w = v → T.mulVec v = Hs.mulVec w := fun v w hw ↦ by
    rw [← hw, ← mulVec_mulVec, frameHomography_inv_mulVec_mulVec hq_ntc]
  have hTq0 : T.mulVec q₀ = (-lams 0) • s₀ := by
    rw [hTq_aux q₀ ![-1, 0, 0] (by rw [frameHomography_mulVec, hq_lam]; simp [Matrix.cons_val]),
      frameHomography_mulVec]; simp [lams, neg_smul]
  have hTq1 : T.mulVec q₁ = (lams 1) • s₁ := by
    rw [hTq_aux q₁ ![0, 1, 0] (by rw [frameHomography_mulVec, hq_lam]; simp),
      frameHomography_mulVec_e1]
  have hTq2 : T.mulVec q₂ = (lams 2) • s₂ := by
    rw [hTq_aux q₂ ![0, 0, 1] (by rw [frameHomography_mulVec, hq_lam]; simp),
      frameHomography_mulVec_e2]
  have hTq3 : T.mulVec q₃ = (1 : K) • s₃ := by
    rw [hTq_aux q₃ ![1, 1, 1] (frameHomography_mulVec_e3 hq_ntc.1 q₃),
      frameHomography_mulVec_e3 hs012 s₃, one_smul]
  let M := Tᵀ * C * T
  have hMdiag : M = Matrix.diagonal (fun i ↦ M i i) := diag_of_pmOne_isOnConic h2 (isSymm_conj hC)
    ((EuclideanGeometry.isOnConic_mulVec C T q₀).mp (hTq0 ▸ EuclideanGeometry.isOnConic_smul _ h₀))
    ((EuclideanGeometry.isOnConic_mulVec C T q₁).mp (hTq1 ▸ EuclideanGeometry.isOnConic_smul _ h₁))
    ((EuclideanGeometry.isOnConic_mulVec C T q₂).mp (hTq2 ▸ EuclideanGeometry.isOnConic_smul _ h₂))
    ((EuclideanGeometry.isOnConic_mulVec C T q₃).mp (hTq3 ▸ EuclideanGeometry.isOnConic_smul _ h₃))
  have hd0q : quadrangleDiag0 q₀ q₁ q₂ q₃ = ![0, -8, 0] := by
    ext i; fin_cases i <;> simp [quadrangleDiag0, q₀, q₁, q₂, q₃, cross_apply]; ring
  have hd1q : quadrangleDiag1 q₀ q₁ q₂ q₃ = ![0, 0, -8] := by
    ext i; fin_cases i <;> simp [quadrangleDiag1, q₀, q₁, q₂, q₃, cross_apply]; ring
  have hd2q : quadrangleDiag2 q₀ q₁ q₂ q₃ = ![8, 0, 0] := by
    ext i; fin_cases i <;> simp [quadrangleDiag2, q₀, q₁, q₂, q₃, cross_apply]; ring
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hspM : IsSelfPolarTriangle M (quadrangleDiag0 q₀ q₁ q₂ q₃)
      (quadrangleDiag1 q₀ q₁ q₂ q₃) (quadrangleDiag2 q₀ q₁ q₂ q₃) := by
    rw [hd0q, hd1q, hd2q, isSelfPolarTriangle_iff, det_vec3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val]
      rw [show (0 : K) * (0 * 0 - -8 * 0) - -8 * (0 * 0 - -8 * 8) + 0 * (0 * 0 - 0 * 8) =
          8 * 8 * 8 by ring]
      exact mul_ne_zero (mul_ne_zero h8 h8) h8
    · rw [polarLine_def, hMdiag]; simp [mulVec, dotProduct, Fin.sum_univ_three]
    · rw [polarLine_def, hMdiag]; simp [mulVec, dotProduct, Fin.sum_univ_three]
    · rw [polarLine_def, hMdiag]; simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hspCT : IsSelfPolarTriangle C (T.mulVec (quadrangleDiag0 q₀ q₁ q₂ q₃))
      (T.mulVec (quadrangleDiag1 q₀ q₁ q₂ q₃)) (T.mulVec (quadrangleDiag2 q₀ q₁ q₂ q₃)) :=
    (isSelfPolarTriangle_mulVec_iff C hTdet _ _ _).mpr hspM
  let cprod := (-lams 0) * lams 1 * lams 2 * 1
  have hcprod : cprod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hls0) hls1) hls2) one_ne_zero
  let k := cprod / T.det
  have hk : k ≠ 0 := div_ne_zero hcprod hTdet
  have hscale : ∀ x y : Fin 3 → K, T.det • T.mulVec x = cprod • y → T.mulVec x = k • y :=
    fun x y hxy ↦ by
      calc T.mulVec x = (T.det)⁻¹ • (T.det • T.mulVec x) := by
            rw [smul_smul, inv_mul_cancel₀ hTdet, one_smul]
        _ = (T.det)⁻¹ • (cprod • y) := by rw [hxy]
        _ = k • y := by rw [smul_smul, ← div_eq_inv_mul]
  have hT0 : T.mulVec (quadrangleDiag0 q₀ q₁ q₂ q₃) = k • quadrangleDiag0 s₀ s₁ s₂ s₃ :=
    hscale _ _ <| by
      have heq := (EuclideanGeometry.double_crossProduct_mulVec T q₀ q₁ q₂ q₃).symm
      rwa [← quadrangleDiag0_def, ← quadrangleDiag0_def, hTq0, hTq1, hTq2, hTq3,
        quadrangleDiag0_smul] at heq
  have hT1 : T.mulVec (quadrangleDiag1 q₀ q₁ q₂ q₃) = k • quadrangleDiag1 s₀ s₁ s₂ s₃ :=
    hscale _ _ <| by
      have heq := (EuclideanGeometry.double_crossProduct_mulVec T q₁ q₂ q₃ q₀).symm
      rwa [← quadrangleDiag1_def, ← quadrangleDiag1_def, hTq0, hTq1, hTq2, hTq3,
        quadrangleDiag1_smul] at heq
  have hT2 : T.mulVec (quadrangleDiag2 q₀ q₁ q₂ q₃) = k • quadrangleDiag2 s₀ s₁ s₂ s₃ :=
    hscale _ _ <| by
      have heq := (EuclideanGeometry.double_crossProduct_mulVec T q₀ q₂ q₁ q₃).symm
      rwa [← quadrangleDiag2_def, ← quadrangleDiag2_def, hTq0, hTq1, hTq2, hTq3,
        quadrangleDiag2_smul] at heq
  rw [hT0, hT1, hT2] at hspCT
  exact (isSelfPolarTriangle_smul_iff C hk hk hk _ _ _).mp hspCT

/-- For any four projectively distinct nonzero points on a nonsingular symmetric conic in
characteristic $\ne 2$, the quadrangle diagonal triangle is self-polar for the conic. -/
theorem diagonalTriangle_isSelfPolar_of_four_distinct_on_conic (h2 : (2 : K) ≠ 0)
    {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) (hCdet : C.det ≠ 0)
    {s : Fin 4 → Fin 3 → K} (hs : ∀ i, s i ≠ 0)
    (hcon : ∀ i, EuclideanGeometry.IsOnConic C (s i))
    (hdist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk K (s i) (hs i) ≠ Projectivization.mk K (s j) (hs j)) :
    IsSelfPolarTriangle C (quadrangleDiag0 (s 0) (s 1) (s 2) (s 3))
      (quadrangleDiag1 (s 0) (s 1) (s 2) (s 3))
      (quadrangleDiag2 (s 0) (s 1) (s 2) (s 3)) :=
  diagonalTriangle_isSelfPolar_of_noThreeCollinear4_on_conic h2 hC
    (noThreeCollinear4_of_four_distinct_on_conic h2 hC hCdet hs hcon hdist)
    (hcon 0) (hcon 1) (hcon 2) (hcon 3)

/-- Any four projectively distinct common points of two symmetric conics (with the first
nonsingular) in characteristic $\ne 2$ define a common self-polar triangle via the quadrangle
diagonal points. -/
theorem diagonalTriangle_isCommonSelfPolar_of_four_distinct_on_conics (h2 : (2 : K) ≠ 0)
    {C₁ C₂ : Matrix (Fin 3) (Fin 3) K} (hC₁ : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (hC₂ : C₂.IsSymm) {s : Fin 4 → Fin 3 → K} (hs : ∀ i, s i ≠ 0)
    (hcon₁ : ∀ i, EuclideanGeometry.IsOnConic C₁ (s i))
    (hcon₂ : ∀ i, EuclideanGeometry.IsOnConic C₂ (s i))
    (hdist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk K (s i) (hs i) ≠ Projectivization.mk K (s j) (hs j)) :
    IsSelfPolarTriangle C₁ (quadrangleDiag0 (s 0) (s 1) (s 2) (s 3))
        (quadrangleDiag1 (s 0) (s 1) (s 2) (s 3))
        (quadrangleDiag2 (s 0) (s 1) (s 2) (s 3)) ∧
      IsSelfPolarTriangle C₂ (quadrangleDiag0 (s 0) (s 1) (s 2) (s 3))
        (quadrangleDiag1 (s 0) (s 1) (s 2) (s 3))
        (quadrangleDiag2 (s 0) (s 1) (s 2) (s 3)) := by
  have hntc := noThreeCollinear4_of_four_distinct_on_conic h2 hC₁ hC₁det hs hcon₁ hdist
  exact ⟨diagonalTriangle_isSelfPolar_of_noThreeCollinear4_on_conic h2 hC₁ hntc
      (hcon₁ 0) (hcon₁ 1) (hcon₁ 2) (hcon₁ 3),
    diagonalTriangle_isSelfPolar_of_noThreeCollinear4_on_conic h2 hC₂ hntc
      (hcon₂ 0) (hcon₂ 1) (hcon₂ 2) (hcon₂ 3)⟩

end FieldQuadrangle

end QuadrangleDiagonalTriangle

/-! ### Eigenvector Formulation, Uniqueness, and Double Tangency -/

section EigenvectorsAndUniqueness

variable {K : Type*} [Field K]

/-- Common self-polar vertices satisfy the generalized eigenvalue equation
`C₁ *ᵥ pᵢ = μᵢ • (C₂ *ᵥ pᵢ)` and `(C₂⁻¹ * C₁) *ᵥ pᵢ = μᵢ • pᵢ` when `C₂.det ≠ 0`. -/
theorem common_selfPolar_eigenvector_eq {C₁ C₂ : Matrix (Fin 3) (Fin 3) K}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) (hC₂det : C₂.det ≠ 0) {p₀ p₁ p₂ : Fin 3 → K}
    (hsp₁ : IsSelfPolarTriangle C₁ p₀ p₁ p₂) (hsp₂ : IsSelfPolarTriangle C₂ p₀ p₁ p₂) :
    ∃ μ₀ μ₁ μ₂ : K,
      C₁.mulVec p₀ = μ₀ • C₂.mulVec p₀ ∧ C₁.mulVec p₁ = μ₁ • C₂.mulVec p₁ ∧
      C₁.mulVec p₂ = μ₂ • C₂.mulVec p₂ ∧ (C₂⁻¹ * C₁).mulVec p₀ = μ₀ • p₀ ∧
      (C₂⁻¹ * C₁).mulVec p₁ = μ₁ • p₁ ∧ (C₂⁻¹ * C₁).mulVec p₂ = μ₂ • p₂ := by
  have hsingle : ∀ q r s : Fin 3 → K, IsSelfPolarTriangle C₁ q r s →
      IsSelfPolarTriangle C₂ q r s →
      ∃ μ : K, C₁.mulVec q = μ • C₂.mulVec q ∧ (C₂⁻¹ * C₁).mulVec q = μ • q := by
    intro q r s hq₁ hq₂
    have hpol2 : polarLine C₂ q ≠ 0 := (polarLine_ne_zero_iff hC₂det).mpr hq₁.ne_zero_zero
    obtain ⟨α₁, hα₁⟩ :=
      exists_smul_cross_of_dotProduct_eq_zero hq₁.det_ne_zero (hq₁.dot_10 hC₁) (hq₁.dot_20 hC₁)
    obtain ⟨α₂, hα₂⟩ :=
      exists_smul_cross_of_dotProduct_eq_zero hq₁.det_ne_zero (hq₂.dot_10 hC₂) (hq₂.dot_20 hC₂)
    have hα₂nz : α₂ ≠ 0 := fun hz ↦ hpol2 (by rw [hα₂, hz, zero_smul])
    have hpol12 : C₁.mulVec q = (α₁ / α₂) • C₂.mulVec q := by
      have h : polarLine C₁ q = (α₁ / α₂) • polarLine C₂ q := by
        rw [hα₁, hα₂, smul_smul, div_mul_cancel₀ _ hα₂nz]
      simpa [polarLine_def] using h
    refine ⟨α₁ / α₂, hpol12, ?_⟩
    rw [← mulVec_mulVec, hpol12, mulVec_smul]
    change (α₁ / α₂) • polarPoint C₂ (polarLine C₂ q) = (α₁ / α₂) • q
    rw [polarPoint_polarLine_eq hC₂det]
  obtain ⟨μ₀, h0a, h0b⟩ := hsingle p₀ p₁ p₂ hsp₁ hsp₂
  obtain ⟨μ₁, h1a, h1b⟩ := hsingle p₁ p₂ p₀ (hsp₁.cycle hC₁) (hsp₂.cycle hC₂)
  obtain ⟨μ₂, h2a, h2b⟩ :=
    hsingle p₂ p₀ p₁ ((hsp₁.cycle hC₁).cycle hC₁) ((hsp₂.cycle hC₂).cycle hC₂)
  exact ⟨μ₀, μ₁, μ₂, h0a, h1a, h2a, h0b, h1b, h2b⟩

/-- Adjugate eigenvector formulation: `(C₂.adjugate * C₁ - (C₂.det * μᵢ) • 1) *ᵥ pᵢ = 0`. -/
theorem common_selfPolar_adjugate_eigenvector_eq {C₁ C₂ : Matrix (Fin 3) (Fin 3) K}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) (hC₂det : C₂.det ≠ 0) {p₀ p₁ p₂ : Fin 3 → K}
    (hsp₁ : IsSelfPolarTriangle C₁ p₀ p₁ p₂) (hsp₂ : IsSelfPolarTriangle C₂ p₀ p₁ p₂) :
    ∃ μ₀ μ₁ μ₂ : K,
      (C₂.adjugate * C₁ - (C₂.det * μ₀) • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec p₀ = 0 ∧
      (C₂.adjugate * C₁ - (C₂.det * μ₁) • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec p₁ = 0 ∧
      (C₂.adjugate * C₁ - (C₂.det * μ₂) • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec p₂ = 0 := by
  obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, _⟩ :=
    common_selfPolar_eigenvector_eq hC₁ hC₂ hC₂det hsp₁ hsp₂
  have helper : ∀ {p : Fin 3 → K} {μ : K}, C₁.mulVec p = μ • C₂.mulVec p →
      (C₂.adjugate * C₁ - (C₂.det * μ) • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec p = 0 := by
    intro p μ hp
    rw [sub_mulVec, ← mulVec_mulVec, hp, mulVec_smul, ← adjPolarPoint_def, ← polarLine_def,
      adjPolarPoint_polarLine_eq, smul_mulVec, one_mulVec, smul_smul, mul_comm μ C₂.det, sub_self]
  exact ⟨μ₀, μ₁, μ₂, helper h0, helper h1, helper h2⟩

/-- Conversely, three non-collinear eigenvectors of `C₂⁻¹ * C₁` with pairwise distinct eigenvalues
form a common self-polar triangle for symmetric `C₁` and `C₂`. -/
theorem isSelfPolarTriangle_of_eigenvectors_distinct {C₁ C₂ : Matrix (Fin 3) (Fin 3) K}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) (hC₂det : C₂.det ≠ 0) {p₀ p₁ p₂ : Fin 3 → K}
    (hdet : Matrix.det ![p₀, p₁, p₂] ≠ 0) {μ₀ μ₁ μ₂ : K}
    (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂) (h12 : μ₁ ≠ μ₂)
    (he0 : (C₂⁻¹ * C₁).mulVec p₀ = μ₀ • p₀)
    (he1 : (C₂⁻¹ * C₁).mulVec p₁ = μ₁ • p₁)
    (he2 : (C₂⁻¹ * C₁).mulVec p₂ = μ₂ • p₂) :
    IsSelfPolarTriangle C₁ p₀ p₁ p₂ ∧ IsSelfPolarTriangle C₂ p₀ p₁ p₂ := by
  have hmul : ∀ {p : Fin 3 → K} {μ : K},
      (C₂⁻¹ * C₁).mulVec p = μ • p → C₁.mulVec p = μ • C₂.mulVec p := fun h ↦ by
    have hc := congrArg C₂.mulVec h
    rw [mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C₂ (isUnit_iff_ne_zero.mpr hC₂det), Matrix.one_mul,
      mulVec_smul] at hc
    exact hc
  have horth : ∀ {u v : Fin 3 → K} {a b : K}, a ≠ b →
      C₁.mulVec u = a • C₂.mulVec u → C₁.mulVec v = b • C₂.mulVec v →
      dotProduct u (polarLine C₂ v) = 0 ∧ dotProduct u (polarLine C₁ v) = 0 := by
    intro u v a b hab hu hv
    have hdiff : (a - b) * dotProduct u (polarLine C₂ v) = 0 := by
      have ha : a * dotProduct u (polarLine C₂ v) = dotProduct v (polarLine C₁ u) := by
        rw [dotProduct_polarLine_comm hC₂, polarLine_def, polarLine_def, hu, dotProduct_smul,
          smul_eq_mul]
      have hb : b * dotProduct u (polarLine C₂ v) = dotProduct u (polarLine C₁ v) := by
        simp only [polarLine_def, hv, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_polarLine_comm hC₁] at hb
      linear_combination ha - hb
    have hd2 : dotProduct u (polarLine C₂ v) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab)
    exact ⟨hd2, by rw [polarLine_def, hv, dotProduct_smul, smul_eq_mul, ← polarLine_def, hd2,
      mul_zero]⟩
  obtain ⟨h2_01, h1_01⟩ := horth h01 (hmul he0) (hmul he1)
  obtain ⟨h2_02, h1_02⟩ := horth h02 (hmul he0) (hmul he2)
  obtain ⟨h2_12, h1_12⟩ := horth h12 (hmul he1) (hmul he2)
  exact ⟨⟨hdet, h1_01, h1_02, h1_12⟩, ⟨hdet, h2_01, h2_02, h2_12⟩⟩

private lemma diag_eigenvalues_inj {D₁ D₂ : Matrix (Fin 3) (Fin 3) K}
    (hD₁ : D₁ = Matrix.diagonal (fun i ↦ D₁ i i))
    (hD₂ : D₂ = Matrix.diagonal (fun i ↦ D₂ i i))
    (hd2 : ∀ i : Fin 3, D₂ i i ≠ 0) (hdist_D : ∀ α : K, D₁ ≠ α • D₂)
    {t : Fin 3 → Fin 3 → K} (ht_det : Matrix.det ![t 0, t 1, t 2] ≠ 0)
    (ht1 : ∀ a : Fin 3, EuclideanGeometry.IsOnConic D₁ (t a))
    (ht2 : ∀ a : Fin 3, EuclideanGeometry.IsOnConic D₂ (t a)) :
    Function.Injective (fun i ↦ D₁ i i / D₂ i i) := by
  intro i j heq
  by_contra hij
  obtain ⟨k, hki, hkj, hcov⟩ :
      ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact ⟨0, by decide, by decide, fun m ↦ by fin_cases m <;> decide⟩
      | exact ⟨1, by decide, by decide, fun m ↦ by fin_cases m <;> decide⟩
      | exact ⟨2, by decide, by decide, fun m ↦ by fin_cases m <;> decide⟩
  have hcross : D₂ i i * D₁ j j - D₁ i i * D₂ j j = 0 := by
    have h := congrArg (· * (D₂ i i * D₂ j j)) heq
    field_simp [hd2 i, hd2 j] at h
    linear_combination -h
  have hMk : D₂ i i * D₁ k k - D₁ i i * D₂ k k ≠ 0 := by
    intro hkz
    have hdiag_eq : ∀ m : Fin 3, D₁ m m = (D₁ i i / D₂ i i) * D₂ m m := fun m ↦ by
      rcases hcov m with hm | hm | hm <;> rw [hm]
      · exact (div_mul_cancel₀ (D₁ i i) (hd2 i)).symm
      · rw [div_mul_eq_mul_div, eq_div_iff (hd2 i)]; linear_combination hcross
      · rw [div_mul_eq_mul_div, eq_div_iff (hd2 i)]; linear_combination hkz
    apply hdist_D (D₁ i i / D₂ i i)
    rw [hD₁, hD₂]; ext m n; by_cases hmn : m = n
    · subst hmn; simp [hdiag_eq m]
    · simp [hmn]
  have htk0 : ∀ x : Fin 3, t x k = 0 := fun x ↦ by
    have hsum_diag : ∀ D : Matrix (Fin 3) (Fin 3) K, D = Matrix.diagonal (fun m ↦ D m m) →
        EuclideanGeometry.IsOnConic D (t x) → ∑ m : Fin 3, t x m * (D m m * t x m) = 0 := by
      intro D hD hx
      have hmul : ∀ m : Fin 3, D.mulVec (t x) m = D m m * t x m := fun m ↦ by
        simpa [Matrix.mulVec_diagonal] using
          congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M.mulVec (t x)) hD) m
      rw [EuclideanGeometry.isOnConic_iff] at hx
      simpa [dotProduct, hmul] using hx
    have h1 := hsum_diag D₁ hD₁ (ht1 x)
    have h2' := hsum_diag D₂ hD₂ (ht2 x)
    have hii : D₂ i i * D₁ i i - D₁ i i * D₂ i i = 0 := by ring
    have hcomb : ∑ m : Fin 3, (D₂ i i * (t x m * (D₁ m m * t x m)) -
        D₁ i i * (t x m * (D₂ m m * t x m))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2', mul_zero,
        mul_zero, sub_zero]
    have hterm : ∀ m : Fin 3, D₂ i i * (t x m * (D₁ m m * t x m)) -
        D₁ i i * (t x m * (D₂ m m * t x m)) =
        if m = k then (D₂ i i * D₁ k k - D₁ i i * D₂ k k) * t x k ^ 2 else 0 := fun m ↦ by
      rcases hcov m with hm | hm | hm <;> rw [hm]
      · simp [Ne.symm hki]; linear_combination t x i ^ 2 * hii
      · simp [Ne.symm hkj]; linear_combination t x j ^ 2 * hcross
      · simp; ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcomb
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hcomb).resolve_left hMk)
  have h0 := htk0 0; have h1 := htk0 1; have h2' := htk0 2
  have htdet : Matrix.det ![t 0, t 1, t 2] = 0 := by
    rw [det_vec3]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk | hk | hk <;>
      rw [hk] at h0 h1 h2' <;> simp [h0, h1, h2']
  exact ht_det htdet

private lemma diag_common_selfPolar_perm {D₁ D₂ : Matrix (Fin 3) (Fin 3) K}
    (hD₁ : D₁ = Matrix.diagonal (fun i ↦ D₁ i i))
    (hD₂ : D₂ = Matrix.diagonal (fun i ↦ D₂ i i))
    (hd2 : ∀ i : Fin 3, D₂ i i ≠ 0)
    (hμ_inj : Function.Injective (fun i ↦ D₁ i i / D₂ i i))
    {r : Fin 3 → Fin 3 → K} (hr_det : Matrix.det ![r 0, r 1, r 2] ≠ 0)
    (hrv : ∀ j : Fin 3, ∃ ν : K, D₁.mulVec (r j) = ν • D₂.mulVec (r j)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (tvec : Fin 3 → K),
      (∀ j, tvec j ≠ 0) ∧ (∀ j, r j = tvec j • Pi.single (σ j) 1) := by
  have hmul₁ : ∀ (v : Fin 3 → K) (i : Fin 3), D₁.mulVec v i = D₁ i i * v i := fun v i ↦ by
    simpa [Matrix.mulVec_diagonal] using
      congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M.mulVec v) hD₁) i
  have hmul₂ : ∀ (v : Fin 3 → K) (i : Fin 3), D₂.mulVec v i = D₂ i i * v i := fun v i ↦ by
    simpa [Matrix.mulVec_diagonal] using
      congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M.mulVec v) hD₂) i
  have hbasis : ∀ j : Fin 3, ∃ idx : Fin 3, ∃ t : K, t ≠ 0 ∧ r j = t • Pi.single idx 1 := by
    intro j
    obtain ⟨ν, hrvj⟩ := hrv j
    have hrj : r j ≠ 0 := fun hz ↦ hr_det <| by
      fin_cases j <;> dsimp at hz <;> simp [hz, det_vec3]
    have hcoord : ∀ i : Fin 3, (D₁ i i - ν * D₂ i i) * r j i = 0 := fun i ↦ by
      have hi := congrFun hrvj i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hmul₁, hmul₂] at hi
      linear_combination hi
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin 3, r j idx ≠ 0 := by
      by_contra h; push Not at h; exact hrj (funext h)
    have hν : ν = D₁ idx idx / D₂ idx idx := by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp (hcoord idx)).resolve_right hidx),
        mul_div_cancel_right₀ _ (hd2 idx)]
    refine ⟨idx, r j idx, hidx, ?_⟩
    ext i; by_cases hi : i = idx
    · subst hi; simp
    · have hfac : D₁ i i - ν * D₂ i i ≠ 0 := fun hz ↦ hi <| hμ_inj <| by
        dsimp only; rw [← hν, sub_eq_zero.mp hz, mul_div_cancel_right₀ _ (hd2 i)]
      simp [(mul_eq_zero.mp (hcoord i)).resolve_left hfac, hi]
  choose f tvec htvec hreq using hbasis
  have hdet0 : ∀ (i : Fin 3) (c₁ c₂ : K) (w : Fin 3 → K),
      Matrix.det ![c₁ • Pi.single i (1 : K), c₂ • Pi.single i (1 : K), w] = 0 := by
    intro i c₁ c₂ w; rw [det_vec3]; fin_cases i <;> simp
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp at hab
    all_goals first | rfl | exact absurd (by
      first
      | (rw [hreq 0, hreq 1, hab, hdet0])
      | (rw [show Matrix.det ![r 0, r 1, r 2] = -Matrix.det ![r 0, r 2, r 1] by
          rw [det_vec3, det_vec3]; ring, hreq 0, hreq 2, hab, hdet0, neg_zero])
      | (rw [show Matrix.det ![r 0, r 1, r 2] = Matrix.det ![r 1, r 2, r 0] by
          rw [det_vec3, det_vec3]; ring, hreq 1, hreq 2, hab, hdet0])) hr_det
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  exact ⟨σ, tvec, htvec, fun j ↦ by simpa [σ] using hreq j⟩

private lemma common_selfPolar_triangle_unique_diag {C₁ C₂ H D₁ D₂ : Matrix (Fin 3) (Fin 3) K}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) (hC₂det : C₂.det ≠ 0)
    (hdistinct : ∀ α : K, C₁ ≠ α • C₂) (hHdet : H.det ≠ 0)
    (hD₁eq : D₁ = Hᵀ * C₁ * H) (hD₂eq : D₂ = Hᵀ * C₂ * H)
    (hD₁diag : D₁ = Matrix.diagonal (fun i ↦ D₁ i i))
    (hD₂diag : D₂ = Matrix.diagonal (fun i ↦ D₂ i i))
    (hd2_nz : ∀ i : Fin 3, D₂ i i ≠ 0) {p q t : Fin 3 → Fin 3 → K}
    (ht_det : Matrix.det ![t 0, t 1, t 2] ≠ 0)
    (ht1 : ∀ a : Fin 3, EuclideanGeometry.IsOnConic D₁ (t a))
    (ht2 : ∀ a : Fin 3, EuclideanGeometry.IsOnConic D₂ (t a))
    (hq₁ : IsSelfPolarTriangle C₁ (q 0) (q 1) (q 2))
    (hq₂ : IsSelfPolarTriangle C₂ (q 0) (q 1) (q 2))
    {lam : Fin 3 → K} (hlam : ∀ i : Fin 3, lam i ≠ 0)
    (hH_single : ∀ idx : Fin 3, H.mulVec (Pi.single idx 1) = lam idx • p idx) :
    ∃ (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → K),
      (∀ i, c i ≠ 0) ∧ (∀ i, q i = c i • p (σ i)) := by
  have hHinv : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hHdet
  have hdist_D : ∀ α : K, D₁ ≠ α • D₂ := fun α hDeq ↦ by
    have hconj : Hᵀ * (C₁ - α • C₂) * H = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hD₁eq, ← hD₂eq,
        sub_eq_zero]
      exact hDeq
    have hc' : C₁ - α • C₂ = 0 := calc
      C₁ - α • C₂ = (Hᵀ)⁻¹ * (Hᵀ * (C₁ - α • C₂) * H) * H⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet),
          Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Hᵀ (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_transpose]; exact hHdet)), Matrix.one_mul]
      _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]
    exact hdistinct α (sub_eq_zero.mp hc')
  have hμ_inj := diag_eigenvalues_inj hD₁diag hD₂diag hd2_nz hdist_D ht_det ht1 ht2
  let r : Fin 3 → Fin 3 → K := fun j ↦ H⁻¹.mulVec (q j)
  have hr_det : Matrix.det ![r 0, r 1, r 2] ≠ 0 := by
    rw [EuclideanGeometry.det_mulVec_rows]; exact mul_ne_zero hHinv hq₁.det_ne_zero
  have hrq : ∀ j, H.mulVec (r j) = q j := fun j ↦ by
    simp only [r, mulVec_mulVec, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet),
      one_mulVec]
  have hqr : ∀ (C : Matrix (Fin 3) (Fin 3) K) (D : Matrix (Fin 3) (Fin 3) K),
      D = Hᵀ * C * H → IsSelfPolarTriangle C (q 0) (q 1) (q 2) →
      IsSelfPolarTriangle D (r 0) (r 1) (r 2) := fun C D hD hqC ↦ by
    rw [hD, ← isSelfPolarTriangle_mulVec_iff C hHdet, hrq 0, hrq 1, hrq 2]
    exact hqC
  have hD₂det : D₂.det ≠ 0 := by
    rw [hD₂eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hHdet hC₂det) hHdet
  obtain ⟨ν₀, ν₁, ν₂, hrv0, hrv1, hrv2, _⟩ := common_selfPolar_eigenvector_eq
    (hD₁eq ▸ isSymm_conj hC₁) (hD₂eq ▸ isSymm_conj hC₂) hD₂det
    (hqr C₁ D₁ hD₁eq hq₁) (hqr C₂ D₂ hD₂eq hq₂)
  have hrv : ∀ j : Fin 3, ∃ ν : K, D₁.mulVec (r j) = ν • D₂.mulVec (r j) := fun j ↦ by
    fin_cases j
    exacts [⟨ν₀, hrv0⟩, ⟨ν₁, hrv1⟩, ⟨ν₂, hrv2⟩]
  obtain ⟨σ, tvec, htvec, hr_eq⟩ :=
    diag_common_selfPolar_perm hD₁diag hD₂diag hd2_nz hμ_inj hr_det hrv
  refine ⟨σ, fun j ↦ tvec j * lam (σ j), fun j ↦ mul_ne_zero (htvec j) (hlam (σ j)),
    fun j ↦ ?_⟩
  rw [← hrq j, hr_eq j, mulVec_smul, hH_single (σ j), smul_smul]

/-- **Uniqueness of the common self-polar triangle**: if two symmetric conics `C₁` and `C₂` (with
`C₂.det ≠ 0` and not scalar multiples of each other) share four projectively distinct points in
characteristic $\ne 2$, then any two common self-polar triangles `(p 0, p 1, p 2)` and
`(q 0, q 1, q 2)` coincide up to permutation and nonzero scaling of their vertices. -/
theorem common_selfPolar_triangle_unique (h2 : (2 : K) ≠ 0) {C₁ C₂ : Matrix (Fin 3) (Fin 3) K}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) (hC₂det : C₂.det ≠ 0)
    (hdistinct : ∀ α : K, C₁ ≠ α • C₂) {s : Fin 4 → Fin 3 → K} (hs : ∀ i, s i ≠ 0)
    (hcon₁ : ∀ i, EuclideanGeometry.IsOnConic C₁ (s i))
    (hcon₂ : ∀ i, EuclideanGeometry.IsOnConic C₂ (s i))
    (hdist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk K (s i) (hs i) ≠ Projectivization.mk K (s j) (hs j))
    {p q : Fin 3 → Fin 3 → K}
    (hp₁ : IsSelfPolarTriangle C₁ (p 0) (p 1) (p 2))
    (hp₂ : IsSelfPolarTriangle C₂ (p 0) (p 1) (p 2))
    (hq₁ : IsSelfPolarTriangle C₁ (q 0) (q 1) (q 2))
    (hq₂ : IsSelfPolarTriangle C₂ (q 0) (q 1) (q 2)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → K),
      (∀ i, c i ≠ 0) ∧ (∀ i, q i = c i • p (σ i)) := by
  let p₃ := p 0 + p 1 + p 2
  have hp_ntc : NoThreeCollinear4 (p 0) (p 1) (p 2) p₃ := by
    rw [noThreeCollinear4_iff]
    refine ⟨hp₁.det_ne_zero, ?_, ?_, ?_⟩
    · rw [show Matrix.det ![p 0, p 1, p₃] = Matrix.det ![p 0, p 1, p 2] by
        rw [det_vec3, det_vec3]; simp only [p₃, Pi.add_apply]; ring]; exact hp₁.det_ne_zero
    · rw [show Matrix.det ![p 0, p 2, p₃] = -Matrix.det ![p 0, p 1, p 2] by
        rw [det_vec3, det_vec3]; simp only [p₃, Pi.add_apply]; ring]
      exact neg_ne_zero.mpr hp₁.det_ne_zero
    · rw [show Matrix.det ![p 1, p 2, p₃] = Matrix.det ![p 0, p 1, p 2] by
        rw [det_vec3, det_vec3]; simp only [p₃, Pi.add_apply]; ring]; exact hp₁.det_ne_zero
  let H := frameHomography (p 0) (p 1) (p 2) p₃
  have hHdet : H.det ≠ 0 := frameHomography_det_ne_zero hp_ntc
  have hHinv : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hHdet
  let lam := homographyScalars (p 0) (p 1) (p 2) p₃
  obtain ⟨_, hlam0, hlam1, hlam2⟩ :=
    (noThreeCollinear4_iff_homographyScalars_ne_zero (p 0) (p 1) (p 2) p₃).mp hp_ntc
  obtain ⟨hd20, hd21, hd22⟩ := frameHomography_diagonal_entries_ne_zero hC₂ hC₂det hp_ntc hp₂
  let D₁ := Hᵀ * C₁ * H
  let D₂ := Hᵀ * C₂ * H
  have hd2_nz : ∀ i : Fin 3, D₂ i i ≠ 0 := fun i ↦ match i with
    | 0 => hd20
    | 1 => hd21
    | 2 => hd22
  have hlam_nz : ∀ i : Fin 3, lam i ≠ 0 := fun i ↦ match i with
    | 0 => hlam0
    | 1 => hlam1
    | 2 => hlam2
  have hs_ntc := noThreeCollinear4_of_four_distinct_on_conic h2 hC₂ hC₂det hs hcon₂ hdist
  let t : Fin 3 → Fin 3 → K := fun a ↦ H⁻¹.mulVec (s a.castSucc)
  have ht_det : Matrix.det ![t 0, t 1, t 2] ≠ 0 := by
    change Matrix.det ![H⁻¹.mulVec (s 0), H⁻¹.mulVec (s 1), H⁻¹.mulVec (s 2)] ≠ 0
    rw [EuclideanGeometry.det_mulVec_rows]; exact mul_ne_zero hHinv hs_ntc.1
  have hH_single : ∀ idx : Fin 3, H.mulVec (Pi.single idx 1) = lam idx • p idx := by
    rintro ⟨_ | _ | _ | _, hlt⟩
    · change H.mulVec (Pi.single 0 1) = lam 0 • p 0
      rw [show (Pi.single (0 : Fin 3) (1 : K)) = ![1, 0, 0] by ext i; fin_cases i <;> simp]
      exact frameHomography_mulVec_e0 (p 0) (p 1) (p 2) p₃
    · change H.mulVec (Pi.single 1 1) = lam 1 • p 1
      rw [show (Pi.single (1 : Fin 3) (1 : K)) = ![0, 1, 0] by ext i; fin_cases i <;> simp]
      exact frameHomography_mulVec_e1 (p 0) (p 1) (p 2) p₃
    · change H.mulVec (Pi.single 2 1) = lam 2 • p 2
      rw [show (Pi.single (2 : Fin 3) (1 : K)) = ![0, 0, 1] by ext i; fin_cases i <;> simp]
      exact frameHomography_mulVec_e2 (p 0) (p 1) (p 2) p₃
    · omega
  exact common_selfPolar_triangle_unique_diag (H := H) (D₁ := D₁) (D₂ := D₂)
    hC₁ hC₂ hC₂det hdistinct hHdet rfl rfl
    ((isSelfPolarTriangle_iff_frameHomography_diagonal hC₁ hp_ntc).mp hp₁)
    ((isSelfPolarTriangle_iff_frameHomography_diagonal hC₂ hp_ntc).mp hp₂)
    hd2_nz (t := t) ht_det
    (fun a ↦ (isOnConic_frameHomography_inv_iff C₁ hp_ntc (s a.castSucc)).mpr (hcon₁ _))
    (fun a ↦ (isOnConic_frameHomography_inv_iff C₂ hp_ntc (s a.castSucc)).mpr (hcon₂ _))
    hq₁ hq₂ hlam_nz hH_single

/-- Parametric family of common self-polar triangles for two doubly tangent symmetric nonsingular
conics in characteristic $\ne 2$: if $r_1, r_2$ are projectively distinct common points sharing
polar lines at both points, then `(r₁ + t • r₂, r₁ - t • r₂, polarLine C₁ r₁ ⨯₃ polarLine C₁ r₂)`
is a common self-polar triangle for every $t \ne 0$. -/
theorem doubleTangency_common_selfPolar_family (h2 : (2 : K) ≠ 0)
    {C₁ C₂ : Matrix (Fin 3) (Fin 3) K} (hC₁ : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (hC₂ : C₂.IsSymm) {r₁ r₂ : Fin 3 → K} (hr12 : r₁ ⨯₃ r₂ ≠ 0)
    (h1_1 : EuclideanGeometry.IsOnConic C₁ r₁) (h1_2 : EuclideanGeometry.IsOnConic C₁ r₂)
    (h2_1 : EuclideanGeometry.IsOnConic C₂ r₁) (h2_2 : EuclideanGeometry.IsOnConic C₂ r₂)
    {α₁ α₂ : K} (htan₁ : polarLine C₂ r₁ = α₁ • polarLine C₁ r₁)
    (htan₂ : polarLine C₂ r₂ = α₂ • polarLine C₁ r₂) {t : K} (ht : t ≠ 0) :
    let p₂ := polarLine C₁ r₁ ⨯₃ polarLine C₁ r₂
    IsSelfPolarTriangle C₁ (r₁ + t • r₂) (r₁ - t • r₂) p₂ ∧
      IsSelfPolarTriangle C₂ (r₁ + t • r₂) (r₁ - t • r₂) p₂ := by
  intro p₂
  have hd12 : dotProduct r₁ (polarLine C₁ r₂) ≠ 0 :=
    dotProduct_polarLine_ne_zero_of_isOnConic hC₁ hC₁det hr12 h1_1 h1_2
  have hd21 : dotProduct r₂ (polarLine C₁ r₁) = dotProduct r₁ (polarLine C₁ r₂) :=
    dotProduct_polarLine_comm hC₁ r₂ r₁
  have hp2_ne : p₂ ≠ 0 := fun hz ↦ hr12 (cross_eq_zero_of_polarLine_cross_eq_zero hC₁ hC₁det hz)
  have hdet12 : Matrix.det ![r₁, r₂, p₂] ≠ 0 := by
    intro hdet
    have hTdet : (Matrix.of ![r₁, r₂, p₂])ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
    obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hTdet
    have hlin : c 0 • r₁ + c 1 • r₂ + c 2 • p₂ = 0 := by
      rw [← mulVec_transpose_of_cols r₁ r₂ p₂ (c 0) (c 1) (c 2),
        show ![c 0, c 1, c 2] = c by ext i; fin_cases i <;> rfl]
      exact hcmul
    have hc1z : c 1 = 0 := (mul_eq_zero.mp <| by
      have h0 := congrArg (dotProduct · (polarLine C₁ r₁)) hlin
      simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        (dotProduct_polarLine_self_iff C₁ r₁).mpr h1_1, mul_zero, zero_add,
        show dotProduct p₂ (polarLine C₁ r₁) = 0 by
          rw [dotProduct_comm]; exact dot_self_cross _ _, add_zero] at h0
      exact h0).resolve_right (hd21 ▸ hd12)
    have hc0z : c 0 = 0 := (mul_eq_zero.mp <| by
      have h0 := congrArg (dotProduct · (polarLine C₁ r₂)) hlin
      simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        (dotProduct_polarLine_self_iff C₁ r₂).mpr h1_2, mul_zero, add_zero,
        show dotProduct p₂ (polarLine C₁ r₂) = 0 by
          rw [dotProduct_comm]; exact dot_cross_self _ _] at h0
      exact h0).resolve_right hd12
    have hc2z : c 2 = 0 := (smul_eq_zero.mp (by simpa [hc0z, hc1z] using hlin)).resolve_right hp2_ne
    exact hc0 (by ext i; fin_cases i <;> assumption)
  have hdet_t : Matrix.det ![r₁ + t • r₂, r₁ - t • r₂, p₂] ≠ 0 := by
    have hmul : Matrix.det ![r₁ + t • r₂, r₁ - t • r₂, p₂] =
        -(2 * t) * Matrix.det ![r₁, r₂, p₂] := by
      rw [det_vec3, det_vec3]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]; exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 ht)) hdet12
  have hspM : ∀ M : Matrix (Fin 3) (Fin 3) K, M.IsSymm →
      EuclideanGeometry.IsOnConic M r₁ → EuclideanGeometry.IsOnConic M r₂ →
      dotProduct r₁ (polarLine M p₂) = 0 → dotProduct r₂ (polarLine M p₂) = 0 →
      IsSelfPolarTriangle M (r₁ + t • r₂) (r₁ - t • r₂) p₂ := by
    intro M hM hm1 hm2 hmp1 hmp2
    refine ⟨hdet_t, ?_, ?_, ?_⟩
    · simp only [polarLine_def, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show dotProduct r₁ (M.mulVec r₁) = 0 from (dotProduct_polarLine_self_iff M r₁).mpr hm1,
        show dotProduct r₂ (M.mulVec r₂) = 0 from (dotProduct_polarLine_self_iff M r₂).mpr hm2,
        show dotProduct r₂ (M.mulVec r₁) = dotProduct r₁ (M.mulVec r₂) from
          dotProduct_polarLine_comm hM r₂ r₁]; ring
    · simp only [polarLine_def, add_dotProduct, smul_dotProduct, smul_eq_mul,
        show dotProduct r₁ (M.mulVec p₂) = 0 from hmp1,
        show dotProduct r₂ (M.mulVec p₂) = 0 from hmp2]; ring
    · simp only [polarLine_def, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        show dotProduct r₁ (M.mulVec p₂) = 0 from hmp1,
        show dotProduct r₂ (M.mulVec p₂) = 0 from hmp2]; ring
  exact ⟨hspM C₁ hC₁ h1_1 h1_2
      (by rw [dotProduct_polarLine_comm hC₁, dotProduct_comm]; exact dot_self_cross _ _)
      (by rw [dotProduct_polarLine_comm hC₁, dotProduct_comm]; exact dot_cross_self _ _),
    hspM C₂ hC₂ h2_1 h2_2
      (by rw [dotProduct_polarLine_comm hC₂, dotProduct_comm, htan₁, smul_dotProduct, smul_eq_mul,
        dot_self_cross, mul_zero])
      (by rw [dotProduct_polarLine_comm hC₂, dotProduct_comm, htan₂, smul_dotProduct, smul_eq_mul,
        dot_cross_self, mul_zero])⟩

/-- Over an infinite field of characteristic $\ne 2$, two doubly tangent symmetric conics (with
the first nonsingular) admit infinitely many distinct unordered projective common self-polar
triangles. -/
theorem doubleTangency_infinite_common_selfPolar [Infinite K] (h2 : (2 : K) ≠ 0)
    {C₁ C₂ : Matrix (Fin 3) (Fin 3) K} (hC₁ : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (hC₂ : C₂.IsSymm) {r₁ r₂ : Fin 3 → K} (hr12 : r₁ ⨯₃ r₂ ≠ 0)
    (h1_1 : EuclideanGeometry.IsOnConic C₁ r₁) (h1_2 : EuclideanGeometry.IsOnConic C₁ r₂)
    (h2_1 : EuclideanGeometry.IsOnConic C₂ r₁) (h2_2 : EuclideanGeometry.IsOnConic C₂ r₂)
    {α₁ α₂ : K} (htan₁ : polarLine C₂ r₁ = α₁ • polarLine C₁ r₁)
    (htan₂ : polarLine C₂ r₂ = α₂ • polarLine C₁ r₂) :
    { T : Set (ℙ K (Fin 3 → K)) | ∃ (p₀ p₁ p₂ : Fin 3 → K)
        (h : IsSelfPolarTriangle C₁ p₀ p₁ p₂ ∧ IsSelfPolarTriangle C₂ p₀ p₁ p₂),
        T = {Projectivization.mk K p₀ h.1.ne_zero_zero,
          Projectivization.mk K p₁ h.1.ne_zero_one,
          Projectivization.mk K p₂ h.1.ne_zero_two} }.Infinite := by
  let S : Set (Set (ℙ K (Fin 3 → K))) :=
    { T | ∃ (p₀ p₁ p₂ : Fin 3 → K)
        (h : IsSelfPolarTriangle C₁ p₀ p₁ p₂ ∧ IsSelfPolarTriangle C₂ p₀ p₁ p₂),
        T = {Projectivization.mk K p₀ h.1.ne_zero_zero,
          Projectivization.mk K p₁ h.1.ne_zero_one,
          Projectivization.mk K p₂ h.1.ne_zero_two} }
  intro hfin
  have hunion : (⋃ T ∈ S, T).Finite := hfin.biUnion fun T hT ↦ by
    obtain ⟨p₀, p₁, p₂, h, rfl⟩ := hT
    exact (Set.finite_singleton _).insert _ |>.insert _
  let D : Set K := {t | t ≠ 0}
  have hD : D.Infinite := by
    have hdiff := (Set.finite_singleton (0 : K)).infinite_compl
    rwa [show ({(0 : K)}ᶜ : Set K) = D by ext x; simp [D]] at hdiff
  have hnz : ∀ t : K, t ≠ 0 → r₁ + t • r₂ ≠ 0 := fun t ht ↦
    (doubleTangency_common_selfPolar_family h2 hC₁ hC₁det hC₂ hr12 h1_1 h1_2 h2_1 h2_2
      htan₁ htan₂ ht).1.ne_zero_zero
  classical
  let φ : K → ℙ K (Fin 3 → K) := fun t ↦
    if ht : t = 0 then
      Projectivization.mk K r₁ (fun h ↦ hr12 (by rw [h]; ext i; fin_cases i <;> simp))
    else Projectivization.mk K (r₁ + t • r₂) (hnz t ht)
  have hInj : Set.InjOn φ D := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    by_cases h1 : t₁ = 0
    · exact absurd h1 ht₁
    by_cases h2' : t₂ = 0
    · exact absurd h2' ht₂
    simp only [φ, h1, h2', ↓reduceDIte] at heq
    have hcr : (r₁ + t₁ • r₂) ⨯₃ (r₁ + t₂ • r₂) = 0 := by
      by_contra hnz'
      exact ((mk_ne_mk_iff_cross_ne_zero (hnz t₁ ht₁) (hnz t₂ ht₂)).mpr hnz') heq
    have hcr_eq : (r₁ + t₁ • r₂) ⨯₃ (r₁ + t₂ • r₂) = (t₂ - t₁) • (r₁ ⨯₃ r₂) := by
      ext i; fin_cases i <;> (simp [cross_apply]; ring)
    rw [hcr_eq, smul_eq_zero] at hcr
    exact (sub_eq_zero.mp (hcr.resolve_right hr12)).symm
  have hsub : φ '' D ⊆ ⋃ T ∈ S, T := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h0 : t = 0
    · exact absurd h0 ht
    simp only [φ, h0, ↓reduceDIte]
    have hsp := doubleTangency_common_selfPolar_family h2 hC₁ hC₁det hC₂ hr12 h1_1 h1_2 h2_1 h2_2
      htan₁ htan₂ ht
    exact Set.mem_biUnion ⟨r₁ + t • r₂, r₁ - t • r₂, _, hsp, rfl⟩ (Set.mem_insert _ _)
  exact (hD.image hInj).mono hsub hunion

end EigenvectorsAndUniqueness

/-! ### Simultaneous Diagonal Conic Intersection -/

section DiagonalIntersection

variable {K : Type*} [Field K]

/-- When $a_2' c_1' - a_1' c_2' \ne 0$, any nonzero common point of two diagonal conics has
nonzero third projective coordinate $z' \ne 0$. -/
theorem isOnConic_diagonal_pair_z_ne_zero {a₁' c₁' f₁' a₂' c₂' f₂' : K}
    (hΔ : a₂' * c₁' - a₁' * c₂' ≠ 0) {x' : Fin 3 → K} (hx' : x' ≠ 0)
    (h1 : EuclideanGeometry.IsOnConic (Matrix.diagonal ![a₁', c₁', f₁']) x')
    (h2 : EuclideanGeometry.IsOnConic (Matrix.diagonal ![a₂', c₂', f₂']) x') :
    x' 2 ≠ 0 := by
  intro hz
  simp only [EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val, hz, mul_zero, add_zero] at h1 h2
  have hx0 : x' 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
    (a₂' * c₁' - a₁' * c₂') * x' 0 ^ 2 = 0 by linear_combination c₁' * h2 - c₂' * h1)).resolve_left
    hΔ)
  have hx1 : x' 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
    (a₂' * c₁' - a₁' * c₂') * x' 1 ^ 2 = 0 by linear_combination a₂' * h1 - a₁' * h2)).resolve_left
    hΔ)
  exact hx' (by ext i; fin_cases i <;> assumption)

/-- Affine intersection characterization in the simultaneous diagonal frame: `[x', y', 1]` lies on
both diagonal conics iff $x'^2 = (f_1' c_2' - f_2' c_1') / \Delta$ and
$y'^2 = (f_2' a_1' - f_1' a_2') / \Delta$ where $\Delta = a_2' c_1' - a_1' c_2' \ne 0$. -/
theorem isOnConic_diagonal_pair_affine_iff {a₁' c₁' f₁' a₂' c₂' f₂' : K}
    (hΔ : a₂' * c₁' - a₁' * c₂' ≠ 0) (x' y' : K) :
    (EuclideanGeometry.IsOnConic (Matrix.diagonal ![a₁', c₁', f₁']) ![x', y', 1] ∧
        EuclideanGeometry.IsOnConic (Matrix.diagonal ![a₂', c₂', f₂']) ![x', y', 1]) ↔
      x' ^ 2 = (f₁' * c₂' - f₂' * c₁') / (a₂' * c₁' - a₁' * c₂') ∧
        y' ^ 2 = (f₂' * a₁' - f₁' * a₂') / (a₂' * c₁' - a₁' * c₂') := by
  simp only [EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val, mul_one, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨eq_div_of_mul_eq hΔ (by linear_combination c₁' * h2 - c₂' * h1),
      eq_div_of_mul_eq hΔ (by linear_combination a₂' * h1 - a₁' * h2)⟩
  · rintro ⟨hx, hy⟩
    have hxmul : (a₂' * c₁' - a₁' * c₂') * x' ^ 2 = f₁' * c₂' - f₂' * c₁' := by
      rw [hx, mul_div_cancel₀ _ hΔ]
    have hymul : (a₂' * c₁' - a₁' * c₂') * y' ^ 2 = f₂' * a₁' - f₁' * a₂' := by
      rw [hy, mul_div_cancel₀ _ hΔ]
    have h1 : a₁' * x' ^ 2 + c₁' * y' ^ 2 + f₁' = 0 := (mul_eq_zero.mp
      (show (a₂' * c₁' - a₁' * c₂') * (a₁' * x' ^ 2 + c₁' * y' ^ 2 + f₁') = 0 by
        linear_combination a₁' * hxmul + c₁' * hymul)).resolve_left hΔ
    have h2 : a₂' * x' ^ 2 + c₂' * y' ^ 2 + f₂' = 0 := (mul_eq_zero.mp
      (show (a₂' * c₁' - a₁' * c₂') * (a₂' * x' ^ 2 + c₂' * y' ^ 2 + f₂') = 0 by
        linear_combination a₂' * hxmul + c₂' * hymul)).resolve_left hΔ
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Explicit four-point projective intersection set for two diagonal conics given square roots
$s_x, s_y$ of the diagonal intersection ratios $(f_1' c_2' - f_2' c_1') / \Delta$ and
$(f_2' a_1' - f_1' a_2') / \Delta$. -/
theorem projectiveConicSet_diagonal_pair_iff_sqrt {a₁' c₁' f₁' a₂' c₂' f₂' sx sy : K}
    (hΔ : a₂' * c₁' - a₁' * c₂' ≠ 0)
    (hsx : sx ^ 2 = (f₁' * c₂' - f₂' * c₁') / (a₂' * c₁' - a₁' * c₂'))
    (hsy : sy ^ 2 = (f₂' * a₁' - f₁' * a₂') / (a₂' * c₁' - a₁' * c₂'))
    (p : ℙ K (Fin 3 → K)) :
    (p ∈ ProjectiveConicSet (Matrix.diagonal ![a₁', c₁', f₁']) ∩
        ProjectiveConicSet (Matrix.diagonal ![a₂', c₂', f₂'])) ↔
      p = Projectivization.mk K ![sx, sy, 1] (by simp) ∨
      p = Projectivization.mk K ![-sx, -sy, 1] (by simp) ∨
      p = Projectivization.mk K ![sx, -sy, 1] (by simp) ∨
      p = Projectivization.mk K ![-sx, sy, 1] (by simp) := by
  have hmk : ∀ u v : K, u ^ 2 = sx ^ 2 → v ^ 2 = sy ^ 2 →
      Projectivization.mk K ![u, v, 1] (by simp) = Projectivization.mk K ![sx, sy, 1] (by simp) ∨
      Projectivization.mk K ![u, v, 1] (by simp) = Projectivization.mk K ![-sx, -sy, 1] (by simp) ∨
      Projectivization.mk K ![u, v, 1] (by simp) = Projectivization.mk K ![sx, -sy, 1] (by simp) ∨
      Projectivization.mk K ![u, v, 1] (by simp) = Projectivization.mk K ![-sx, sy, 1] (by simp) :=
    fun u v hu hv ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
  constructor
  · rintro ⟨hp1, hp2⟩
    rw [mem_projectiveConicSet_iff] at hp1 hp2
    have hz : p.rep 2 ≠ 0 := isOnConic_diagonal_pair_z_ne_zero hΔ p.rep_ne_zero hp1 hp2
    let u := p.rep 0 / p.rep 2; let v := p.rep 1 / p.rep 2
    have hrep : p.rep = p.rep 2 • ![u, v, 1] := by
      ext i; fin_cases i <;> simp [u, v, mul_div_cancel₀ _ hz]
    obtain ⟨hux, hvy⟩ := (isOnConic_diagonal_pair_affine_iff hΔ u v).mp
      ⟨(EuclideanGeometry.isOnConic_smul_iff hz).mp (hrep ▸ hp1),
       (EuclideanGeometry.isOnConic_smul_iff hz).mp (hrep ▸ hp2)⟩
    have hp_eq : p = Projectivization.mk K ![u, v, 1] (by simp) := by
      rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (p.rep 2) hz, hrep.symm⟩
    rw [hp_eq]; exact hmk u v (hux.trans hsx.symm) (hvy.trans hsy.symm)
  · intro hor
    have hmem_uv : ∀ u v : K, u ^ 2 = sx ^ 2 → v ^ 2 = sy ^ 2 →
        Projectivization.mk K ![u, v, 1] (by simp) ∈
          ProjectiveConicSet (Matrix.diagonal ![a₁', c₁', f₁']) ∩
          ProjectiveConicSet (Matrix.diagonal ![a₂', c₂', f₂']) := fun u v hu hv ↦ by
      have haff := (isOnConic_diagonal_pair_affine_iff hΔ u v).mpr ⟨hu.trans hsx, hv.trans hsy⟩
      exact ⟨(mk_mem_projectiveConicSet_iff (by simp)).mpr haff.1,
        (mk_mem_projectiveConicSet_iff (by simp)).mpr haff.2⟩
    rcases hor with rfl | rfl | rfl | rfl
    · exact hmem_uv sx sy rfl rfl
    · exact hmem_uv (-sx) (-sy) (neg_sq sx) (neg_sq sy)
    · exact hmem_uv sx (-sy) rfl (neg_sq sy)
    · exact hmem_uv (-sx) sy (neg_sq sx) rfl

/-- Over an algebraically closed field $K$, transforming a common self-polar triangle via
`H := frameHomography p₀ p₁ p₂ p₃` yields the exact 4-point intersection set
`ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂` whenever `Δ_ac ≠ 0`. -/
theorem projectiveConicSet_commonSelfPolar_eq_algClosed [IsAlgClosed K]
    {C₁ C₂ : Matrix (Fin 3) (Fin 3) K} (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm)
    {p₀ p₁ p₂ p₃ : Fin 3 → K} (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃)
    (hsp₁ : IsSelfPolarTriangle C₁ p₀ p₁ p₂) (hsp₂ : IsSelfPolarTriangle C₂ p₀ p₁ p₂)
    (hΔ : ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 1 1 -
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 1 1 ≠ 0) :
    let H := frameHomography p₀ p₁ p₂ p₃
    let C₁' := Hᵀ * C₁ * H
    let C₂' := Hᵀ * C₂ * H
    let Δ := C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1
    ∃ sx sy : K,
      sx ^ 2 = (C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ ∧
      sy ^ 2 = (C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ ∧
      ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ =
        { Projectivization.mk K (H.mulVec ![sx, sy, 1])
            ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
          Projectivization.mk K (H.mulVec ![-sx, -sy, 1])
            ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
          Projectivization.mk K (H.mulVec ![sx, -sy, 1])
            ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
          Projectivization.mk K (H.mulVec ![-sx, sy, 1])
            ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)) } := by
  intro H C₁' C₂' Δ
  obtain ⟨sx, hsx⟩ := IsAlgClosed.exists_pow_nat_eq
    ((C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ) zero_lt_two
  obtain ⟨sy, hsy⟩ := IsAlgClosed.exists_pow_nat_eq
    ((C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ) zero_lt_two
  refine ⟨sx, sy, hsx, hsy, ?_⟩
  have hD₁ : C₁' = Matrix.diagonal ![C₁' 0 0, C₁' 1 1, C₁' 2 2] := by
    dsimp only [C₁', H]
    rw [(isSelfPolarTriangle_iff_frameHomography_diagonal hC₁ hntc).mp hsp₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD₂ : C₂' = Matrix.diagonal ![C₂' 0 0, C₂' 1 1, C₂' 2 2] := by
    dsimp only [C₂', H]
    rw [(isSelfPolarTriangle_iff_frameHomography_diagonal hC₂ hntc).mp hsp₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHdet : H.det ≠ 0 := frameHomography_det_ne_zero hntc
  have hHinv : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hHdet
  ext p
  let q := Projectivization.mk K (H⁻¹.mulVec p.rep) (by
    rw [ne_eq, mulVec_eq_zero_iff_of_det_ne_zero hHinv]; exact p.rep_ne_zero)
  have hmem1 : p ∈ ProjectiveConicSet C₁ ↔ q ∈ ProjectiveConicSet C₁' := by
    rw [mem_projectiveConicSet_iff, mem_projectiveConicSet_iff,
      ← isOnConic_frameHomography_inv_iff C₁ hntc p.rep]
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (H⁻¹.mulVec p.rep) _
    rw [← hu, Units.smul_def]; exact (EuclideanGeometry.isOnConic_smul_iff u.ne_zero).symm
  have hmem2 : p ∈ ProjectiveConicSet C₂ ↔ q ∈ ProjectiveConicSet C₂' := by
    rw [mem_projectiveConicSet_iff, mem_projectiveConicSet_iff,
      ← isOnConic_frameHomography_inv_iff C₂ hntc p.rep]
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (H⁻¹.mulVec p.rep) _
    rw [← hu, Units.smul_def]; exact (EuclideanGeometry.isOnConic_smul_iff u.ne_zero).symm
  have hq_iff : q ∈ ProjectiveConicSet C₁' ∩ ProjectiveConicSet C₂' ↔
      q = Projectivization.mk K ![sx, sy, 1] (by simp) ∨
      q = Projectivization.mk K ![-sx, -sy, 1] (by simp) ∨
      q = Projectivization.mk K ![sx, -sy, 1] (by simp) ∨
      q = Projectivization.mk K ![-sx, sy, 1] (by simp) := by
    rw [hD₁, hD₂]; exact projectiveConicSet_diagonal_pair_iff_sqrt hΔ hsx hsy q
  have hH_eq : ∀ {v : Fin 3 → K} (hv : v ≠ 0) (hv' : H.mulVec v ≠ 0),
      p = Projectivization.mk K (H.mulVec v) hv' ↔ q = Projectivization.mk K v hv := by
    intro v hv hv'
    constructor
    · intro hpv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ p.rep_ne_zero hv').mp
        (p.mk_rep.trans hpv)
      refine (Projectivization.mk_eq_mk_iff K _ _ _ hv).mpr ⟨c, ?_⟩
      calc (c : K) • v = (c : K) • (H⁻¹.mulVec (H.mulVec v)) := by
            rw [frameHomography_inv_mulVec_mulVec hntc]
        _ = H⁻¹.mulVec ((c : K) • H.mulVec v) := by rw [mulVec_smul]
        _ = H⁻¹.mulVec p.rep := by rw [← Units.smul_def, hc]
    · intro hqv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ q.rep_ne_zero hv).mp
        (q.mk_rep.trans hqv)
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (H⁻¹.mulVec p.rep) _
      rw [← p.mk_rep]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨u⁻¹ * c, ?_⟩
      have hmul : H.mulVec ((c : K) • v) = (u : K) • p.rep := by
        rw [← Units.smul_def, hc, ← hu, Units.smul_def, mulVec_smul,
          frameHomography_mulVec_inv_mulVec hntc]
      rw [Units.smul_def, Units.val_mul, mul_smul, ← mulVec_smul, ← Units.smul_def, hmul,
        Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, one_smul]
  simp only [Set.mem_inter_iff, hmem1, hmem2, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [show (q ∈ ProjectiveConicSet C₁' ∧ q ∈ ProjectiveConicSet C₂') ↔
    q ∈ ProjectiveConicSet C₁' ∩ ProjectiveConicSet C₂' from Iff.rfl, hq_iff,
    hH_eq (v := ![sx, sy, 1]) (by simp) _, hH_eq (v := ![-sx, -sy, 1]) (by simp) _,
    hH_eq (v := ![sx, -sy, 1]) (by simp) _, hH_eq (v := ![-sx, sy, 1]) (by simp) _]

end DiagonalIntersection

end Papers.arxiv_2403_08953
