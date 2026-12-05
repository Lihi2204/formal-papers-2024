module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10923.ContinuumModel

/-!
# Uniform-Strain Triangular Element Definitions and Closed-Form Nodal Blocks

This module defines the planar uniform-strain triangular finite-element structures and analytical
nodal gradient and Hessian block expressions under standard Lean axioms:

- Counterclockwise vertex cyclic successors $k \to k^- \to k^+$ (`triVertexMinus`, `triVertexPlus`)
  and cyclic orientation sign $\epsilon(k_1, k_2)$ (`triVertexEpsilon`).
- Edge column matrices $\mathbf{m}^\alpha, \mathbf{M}^\alpha$ (`triEdgeMat`), signed element area
  $A_0^\alpha = \frac{1}{2}\det\mathbf{M}^\alpha$ (`triSignedArea`), strict counterclockwise
  nondegeneracy (`IsCounterclockwiseTri`), and uniform element deformation gradient
  $\mathbf{F}^\alpha = \mathbf{m}^\alpha (\mathbf{M}^\alpha)^{-1}$ (`elemDeformationGrad`) with
  base-vertex independence across all three vertices of $\alpha$.
- Element elastic deformation $\mathbf{F}_e^\alpha = \mathbf{F}^\alpha (\mathbf{G}^\alpha)^{-1}$
  (`elemElasticDeformation`), discrete element energy
  $E^\alpha = J_g^\alpha W(\mathbf{F}_e^\alpha) A_0^\alpha$ (`elemEnergy`), and area-variation
  ratio $A^\alpha / A_0^\alpha = J_g^\alpha J_e^\alpha$.
- Opposing-edge counterclockwise orthogonal vector $\varphi^{k\perp,\alpha}$ (`oppEdgePerp`),
  analytical nodal energy gradient $\frac{1}{2}\boldsymbol{\sigma}^\alpha \varphi^{k\perp,\alpha}$
  (`elemNodalGradFormula`), nodal force (`elemNodalForce`), left Cauchy–Green tensor
  $\mathbf{B}^\alpha = \mathbf{F}_e^\alpha (\mathbf{F}_e^\alpha)^{\mathsf{T}}$ (`leftCauchyGreen`),
  and analytical $2 \times 2$ neo-Hookean Hessian blocks (`elemHessianMuBlock`,
  `elemHessianKBlock`, `elemHessianBlock`).

The Fréchet-derivative proofs identifying `elemNodalGradFormula` and `elemHessianBlock` with the
exact first and second derivatives of `elemEnergy` (together with affine $P_1$ Lebesgue integration
and Bubnov–Galerkin equivalence) are established in `ElementForce.lean` and `ElementHessian.lean`.

## Main declarations

- `Papers.arxiv_2402_10923.triVertexMinus`, `Papers.arxiv_2402_10923.triVertexPlus`,
  `Papers.arxiv_2402_10923.triVertexEpsilon`
- `Papers.arxiv_2402_10923.triEdgeMat`, `Papers.arxiv_2402_10923.triSignedArea`,
  `Papers.arxiv_2402_10923.IsCounterclockwiseTri`,
  `Papers.arxiv_2402_10923.elemDeformationGrad`,
  `Papers.arxiv_2402_10923.elemDeformationGrad_eq_mul_inv`
- `Papers.arxiv_2402_10923.elemElasticDeformation`, `Papers.arxiv_2402_10923.elemEnergy`,
  `Papers.arxiv_2402_10923.triSignedArea_div_eq_growthJacobian_mul_det`
- `Papers.arxiv_2402_10923.oppEdgePerp`, `Papers.arxiv_2402_10923.elemNodalGradFormula`,
  `Papers.arxiv_2402_10923.elemNodalForce`
- `Papers.arxiv_2402_10923.leftCauchyGreen`, `Papers.arxiv_2402_10923.elemHessianMuBlock`,
  `Papers.arxiv_2402_10923.elemHessianKBlock`, `Papers.arxiv_2402_10923.elemHessianBlock`

## Source correspondence

Section 3.1 (`\label{Energy_d}`, lines 317–337), Section 3.2 (`\label{force}`, lines 339–378),
and Appendix A (lines 585–602) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10923

open scoped InnerProductSpace Matrix

/-! ### 1. Counterclockwise Triangle Vertex Indexing and Orientation Sign -/

/-- Next vertex $k^-$ after $k$ in the counterclockwise cyclic order $0 \to 1 \to 2 \to 0$ on a
planar triangle (`φ^k → φ^{k-,α} → φ^{k+,α}`). -/
def triVertexMinus : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Second vertex $k^+$ after $k$ in the counterclockwise cyclic order $0 \to 1 \to 2 \to 0$ on a
planar triangle (`φ^k → φ^{k-,α} → φ^{k+,α}`). -/
def triVertexPlus : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

@[simp, grind =] lemma triVertexMinus_zero : triVertexMinus 0 = 1 := by rfl
@[simp, grind =] lemma triVertexMinus_one : triVertexMinus 1 = 2 := by rfl
@[simp, grind =] lemma triVertexMinus_two : triVertexMinus 2 = 0 := by rfl

@[simp, grind =] lemma triVertexPlus_zero : triVertexPlus 0 = 2 := by rfl
@[simp, grind =] lemma triVertexPlus_one : triVertexPlus 1 = 0 := by rfl
@[simp, grind =] lemma triVertexPlus_two : triVertexPlus 2 = 1 := by rfl

@[simp] lemma triVertexMinus_triVertexMinus (k : Fin 3) :
    triVertexMinus (triVertexMinus k) = triVertexPlus k := by fin_cases k <;> rfl

@[simp] lemma triVertexMinus_triVertexPlus (k : Fin 3) :
    triVertexMinus (triVertexPlus k) = k := by fin_cases k <;> rfl

@[simp] lemma triVertexPlus_triVertexMinus (k : Fin 3) :
    triVertexPlus (triVertexMinus k) = k := by fin_cases k <;> rfl

@[simp] lemma triVertexPlus_triVertexPlus (k : Fin 3) :
    triVertexPlus (triVertexPlus k) = triVertexMinus k := by fin_cases k <;> rfl

lemma triVertexMinus_ne_self (k : Fin 3) : triVertexMinus k ≠ k := by fin_cases k <;> decide
lemma triVertexPlus_ne_self (k : Fin 3) : triVertexPlus k ≠ k := by fin_cases k <;> decide
lemma triVertexMinus_ne_triVertexPlus (k : Fin 3) : triVertexMinus k ≠ triVertexPlus k := by
  fin_cases k <;> decide

/-- Exhaustive trichotomy of vertices relative to base vertex `k` in `Fin 3`. -/
theorem eq_or_eq_triVertexMinus_or_eq_triVertexPlus (j k : Fin 3) :
    j = k ∨ j = triVertexMinus k ∨ j = triVertexPlus k := by
  fin_cases j <;> fin_cases k <;> decide

/-- Reciprocity between `triVertexPlus` and `triVertexMinus`: $k_1 = k_2^+ \iff k_2 = k_1^-$. -/
theorem eq_triVertexPlus_iff {k₁ k₂ : Fin 3} :
    k₁ = triVertexPlus k₂ ↔ k₂ = triVertexMinus k₁ := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

/-- Ordered-pair orientation sign $\epsilon(k_1, k_2) \in \{0, -1, 1\}$ on a triangle element:
$0$ if $k_1 = k_2$, $-1$ if $k_1 = k_2^+$, and $+1$ if $k_1 = k_2^-$. -/
def triVertexEpsilon (k₁ k₂ : Fin 3) : ℝ :=
  if k₁ = k₂ then 0 else if k₁ = triVertexPlus k₂ then -1 else 1

/-- Definitional formula for `triVertexEpsilon`. -/
lemma triVertexEpsilon_def (k₁ k₂ : Fin 3) :
    triVertexEpsilon k₁ k₂ =
      if k₁ = k₂ then 0 else if k₁ = triVertexPlus k₂ then -1 else 1 := by rfl

@[simp, grind =] lemma triVertexEpsilon_self (k : Fin 3) : triVertexEpsilon k k = 0 := by
  simp [triVertexEpsilon]

@[simp, grind =] lemma triVertexEpsilon_triVertexPlus (k : Fin 3) :
    triVertexEpsilon (triVertexPlus k) k = -1 := by
  fin_cases k <;> simp [triVertexEpsilon]

@[simp, grind =] lemma triVertexEpsilon_triVertexMinus (k : Fin 3) :
    triVertexEpsilon (triVertexMinus k) k = 1 := by
  fin_cases k <;> simp [triVertexEpsilon]

/-- Skew-symmetry $\epsilon(k_2, k_1) = -\epsilon(k_1, k_2)$ across every vertex pair. -/
theorem triVertexEpsilon_swap (k₁ k₂ : Fin 3) :
    triVertexEpsilon k₂ k₁ = -triVertexEpsilon k₁ k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> norm_num [triVertexEpsilon]

/-! ### 2. Edge Matrices, Signed Area, Counterclockwise Orientation, and Uniform Strain -/

/-- Edge column matrix $[v^{k-} - v^k,\; v^{k+} - v^k] \in \mathbb{R}^{2 \times 2}$ based at vertex
$k$ of a planar triangle with vertex coordinates `v : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
def triEdgeMat (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (v (triVertexMinus k) i - v k i) (fun _ ↦ v (triVertexPlus k) i - v k i) j

/-- Definitional formula for `triEdgeMat`. -/
lemma triEdgeMat_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    triEdgeMat v k = Matrix.of fun i j ↦
      Fin.cases (v (triVertexMinus k) i - v k i) (fun _ ↦ v (triVertexPlus k) i - v k i) j := by
  rfl

@[simp, grind =] lemma triEdgeMat_apply_zero (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) (i : Fin 2) :
    triEdgeMat v k i 0 = v (triVertexMinus k) i - v k i := by rfl

@[simp, grind =] lemma triEdgeMat_apply_one (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) (i : Fin 2) :
    triEdgeMat v k i 1 = v (triVertexPlus k) i - v k i := by rfl

/-- Translation invariance of `triEdgeMat` under adding a uniform vector `c` to all 3 vertices. -/
@[simp] lemma triEdgeMat_add_const (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    triEdgeMat (fun j ↦ v j + c) k = triEdgeMat v k := by
  ext i j; fin_cases j <;> simp

/-- Left covariance of `triEdgeMat` under applying a linear transformation `A` to all 3 vertices. -/
theorem triEdgeMat_comp_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    triEdgeMat (fun j ↦ Matrix.toEuclideanLin A (v j)) k = A * triEdgeMat v k := by
  ext i j
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;>
    ring

/-- The determinant of `triEdgeMat v k` is independent of the chosen base vertex `k : Fin 3`. -/
theorem det_triEdgeMat_eq (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    (triEdgeMat v k).det = (triEdgeMat v 0).det := by
  fin_cases k
  · rfl
  · change (triEdgeMat v 1).det = (triEdgeMat v 0).det
    simp only [Matrix.det_fin_two, triEdgeMat_apply_zero, triEdgeMat_apply_one,
      triVertexMinus_one, triVertexPlus_one, triVertexMinus_zero, triVertexPlus_zero]
    ring
  · change (triEdgeMat v 2).det = (triEdgeMat v 0).det
    simp only [Matrix.det_fin_two, triEdgeMat_apply_zero, triEdgeMat_apply_one,
      triVertexMinus_two, triVertexPlus_two, triVertexMinus_zero, triVertexPlus_zero]
    ring

/-- Signed planar area $A^\alpha = \frac{1}{2}\det [v^1 - v^0,\; v^2 - v^0]$ of a triangle with
ordered vertices `v : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
def triSignedArea (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (triEdgeMat v 0).det

/-- Definitional formula for `triSignedArea`. -/
lemma triSignedArea_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triSignedArea v = (1 / 2) * (triEdgeMat v 0).det := by rfl

/-- `triSignedArea v` equals `(1 / 2) * (triEdgeMat v k).det` at every base vertex `k : Fin 3`. -/
theorem triSignedArea_eq_half_det (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    triSignedArea v = (1 / 2) * (triEdgeMat v k).det := by
  rw [triSignedArea_def, det_triEdgeMat_eq v k]

/-- Predicate asserting that `v 0 → v 1 → v 2` is nondegenerate and strictly counterclockwise
($\det \mathbf{M}^\alpha > 0$). -/
def IsCounterclockwiseTri (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < (triEdgeMat v 0).det

/-- Characterization of `IsCounterclockwiseTri`. -/
@[simp, grind =] lemma isCounterclockwiseTri_iff {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} :
    IsCounterclockwiseTri v ↔ 0 < (triEdgeMat v 0).det := by rfl

/-- Strict positivity of `triSignedArea` on any counterclockwise triangle. -/
theorem IsCounterclockwiseTri.triSignedArea_pos {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsCounterclockwiseTri v) : 0 < triSignedArea v := by
  rw [triSignedArea_def]
  linarith [isCounterclockwiseTri_iff.mp hv]

/-- Nonsingularity of `triEdgeMat v k` at every vertex `k` for a counterclockwise triangle. -/
theorem IsCounterclockwiseTri.det_triEdgeMat_pos {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsCounterclockwiseTri v) (k : Fin 3) : 0 < (triEdgeMat v k).det := by
  rw [det_triEdgeMat_eq]; exact hv

/-- Whenever `(triEdgeMat v 0).det ≠ 0`, the three vertex positions `v 0, v 1, v 2` are pairwise
distinct (`Function.Injective v`). -/
theorem injective_of_det_triEdgeMat_ne_zero {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : (triEdgeMat v 0).det ≠ 0) : Function.Injective v := by
  intro k₁ k₂ heq
  by_contra hne
  apply hdet
  fin_cases k₁ <;> fin_cases k₂
  · exact (hne rfl).elim
  · have h0 : v 0 0 = v 1 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 0 1 = v 1 1 := congrArg (fun x ↦ x 1) heq
    simp [Matrix.det_fin_two, h0, h1]
  · have h0 : v 0 0 = v 2 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 0 1 = v 2 1 := congrArg (fun x ↦ x 1) heq
    simp [Matrix.det_fin_two, h0, h1]
  · have h0 : v 1 0 = v 0 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 1 1 = v 0 1 := congrArg (fun x ↦ x 1) heq
    simp [Matrix.det_fin_two, h0, h1]
  · exact (hne rfl).elim
  · have h0 : v 1 0 = v 2 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 1 1 = v 2 1 := congrArg (fun x ↦ x 1) heq
    simp only [Matrix.det_fin_two, triEdgeMat_apply_zero, triEdgeMat_apply_one,
      triVertexMinus_zero, triVertexPlus_zero, h0, h1]
    ring
  · have h0 : v 2 0 = v 0 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 2 1 = v 0 1 := congrArg (fun x ↦ x 1) heq
    simp [Matrix.det_fin_two, h0, h1]
  · have h0 : v 2 0 = v 1 0 := congrArg (fun x ↦ x 0) heq
    have h1 : v 2 1 = v 1 1 := congrArg (fun x ↦ x 1) heq
    simp only [Matrix.det_fin_two, triEdgeMat_apply_zero, triEdgeMat_apply_one,
      triVertexMinus_zero, triVertexPlus_zero, h0, h1]
    ring
  · exact (hne rfl).elim

/-- Uniform element deformation gradient
$\mathbf{F}^\alpha = \mathbf{m}^\alpha (\mathbf{M}^\alpha)^{-1}$ determined by reference nodal
coordinates `X` and deformed nodal coordinates `φ`. -/
def elemDeformationGrad (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  triEdgeMat φ 0 * (triEdgeMat X 0)⁻¹

/-- Definitional formula for `elemDeformationGrad`. -/
lemma elemDeformationGrad_def (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    elemDeformationGrad X φ = triEdgeMat φ 0 * (triEdgeMat X 0)⁻¹ := by rfl

private def cyclicChangeBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | 1 => Matrix.of ![![-1, -1], ![1, 0]]
  | 2 => Matrix.of ![![0, 1], ![-1, -1]]

private lemma triEdgeMat_eq_mul_cyclicChangeBasis (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) : triEdgeMat v k = triEdgeMat v 0 * cyclicChangeBasis k := by
  fin_cases k
  · simp [cyclicChangeBasis]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cyclicChangeBasis, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cyclicChangeBasis, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_cyclicChangeBasis (k : Fin 3) : (cyclicChangeBasis k).det = 1 := by
  fin_cases k <;> simp [cyclicChangeBasis, Matrix.det_fin_two]

/-- Cyclic base-vertex independence of
$\mathbf{F}^\alpha = \mathbf{m}^\alpha (\mathbf{M}^\alpha)^{-1}$: computing
$\mathbf{m}^\alpha (\mathbf{M}^\alpha)^{-1}$ from any vertex $k \in \mathrm{Fin}\, 3$ gives the
exact same matrix `elemDeformationGrad X φ` whenever `(triEdgeMat X 0).det ≠ 0`. -/
theorem elemDeformationGrad_eq_mul_inv {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    triEdgeMat φ k * (triEdgeMat X k)⁻¹ = elemDeformationGrad X φ := by
  have hC : IsUnit (cyclicChangeBasis k).det := by rw [det_cyclicChangeBasis]; exact isUnit_one
  have hM : IsUnit (triEdgeMat X 0).det := isUnit_iff_ne_zero.mpr hX
  rw [triEdgeMat_eq_mul_cyclicChangeBasis φ k, triEdgeMat_eq_mul_cyclicChangeBasis X k,
    Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc (triEdgeMat φ 0),
    Matrix.mul_nonsing_inv _ hC, Matrix.mul_one, elemDeformationGrad_def]

/-- At the undeformed configuration `φ = X` on a nondegenerate reference triangle,
`elemDeformationGrad X X = 1`. -/
@[simp] theorem elemDeformationGrad_self {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) : elemDeformationGrad X X = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX)

/-- Element elastic deformation
$\mathbf{F}_e^\alpha = \mathbf{F}^\alpha (\mathbf{G}^\alpha)^{-1}$. -/
def elemElasticDeformation (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  elasticDeformation (elemDeformationGrad X φ) G

/-- Definitional formula for `elemElasticDeformation`. -/
lemma elemElasticDeformation_def (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    elemElasticDeformation X φ G = triEdgeMat φ 0 * (triEdgeMat X 0)⁻¹ * G⁻¹ := by
  rw [elemElasticDeformation, elasticDeformation_def, elemDeformationGrad_def]

/-- Determinant of `elemElasticDeformation` as
$\det\mathbf{m}^\alpha / (J_g^\alpha \det\mathbf{M}^\alpha)$. -/
theorem det_elemElasticDeformation {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (elemElasticDeformation X φ G).det =
      (triEdgeMat φ 0).det / (growthJacobian G * (triEdgeMat X 0).det) := by
  rw [elemElasticDeformation_def, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, growthJacobian_def,
    Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  field_simp [hX, hG]

/-- Area-variation identity $A^\alpha / A_0^\alpha = J_g^\alpha J_e^\alpha$ on any nondegenerate
element. -/
theorem triSignedArea_div_eq_growthJacobian_mul_det {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triSignedArea φ / triSignedArea X =
      growthJacobian G * (elemElasticDeformation X φ G).det := by
  have hJg : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
  rw [triSignedArea_def, triSignedArea_def, det_elemElasticDeformation hX hG]
  field_simp [hX, hJg]

/-- Discrete uniform-strain element energy
$E^\alpha(\varphi^{0,\alpha}, \varphi^{1,\alpha}, \varphi^{2,\alpha}, \mathbf{G}^\alpha) =
J_g^\alpha W(\mathbf{F}_e^\alpha) A_0^\alpha$. -/
def elemEnergy (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  growthJacobian G * W (elemElasticDeformation X φ G) * triSignedArea X

/-- Definitional formula for `elemEnergy`. -/
lemma elemEnergy_def (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    elemEnergy W X G φ =
      growthJacobian G * W (elemElasticDeformation X φ G) * triSignedArea X := by rfl

/-! ### 3. Opposing-Edge Orthogonal Vector, Nodal Force, and Analytical Hessian Blocks -/

/-- Counterclockwise orthogonal rotation $\varphi^{k\perp,\alpha} = J_2 (\varphi^{k+,\alpha} -
\varphi^{k-,\alpha})$ of the edge opposing vertex $k$ in triangle $\alpha$. -/
def oppEdgePerp (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin Matrix.rotQuarterFinTwo (φ (triVertexPlus k) - φ (triVertexMinus k))

/-- Definitional formula for `oppEdgePerp`. -/
lemma oppEdgePerp_def (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    oppEdgePerp φ k =
      Matrix.toEuclideanLin Matrix.rotQuarterFinTwo
        (φ (triVertexPlus k) - φ (triVertexMinus k)) := by
  rfl

@[simp, grind =] lemma oppEdgePerp_apply_zero (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    oppEdgePerp φ k 0 = -(φ (triVertexPlus k) 1 - φ (triVertexMinus k) 1) := by
  simp [oppEdgePerp, Matrix.rotQuarterFinTwo_def, Matrix.toLpLin_apply, dotProduct]

@[simp, grind =] lemma oppEdgePerp_apply_one (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    oppEdgePerp φ k 1 = φ (triVertexPlus k) 0 - φ (triVertexMinus k) 0 := by
  simp [oppEdgePerp, Matrix.rotQuarterFinTwo_def, Matrix.toLpLin_apply, dotProduct]

/-- Orthogonality of `oppEdgePerp φ k` to the opposing edge
`φ (triVertexPlus k) - φ (triVertexMinus k)`. -/
theorem inner_oppEdgePerp_self_edge (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    ⟪oppEdgePerp φ k, φ (triVertexPlus k) - φ (triVertexMinus k)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Norm preservation: `‖oppEdgePerp φ k‖` equals the opposing edge length
`‖φ (triVertexPlus k) - φ (triVertexMinus k)‖`. -/
theorem norm_oppEdgePerp (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    ‖oppEdgePerp φ k‖ = ‖φ (triVertexPlus k) - φ (triVertexMinus k)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [oppEdgePerp_apply_zero, oppEdgePerp_apply_one, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs]
  ring

/-- Sum of opposing-edge orthogonal vectors around a closed triangle vanishes identically. -/
@[simp] theorem sum_oppEdgePerp (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, oppEdgePerp φ k = 0 := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Closed-form analytical nodal gradient
$\frac{1}{2}\boldsymbol{\sigma}^\alpha \varphi^{k\perp,\alpha}$ of `elemEnergy` with respect to
node `k`. -/
def elemNodalGradFormula (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • Matrix.toEuclideanLin (cauchyStress W (elemElasticDeformation X φ G))
    (oppEdgePerp φ k)

/-- Definitional formula for `elemNodalGradFormula`. -/
lemma elemNodalGradFormula_def (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    elemNodalGradFormula W X G φ k =
      (1 / 2 : ℝ) • Matrix.toEuclideanLin (cauchyStress W (elemElasticDeformation X φ G))
        (oppEdgePerp φ k) := by rfl

/-- Element nodal mechanical force $\vec{F}_{\alpha_k} = -\frac{1}{2}\boldsymbol{\sigma}^\alpha
\varphi^{k\perp,\alpha}$ exerted on node `k` by triangle $\alpha$. -/
def elemNodalForce (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  -elemNodalGradFormula W X G φ k

/-- Definitional formula for `elemNodalForce`. -/
lemma elemNodalForce_def (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    elemNodalForce W X G φ k = -elemNodalGradFormula W X G φ k := by rfl

/-- Left Cauchy–Green elastic stretch tensor
$\mathbf{B} = \mathbf{F}_e \mathbf{F}_e^{\mathsf{T}}$. -/
def leftCauchyGreen (Fe : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Fe * Feᵀ

/-- Definitional formula for `leftCauchyGreen`. -/
lemma leftCauchyGreen_def (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    leftCauchyGreen Fe = Fe * Feᵀ := by rfl

@[simp] lemma isSymm_leftCauchyGreen (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    (leftCauchyGreen Fe).IsSymm := by
  rw [leftCauchyGreen_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

@[simp] lemma det_leftCauchyGreen (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    (leftCauchyGreen Fe).det = Fe.det ^ 2 := by
  rw [leftCauchyGreen_def, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Shear-modulus $2 \times 2$ Hessian submatrix $\left[\partial^2 E_\mu^\alpha /
(\partial \varphi^{k_1}\partial \varphi^{k_2})\right]$ of the neo-Hookean element energy. -/
def elemHessianMuBlock (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  let B := leftCauchyGreen (elemElasticDeformation X φ G)
  (⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ / (triEdgeMat φ 0).det) • B⁻¹ -
    (B.trace * triVertexEpsilon k₁ k₂ / (2 * B.det)) • Matrix.rotQuarterFinTwo

/-- Definitional formula for `elemHessianMuBlock`. -/
lemma elemHessianMuBlock_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    elemHessianMuBlock X G φ k₁ k₂ =
      (⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ /
          (triEdgeMat φ 0).det) • (leftCauchyGreen (elemElasticDeformation X φ G))⁻¹ -
        ((leftCauchyGreen (elemElasticDeformation X φ G)).trace * triVertexEpsilon k₁ k₂ /
          (2 * (leftCauchyGreen (elemElasticDeformation X φ G)).det)) •
          Matrix.rotQuarterFinTwo := by rfl

/-- Bulk-modulus $2 \times 2$ Hessian submatrix $\left[\partial^2 E_K^\alpha /
(\partial \varphi^{k_1}\partial \varphi^{k_2})\right]$ of the neo-Hookean element energy. -/
def elemHessianKBlock (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (growthJacobian G * (triEdgeMat X 0).det)) •
      Matrix.vecMulVec (oppEdgePerp φ k₁).ofLp (oppEdgePerp φ k₂).ofLp +
    (((elemElasticDeformation X φ G).det - 1) * triVertexEpsilon k₁ k₂) • Matrix.rotQuarterFinTwo

/-- Definitional formula for `elemHessianKBlock`. -/
lemma elemHessianKBlock_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    elemHessianKBlock X G φ k₁ k₂ =
      (1 / (growthJacobian G * (triEdgeMat X 0).det)) •
          Matrix.vecMulVec (oppEdgePerp φ k₁).ofLp (oppEdgePerp φ k₂).ofLp +
        (((elemElasticDeformation X φ G).det - 1) * triVertexEpsilon k₁ k₂) •
          Matrix.rotQuarterFinTwo := by rfl

/-- Total analytical $2 \times 2$ neo-Hookean element Hessian block combining the $\mu / 2$ shear
block and the $K / 2$ bulk block. -/
def elemHessianBlock (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k₁ k₂ : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (μ / 2) • elemHessianMuBlock X G φ k₁ k₂ + (K / 2) • elemHessianKBlock X G φ k₁ k₂

/-- Definitional formula for `elemHessianBlock`. -/
lemma elemHessianBlock_def (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    elemHessianBlock μ K X G φ k₁ k₂ =
      (μ / 2) • elemHessianMuBlock X G φ k₁ k₂ + (K / 2) • elemHessianKBlock X G φ k₁ k₂ := by rfl

end Papers.arxiv_2402_10923
