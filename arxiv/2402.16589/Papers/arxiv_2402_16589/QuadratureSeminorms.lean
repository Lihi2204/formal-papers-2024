module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2402_16589.VariationalCrimes

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quadrature Bilinear Forms, Matrices, and Error Seminorms

Formalization of Section 4.3 (quadrature-approximated stiffness and mass bilinear forms and
matrices) and Section 5.1 (quadrature-based `L²_h(Ω)` and `H¹_h(Ω)` error seminorms) of
Thomas Apel and Philipp Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on circular
sectors: Regularity properties, graded meshes & variational crimes* (`arXiv:2402.16589`).

## Main declarations

* Elementwise quadrature rules and coarse Bézier witness: `ElementQuadrature`,
  `ElementQuadrature.Idx`, `ElementQuadrature.pts`, `ElementQuadrature.wts`,
  `coarseMidpointQuadrature`, `coarseMidpointQuadrature_weight_pos`.
* Quadrature stiffness and mass bilinear forms and matrices: `quadStiffnessForm`,
  `ElementQuadrature.quadStiffnessForm_eq_sum`, `quadMassForm`,
  `ElementQuadrature.quadMassForm_eq_sum`, `quadStiffnessMatrix`, `quadMassMatrix`,
  `coarsePhysBasisFn_smooth_at_quadPts`, `isSymm_quadStiffnessMatrix`, `isSymm_quadMassMatrix`,
  `posSemidef_quadStiffnessMatrix`, `posSemidef_quadMassMatrix`,
  `nonneg_of_quadStiffnessMatrix_mulVec_eq`.
* Differentiability domain and quadrature error seminorms: `differentiableAtPts`,
  `mem_differentiableAtPts_of_contDiffOn`, `coarsePhysBasisFn_mem_differentiableAtPts`,
  `quadL2Norm`, `quadL2Norm_sq_eq_quadMassForm`, `quadH1Norm`, `quadH1Norm_sq_eq`,
  `quadL2Seminorm`, `quadH1Seminorm`.
* Concrete non-degeneracy witnesses: `coarseMidpointQuadrature_mass_pos`,
  `coarseMidpointQuadrature_seminorm_pos`, `coarseMidpointQuadrature_stiffness_pos`.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Section 4.3 (`\label{eq: approximate stiffness matrix entries}`, lines 1086–1103):
  `ElementQuadrature`, `quadStiffnessForm`, `quadMassForm`, `quadStiffnessMatrix`,
  `quadMassMatrix`, `isSymm_quadStiffnessMatrix`, `isSymm_quadMassMatrix`,
  `posSemidef_quadStiffnessMatrix`, `posSemidef_quadMassMatrix`,
  `nonneg_of_quadStiffnessMatrix_mulVec_eq`, `coarseMidpointQuadrature_stiffness_pos`.
* Section 5.1 (`\label{eq: l2-norm quadrature}`, `\label{eq: h1-norm quadrature}`,
  lines 1401–1417): `differentiableAtPts`, `quadL2Norm`, `quadH1Norm`, `quadL2Seminorm`,
  `quadH1Seminorm`, `coarseMidpointQuadrature_seminorm_pos`.

## Formalization notes

None.
-/

public section

open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2402_16589

/-! ### 1. Elementwise Quadrature Rules and Coarse Bézier Midpoint Witness -/

/-- Elementwise quadrature rule `{(x_{l, k}, w_{l, k})}` over a family of physical Bézier elements
`{K_k}_{k ∈ ι}` (Section 4.3, line 1087). -/
structure ElementQuadrature (ι : Type*) where
  /-- Physical Bézier element `K_k` for each element index `k : ι`. -/
  cell : ι → Set (EuclideanSpace ℝ (Fin 2))
  /-- Number of quadrature points `n_k` on element `K_k`. -/
  numPts : ι → ℕ
  /-- Quadrature nodes `x_{l, k}` on element `K_k`. -/
  node : (k : ι) → Fin (numPts k) → EuclideanSpace ℝ (Fin 2)
  /-- Containment `x_{l, k} ∈ K_k` for every element `k` and local index `l`. -/
  node_mem : ∀ (k : ι) (l : Fin (numPts k)), node k l ∈ cell k
  /-- Quadrature weights `w_{l, k} ∈ ℝ`. -/
  weight : (k : ι) → Fin (numPts k) → ℝ

/-- Flattened quadrature index type `Σ k : ι, Fin (Q.numPts k)`. -/
abbrev ElementQuadrature.Idx {ι : Type*} (Q : ElementQuadrature ι) : Type _ :=
  Σ k : ι, Fin (Q.numPts k)

/-- Flattened quadrature point map `Q.Idx → ℝ²`. -/
def ElementQuadrature.pts {ι : Type*} (Q : ElementQuadrature ι) (q : Q.Idx) :
    EuclideanSpace ℝ (Fin 2) := Q.node q.1 q.2

@[simp, grind =] theorem ElementQuadrature.pts_apply {ι : Type*} (Q : ElementQuadrature ι)
    (q : Q.Idx) : Q.pts q = Q.node q.1 q.2 := by rfl

/-- Flattened quadrature weight map `Q.Idx → ℝ`. -/
def ElementQuadrature.wts {ι : Type*} (Q : ElementQuadrature ι) (q : Q.Idx) : ℝ :=
  Q.weight q.1 q.2

@[simp, grind =] theorem ElementQuadrature.wts_apply {ι : Type*} (Q : ElementQuadrature ι)
    (q : Q.Idx) : Q.wts q = Q.weight q.1 q.2 := by rfl

/-- Every flattened quadrature point `Q.pts q` lies in its element cell `Q.cell q.1`. -/
theorem ElementQuadrature.pts_mem {ι : Type*} (Q : ElementQuadrature ι) (q : Q.Idx) :
    Q.pts q ∈ Q.cell q.1 := Q.node_mem q.1 q.2

/-- Concrete midpoint 1-point-per-quadrant quadrature witness on `coarsePhysMesh` (`Fin 4`). -/
noncomputable def coarseMidpointQuadrature : ElementQuadrature (Fin 4) where
  cell := coarsePhysMesh
  numPts _ := 1
  node k _ := polarPoint (1 / 2) ((k : ℝ) * Real.pi / 2 + Real.pi / 4)
  node_mem k _ := (mem_coarsePhysMesh_iff k _).mpr
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (k : ℝ) * Real.pi / 2 + Real.pi / 4,
      ⟨by linarith [Real.pi_pos], by
        have : ((k : ℝ) + 1) * Real.pi / 2 = (k : ℝ) * Real.pi / 2 + Real.pi / 2 := by ring
        linarith [Real.pi_pos]⟩,
      polarPoint_def _ _⟩
  weight _ _ := Real.pi / 4

/-- Strictly positive weights for `coarseMidpointQuadrature`. -/
theorem coarseMidpointQuadrature_weight_pos (q : coarseMidpointQuadrature.Idx) :
    0 < coarseMidpointQuadrature.wts q := by
  change 0 < Real.pi / 4; positivity

/-- Every node of `coarseMidpointQuadrature` lies in the open quadrant `coarsePhysMesh q.1`. -/
theorem coarseMidpointQuadrature_pts_mem (q : coarseMidpointQuadrature.Idx) :
    coarseMidpointQuadrature.pts q ∈ coarsePhysMesh q.1 :=
  coarseMidpointQuadrature.pts_mem q

/-! ### 2. Quadrature Stiffness and Mass Bilinear Forms and Matrices -/

/-- Approximate stiffness bilinear form `ã(u, v) = ∑_q w_q ⟪∇ u(x_q), ∇ v(x_q)⟫`
(Section 4.3, eq. (4.5)). -/
noncomputable def quadStiffnessForm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ q : κ, wts q * ⟪∇ u (pts q), ∇ v (pts q)⟫_ℝ

@[simp, grind =] theorem quadStiffnessForm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadStiffnessForm pts wts u v = ∑ q : κ, wts q * ⟪∇ u (pts q), ∇ v (pts q)⟫_ℝ := by rfl

/-- Double-sum elementwise representation of `quadStiffnessForm` (Section 4.3, eq. (4.5)). -/
theorem ElementQuadrature.quadStiffnessForm_eq_sum {ι : Type*} [Fintype ι]
    (Q : ElementQuadrature ι) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadStiffnessForm Q.pts Q.wts u v =
      ∑ k : ι, ∑ l : Fin (Q.numPts k), Q.weight k l * ⟪∇ u (Q.node k l), ∇ v (Q.node k l)⟫_ℝ :=
  Fintype.sum_sigma _

/-- Symmetry `ã(u, v) = ã(v, u)` of `quadStiffnessForm`. -/
theorem quadStiffnessForm_comm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadStiffnessForm pts wts u v = quadStiffnessForm pts wts v u := by
  simp only [quadStiffnessForm_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [real_inner_comm]

/-- Nonnegativity `0 ≤ ã(v, v)` under nonnegative quadrature weights. -/
theorem quadStiffnessForm_self_nonneg {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ quadStiffnessForm pts wts v v :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) real_inner_self_nonneg

/-- Approximate mass bilinear form `m̃(u, v) = ∑_q w_q u(x_q) v(x_q)` (Section 4.3, line 1093). -/
noncomputable def quadMassForm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ q : κ, wts q * (u (pts q) * v (pts q))

@[simp, grind =] theorem quadMassForm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadMassForm pts wts u v = ∑ q : κ, wts q * (u (pts q) * v (pts q)) := by rfl

/-- Double-sum elementwise representation of `quadMassForm` (Section 4.3, line 1093). -/
theorem ElementQuadrature.quadMassForm_eq_sum {ι : Type*} [Fintype ι]
    (Q : ElementQuadrature ι) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadMassForm Q.pts Q.wts u v =
      ∑ k : ι, ∑ l : Fin (Q.numPts k), Q.weight k l * (u (Q.node k l) * v (Q.node k l)) :=
  Fintype.sum_sigma _

/-- Symmetry `m̃(u, v) = m̃(v, u)` of `quadMassForm`. -/
theorem quadMassForm_comm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadMassForm pts wts u v = quadMassForm pts wts v u := by
  simp only [quadMassForm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity `0 ≤ m̃(v, v)` under nonnegative quadrature weights. -/
theorem quadMassForm_self_nonneg {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ quadMassForm pts wts v v :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (mul_self_nonneg _)

/-- Quadrature stiffness matrix `Ã_{i, j} = ã(b_i, b_j)` (Section 4.3, line 1099). -/
noncomputable def quadStiffnessMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ quadStiffnessForm pts wts (b i) (b j)

@[simp, grind =] theorem quadStiffnessMatrix_apply {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ι) :
    quadStiffnessMatrix pts wts b i j = quadStiffnessForm pts wts (b i) (b j) := by rfl

/-- Quadrature mass matrix `M̃_{i, j} = m̃(b_i, b_j)` (Section 4.3, line 1100). -/
noncomputable def quadMassMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ quadMassForm pts wts (b i) (b j)

@[simp, grind =] theorem quadMassMatrix_apply {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ι) :
    quadMassMatrix pts wts b i j = quadMassForm pts wts (b i) (b j) := by rfl

/-- Classical `C^∞` smoothness of every `coarsePhysBasisFn i` at interior element quadrature
points, ensuring every entry of `quadStiffnessMatrix` evaluates genuine classical gradients. -/
theorem coarsePhysBasisFn_smooth_at_quadPts {κ : Type*}
    {pts : κ → EuclideanSpace ℝ (Fin 2)} (hpts : ∀ q, ∃ k : Fin 4, pts q ∈ coarsePhysMesh k)
    (i : Fin 2 × Fin 9) (q : κ) : ContDiffAt ℝ (⊤ : ℕ∞) (coarsePhysBasisFn i) (pts q) := by
  obtain ⟨k, hk⟩ := hpts q; exact contDiffAt_coarsePhysBasisFn i hk

/-- Classical `C^∞` smoothness of every `coarsePhysBasisFn i` at `coarseMidpointQuadrature`
nodes. -/
theorem coarsePhysBasisFn_smooth_at_coarseMidpoint (i : Fin 2 × Fin 9)
    (q : coarseMidpointQuadrature.Idx) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coarsePhysBasisFn i) (coarseMidpointQuadrature.pts q) :=
  coarsePhysBasisFn_smooth_at_quadPts (fun p ↦ ⟨p.1, coarseMidpointQuadrature_pts_mem p⟩) i q

/-- Symmetry `Ãᵀ = Ã` of `quadStiffnessMatrix`. -/
theorem isSymm_quadStiffnessMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadStiffnessMatrix pts wts b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quadStiffnessMatrix_apply]
  exact quadStiffnessForm_comm pts wts (b j) (b i)

/-- Symmetry `M̃ᵀ = M̃` of `quadMassMatrix`. -/
theorem isSymm_quadMassMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadMassMatrix pts wts b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quadMassMatrix_apply]
  exact quadMassForm_comm pts wts (b j) (b i)

/-- Positive semidefiniteness of `quadStiffnessMatrix` under nonnegative quadrature weights. -/
theorem posSemidef_quadStiffnessMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadStiffnessMatrix pts wts b).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact isSymm_quadStiffnessMatrix pts wts b, fun c ↦ ?_⟩
  have hid : (c.sum fun i ci ↦ c.sum fun j cj ↦
      star ci * quadStiffnessMatrix pts wts b i j * cj) =
      ∑ q : κ, wts q * ‖∑ i ∈ c.support, c i • ∇ (b i) (pts q)‖ ^ 2 := by
    simp only [Finsupp.sum, star_trivial, quadStiffnessMatrix_apply, quadStiffnessForm_apply,
      Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (β := ℝ) (s := c.support) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hid]; exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _)

/-- Positive semidefiniteness of `quadMassMatrix` under nonnegative quadrature weights. -/
theorem posSemidef_quadMassMatrix {κ ι : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadMassMatrix pts wts b).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact isSymm_quadMassMatrix pts wts b, fun c ↦ ?_⟩
  have hid : (c.sum fun i ci ↦ c.sum fun j cj ↦
      star ci * quadMassMatrix pts wts b i j * cj) =
      ∑ q : κ, wts q * (∑ i ∈ c.support, c i * b i (pts q)) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, quadMassMatrix_apply, quadMassForm_apply,
      Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (β := ℝ) (s := c.support) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hid]; exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _)

/-- Every generalized discrete eigenvalue of `Ã u = λ M̃ u` (Section 4.3, line 1095) is
nonnegative when `0 ≤ wts` and `0 < u ⬝ᵥ (M̃ *ᵥ u)`. -/
theorem nonneg_of_quadStiffnessMatrix_mulVec_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (b : ι → EuclideanSpace ℝ (Fin 2) → ℝ) {u : ι → ℝ} {lam : ℝ}
    (heig : quadStiffnessMatrix pts wts b *ᵥ u = lam • (quadMassMatrix pts wts b *ᵥ u))
    (hmass : 0 < dotProduct u (quadMassMatrix pts wts b *ᵥ u)) : 0 ≤ lam := by
  classical
  have hstiff : 0 ≤ dotProduct u (quadStiffnessMatrix pts wts b *ᵥ u) := by
    simpa [star_trivial] using
      (posSemidef_quadStiffnessMatrix pts hw b).dotProduct_mulVec_nonneg u
  rw [heig, dotProduct_smul, smul_eq_mul] at hstiff
  exact nonneg_of_mul_nonneg_left hstiff hmass

/-! ### 3. Section 5.1 Quadrature `L²_h(Ω)` and `H¹_h(Ω)` Error Seminorms -/

/-- Subspace of functions differentiable at all quadrature nodes `pts q`, containing both smooth
functions on `Ω` and all coarse physical NURBS basis functions when `pts` lie in Bézier cells. -/
def differentiableAtPts {κ : Type*} (pts : κ → EuclideanSpace ℝ (Fin 2)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {v | ∀ q, DifferentiableAt ℝ v (pts q)}
  add_mem' hu hv q := (hu q).add (hv q)
  zero_mem' _ := differentiableAt_const 0
  smul_mem' c _ hv q := (hv q).const_smul c

@[simp, grind =] theorem mem_differentiableAtPts_iff {κ : Type*}
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    v ∈ differentiableAtPts pts ↔ ∀ q, DifferentiableAt ℝ v (pts q) := by rfl

/-- Every `C¹` function on an open set `U` containing all `pts q` lies in `differentiableAtPts`. -/
theorem mem_differentiableAtPts_of_contDiffOn {κ : Type*} {pts : κ → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hpts : ∀ q, pts q ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 1 u U) :
    u ∈ differentiableAtPts pts :=
  fun q ↦ (hu.contDiffAt (hU.mem_nhds (hpts q))).differentiableAt one_ne_zero

/-- Every `coarsePhysBasisFn i` lies in `differentiableAtPts pts` when `pts` lie in Bézier cells. -/
theorem coarsePhysBasisFn_mem_differentiableAtPts {κ : Type*}
    {pts : κ → EuclideanSpace ℝ (Fin 2)} (hpts : ∀ q, ∃ k : Fin 4, pts q ∈ coarsePhysMesh k)
    (i : Fin 2 × Fin 9) : coarsePhysBasisFn i ∈ differentiableAtPts pts :=
  fun q ↦ (coarsePhysBasisFn_smooth_at_quadPts hpts i q).differentiableAt (by simp)

/-- Quadrature `L²_h(Ω)` error quantity `(∑_q w_q v(x_q)²)^{1/2}` (Section 5.1, eq. (5.1)). -/
noncomputable def quadL2Norm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (∑ q : κ, wts q * v (pts q) ^ 2)

/-- Evaluation formula for `quadL2Norm`. -/
theorem quadL2Norm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadL2Norm pts wts v = Real.sqrt (∑ q : κ, wts q * v (pts q) ^ 2) := by rfl

/-- Nonnegativity of `quadL2Norm`. -/
theorem quadL2Norm_nonneg {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ quadL2Norm pts wts v := Real.sqrt_nonneg _

/-- Squared `quadL2Norm` equals the diagonal quadrature mass form `m̃(v, v)` under `0 ≤ wts`. -/
theorem quadL2Norm_sq_eq_quadMassForm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadL2Norm pts wts v ^ 2 = quadMassForm pts wts v v := by
  rw [quadL2Norm_apply, Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _)),
    quadMassForm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadrature `H¹_h(Ω)` error quantity `(‖v‖_{L²_h}² + ∑_q w_q ‖∇ v(x_q)‖²)^{1/2}`
(Section 5.1, eq. (5.2)). -/
noncomputable def quadH1Norm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (quadL2Norm pts wts v ^ 2 + ∑ q : κ, wts q * ‖fderiv ℝ v (pts q)‖ ^ 2)

/-- Evaluation formula for `quadH1Norm`. -/
theorem quadH1Norm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadH1Norm pts wts v =
      Real.sqrt (quadL2Norm pts wts v ^ 2 + ∑ q : κ, wts q * ‖fderiv ℝ v (pts q)‖ ^ 2) := by rfl

/-- Nonnegativity of `quadH1Norm`. -/
theorem quadH1Norm_nonneg {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) (wts : κ → ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ quadH1Norm pts wts v := Real.sqrt_nonneg _

/-- Squared `quadH1Norm` equals `m̃(v, v) + ã(v, v)` under nonnegative quadrature weights. -/
theorem quadH1Norm_sq_eq {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    quadH1Norm pts wts v ^ 2 = quadMassForm pts wts v v + quadStiffnessForm pts wts v v := by
  have hsum_nonneg : 0 ≤ quadL2Norm pts wts v ^ 2 + ∑ q : κ, wts q * ‖fderiv ℝ v (pts q)‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _))
  rw [quadH1Norm_apply, Real.sq_sqrt hsum_nonneg, quadL2Norm_sq_eq_quadMassForm pts hw v,
    quadStiffnessForm_apply]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, TauCeti.norm_gradient_eq_norm_fderiv]

/-- Under nonnegative quadrature weights, `quadL2Norm pts wts` is a `Seminorm` (Section 5.1). -/
noncomputable def quadL2Seminorm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  let Φ : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ :=
    { toFun := fun v ↦ WithLp.toLp 2 fun q ↦ Real.sqrt (wts q) * v (pts q)
      map_add' := fun u v ↦ by ext q; simp [mul_add]
      map_smul' := fun c v ↦ by ext q; simp [mul_left_comm] }
  have hnorm (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ‖Φ v‖ = quadL2Norm pts wts v := by
    rw [EuclideanSpace.norm_eq, quadL2Norm_apply]; congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Φ, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw q)]
  Seminorm.of (quadL2Norm pts wts)
    (fun u v ↦ by simpa only [← hnorm, ← map_add] using norm_add_le (Φ u) (Φ v))
    (fun c v ↦ by simpa only [← hnorm, ← map_smul] using norm_smul c (Φ v))

@[simp, grind =] theorem quadL2Seminorm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) : quadL2Seminorm pts hw v = quadL2Norm pts wts v := by rfl

/-- Under nonnegative quadrature weights, `quadH1Norm pts wts` defines a `Seminorm` on
`differentiableAtPts pts` (Section 5.1, line 1412). -/
noncomputable def quadH1Seminorm {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q) :
    Seminorm ℝ (differentiableAtPts pts) :=
  let Φ : differentiableAtPts pts →ₗ[ℝ] EuclideanSpace ℝ (κ ⊕ (κ × Fin 2)) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl q => Real.sqrt (wts q) * v.1 (pts q)
        | Sum.inr (q, d) => Real.sqrt (wts q) * ∇ v.1 (pts q) d
      map_add' := fun u v ↦ by
        ext (q | ⟨q, d⟩)
        · simp [mul_add]
        · simp [TauCeti.gradient_add (u.2 q) (v.2 q), mul_add]
      map_smul' := fun c v ↦ by
        ext (q | ⟨q, d⟩)
        · simp [mul_left_comm]
        · simp [TauCeti.gradient_const_smul, mul_left_comm] }
  have hnorm (v : differentiableAtPts pts) : ‖Φ v‖ = quadH1Norm pts wts v.1 := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fintype.sum_prod_type, quadH1Norm_apply,
      quadL2Norm_apply, Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) (sq_nonneg _))]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [Φ, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw q)]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hgrad : ∑ d : Fin 2, ‖Φ v (Sum.inr (q, d))‖ ^ 2 = wts q * ‖∇ v.1 (pts q)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [Φ, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw q)]
      rw [hgrad, TauCeti.norm_gradient_eq_norm_fderiv]
  Seminorm.of (fun v ↦ quadH1Norm pts wts v.1)
    (fun u v ↦ by simpa only [← hnorm, ← map_add] using norm_add_le (Φ u) (Φ v))
    (fun c v ↦ by simpa only [← hnorm, ← map_smul] using norm_smul c (Φ v))

@[simp, grind =] theorem quadH1Seminorm_apply {κ : Type*} [Fintype κ]
    (pts : κ → EuclideanSpace ℝ (Fin 2)) {wts : κ → ℝ} (hw : ∀ q, 0 ≤ wts q)
    (v : differentiableAtPts pts) : quadH1Seminorm pts hw v = quadH1Norm pts wts v.1 := by rfl

/-! ### 4. Concrete Non-Degeneracy Witnesses on `coarseMidpointQuadrature` -/

private lemma coarseMidpointQuadrature_q0_eq :
    coarseMidpointQuadrature.pts ⟨0, ⟨0, by decide⟩⟩ = polarPoint (1 / 2) (Real.pi / 4) := by
  simp [coarseMidpointQuadrature]

private lemma coarsePhysBasisFn_zero_zero_at_q0_pos :
    0 < coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts ⟨0, ⟨0, by decide⟩⟩) := by
  let q₀ : coarseMidpointQuadrature.Idx := ⟨0, ⟨0, by decide⟩⟩
  have hmem : coarseMidpointQuadrature.pts q₀ ∈ diskWithCrack :=
    coarsePhysMesh_subset_diskWithCrack 0 (coarseMidpointQuadrature_pts_mem q₀)
  have hpar : diskParam (1 / 2, 1 / 8) = coarseMidpointQuadrature.pts q₀ := by
    rw [coarseMidpointQuadrature_q0_eq, diskParam_eq_radial_mul_g (by norm_num)]
    have hg := g_at_eighths 1
    rw [show ((1 : Fin 9) : ℝ) / 8 = 1 / 8 by norm_num,
      show 2 * Real.pi * ((1 : ℝ) / 8) = Real.pi / 4 by ring] at hg
    ext k; fin_cases k
    · simp only [PiLp.smul_apply, smul_eq_mul, polarPoint_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      rw [hg.1]
    · simp only [PiLp.smul_apply, smul_eq_mul, polarPoint_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one]
      rw [hg.2]; rfl
  have hinv : diskParamInv (coarseMidpointQuadrature.pts q₀) = (1 / 2, 1 / 8) := by
    rw [← hpar]
    exact diskParamInv_diskParam
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [coarsePhysBasisFn_of_mem _ hmem, hinv, diskNURBSBasis_apply, NURBS.basis_apply,
    ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn (by norm_num),
    diskWeights_apply, diskBSplineBasis_apply,
    radialBSpline_zero_eq (by norm_num), angularBSpline_zero_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 / 8 : ℝ) ∈ Set.Icc 0 (1 / 4)) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : ((0 : Fin 9) : ℕ) % 2 = 0) h)]
  have hW : 0 < unitWeightFn (1 / 8) := unitWeightFn_pos (by norm_num)
  have hr : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have ha : (0 : ℝ) < (1 - 4 * (1 / 8)) ^ 2 := by norm_num
  exact div_pos (mul_pos one_pos (mul_pos hr ha)) hW

/-- Strictly positive diagonal quadrature mass entry
`0 < m̃(N_{(0, 0)}, N_{(0, 0)})` for `coarseMidpointQuadrature`. -/
theorem coarseMidpointQuadrature_mass_pos :
    0 < quadMassForm coarseMidpointQuadrature.pts coarseMidpointQuadrature.wts
      (coarsePhysBasisFn (0, 0)) (coarsePhysBasisFn (0, 0)) := by
  let q₀ : coarseMidpointQuadrature.Idx := ⟨0, ⟨0, by decide⟩⟩
  have hterm : 0 < coarseMidpointQuadrature.wts q₀ *
      (coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts q₀) *
        coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts q₀)) :=
    mul_pos (coarseMidpointQuadrature_weight_pos q₀)
      (mul_pos coarsePhysBasisFn_zero_zero_at_q0_pos coarsePhysBasisFn_zero_zero_at_q0_pos)
  rw [quadMassForm_apply]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun q ↦ coarseMidpointQuadrature.wts q *
      (coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts q) *
        coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts q)))
    (fun q _ ↦ mul_nonneg (coarseMidpointQuadrature_weight_pos q).le (mul_self_nonneg _))
    (Finset.mem_univ q₀))

/-- Strictly positive `L²_h` and `H¹_h` quadrature seminorms on `coarsePhysBasisFn (0, 0)`
witnessing non-degeneracy of `quadL2Seminorm` and `quadH1Seminorm`. -/
theorem coarseMidpointQuadrature_seminorm_pos :
    0 < quadL2Seminorm coarseMidpointQuadrature.pts
      (fun q ↦ (coarseMidpointQuadrature_weight_pos q).le) (coarsePhysBasisFn (0, 0)) ∧
    0 < quadH1Seminorm coarseMidpointQuadrature.pts
      (fun q ↦ (coarseMidpointQuadrature_weight_pos q).le)
      ⟨coarsePhysBasisFn (0, 0), coarsePhysBasisFn_mem_differentiableAtPts
        (fun p ↦ ⟨p.1, coarseMidpointQuadrature_pts_mem p⟩) (0, 0)⟩ := by
  let hw : ∀ q, 0 ≤ coarseMidpointQuadrature.wts q :=
    fun q ↦ (coarseMidpointQuadrature_weight_pos q).le
  have hl2_sq : 0 < quadL2Norm coarseMidpointQuadrature.pts coarseMidpointQuadrature.wts
      (coarsePhysBasisFn (0, 0)) ^ 2 := by
    rw [quadL2Norm_sq_eq_quadMassForm _ hw]; exact coarseMidpointQuadrature_mass_pos
  have hl2 : 0 < quadL2Seminorm coarseMidpointQuadrature.pts hw (coarsePhysBasisFn (0, 0)) := by
    rw [quadL2Seminorm_apply]
    exact lt_of_le_of_ne (quadL2Norm_nonneg _ _ _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hl2_sq; exact lt_irrefl 0 hl2_sq
  have hh1_sq : 0 < quadH1Norm coarseMidpointQuadrature.pts coarseMidpointQuadrature.wts
      (coarsePhysBasisFn (0, 0)) ^ 2 := by
    rw [quadH1Norm_sq_eq _ hw]
    exact add_pos_of_pos_of_nonneg coarseMidpointQuadrature_mass_pos
      (quadStiffnessForm_self_nonneg _ hw _)
  have hh1 : 0 < quadH1Seminorm coarseMidpointQuadrature.pts hw
      ⟨coarsePhysBasisFn (0, 0), coarsePhysBasisFn_mem_differentiableAtPts
        (fun p ↦ ⟨p.1, coarseMidpointQuadrature_pts_mem p⟩) (0, 0)⟩ := by
    rw [quadH1Seminorm_apply]
    exact lt_of_le_of_ne (quadH1Norm_nonneg _ _ _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hh1_sq; exact lt_irrefl 0 hh1_sq
  exact ⟨hl2, hh1⟩

/-- Strictly positive finite diagonal quadrature stiffness entry `0 < ã(N_{(0, 0)}, N_{(0, 0)})`
under `coarseMidpointQuadrature` (Section 4.3, eq. (4.5)), even though the exact Dirichlet energy
`lintegral_enorm_fderiv_sq_coarsePhysBasisFn_zero_eq_top 0 = ⊤`. -/
theorem coarseMidpointQuadrature_stiffness_pos :
    0 < quadStiffnessForm coarseMidpointQuadrature.pts coarseMidpointQuadrature.wts
      (coarsePhysBasisFn (0, 0)) (coarsePhysBasisFn (0, 0)) := by
  let q₀ : coarseMidpointQuadrature.Idx := ⟨0, ⟨0, by decide⟩⟩
  have hmem0 : coarseMidpointQuadrature.pts q₀ ∈ coarsePhysMesh 0 :=
    coarseMidpointQuadrature_pts_mem q₀
  have hdiff0 : DifferentiableAt ℝ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀) :=
    (coarsePhysBasisFn_smooth_at_coarseMidpoint (0, 0) q₀).differentiableAt (by simp)
  have hq0_ne : coarseMidpointQuadrature.pts q₀ ≠ 0 :=
    ne_zero_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp (diskWithCrack_eq_sectorDomain_two_pi ▸
      coarsePhysMesh_subset_diskWithCrack 0 hmem0)).1
  let γ (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (1 + t) • coarseMidpointQuadrature.pts q₀
  have hγ_deriv : HasDerivAt γ (coarseMidpointQuadrature.pts q₀) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (coarseMidpointQuadrature.pts q₀)
    simpa [γ] using h
  have hγ0 : γ 0 = coarseMidpointQuadrature.pts q₀ := by simp [γ]
  let c₀ : ℝ := coarsePhysBasisFn (0, 0) (coarseMidpointQuadrature.pts q₀)
  have hc₀_pos : 0 < c₀ := coarsePhysBasisFn_zero_zero_at_q0_pos
  have hopen : IsOpen (coarsePhysMesh 0) := isOpen_coarsePhysMesh 0
  have hev : (fun t : ℝ ↦ coarsePhysBasisFn (0, 0) (γ t)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ 2 * c₀ * (1 - (1 + t) * (1 / 2)) := by
    have hcont_γ : ContinuousAt γ 0 := hγ_deriv.continuousAt
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ coarsePhysMesh 0 :=
      hcont_γ.eventually (hγ0 ▸ hopen.mem_nhds hmem0)
    have ht_half : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / 2 :=
      Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ by simpa using hy⟩
    filter_upwards [hnhds, ht_half] with t ht_mesh ht_abs
    have h1t_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    have hnorm0 : ‖coarseMidpointQuadrature.pts q₀‖ = 1 / 2 := by
      rw [coarseMidpointQuadrature_q0_eq, norm_polarPoint_of_nonneg (by norm_num)]
    have hnorm_γ : ‖γ t‖ = (1 + t) * (1 / 2) := by
      rw [show γ t = (1 + t) • coarseMidpointQuadrature.pts q₀ from rfl, norm_smul,
        Real.norm_of_nonneg h1t_pos.le, hnorm0]
    have hγ_mem_c : γ t ∈ diskWithCrack := coarsePhysMesh_subset_diskWithCrack 0 ht_mesh
    have h0_mem_c : coarseMidpointQuadrature.pts q₀ ∈ diskWithCrack :=
      coarsePhysMesh_subset_diskWithCrack 0 hmem0
    have hinv_snd : (diskParamInv (γ t)).2 =
      (diskParamInv (coarseMidpointQuadrature.pts q₀)).2 := by
      rw [diskParamInv_apply, diskParamInv_apply]
      dsimp only
      have hdiv0 (d : Fin 2) : (γ t) d / ‖γ t‖ =
          (coarseMidpointQuadrature.pts q₀) d / ‖coarseMidpointQuadrature.pts q₀‖ := by
        rw [show (γ t) d = (1 + t) * (coarseMidpointQuadrature.pts q₀) d by simp [γ], hnorm_γ,
          hnorm0, mul_div_mul_left _ _ h1t_pos.ne']
      rw [hdiv0 0, hdiv0 1]
    have hinv_fst : (diskParamInv (γ t)).1 = (1 + t) * (1 / 2) := by
      rw [diskParamInv_apply]; exact hnorm_γ
    have hinv0_fst : (diskParamInv (coarseMidpointQuadrature.pts q₀)).1 = 1 / 2 := by
      rw [diskParamInv_apply]; exact hnorm0
    have hζ_γ := (mem_paramUnitSquare_iff _).mp (diskParamInv_mem_paramUnitSquare hγ_mem_c)
    have hζ_0 := (mem_paramUnitSquare_iff _).mp (diskParamInv_mem_paramUnitSquare h0_mem_c)
    have hIcc1_γ : (diskParamInv (γ t)).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hζ_γ.1.1.le, hζ_γ.1.2.le⟩
    have hIcc1_0 : (diskParamInv (coarseMidpointQuadrature.pts q₀)).1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hζ_0.1.1.le, hζ_0.1.2.le⟩
    rw [coarsePhysBasisFn_of_mem _ hγ_mem_c, diskNURBSBasis_apply, NURBS.basis_apply,
      ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn hIcc1_γ, diskBSplineBasis_apply,
      radialBSpline_zero_eq hIcc1_γ, hinv_fst, hinv_snd]
    dsimp only [c₀]
    rw [coarsePhysBasisFn_of_mem _ h0_mem_c, diskNURBSBasis_apply, NURBS.basis_apply,
      ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn hIcc1_0, diskBSplineBasis_apply,
      radialBSpline_zero_eq hIcc1_0, hinv0_fst]
    norm_num; ring
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ coarsePhysBasisFn (0, 0) (γ t)) (-c₀) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * c₀ * (1 - (1 + t) * (1 / 2))) (-c₀) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) 1).sub
        (((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (1 / 2))).const_mul (2 * c₀)
      convert h using 1; ring
    exact hlin.congr_of_eventuallyEq hev
  have hfd_γ : HasFDerivAt (coarsePhysBasisFn (0, 0))
      (fderiv ℝ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀)) (γ 0) := by
    rw [hγ0]; exact hdiff0.hasFDerivAt
  have hfderiv : fderiv ℝ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀)
      (coarseMidpointQuadrature.pts q₀) = -c₀ :=
    (hfd_γ.comp_hasDerivAt 0 hγ_deriv).unique hcomp_deriv
  have hgrad_ne : ∇ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀) ≠ 0 := by
    intro h0
    have hfd0 : fderiv ℝ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀) = 0 :=
      TauCeti.gradient_eq_zero_iff.mp h0
    rw [hfd0, zero_apply] at hfderiv
    linarith [hc₀_pos]
  have hterm : 0 < coarseMidpointQuadrature.wts q₀ *
      ⟪∇ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀),
        ∇ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q₀)⟫_ℝ :=
    mul_pos (coarseMidpointQuadrature_weight_pos q₀) (real_inner_self_pos.mpr hgrad_ne)
  rw [quadStiffnessForm_apply]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun q ↦ coarseMidpointQuadrature.wts q *
      ⟪∇ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q),
        ∇ (coarsePhysBasisFn (0, 0)) (coarseMidpointQuadrature.pts q)⟫_ℝ)
    (fun q _ ↦ mul_nonneg (coarseMidpointQuadrature_weight_pos q).le real_inner_self_nonneg)
    (Finset.mem_univ q₀))

end Papers.arxiv_2402_16589
end
