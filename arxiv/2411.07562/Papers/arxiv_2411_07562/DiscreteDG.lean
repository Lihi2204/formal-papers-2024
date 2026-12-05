module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Thermodynamic consistency and structure-preservation in summation by parts methods for the
   moist compressible Euler equations", arXiv:2411.07562 (v1), https://arxiv.org/abs/2411.07562v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.Basic.Real.Sign

/-!
# Curvilinear GLL DG-SEM Discretization for the Moist Compressible Euler Equations

Formalization of Section 4 of Ricardo, Lee, and Duru (`arXiv:2411.07562v1`), constructing the
curvilinear quadrilateral Gauss–Lobatto–Legendre (GLL) discontinuous Galerkin spectral element
method (DG-SEM) discretization of the 2D skew-symmetric moist compressible Euler equations under
standard Lean axioms:

1. **Curvilinear quadrilateral elements and discrete differential operators** (Section 4.1–4.2,
   Eqs. 38–43): `ScalarField2D`, `VectorField2D`, `CurvilinearElement2D`, `discreteDiv`,
   `discreteGrad`, `discreteCurl`, and `discreteGrad_const_eq_zero`.
2. **Element volume/boundary quadrature inner products and element-wise SBP** (Section 4.3,
   Eqs. 44–50): `elemInner`, `elemVecInner`, `elemBoundaryInner`, and Lemma 4.1
   (`elem_sbp_property`).
3. **Conforming multi-element mesh and boundary decomposition** (Section 4.3–4.4):
   `EdgeSide`, `ElementFacet`, `ConformingMesh2D`, `sum_facets_eq_wall_add_interior`, and
   `sum_elemBoundaryInner_eq_wall_add_interior`.
4. **Boundary mean/jump operators and numerical fluxes** (Section 4.3–4.4, Eqs. 50–51, 57–63):
   `faceAvg`, `faceJump`, `faceJump_mul`, `faceJump_sq`, `faceJump_smul`, interior numerical fluxes
   (`numFluxG`, `numFluxF`, `numFluxV`, `numFluxT`, `numFluxMuw`, `numFluxQw`, `numFluxEta`) with
   interface symmetry, and wall boundary fluxes (`wallFluxF`, `wallFluxG`, `wallFluxV`, `wallFluxT`,
   `wallFluxMuw`).
5. **Semi-discrete DG-SEM formulation** (Section 4.4, Eqs. 52–56):
   `SemiDiscreteMoistDGState`, `IsSemiDiscreteDGSolution`, and test-function specialization
   lemmas (`eval_dgVelocity`, `eval_dgDensity`, `eval_dgEntropy`, `eval_dgWater`,
   `eval_dgVorticity`).

## Main declarations

- `Papers.arxiv_2411_07562.ScalarField2D`, `Papers.arxiv_2411_07562.VectorField2D`,
  `Papers.arxiv_2411_07562.CurvilinearElement2D`,
  `Papers.arxiv_2411_07562.discreteDiv`, `Papers.arxiv_2411_07562.discreteGrad`,
  `Papers.arxiv_2411_07562.discreteCurl`,
  `Papers.arxiv_2411_07562.discreteGrad_const_eq_zero`.
- `Papers.arxiv_2411_07562.elemInner`, `Papers.arxiv_2411_07562.elemVecInner`,
  `Papers.arxiv_2411_07562.elemBoundaryInner`,
  `Papers.arxiv_2411_07562.elem_sbp_property`.
- `Papers.arxiv_2411_07562.EdgeSide`, `Papers.arxiv_2411_07562.ElementFacet`,
  `Papers.arxiv_2411_07562.ConformingMesh2D`,
  `Papers.arxiv_2411_07562.sum_facets_eq_wall_add_interior`,
  `Papers.arxiv_2411_07562.sum_elemBoundaryInner_eq_wall_add_interior`.
- `Papers.arxiv_2411_07562.faceAvg`, `Papers.arxiv_2411_07562.faceJump`,
  `Papers.arxiv_2411_07562.faceJump_mul`, `Papers.arxiv_2411_07562.faceJump_sq`,
  `Papers.arxiv_2411_07562.numFluxG`, `Papers.arxiv_2411_07562.numFluxF`,
  `Papers.arxiv_2411_07562.numFluxV`, `Papers.arxiv_2411_07562.numFluxT`,
  `Papers.arxiv_2411_07562.numFluxMuw`, `Papers.arxiv_2411_07562.numFluxQw`,
  `Papers.arxiv_2411_07562.numFluxEta`,
  `Papers.arxiv_2411_07562.wallFluxF`, `Papers.arxiv_2411_07562.wallFluxG`,
  `Papers.arxiv_2411_07562.wallFluxV`, `Papers.arxiv_2411_07562.wallFluxT`,
  `Papers.arxiv_2411_07562.wallFluxMuw`.
- `Papers.arxiv_2411_07562.SemiDiscreteMoistDGState`,
  `Papers.arxiv_2411_07562.IsSemiDiscreteDGSolution`,
  `Papers.arxiv_2411_07562.eval_dgVelocity`, `Papers.arxiv_2411_07562.eval_dgDensity`,
  `Papers.arxiv_2411_07562.eval_dgEntropy`, `Papers.arxiv_2411_07562.eval_dgWater`,
  `Papers.arxiv_2411_07562.eval_dgVorticity`.

## Source correspondence

- `main.tex` Section 4 (lines 415–574):
  - Section 4.1 (Eqs. 35–37): `ScalarField2D`, `VectorField2D`.
  - Section 4.2 (Eqs. 38–43): `CurvilinearElement2D`, `discreteDiv`, `discreteGrad`,
    `discreteCurl`, `discreteGrad_const_eq_zero`.
  - Section 4.3 (Eqs. 44–51) and Lemma 4.1: `elemInner`, `elemVecInner`, `elemBoundaryInner`,
    `elem_sbp_property`, `faceAvg`, `faceJump`, `faceJump_mul`, `faceJump_sq`.
  - Section 4.4 (Eqs. 52–63): `EdgeSide`, `ElementFacet`, `ConformingMesh2D`,
    `sum_facets_eq_wall_add_interior`, `sum_elemBoundaryInner_eq_wall_add_interior`, `numFluxG`,
    `numFluxF`, `numFluxV`, `numFluxT`, `numFluxMuw`, `numFluxQw`, `numFluxEta`, `wallFluxF`,
    `wallFluxG`, `wallFluxV`, `wallFluxT`, `wallFluxMuw`, `SemiDiscreteMoistDGState`,
    `IsSemiDiscreteDGSolution`, `eval_dgVelocity`, `eval_dgDensity`, `eval_dgEntropy`,
    `eval_dgWater`, `eval_dgVorticity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_07562

open scoped Matrix
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Curvilinear Quadrilateral Element Geometry & Operators (Section 4.1–4.2) -/

section ElementOperators

/-- Discrete scalar field on a single `(P + 1) × (P + 1)` tensor-product GLL element
(Section 4.1, Eq. 35). -/
abbrev ScalarField2D (P : ℕ) := Fin (P + 1) × Fin (P + 1) → ℝ

/-- Discrete 2D vector field on a single `(P + 1) × (P + 1)` tensor-product GLL element
(Section 4.1, Eq. 37). -/
abbrev VectorField2D (P : ℕ) := Fin (P + 1) × Fin (P + 1) → Fin 2 → ℝ

/-- Counterclockwise $90^\circ$ planar rotation $\mathbf{k} \times \mathbf{u} = (-u_2, u_1)$
in $\mathbb{R}^2$. -/
def perp2D (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-u 1, u 0]

theorem perp2D_def (u : Fin 2 → ℝ) : perp2D u = ![-u 1, u 0] := rfl

@[simp, grind =]
theorem perp2D_zero (u : Fin 2 → ℝ) : perp2D u 0 = -u 1 := rfl

@[simp, grind =]
theorem perp2D_one (u : Fin 2 → ℝ) : perp2D u 1 = u 0 := rfl

/-- Pointwise orthogonality $\mathbf{u} \cdot (\mathbf{k} \times \mathbf{u}) = 0$. -/
theorem dotProduct_perp2D_self (u : Fin 2 → ℝ) : u ⬝ᵥ perp2D u = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, perp2D_zero, perp2D_one]
  ring

/-- Pointwise orthogonality $(\rho \mathbf{v}) \cdot (\omega \mathbf{k} \times \mathbf{v}) = 0$
for collocated velocity and vorticity fields. -/
theorem smul_dotProduct_perp2D_self (ρ ω : ℝ) (v : Fin 2 → ℝ) :
    (ρ • v) ⬝ᵥ (ω • perp2D v) = 0 := by
  rw [smul_dotProduct, dotProduct_smul, dotProduct_perp2D_self]
  simp

/-- Curvilinear quadrilateral spectral element of polynomial order `P` equipped with covariant
basis vectors $\mathbf{g}_1, \mathbf{g}_2$, contravariant basis vectors
$\mathbf{g}^1, \mathbf{g}^2$, positive Jacobian determinant $J > 0$, outward unit normals
$\mathbf{n}$, and edge metric scale factors $|g_1|, |g_2|$ satisfying the curvilinear face
metric identities (Section 4.2–4.3, Eqs. 38–40, 49). -/
structure CurvilinearElement2D (P : ℕ) where
  /-- First covariant basis vector $\mathbf{g}_1 = \partial \mathbf{x}/\partial \xi$ at GLL
  nodes. -/
  g1 : VectorField2D P
  /-- Second covariant basis vector $\mathbf{g}_2 = \partial \mathbf{x}/\partial \eta$ at GLL
  nodes. -/
  g2 : VectorField2D P
  /-- First contravariant basis vector $\mathbf{g}^1 = \nabla \xi$ at GLL nodes. -/
  gContra1 : VectorField2D P
  /-- Second contravariant basis vector $\mathbf{g}^2 = \nabla \eta$ at GLL nodes. -/
  gContra2 : VectorField2D P
  /-- Determinant $J$ of the reference-to-physical mapping Jacobian at GLL nodes. -/
  jac : ScalarField2D P
  /-- Positivity of the Jacobian determinant at every GLL node. -/
  hjac : ∀ ij, 0 < jac ij
  /-- Outward unit normal along the left face $\xi = -1$ (`i = 0`). -/
  normalLeft : Fin (P + 1) → Fin 2 → ℝ
  /-- Outward unit normal along the right face $\xi = +1$ (`i = Fin.last P`). -/
  normalRight : Fin (P + 1) → Fin 2 → ℝ
  /-- Outward unit normal along the bottom face $\eta = -1$ (`j = 0`). -/
  normalBottom : Fin (P + 1) → Fin 2 → ℝ
  /-- Outward unit normal along the top face $\eta = +1$ (`j = Fin.last P`). -/
  normalTop : Fin (P + 1) → Fin 2 → ℝ
  /-- Edge metric scale factor along the left face $\xi = -1$. -/
  edgeScaleLeft : Fin (P + 1) → ℝ
  /-- Edge metric scale factor along the right face $\xi = +1$. -/
  edgeScaleRight : Fin (P + 1) → ℝ
  /-- Edge metric scale factor along the bottom face $\eta = -1$. -/
  edgeScaleBottom : Fin (P + 1) → ℝ
  /-- Edge metric scale factor along the top face $\eta = +1$. -/
  edgeScaleTop : Fin (P + 1) → ℝ
  /-- Positivity of the left edge metric scale factor $|g_1|_{1j} > 0$. -/
  hedgeScaleLeft : ∀ j, 0 < edgeScaleLeft j
  /-- Positivity of the right edge metric scale factor $|g_1|_{(p+1)j} > 0$. -/
  hedgeScaleRight : ∀ j, 0 < edgeScaleRight j
  /-- Positivity of the bottom edge metric scale factor $|g_2|_{i1} > 0$. -/
  hedgeScaleBottom : ∀ i, 0 < edgeScaleBottom i
  /-- Positivity of the top edge metric scale factor $|g_2|_{i(p+1)} > 0$. -/
  hedgeScaleTop : ∀ i, 0 < edgeScaleTop i
  /-- Curvilinear Piola face metric identity on the left face $\xi = -1$. -/
  metric_left : ∀ j, edgeScaleLeft j • normalLeft j = -(jac (0, j) • gContra1 (0, j))
  /-- Curvilinear Piola face metric identity on the right face $\xi = +1$. -/
  metric_right :
    ∀ j, edgeScaleRight j • normalRight j = jac (Fin.last P, j) • gContra1 (Fin.last P, j)
  /-- Curvilinear Piola face metric identity on the bottom face $\eta = -1$. -/
  metric_bottom : ∀ i, edgeScaleBottom i • normalBottom i = -(jac (i, 0) • gContra2 (i, 0))
  /-- Curvilinear Piola face metric identity on the top face $\eta = +1$. -/
  metric_top :
    ∀ i, edgeScaleTop i • normalTop i = jac (i, Fin.last P) • gContra2 (i, Fin.last P)

/-- Discrete divergence $\nabla_d \cdot \mathbf{w}$ on a curvilinear GLL element (Eq. 41):
$$(\nabla_d \cdot \mathbf{w})_{i j} = \frac{1}{J_{i j}} \left(
  \sum_r D_{i r} J_{r j} \mathbf{w}_{r j} \cdot \mathbf{g}^1_{r j} +
  \sum_r D_{j r} J_{i r} \mathbf{w}_{i r} \cdot \mathbf{g}^2_{i r} \right).$$ -/
noncomputable def discreteDiv {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P) :
    ScalarField2D P :=
  fun ij ↦
    (el.jac ij)⁻¹ *
      ((∑ r : Fin (P + 1),
          gllDiffMatrix P ij.1 r *
            (el.jac (r, ij.2) * (w (r, ij.2) ⬝ᵥ el.gContra1 (r, ij.2)))) +
       (∑ r : Fin (P + 1),
          gllDiffMatrix P ij.2 r *
            (el.jac (ij.1, r) * (w (ij.1, r) ⬝ᵥ el.gContra2 (ij.1, r)))))

theorem discreteDiv_def {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P) :
    discreteDiv el w = fun ij ↦
      (el.jac ij)⁻¹ *
        ((∑ r : Fin (P + 1),
            gllDiffMatrix P ij.1 r *
              (el.jac (r, ij.2) * (w (r, ij.2) ⬝ᵥ el.gContra1 (r, ij.2)))) +
         (∑ r : Fin (P + 1),
            gllDiffMatrix P ij.2 r *
              (el.jac (ij.1, r) * (w (ij.1, r) ⬝ᵥ el.gContra2 (ij.1, r))))) :=
  rfl

@[simp, grind =]
theorem discreteDiv_apply {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P)
    (ij : Fin (P + 1) × Fin (P + 1)) :
    discreteDiv el w ij =
      (el.jac ij)⁻¹ *
        ((∑ r : Fin (P + 1),
            gllDiffMatrix P ij.1 r *
              (el.jac (r, ij.2) * (w (r, ij.2) ⬝ᵥ el.gContra1 (r, ij.2)))) +
         (∑ r : Fin (P + 1),
            gllDiffMatrix P ij.2 r *
              (el.jac (ij.1, r) * (w (ij.1, r) ⬝ᵥ el.gContra2 (ij.1, r))))) :=
  rfl

/-- Discrete gradient $\nabla_d \phi$ on a curvilinear GLL element (Eq. 42):
$$(\nabla_d \phi)_{i j} = \left(\sum_r D_{i r} \phi_{r j}\right) \mathbf{g}^1_{i j} +
  \left(\sum_r D_{j r} \phi_{i r}\right) \mathbf{g}^2_{i j}.$$ -/
noncomputable def discreteGrad {P : ℕ} (el : CurvilinearElement2D P) (ϕ : ScalarField2D P) :
    VectorField2D P :=
  fun ij ↦
    (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * ϕ (r, ij.2)) • el.gContra1 ij +
      (∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * ϕ (ij.1, r)) • el.gContra2 ij

theorem discreteGrad_def {P : ℕ} (el : CurvilinearElement2D P) (ϕ : ScalarField2D P) :
    discreteGrad el ϕ = fun ij ↦
      (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * ϕ (r, ij.2)) • el.gContra1 ij +
        (∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * ϕ (ij.1, r)) • el.gContra2 ij :=
  rfl

@[simp, grind =]
theorem discreteGrad_apply {P : ℕ} (el : CurvilinearElement2D P) (ϕ : ScalarField2D P)
    (ij : Fin (P + 1) × Fin (P + 1)) :
    discreteGrad el ϕ ij =
      (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * ϕ (r, ij.2)) • el.gContra1 ij +
        (∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * ϕ (ij.1, r)) • el.gContra2 ij :=
  rfl

/-- Discrete scalar curl $(\nabla_d \times \mathbf{w}) \cdot \mathbf{k}$ on a curvilinear GLL
element (Eq. 43):
$$(\nabla_d \times \mathbf{w})_{i j} = \frac{1}{J_{i j}} \left(
  \sum_r D_{j r} (\mathbf{w}_{i r} \cdot \mathbf{g}_{2, i r}) -
  \sum_r D_{i r} (\mathbf{w}_{r j} \cdot \mathbf{g}_{1, r j}) \right).$$ -/
noncomputable def discreteCurl {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P) :
    ScalarField2D P :=
  fun ij ↦
    (el.jac ij)⁻¹ *
      ((∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * (w (ij.1, r) ⬝ᵥ el.g2 (ij.1, r))) -
       (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * (w (r, ij.2) ⬝ᵥ el.g1 (r, ij.2))))

theorem discreteCurl_def {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P) :
    discreteCurl el w = fun ij ↦
      (el.jac ij)⁻¹ *
        ((∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * (w (ij.1, r) ⬝ᵥ el.g2 (ij.1, r))) -
         (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * (w (r, ij.2) ⬝ᵥ el.g1 (r, ij.2)))) :=
  rfl

@[simp, grind =]
theorem discreteCurl_apply {P : ℕ} (el : CurvilinearElement2D P) (w : VectorField2D P)
    (ij : Fin (P + 1) × Fin (P + 1)) :
    discreteCurl el w ij =
      (el.jac ij)⁻¹ *
        ((∑ r : Fin (P + 1), gllDiffMatrix P ij.2 r * (w (ij.1, r) ⬝ᵥ el.g2 (ij.1, r))) -
         (∑ r : Fin (P + 1), gllDiffMatrix P ij.1 r * (w (r, ij.2) ⬝ᵥ el.g1 (r, ij.2)))) :=
  rfl

/-- Constant scalar fields lie in the kernel of `discreteGrad` because each row of
`gllDiffMatrix P` sums to zero. -/
theorem discreteGrad_const_eq_zero {P : ℕ} (el : CurvilinearElement2D P) (c : ℝ) :
    discreteGrad el (fun _ ↦ c) = 0 := by
  ext ij k
  simp only [discreteGrad_apply, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_mul, sum_gllDiffMatrix_row, zero_mul, add_zero]

end ElementOperators

/-! ### 2. Element Quadrature Inner Products & Lemma 4.1 (Section 4.3, Eqs. 44–50) -/

section ElementInnerProducts

/-- Discrete scalar inner product $\langle f, g \rangle_{\Omega^m} =
\sum_{i, j} w_i w_j J_{i j} f_{i j} g_{i j}$ on a GLL element (Eq. 44). -/
noncomputable def elemInner {P : ℕ} (el : CurvilinearElement2D P) (f g : ScalarField2D P) : ℝ :=
  ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
    gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * f (i, j) * g (i, j)

theorem elemInner_def {P : ℕ} (el : CurvilinearElement2D P) (f g : ScalarField2D P) :
    elemInner el f g = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
      gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * f (i, j) * g (i, j) := rfl

theorem elemInner_symm {P : ℕ} (el : CurvilinearElement2D P) (f g : ScalarField2D P) :
    elemInner el f g = elemInner el g f := by
  simp only [elemInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp, grind =]
theorem elemInner_zero_left {P : ℕ} (el : CurvilinearElement2D P) (g : ScalarField2D P) :
    elemInner el 0 g = 0 := by
  simp [elemInner_def]

@[simp, grind =]
theorem elemInner_zero_right {P : ℕ} (el : CurvilinearElement2D P) (f : ScalarField2D P) :
    elemInner el f 0 = 0 := by
  simp [elemInner_def]

theorem elemInner_add_left {P : ℕ} (el : CurvilinearElement2D P)
    (f₁ f₂ g : ScalarField2D P) :
    elemInner el (f₁ + f₂) g = elemInner el f₁ g + elemInner el f₂ g := by
  simp only [elemInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem elemInner_add_right {P : ℕ} (el : CurvilinearElement2D P)
    (f g₁ g₂ : ScalarField2D P) :
    elemInner el f (g₁ + g₂) = elemInner el f g₁ + elemInner el f g₂ := by
  simp only [elemInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem elemInner_smul_left {P : ℕ} (el : CurvilinearElement2D P) (c : ℝ)
    (f g : ScalarField2D P) :
    elemInner el (c • f) g = c * elemInner el f g := by
  simp only [elemInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem elemInner_smul_right {P : ℕ} (el : CurvilinearElement2D P) (c : ℝ)
    (f g : ScalarField2D P) :
    elemInner el f (c • g) = c * elemInner el f g := by
  simp only [elemInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Discrete vector inner product $\langle \mathbf{f}, \mathbf{g} \rangle_{\Omega^m} =
\sum_{i, j} w_i w_j J_{i j} (\mathbf{f}_{i j} \cdot \mathbf{g}_{i j})$ on a GLL element
(Eq. 46). -/
noncomputable def elemVecInner {P : ℕ} (el : CurvilinearElement2D P) (f g : VectorField2D P) : ℝ :=
  ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
    gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * (f (i, j) ⬝ᵥ g (i, j))

theorem elemVecInner_def {P : ℕ} (el : CurvilinearElement2D P) (f g : VectorField2D P) :
    elemVecInner el f g = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
      gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * (f (i, j) ⬝ᵥ g (i, j)) := rfl

theorem elemVecInner_symm {P : ℕ} (el : CurvilinearElement2D P) (f g : VectorField2D P) :
    elemVecInner el f g = elemVecInner el g f := by
  simp only [elemVecInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_comm]

@[simp, grind =]
theorem elemVecInner_zero_left {P : ℕ} (el : CurvilinearElement2D P) (g : VectorField2D P) :
    elemVecInner el 0 g = 0 := by
  simp [elemVecInner_def]

@[simp, grind =]
theorem elemVecInner_zero_right {P : ℕ} (el : CurvilinearElement2D P) (f : VectorField2D P) :
    elemVecInner el f 0 = 0 := by
  simp [elemVecInner_def]

theorem elemVecInner_add_left {P : ℕ} (el : CurvilinearElement2D P)
    (f₁ f₂ g : VectorField2D P) :
    elemVecInner el (f₁ + f₂) g = elemVecInner el f₁ g + elemVecInner el f₂ g := by
  simp only [elemVecInner_def, Pi.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib]

theorem elemVecInner_add_right {P : ℕ} (el : CurvilinearElement2D P)
    (f g₁ g₂ : VectorField2D P) :
    elemVecInner el f (g₁ + g₂) = elemVecInner el f g₁ + elemVecInner el f g₂ := by
  simp only [elemVecInner_def, Pi.add_apply, dotProduct_add, mul_add, Finset.sum_add_distrib]

theorem elemVecInner_smul_left {P : ℕ} (el : CurvilinearElement2D P) (c : ℝ)
    (f g : VectorField2D P) :
    elemVecInner el (c • f) g = c * elemVecInner el f g := by
  simp only [elemVecInner_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem elemVecInner_smul_right {P : ℕ} (el : CurvilinearElement2D P) (c : ℝ)
    (f g : VectorField2D P) :
    elemVecInner el f (c • g) = c * elemVecInner el f g := by
  simp only [elemVecInner_def, Pi.smul_apply, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Discrete element boundary quadrature inner product $\langle \mathbf{f}, \mathbf{n}
\rangle_{\partial \Omega^m}$ summed over the left, right, bottom, and top GLL faces
(Eqs. 48–49). -/
noncomputable def elemBoundaryInner {P : ℕ} (el : CurvilinearElement2D P) (f : VectorField2D P) :
    ℝ :=
  ∑ k : Fin (P + 1), gllRefWeights P k *
    (el.edgeScaleLeft k * (f (0, k) ⬝ᵥ el.normalLeft k) +
     el.edgeScaleRight k * (f (Fin.last P, k) ⬝ᵥ el.normalRight k) +
     el.edgeScaleBottom k * (f (k, 0) ⬝ᵥ el.normalBottom k) +
     el.edgeScaleTop k * (f (k, Fin.last P) ⬝ᵥ el.normalTop k))

theorem elemBoundaryInner_def {P : ℕ} (el : CurvilinearElement2D P) (f : VectorField2D P) :
    elemBoundaryInner el f = ∑ k : Fin (P + 1), gllRefWeights P k *
      (el.edgeScaleLeft k * (f (0, k) ⬝ᵥ el.normalLeft k) +
       el.edgeScaleRight k * (f (Fin.last P, k) ⬝ᵥ el.normalRight k) +
       el.edgeScaleBottom k * (f (k, 0) ⬝ᵥ el.normalBottom k) +
       el.edgeScaleTop k * (f (k, Fin.last P) ⬝ᵥ el.normalTop k)) := rfl

private lemma sbp_1d_bilinear {P : ℕ} (hP : 1 ≤ P) (u v : Fin (P + 1) → ℝ) :
    (∑ a : Fin (P + 1), ∑ b : Fin (P + 1), gllRefWeights P a * gllDiffMatrix P a b * u a * v b) +
      (∑ a : Fin (P + 1), ∑ b : Fin (P + 1), gllRefWeights P a * gllDiffMatrix P a b * v a * u b) =
      u (Fin.last P) * v (Fin.last P) - u 0 * v 0 := by
  have hQ : stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) +
      (stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P))ᵀ = sbpBoundaryOp (P + 1) :=
    gll_sbp_identity hP
  have hquad : u ⬝ᵥ (sbpBoundaryOp (P + 1) *ᵥ v) =
      u (Fin.last P) * v (Fin.last P) - u 0 * v 0 := by
    rw [sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (Nat.succ_pos P)]
    rfl
  have hexpand : u ⬝ᵥ (sbpBoundaryOp (P + 1) *ᵥ v) =
      (∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
        gllRefWeights P a * gllDiffMatrix P a b * u a * v b) +
      (∑ a : Fin (P + 1), ∑ b : Fin (P + 1),
        gllRefWeights P a * gllDiffMatrix P a b * v a * u b) := by
    rw [← hQ, Matrix.add_mulVec, dotProduct_add]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, stiffnessMatrix_apply,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
  linarith

/-- **Lemma 4.1 (`eq:sbp`)**: Element-wise summation-by-parts identity
$$\langle \phi, \nabla_d \cdot \mathbf{w} \rangle_{\Omega^m} +
  \langle \nabla_d \phi, \mathbf{w} \rangle_{\Omega^m} =
  \langle \phi \mathbf{w}, \mathbf{n} \rangle_{\partial \Omega^m}$$
for every polynomial degree `1 ≤ P`, scalar field `ϕ`, and vector field `w`. -/
theorem elem_sbp_property {P : ℕ} (hP : 1 ≤ P) (el : CurvilinearElement2D P)
    (ϕ : ScalarField2D P) (w : VectorField2D P) :
    elemInner el ϕ (discreteDiv el w) + elemVecInner el (discreteGrad el ϕ) w =
      elemBoundaryInner el (fun ij ↦ ϕ ij • w ij) := by
  have hdiv : elemInner el ϕ (discreteDiv el w) =
      (∑ j : Fin (P + 1), gllRefWeights P j *
        ∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, j) *
            (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
      (∑ i : Fin (P + 1), gllRefWeights P i *
        ∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P j * gllDiffMatrix P j r * ϕ (i, j) *
            (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))) := by
    simp only [elemInner_def, discreteDiv_apply]
    have hterm : ∀ i j : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * ϕ (i, j) *
          ((el.jac (i, j))⁻¹ *
            ((∑ r : Fin (P + 1), gllDiffMatrix P i r *
                (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
             (∑ r : Fin (P + 1), gllDiffMatrix P j r *
                (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))))) =
        gllRefWeights P j *
          (∑ r : Fin (P + 1), gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, j) *
            (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
        gllRefWeights P i *
          (∑ r : Fin (P + 1), gllRefWeights P j * gllDiffMatrix P j r * ϕ (i, j) *
            (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))) := fun i j ↦ by
      have hjne : el.jac (i, j) ≠ 0 := (el.hjac (i, j)).ne'
      have hcancel : el.jac (i, j) * (el.jac (i, j))⁻¹ = 1 := mul_inv_cancel₀ hjne
      calc
        gllRefWeights P i * gllRefWeights P j * el.jac (i, j) * ϕ (i, j) *
            ((el.jac (i, j))⁻¹ *
              ((∑ r : Fin (P + 1), gllDiffMatrix P i r *
                  (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
               (∑ r : Fin (P + 1), gllDiffMatrix P j r *
                  (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r))))))
          = (el.jac (i, j) * (el.jac (i, j))⁻¹) *
              (gllRefWeights P i * gllRefWeights P j * ϕ (i, j) *
                ((∑ r : Fin (P + 1), gllDiffMatrix P i r *
                    (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
                 (∑ r : Fin (P + 1), gllDiffMatrix P j r *
                    (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))))) := by ring
        _ = gllRefWeights P j *
              (∑ r : Fin (P + 1), gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, j) *
                (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
            gllRefWeights P i *
              (∑ r : Fin (P + 1), gllRefWeights P j * gllDiffMatrix P j r * ϕ (i, j) *
                (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))) := by
            rw [hcancel, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
            · refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hgrad : elemVecInner el (discreteGrad el ϕ) w =
      (∑ j : Fin (P + 1), gllRefWeights P j *
        ∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P i * gllDiffMatrix P i r *
            (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra1 (i, j))) * ϕ (r, j)) +
      (∑ i : Fin (P + 1), gllRefWeights P i *
        ∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P j * gllDiffMatrix P j r *
            (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra2 (i, j))) * ϕ (i, r)) := by
    simp only [elemVecInner_def, discreteGrad_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hterm : ∀ i j : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P j * el.jac (i, j) *
          ((∑ r : Fin (P + 1), gllDiffMatrix P i r * ϕ (r, j)) *
              (el.gContra1 (i, j) ⬝ᵥ w (i, j)) +
           (∑ r : Fin (P + 1), gllDiffMatrix P j r * ϕ (i, r)) *
              (el.gContra2 (i, j) ⬝ᵥ w (i, j))) =
        gllRefWeights P j *
          (∑ r : Fin (P + 1), gllRefWeights P i * gllDiffMatrix P i r *
            (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra1 (i, j))) * ϕ (r, j)) +
        gllRefWeights P i *
          (∑ r : Fin (P + 1), gllRefWeights P j * gllDiffMatrix P j r *
            (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra2 (i, j))) * ϕ (i, r)) := fun i j ↦ by
      rw [mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, dotProduct_comm (el.gContra1 (i, j)),
        dotProduct_comm (el.gContra2 (i, j))]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hdiv, hgrad, elemBoundaryInner_def]
  have hxi : ∀ j : Fin (P + 1),
      (∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
        gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, j) *
          (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
      (∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
        gllRefWeights P i * gllDiffMatrix P i r *
          (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra1 (i, j))) * ϕ (r, j)) =
      el.edgeScaleLeft j * ((ϕ (0, j) • w (0, j)) ⬝ᵥ el.normalLeft j) +
        el.edgeScaleRight j * ((ϕ (Fin.last P, j) • w (Fin.last P, j)) ⬝ᵥ el.normalRight j) := by
    intro j
    rw [sbp_1d_bilinear hP (fun i ↦ ϕ (i, j))
      (fun i ↦ el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra1 (i, j)))]
    have hL : -(ϕ (0, j) * (el.jac (0, j) * (w (0, j) ⬝ᵥ el.gContra1 (0, j)))) =
        el.edgeScaleLeft j * ((ϕ (0, j) • w (0, j)) ⬝ᵥ el.normalLeft j) := by
      have hm := congrArg (fun u : Fin 2 → ℝ ↦ ϕ (0, j) * (w (0, j) ⬝ᵥ u)) (el.metric_left j)
      simp only [smul_dotProduct, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hm ⊢
      linarith
    have hR : ϕ (Fin.last P, j) *
          (el.jac (Fin.last P, j) * (w (Fin.last P, j) ⬝ᵥ el.gContra1 (Fin.last P, j))) =
        el.edgeScaleRight j * ((ϕ (Fin.last P, j) • w (Fin.last P, j)) ⬝ᵥ el.normalRight j) := by
      have hm := congrArg (fun u : Fin 2 → ℝ ↦ ϕ (Fin.last P, j) * (w (Fin.last P, j) ⬝ᵥ u))
        (el.metric_right j)
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hm ⊢
      linarith
    linarith
  have heta : ∀ i : Fin (P + 1),
      (∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
        gllRefWeights P j * gllDiffMatrix P j r * ϕ (i, j) *
          (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))) +
      (∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
        gllRefWeights P j * gllDiffMatrix P j r *
          (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra2 (i, j))) * ϕ (i, r)) =
      el.edgeScaleBottom i * ((ϕ (i, 0) • w (i, 0)) ⬝ᵥ el.normalBottom i) +
        el.edgeScaleTop i * ((ϕ (i, Fin.last P) • w (i, Fin.last P)) ⬝ᵥ el.normalTop i) := by
    intro i
    rw [sbp_1d_bilinear hP (fun j ↦ ϕ (i, j))
      (fun j ↦ el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra2 (i, j)))]
    have hB : -(ϕ (i, 0) * (el.jac (i, 0) * (w (i, 0) ⬝ᵥ el.gContra2 (i, 0)))) =
        el.edgeScaleBottom i * ((ϕ (i, 0) • w (i, 0)) ⬝ᵥ el.normalBottom i) := by
      have hm := congrArg (fun u : Fin 2 → ℝ ↦ ϕ (i, 0) * (w (i, 0) ⬝ᵥ u)) (el.metric_bottom i)
      simp only [smul_dotProduct, dotProduct_smul, dotProduct_neg, smul_eq_mul] at hm ⊢
      linarith
    have hT : ϕ (i, Fin.last P) *
          (el.jac (i, Fin.last P) * (w (i, Fin.last P) ⬝ᵥ el.gContra2 (i, Fin.last P))) =
        el.edgeScaleTop i * ((ϕ (i, Fin.last P) • w (i, Fin.last P)) ⬝ᵥ el.normalTop i) := by
      have hm := congrArg (fun u : Fin 2 → ℝ ↦ ϕ (i, Fin.last P) * (w (i, Fin.last P) ⬝ᵥ u))
        (el.metric_top i)
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hm ⊢
      linarith
    linarith
  calc
    (∑ j : Fin (P + 1), gllRefWeights P j *
        ∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, j) *
            (el.jac (r, j) * (w (r, j) ⬝ᵥ el.gContra1 (r, j)))) +
      (∑ i : Fin (P + 1), gllRefWeights P i *
        ∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
          gllRefWeights P j * gllDiffMatrix P j r * ϕ (i, j) *
            (el.jac (i, r) * (w (i, r) ⬝ᵥ el.gContra2 (i, r)))) +
      ((∑ j : Fin (P + 1), gllRefWeights P j *
          ∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
            gllRefWeights P i * gllDiffMatrix P i r *
              (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra1 (i, j))) * ϕ (r, j)) +
       (∑ i : Fin (P + 1), gllRefWeights P i *
          ∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
            gllRefWeights P j * gllDiffMatrix P j r *
              (el.jac (i, j) * (w (i, j) ⬝ᵥ el.gContra2 (i, j))) * ϕ (i, r)))
      = (∑ k : Fin (P + 1), gllRefWeights P k *
          ((∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
              gllRefWeights P i * gllDiffMatrix P i r * ϕ (i, k) *
                (el.jac (r, k) * (w (r, k) ⬝ᵥ el.gContra1 (r, k)))) +
           (∑ i : Fin (P + 1), ∑ r : Fin (P + 1),
              gllRefWeights P i * gllDiffMatrix P i r *
                (el.jac (i, k) * (w (i, k) ⬝ᵥ el.gContra1 (i, k))) * ϕ (r, k)))) +
        (∑ k : Fin (P + 1), gllRefWeights P k *
          ((∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
              gllRefWeights P j * gllDiffMatrix P j r * ϕ (k, j) *
                (el.jac (k, r) * (w (k, r) ⬝ᵥ el.gContra2 (k, r)))) +
           (∑ j : Fin (P + 1), ∑ r : Fin (P + 1),
              gllRefWeights P j * gllDiffMatrix P j r *
                (el.jac (k, j) * (w (k, j) ⬝ᵥ el.gContra2 (k, j))) * ϕ (k, r)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
    _ = ∑ k : Fin (P + 1), gllRefWeights P k *
          (el.edgeScaleLeft k * ((ϕ (0, k) • w (0, k)) ⬝ᵥ el.normalLeft k) +
           el.edgeScaleRight k * ((ϕ (Fin.last P, k) • w (Fin.last P, k)) ⬝ᵥ el.normalRight k) +
           el.edgeScaleBottom k * ((ϕ (k, 0) • w (k, 0)) ⬝ᵥ el.normalBottom k) +
           el.edgeScaleTop k * ((ϕ (k, Fin.last P) • w (k, Fin.last P)) ⬝ᵥ el.normalTop k)) := by
          simp_rw [hxi, heta, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring

end ElementInnerProducts

/-! ### 3. Conforming Multi-Element Mesh & Boundary Decomposition (Section 4.3–4.4) -/

section ConformingMesh

/-- The four reference sides of a quadrilateral element. -/
inductive EdgeSide
  | left
  | right
  | bottom
  | top
  deriving DecidableEq, Repr

/-- Explicit equivalence between `EdgeSide` and `Fin 4`. -/
def EdgeSide.equivFin4 : EdgeSide ≃ Fin 4 where
  toFun
    | .left => 0
    | .right => 1
    | .bottom => 2
    | .top => 3
  invFun
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .right
    | ⟨2, _⟩ => .bottom
    | ⟨3, _⟩ => .top
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeEdgeSide : Fintype EdgeSide :=
  Fintype.ofEquiv (Fin 4) EdgeSide.equivFin4.symm

/-- Explicit four-term expansion of a sum over `EdgeSide`. -/
theorem sum_edgeSide (f : EdgeSide → ℝ) :
    ∑ s : EdgeSide, f s = f .left + f .right + f .bottom + f .top := by
  rw [← EdgeSide.equivFin4.symm.sum_comp, Fin.sum_univ_four]
  rfl

/-- A boundary quadrature node on one of the four edges of element `elem : Fin M`. -/
structure ElementFacet (M P : ℕ) where
  /-- Index of the quadrilateral element in `Fin M`. -/
  elem : Fin M
  /-- Side of the quadrilateral element. -/
  side : EdgeSide
  /-- 1D GLL node index along that edge. -/
  node : Fin (P + 1)
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ElementFacet M P` and `Fin M × EdgeSide × Fin (P + 1)`. -/
def ElementFacet.equivProd (M P : ℕ) : ElementFacet M P ≃ Fin M × EdgeSide × Fin (P + 1) where
  toFun f := (f.elem, f.side, f.node)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeElementFacet (M P : ℕ) : Fintype (ElementFacet M P) :=
  Fintype.ofEquiv (Fin M × EdgeSide × Fin (P + 1)) (ElementFacet.equivProd M P).symm

/-- The 2D tensor-product GLL node `(i, j) ∈ Fin (P + 1) × Fin (P + 1)` corresponding to a
boundary facet `(elem, side, node)`. -/
def ElementFacet.nodeIdx {M P : ℕ} (f : ElementFacet M P) : Fin (P + 1) × Fin (P + 1) :=
  match f.side with
  | .left => (0, f.node)
  | .right => (Fin.last P, f.node)
  | .bottom => (f.node, 0)
  | .top => (f.node, Fin.last P)

/-- Edge metric scale factor on side `s` at edge GLL node `k`. -/
def CurvilinearElement2D.sideScale {P : ℕ} (el : CurvilinearElement2D P) :
    EdgeSide → Fin (P + 1) → ℝ
  | .left => el.edgeScaleLeft
  | .right => el.edgeScaleRight
  | .bottom => el.edgeScaleBottom
  | .top => el.edgeScaleTop

/-- Outward unit normal on side `s` at edge GLL node `k`. -/
def CurvilinearElement2D.sideNormal {P : ℕ} (el : CurvilinearElement2D P) :
    EdgeSide → Fin (P + 1) → Fin 2 → ℝ
  | .left => el.normalLeft
  | .right => el.normalRight
  | .bottom => el.normalBottom
  | .top => el.normalTop

/-- Positively oriented unit tangent $\mathbf{t} = \mathbf{k} \times \mathbf{n}$ on side `s` at
edge GLL node `k` (Section 4.3, Eq. 56). -/
def CurvilinearElement2D.sideTangent {P : ℕ} (el : CurvilinearElement2D P) (s : EdgeSide)
    (k : Fin (P + 1)) : Fin 2 → ℝ :=
  perp2D (el.sideNormal s k)

/-- A conforming 2D quadrilateral DG mesh of `M` elements of polynomial degree `P`, partitioned
into no-flux wall facets (`isWall f`) and an involutive fixed-point-free pairing (`partner`) of
interior and periodic interface facets with matching edge quadrature weights and opposite outward
unit normals. -/
structure ConformingMesh2D (M P : ℕ) where
  /-- Curvilinear geometry of each element `m : Fin M`. -/
  elements : Fin M → CurvilinearElement2D P
  /-- Predicate identifying no-flux wall boundary facets. -/
  isWall : ElementFacet M P → Prop
  /-- Decidability of the wall boundary predicate. -/
  decidableIsWall : DecidablePred isWall
  /-- Neighbor facet pairing across interior and periodic interfaces. -/
  partner : ElementFacet M P → ElementFacet M P
  /-- `partner` is an involution on interior/periodic facets. -/
  partner_involutive : ∀ f, ¬ isWall f → partner (partner f) = f
  /-- Interior/periodic facets are never paired with themselves. -/
  partner_ne : ∀ f, ¬ isWall f → partner f ≠ f
  /-- The partner of an interior/periodic facet is again interior/periodic. -/
  partner_not_wall : ∀ f, ¬ isWall f → ¬ isWall (partner f)
  /-- Matching edge quadrature weights across paired interior/periodic facets. -/
  partner_weight : ∀ f, ¬ isWall f →
    gllRefWeights P (partner f).node *
        (elements (partner f).elem).sideScale (partner f).side (partner f).node =
      gllRefWeights P f.node * (elements f.elem).sideScale f.side f.node
  /-- Opposite outward unit normals across paired interior/periodic facets. -/
  partner_normal : ∀ f, ¬ isWall f →
    (elements (partner f).elem).sideNormal (partner f).side (partner f).node =
      -((elements f.elem).sideNormal f.side f.node)

instance instDecidablePredIsWall {M P : ℕ} (mesh : ConformingMesh2D M P) :
    DecidablePred mesh.isWall :=
  mesh.decidableIsWall

/-- Edge quadrature weight $w_k |g|_{s, k}$ associated with facet `f` on `mesh`. -/
noncomputable def ConformingMesh2D.facetWeight {M P : ℕ} (mesh : ConformingMesh2D M P)
    (f : ElementFacet M P) : ℝ :=
  gllRefWeights P f.node * (mesh.elements f.elem).sideScale f.side f.node

/-- Outward unit normal $\mathbf{n}$ associated with facet `f` on `mesh`. -/
def ConformingMesh2D.facetNormal {M P : ℕ} (mesh : ConformingMesh2D M P)
    (f : ElementFacet M P) : Fin 2 → ℝ :=
  (mesh.elements f.elem).sideNormal f.side f.node

/-- Unit tangent vector $\mathbf{t} = \mathbf{k} \times \mathbf{n}$ associated with facet `f` on
`mesh`. -/
def ConformingMesh2D.facetTangent {M P : ℕ} (mesh : ConformingMesh2D M P)
    (f : ElementFacet M P) : Fin 2 → ℝ :=
  perp2D (mesh.facetNormal f)

@[simp]
theorem ConformingMesh2D.facetWeight_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    mesh.facetWeight (mesh.partner f) = mesh.facetWeight f :=
  mesh.partner_weight f hf

@[simp]
theorem ConformingMesh2D.facetNormal_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    mesh.facetNormal (mesh.partner f) = -mesh.facetNormal f :=
  mesh.partner_normal f hf

/-- Strict positivity of the edge quadrature weight $w_k |g|_{s, k} > 0$ on every facet. -/
theorem ConformingMesh2D.facetWeight_pos {M P : ℕ} (mesh : ConformingMesh2D M P) (hP : 1 ≤ P)
    (f : ElementFacet M P) :
    0 < mesh.facetWeight f := by
  refine mul_pos (gllRefWeights_pos hP f.node) ?_
  cases f.side with
  | left => exact (mesh.elements f.elem).hedgeScaleLeft f.node
  | right => exact (mesh.elements f.elem).hedgeScaleRight f.node
  | bottom => exact (mesh.elements f.elem).hedgeScaleBottom f.node
  | top => exact (mesh.elements f.elem).hedgeScaleTop f.node

/-- Nonnegativity of the edge quadrature weight $w_k |g|_{s, k} \ge 0$ on every facet. -/
theorem ConformingMesh2D.facetWeight_nonneg {M P : ℕ} (mesh : ConformingMesh2D M P) (hP : 1 ≤ P)
    (f : ElementFacet M P) :
    0 ≤ mesh.facetWeight f :=
  le_of_lt (mesh.facetWeight_pos hP f)

/-- Any sum over all element facets of a conforming mesh decomposes into a sum over wall facets
plus half the paired sum over interior/periodic facets `{f, partner f}`. -/
theorem sum_facets_eq_wall_add_interior {M P : ℕ} (mesh : ConformingMesh2D M P)
    (Φ : ElementFacet M P → ℝ) :
    ∑ f : ElementFacet M P, Φ f =
      (∑ f ∈ Finset.univ.filter mesh.isWall, Φ f) +
        (1 / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
          (Φ f + Φ (mesh.partner f)) := by
  have hsplit : ∑ f : ElementFacet M P, Φ f =
      (∑ f ∈ Finset.univ.filter mesh.isWall, Φ f) +
        (∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), Φ f) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ mesh.isWall Φ).symm
  have hpartner :
      ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), Φ (mesh.partner f) =
        ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f), Φ f := by
    refine Finset.sum_bij (fun f _ ↦ mesh.partner f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact mesh.partner_not_wall f hf
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      rw [← mesh.partner_involutive f₁ hf₁, ← mesh.partner_involutive f₂ hf₂, heq]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨mesh.partner g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mesh.partner_not_wall g hg⟩,
        mesh.partner_involutive g hg⟩
    · intro _ _; rfl
  rw [hsplit]
  congr 1
  rw [Finset.sum_add_distrib, hpartner]
  ring

/-- Global sum of element boundary inner products
$\sum_m \langle \mathbf{w}^m, \mathbf{n} \rangle_{\partial \Omega^m}$ decomposed into wall
boundary facets and interior/periodic interface jumps $(\mathbf{w}^+ - \mathbf{w}^-) \cdot
\mathbf{n}^+$. -/
theorem sum_elemBoundaryInner_eq_wall_add_interior {M P : ℕ} (mesh : ConformingMesh2D M P)
    (w : Fin M → VectorField2D P) :
    ∑ m : Fin M, elemBoundaryInner (mesh.elements m) (w m) =
      (∑ f ∈ Finset.univ.filter mesh.isWall,
        mesh.facetWeight f * (w f.elem f.nodeIdx ⬝ᵥ mesh.facetNormal f)) +
      (1 / 2 : ℝ) * ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ mesh.isWall f),
        mesh.facetWeight f *
          ((w f.elem f.nodeIdx - w (mesh.partner f).elem (mesh.partner f).nodeIdx) ⬝ᵥ
            mesh.facetNormal f) := by
  let Φ : ElementFacet M P → ℝ := fun f ↦
    mesh.facetWeight f * (w f.elem f.nodeIdx ⬝ᵥ mesh.facetNormal f)
  have hsum : ∑ m : Fin M, elemBoundaryInner (mesh.elements m) (w m) =
      ∑ f : ElementFacet M P, Φ f := by
    rw [← (ElementFacet.equivProd M P).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, elemBoundaryInner_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_edgeSide]
    simp only [Φ, ElementFacet.equivProd, Equiv.coe_fn_symm_mk, ConformingMesh2D.facetWeight,
      ConformingMesh2D.facetNormal, CurvilinearElement2D.sideScale, CurvilinearElement2D.sideNormal,
      ElementFacet.nodeIdx]
    ring
  rw [hsum, sum_facets_eq_wall_add_interior mesh Φ]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hnf : ¬ mesh.isWall f := (Finset.mem_filter.mp hf).2
  simp only [Φ, mesh.facetWeight_partner hnf, mesh.facetNormal_partner hnf, dotProduct_neg,
    sub_dotProduct]
  ring

end ConformingMesh

/-! ### 4. Boundary Mean/Jump & Numerical Fluxes (Section 4.3–4.4, Eqs. 50–51, 57–63) -/

section NumericalFluxes

/-- Boundary arithmetic mean $\{\!\{a\}\!\} = \tfrac{1}{2}(a^+ + a^-)$ (Section 4.3, Eq. 50). -/
noncomputable def faceAvg {V : Type*} [Add V] [SMul ℝ V] (a b : V) : V :=
  (1 / 2 : ℝ) • (a + b)

theorem faceAvg_def {V : Type*} [Add V] [SMul ℝ V] (a b : V) :
    faceAvg a b = (1 / 2 : ℝ) • (a + b) := rfl

/-- Boundary jump $[\![a]\!] = a^+ - a^-$ across an element interface (Section 4.3, Eq. 51). -/
def faceJump {V : Type*} [Sub V] (a b : V) : V :=
  a - b

theorem faceJump_def {V : Type*} [Sub V] (a b : V) :
    faceJump a b = a - b := rfl

theorem faceAvg_comm {V : Type*} [AddCommMagma V] [SMul ℝ V] (a b : V) :
    faceAvg a b = faceAvg b a := by
  rw [faceAvg_def, faceAvg_def, add_comm]

theorem faceJump_antisymm {V : Type*} [AddGroup V] (a b : V) :
    faceJump b a = -faceJump a b := by
  rw [faceJump_def, faceJump_def, neg_sub]

/-- Discrete product jump identity $[\![a b]\!] = \{\!\{a\}\!\} [\![b]\!] + [\![a]\!] \{\!\{b\}\!\}$
used in the semi-discrete energy stability proof (Section 5.2, Eq. 67). -/
theorem faceJump_mul (a₁ a₂ b₁ b₂ : ℝ) :
    faceJump (a₁ * b₁) (a₂ * b₂) =
      faceAvg a₁ a₂ * faceJump b₁ b₂ + faceJump a₁ a₂ * faceAvg b₁ b₂ := by
  simp only [faceJump_def, faceAvg_def, smul_eq_mul]
  ring

/-- Discrete square jump identity $[\![a^2]\!] = 2 \{\!\{a\}\!\} [\![a]\!]$ used in the
semi-discrete tracer variance stability proof (Section 5.3, Eq. 72). -/
theorem faceJump_sq (a₁ a₂ : ℝ) :
    faceJump (a₁ ^ 2) (a₂ ^ 2) = 2 * faceAvg a₁ a₂ * faceJump a₁ a₂ := by
  simp only [faceJump_def, faceAvg_def, smul_eq_mul]
  ring

/-- Scalar-vector product jump identity
$[\![a \mathbf{u}]\!] = \{\!\{a\}\!\} [\![\mathbf{u}]\!] + [\![a]\!] \{\!\{\mathbf{u}\}\!\}$. -/
theorem faceJump_smul (a₁ a₂ : ℝ) (u₁ u₂ : Fin 2 → ℝ) :
    faceJump (a₁ • u₁) (a₂ • u₂) =
      faceAvg a₁ a₂ • faceJump u₁ u₂ + faceJump a₁ a₂ • faceAvg u₁ u₂ := by
  ext c
  simp only [faceJump_def, faceAvg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Interior/periodic numerical flux for the Bernoulli potential $G$ (Eq. 57):
$$\hat{G} = \{\!\{G\}\!\} + \alpha [\![\mathbf{F}]\!] \cdot \mathbf{n}^+.$$ -/
noncomputable def numFluxG (α : ℝ) (G₁ G₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) : ℝ :=
  faceAvg G₁ G₂ + α * (faceJump F₁ F₂ ⬝ᵥ n₁)

/-- Interior/periodic numerical flux for the mass flux $\mathbf{F} = \rho \mathbf{v}$ (Eq. 58):
$$\hat{\mathbf{F}} = \{\!\{\mathbf{F}\}\!\}.$$ -/
noncomputable def numFluxF (F₁ F₂ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  faceAvg F₁ F₂

/-- Interior/periodic numerical flux for velocity $\mathbf{v}$ (Eq. 59):
$$\hat{\mathbf{v}} = \{\!\{\mathbf{v}\}\!\}.$$ -/
noncomputable def numFluxV (v₁ v₂ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  faceAvg v₁ v₂

/-- Interior/periodic numerical flux for temperature $T$ (Eq. 60):
$$\hat{T} = \{\!\{T\}\!\}.$$ -/
noncomputable def numFluxT (T₁ T₂ : ℝ) : ℝ :=
  faceAvg T₁ T₂

/-- Interior/periodic numerical flux for water chemical potential $\mu_w$ (Eq. 61):
$$\hat{\mu}_w = \{\!\{\mu_w\}\!\}.$$ -/
noncomputable def numFluxMuw (μw₁ μw₂ : ℝ) : ℝ :=
  faceAvg μw₁ μw₂

/-- Interior/periodic upwinded numerical flux for water mass fraction $q_w$ (Eq. 62):
$$\hat{q}_w = \{\!\{q_w\}\!\} +
  \beta [\![q_w]\!] \mathrm{sign}(\hat{\mathbf{F}} \cdot \mathbf{n}^+).$$ -/
noncomputable def numFluxQw (β : ℝ) (qw₁ qw₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) : ℝ :=
  faceAvg qw₁ qw₂ + β * faceJump qw₁ qw₂ * Real.sign (numFluxF F₁ F₂ ⬝ᵥ n₁)

/-- Interior/periodic upwinded numerical flux for specific entropy $\eta$ (Eq. 63):
$$\hat{\eta} = \{\!\{\eta\}\!\} +
  \beta [\![\eta]\!] \mathrm{sign}(\hat{\mathbf{F}} \cdot \mathbf{n}^+).$$ -/
noncomputable def numFluxEta (β : ℝ) (η₁ η₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) : ℝ :=
  faceAvg η₁ η₂ + β * faceJump η₁ η₂ * Real.sign (numFluxF F₁ F₂ ⬝ᵥ n₁)

theorem numFluxG_symm (α : ℝ) (G₁ G₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) :
    numFluxG α G₂ G₁ F₂ F₁ (-n₁) = numFluxG α G₁ G₂ F₁ F₂ n₁ := by
  simp only [numFluxG, faceAvg_comm G₂ G₁, faceJump_antisymm F₂ F₁, neg_dotProduct, dotProduct_neg]

theorem numFluxF_symm (F₁ F₂ : Fin 2 → ℝ) : numFluxF F₂ F₁ = numFluxF F₁ F₂ :=
  faceAvg_comm F₂ F₁

theorem numFluxV_symm (v₁ v₂ : Fin 2 → ℝ) : numFluxV v₂ v₁ = numFluxV v₁ v₂ :=
  faceAvg_comm v₂ v₁

theorem numFluxT_symm (T₁ T₂ : ℝ) : numFluxT T₂ T₁ = numFluxT T₁ T₂ :=
  faceAvg_comm T₂ T₁

theorem numFluxMuw_symm (μw₁ μw₂ : ℝ) : numFluxMuw μw₂ μw₁ = numFluxMuw μw₁ μw₂ :=
  faceAvg_comm μw₂ μw₁

theorem numFluxQw_symm (β : ℝ) (qw₁ qw₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) :
    numFluxQw β qw₂ qw₁ F₂ F₁ (-n₁) = numFluxQw β qw₁ qw₂ F₁ F₂ n₁ := by
  simp only [numFluxQw, faceAvg_comm qw₂ qw₁, faceJump_antisymm qw₂ qw₁, numFluxF_symm F₂ F₁,
    dotProduct_neg, Real.sign_neg]
  ring

theorem numFluxEta_symm (β : ℝ) (η₁ η₂ : ℝ) (F₁ F₂ n₁ : Fin 2 → ℝ) :
    numFluxEta β η₂ η₁ F₂ F₁ (-n₁) = numFluxEta β η₁ η₂ F₁ F₂ n₁ := by
  simp only [numFluxEta, faceAvg_comm η₂ η₁, faceJump_antisymm η₂ η₁, numFluxF_symm F₂ F₁,
    dotProduct_neg, Real.sign_neg]
  ring

/-- No-flux wall boundary numerical mass flux $\hat{\mathbf{F}} = \mathbf{0}$
(Section 4.4, line 571). -/
def wallFluxF : Fin 2 → ℝ := 0

/-- No-flux wall boundary numerical Bernoulli flux
$\hat{G} = G + \gamma (\mathbf{F} \cdot \mathbf{n}^+)$ (Section 4.4, line 571). -/
def wallFluxG (γ : ℝ) (G : ℝ) (F n₁ : Fin 2 → ℝ) : ℝ :=
  G + γ * (F ⬝ᵥ n₁)

/-- No-flux wall boundary numerical velocity $\hat{\mathbf{v}} = \mathbf{v}$
(Section 4.4, line 571). -/
def wallFluxV (v : Fin 2 → ℝ) : Fin 2 → ℝ := v

/-- No-flux wall boundary numerical temperature $\hat{T} = T$ (Section 4.4, line 571). -/
def wallFluxT (T : ℝ) : ℝ := T

/-- No-flux wall boundary numerical water chemical potential $\hat{\mu}_w = \mu_w$
(Section 4.4, line 571). -/
def wallFluxMuw (μw : ℝ) : ℝ := μw

end NumericalFluxes

/-! ### 5. Semi-Discrete DG-SEM Formulation (Section 4.4, Eqs. 52–56) -/

section SemiDiscreteFormulation

/-- Semi-discrete nodal state and time derivatives across `M` quadrilateral elements of degree `P`
for the 2D moist compressible Euler DG-SEM discretization (Section 4.4, Eqs. 52–56). -/
structure SemiDiscreteMoistDGState (M P : ℕ) where
  /-- Flow velocity $\mathbf{v}$. -/
  v : Fin M → VectorField2D P
  /-- Total mixture density $\rho$. -/
  ρ : Fin M → ScalarField2D P
  /-- Specific entropy $\eta$. -/
  η : Fin M → ScalarField2D P
  /-- Total water mass fraction $q_w$. -/
  qw : Fin M → ScalarField2D P
  /-- Mass flux $\mathbf{F} = \rho \mathbf{v}$. -/
  F : Fin M → VectorField2D P
  /-- Bernoulli potential $G = \tfrac{1}{2}|\mathbf{v}|^2 + \Phi + h - T\eta - \mu_w q_w$. -/
  G : Fin M → ScalarField2D P
  /-- Temperature $T$. -/
  T : Fin M → ScalarField2D P
  /-- Chemical potential of water $\mu_w$. -/
  μw : Fin M → ScalarField2D P
  /-- Coriolis parameter $f$. -/
  fCoriolis : Fin M → ScalarField2D P
  /-- Discrete absolute vorticity $\omega$. -/
  ω : Fin M → ScalarField2D P
  /-- Semi-discrete time derivative $\mathbf{v}_t$. -/
  vt : Fin M → VectorField2D P
  /-- Semi-discrete time derivative $\rho_t$. -/
  ρt : Fin M → ScalarField2D P
  /-- Semi-discrete time derivative $(\rho \eta)_t$. -/
  ρηt : Fin M → ScalarField2D P
  /-- Semi-discrete time derivative $(\rho q_w)_t$. -/
  ρqwt : Fin M → ScalarField2D P
  /-- Collocated mass-flux relation $\mathbf{F} = \rho \mathbf{v}$. -/
  hF : ∀ m ij, F m ij = ρ m ij • v m ij

/-- Facet numerical flux $\hat{G}$ on a conforming mesh (Eq. 57 and line 571). -/
noncomputable def facetFluxG {M P : ℕ} (mesh : ConformingMesh2D M P) (α γ : ℝ)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : ℝ :=
  if mesh.isWall f then
    wallFluxG γ (s.G f.elem f.nodeIdx) (s.F f.elem f.nodeIdx) (mesh.facetNormal f)
  else
    let f₂ := mesh.partner f
    numFluxG α (s.G f.elem f.nodeIdx) (s.G f₂.elem f₂.nodeIdx)
      (s.F f.elem f.nodeIdx) (s.F f₂.elem f₂.nodeIdx) (mesh.facetNormal f)

/-- Facet numerical mass flux $\hat{\mathbf{F}}$ on a conforming mesh (Eq. 58 and line 571). -/
noncomputable def facetFluxF {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : Fin 2 → ℝ :=
  if mesh.isWall f then
    wallFluxF
  else
    let f₂ := mesh.partner f
    numFluxF (s.F f.elem f.nodeIdx) (s.F f₂.elem f₂.nodeIdx)

/-- Facet numerical velocity flux $\hat{\mathbf{v}}$ on a conforming mesh (Eq. 59 and line 571). -/
noncomputable def facetFluxV {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : Fin 2 → ℝ :=
  if mesh.isWall f then
    wallFluxV (s.v f.elem f.nodeIdx)
  else
    let f₂ := mesh.partner f
    numFluxV (s.v f.elem f.nodeIdx) (s.v f₂.elem f₂.nodeIdx)

/-- Facet numerical temperature flux $\hat{T}$ on a conforming mesh (Eq. 60 and line 571). -/
noncomputable def facetFluxT {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : ℝ :=
  if mesh.isWall f then
    wallFluxT (s.T f.elem f.nodeIdx)
  else
    let f₂ := mesh.partner f
    numFluxT (s.T f.elem f.nodeIdx) (s.T f₂.elem f₂.nodeIdx)

/-- Facet numerical water chemical potential flux $\hat{\mu}_w$ on a conforming mesh
(Eq. 61 and line 571). -/
noncomputable def facetFluxMuw {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : ℝ :=
  if mesh.isWall f then
    wallFluxMuw (s.μw f.elem f.nodeIdx)
  else
    let f₂ := mesh.partner f
    numFluxMuw (s.μw f.elem f.nodeIdx) (s.μw f₂.elem f₂.nodeIdx)

/-- Facet numerical water mass fraction flux $\hat{q}_w$ on a conforming mesh
(Eq. 62 and line 571). -/
noncomputable def facetFluxQw {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : ℝ :=
  if mesh.isWall f then
    s.qw f.elem f.nodeIdx
  else
    let f₂ := mesh.partner f
    numFluxQw β (s.qw f.elem f.nodeIdx) (s.qw f₂.elem f₂.nodeIdx)
      (s.F f.elem f.nodeIdx) (s.F f₂.elem f₂.nodeIdx) (mesh.facetNormal f)

/-- Facet numerical specific entropy flux $\hat{\eta}$ on a conforming mesh
(Eq. 63 and line 571). -/
noncomputable def facetFluxEta {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) (f : ElementFacet M P) : ℝ :=
  if mesh.isWall f then
    s.η f.elem f.nodeIdx
  else
    let f₂ := mesh.partner f
    numFluxEta β (s.η f.elem f.nodeIdx) (s.η f₂.elem f₂.nodeIdx)
      (s.F f.elem f.nodeIdx) (s.F f₂.elem f₂.nodeIdx) (mesh.facetNormal f)

theorem facetFluxG_partner {M P : ℕ} (mesh : ConformingMesh2D M P) (α γ : ℝ)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxG mesh α γ s (mesh.partner f) = facetFluxG mesh α γ s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxG, ite_eq_right hpf, facetFluxG, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf, mesh.facetNormal_partner hf]
  exact numFluxG_symm α _ _ _ _ _

theorem facetFluxF_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxF mesh s (mesh.partner f) = facetFluxF mesh s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxF, ite_eq_right hpf, facetFluxF, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf]
  exact numFluxF_symm _ _

theorem facetFluxV_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxV mesh s (mesh.partner f) = facetFluxV mesh s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxV, ite_eq_right hpf, facetFluxV, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf]
  exact numFluxV_symm _ _

theorem facetFluxT_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxT mesh s (mesh.partner f) = facetFluxT mesh s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxT, ite_eq_right hpf, facetFluxT, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf]
  exact numFluxT_symm _ _

theorem facetFluxMuw_partner {M P : ℕ} (mesh : ConformingMesh2D M P)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxMuw mesh s (mesh.partner f) = facetFluxMuw mesh s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxMuw, ite_eq_right hpf, facetFluxMuw, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf]
  exact numFluxMuw_symm _ _

theorem facetFluxQw_partner {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxQw mesh β s (mesh.partner f) = facetFluxQw mesh β s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxQw, ite_eq_right hpf, facetFluxQw, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf, mesh.facetNormal_partner hf]
  exact numFluxQw_symm β _ _ _ _ _

theorem facetFluxEta_partner {M P : ℕ} (mesh : ConformingMesh2D M P) (β : ℝ)
    (s : SemiDiscreteMoistDGState M P) {f : ElementFacet M P} (hf : ¬ mesh.isWall f) :
    facetFluxEta mesh β s (mesh.partner f) = facetFluxEta mesh β s f := by
  have hpf : ¬ mesh.isWall (mesh.partner f) := mesh.partner_not_wall f hf
  rw [facetFluxEta, ite_eq_right hpf, facetFluxEta, ite_eq_right hf]
  dsimp only
  rw [mesh.partner_involutive f hf, mesh.facetNormal_partner hf]
  exact numFluxEta_symm β _ _ _ _ _

/-- Boundary GLL quadrature sum $\sum_{\text{side}, k} w_k |g|_{\text{side}, k}\,
g(\text{side}, k)$ around the four edges of element `m` on `mesh`. -/
noncomputable def elemBoundaryFacetSum {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (g : EdgeSide → Fin (P + 1) → ℝ) : ℝ :=
  ∑ side : EdgeSide, ∑ node : Fin (P + 1), mesh.facetWeight ⟨m, side, node⟩ * g side node

theorem elemBoundaryFacetSum_def {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (g : EdgeSide → Fin (P + 1) → ℝ) :
    elemBoundaryFacetSum mesh m g =
      ∑ side : EdgeSide, ∑ node : Fin (P + 1), mesh.facetWeight ⟨m, side, node⟩ * g side node :=
  rfl

/-- Bridge expressing `elemBoundaryInner (mesh.elements m) f` as `elemBoundaryFacetSum` of the
normal component $f \cdot \mathbf{n}$ on each facet of element `m`. -/
theorem elemBoundaryInner_eq_facetSum {M P : ℕ} (mesh : ConformingMesh2D M P) (m : Fin M)
    (f : VectorField2D P) :
    elemBoundaryInner (mesh.elements m) f =
      elemBoundaryFacetSum mesh m (fun side node ↦
        let fc : ElementFacet M P := ⟨m, side, node⟩
        f fc.nodeIdx ⬝ᵥ mesh.facetNormal fc) := by
  rw [elemBoundaryFacetSum_def, Finset.sum_comm, elemBoundaryInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_edgeSide]
  simp only [ConformingMesh2D.facetWeight, ConformingMesh2D.facetNormal,
    CurvilinearElement2D.sideScale, CurvilinearElement2D.sideNormal, ElementFacet.nodeIdx]
  ring

/-- Predicate asserting that `s : SemiDiscreteMoistDGState M P` satisfies the strong-form
skew-symmetric GLL DG-SEM equations (Section 4.4, Eqs. 52–56) on `mesh` with flux stabilization
parameters `(α, β, γ)` for every element `m : Fin M` and all test functions `w : VectorField2D P`
and `ϕ : ScalarField2D P`. -/
def IsSemiDiscreteDGSolution {M P : ℕ} (mesh : ConformingMesh2D M P) (α β γ : ℝ)
    (s : SemiDiscreteMoistDGState M P) : Prop :=
  (∀ (m : Fin M) (w : VectorField2D P),
    let el := mesh.elements m
    elemVecInner el w (s.vt m) +
      elemVecInner el w (fun ij ↦ s.ω m ij • perp2D (s.v m ij) + discreteGrad el (s.G m) ij) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) * (facetFluxG mesh α γ s f - s.G m f.nodeIdx)) +
      elemVecInner el w (fun ij ↦ (1 / 2 : ℝ) •
        (s.qw m ij • discreteGrad el (s.μw m) ij +
         discreteGrad el (fun kl ↦ s.μw m kl * s.qw m kl) ij -
         s.μw m ij • discreteGrad el (s.qw m) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxQw mesh β s f * (facetFluxMuw mesh s f - s.μw m f.nodeIdx))) +
      elemVecInner el w (fun ij ↦ (1 / 2 : ℝ) •
        (s.η m ij • discreteGrad el (s.T m) ij +
         discreteGrad el (fun kl ↦ s.T m kl * s.η m kl) ij -
         s.T m ij • discreteGrad el (s.η m) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxEta mesh β s f * (facetFluxT mesh s f - s.T m f.nodeIdx))) = 0) ∧
  (∀ (m : Fin M) (ϕ : ScalarField2D P),
    let el := mesh.elements m
    elemInner el ϕ (s.ρt m) +
      elemInner el ϕ (discreteDiv el (s.F m)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx * ((facetFluxF mesh s f - s.F m f.nodeIdx) ⬝ᵥ mesh.facetNormal f)) = 0) ∧
  (∀ (m : Fin M) (ϕ : ScalarField2D P),
    let el := mesh.elements m
    elemInner el ϕ (s.ρηt m) +
      elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (s.η m ij * discreteDiv el (s.F m) ij +
         (s.F m ij ⬝ᵥ discreteGrad el (s.η m) ij) +
         discreteDiv el (fun kl ↦ s.η m kl • s.F m kl) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx *
          ((facetFluxEta mesh β s f • facetFluxF mesh s f - s.η m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0) ∧
  (∀ (m : Fin M) (ϕ : ScalarField2D P),
    let el := mesh.elements m
    elemInner el ϕ (s.ρqwt m) +
      elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (s.qw m ij * discreteDiv el (s.F m) ij +
         (s.F m ij ⬝ᵥ discreteGrad el (s.qw m) ij) +
         discreteDiv el (fun kl ↦ s.qw m kl • s.F m kl) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx *
          ((facetFluxQw mesh β s f • facetFluxF mesh s f - s.qw m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0) ∧
  (∀ (m : Fin M) (ϕ : ScalarField2D P),
    let el := mesh.elements m
    elemInner el ϕ (s.ω m) =
      elemInner el ϕ (discreteCurl el (s.v m)) +
        elemInner el ϕ (s.fCoriolis m) +
        elemBoundaryFacetSum mesh m (fun side node ↦
          let f : ElementFacet M P := ⟨m, side, node⟩
          ϕ f.nodeIdx * ((facetFluxV mesh s f - s.v m f.nodeIdx) ⬝ᵥ mesh.facetTangent f)))

/-- Specialize the semi-discrete DG velocity equation (Eq. 52) to element `m` and test
vector field `w`. -/
theorem eval_dgVelocity {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (m : Fin M) (w : VectorField2D P) :
    let el := mesh.elements m
    elemVecInner el w (s.vt m) +
      elemVecInner el w (fun ij ↦ s.ω m ij • perp2D (s.v m ij) + discreteGrad el (s.G m) ij) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) * (facetFluxG mesh α γ s f - s.G m f.nodeIdx)) +
      elemVecInner el w (fun ij ↦ (1 / 2 : ℝ) •
        (s.qw m ij • discreteGrad el (s.μw m) ij +
         discreteGrad el (fun kl ↦ s.μw m kl * s.qw m kl) ij -
         s.μw m ij • discreteGrad el (s.qw m) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxQw mesh β s f * (facetFluxMuw mesh s f - s.μw m f.nodeIdx))) +
      elemVecInner el w (fun ij ↦ (1 / 2 : ℝ) •
        (s.η m ij • discreteGrad el (s.T m) ij +
         discreteGrad el (fun kl ↦ s.T m kl * s.η m kl) ij -
         s.T m ij • discreteGrad el (s.η m) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        (w f.nodeIdx ⬝ᵥ mesh.facetNormal f) *
          (facetFluxEta mesh β s f * (facetFluxT mesh s f - s.T m f.nodeIdx))) = 0 :=
  hsol.1 m w

/-- Specialize the semi-discrete DG density equation (Eq. 53) to element `m` and test
scalar field `ϕ`. -/
theorem eval_dgDensity {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (m : Fin M) (ϕ : ScalarField2D P) :
    let el := mesh.elements m
    elemInner el ϕ (s.ρt m) +
      elemInner el ϕ (discreteDiv el (s.F m)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx * ((facetFluxF mesh s f - s.F m f.nodeIdx) ⬝ᵥ mesh.facetNormal f)) = 0 :=
  hsol.2.1 m ϕ

/-- Specialize the semi-discrete DG entropy equation (Eq. 54) to element `m` and test
scalar field `ϕ`. -/
theorem eval_dgEntropy {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (m : Fin M) (ϕ : ScalarField2D P) :
    let el := mesh.elements m
    elemInner el ϕ (s.ρηt m) +
      elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (s.η m ij * discreteDiv el (s.F m) ij +
         (s.F m ij ⬝ᵥ discreteGrad el (s.η m) ij) +
         discreteDiv el (fun kl ↦ s.η m kl • s.F m kl) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx *
          ((facetFluxEta mesh β s f • facetFluxF mesh s f - s.η m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0 :=
  hsol.2.2.1 m ϕ

/-- Specialize the semi-discrete DG water equation (Eq. 55) to element `m` and test
scalar field `ϕ`. -/
theorem eval_dgWater {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (m : Fin M) (ϕ : ScalarField2D P) :
    let el := mesh.elements m
    elemInner el ϕ (s.ρqwt m) +
      elemInner el ϕ (fun ij ↦ (1 / 2 : ℝ) *
        (s.qw m ij * discreteDiv el (s.F m) ij +
         (s.F m ij ⬝ᵥ discreteGrad el (s.qw m) ij) +
         discreteDiv el (fun kl ↦ s.qw m kl • s.F m kl) ij)) +
      elemBoundaryFacetSum mesh m (fun side node ↦
        let f : ElementFacet M P := ⟨m, side, node⟩
        ϕ f.nodeIdx *
          ((facetFluxQw mesh β s f • facetFluxF mesh s f - s.qw m f.nodeIdx • s.F m f.nodeIdx) ⬝ᵥ
            mesh.facetNormal f)) = 0 :=
  hsol.2.2.2.1 m ϕ

/-- Specialize the semi-discrete DG vorticity equation (Eq. 56) to element `m` and test
scalar field `ϕ`. -/
theorem eval_dgVorticity {M P : ℕ} {mesh : ConformingMesh2D M P} {α β γ : ℝ}
    {s : SemiDiscreteMoistDGState M P} (hsol : IsSemiDiscreteDGSolution mesh α β γ s)
    (m : Fin M) (ϕ : ScalarField2D P) :
    let el := mesh.elements m
    elemInner el ϕ (s.ω m) =
      elemInner el ϕ (discreteCurl el (s.v m)) +
        elemInner el ϕ (s.fCoriolis m) +
        elemBoundaryFacetSum mesh m (fun side node ↦
          let f : ElementFacet M P := ⟨m, side, node⟩
          ϕ f.nodeIdx * ((facetFluxV mesh s f - s.v m f.nodeIdx) ⬝ᵥ mesh.facetTangent f)) :=
  hsol.2.2.2.2 m ϕ

end SemiDiscreteFormulation

end Papers.arxiv_2411_07562
