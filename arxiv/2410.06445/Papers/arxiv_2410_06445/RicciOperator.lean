module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Allassane Kaboye, Mamadou Ciss, Abdoul
   Salam Diallo, "On a family of Einstein like Walker metrics", arXiv:2410.06445v1
   (arXiv:2410.06445), https://arxiv.org/abs/2410.06445v1,
   DOI: https://doi.org/10.22098/jfga.2025.16924.1150. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2410_06445.Curvature

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Ricci Operator, Characteristic Polynomial, Eigenvalues, and Diagonalizability of Walker Metrics

This module formalizes under standard Lean axioms the spectral theory and diagonalizability
criteria for the Ricci operator $Q$ of the four-dimensional Walker metric family $g_a$ on open
submanifolds $O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$, defined intrinsically by
$g_a(Q(X), Y) = \rho(X, Y)$.

## Main declarations

- `Papers.arxiv_2410_06445.walkerRicciOpMatrix`, `walkerRicciOpMatrix_def`,
  `walkerRicciOpMatrix_eq_walkerInvMatrix_mul`, `ricciOp_walkerMetric_coordField`,
  `toMatrix_ricciOp_walkerMetric`, and component theorems `toMatrix_ricciOp_0_0` through
  `toMatrix_ricciOp_3_3`:
  the block upper-triangular $4 \times 4$ coordinate matrix $\begin{pmatrix} A & B \\ 0 & A
  \end{pmatrix}$ of $Q$ in the coordinate frame $(\partial_1, \partial_2, \partial_3, \partial_4)$,
  together with all twelve potentially non-zero entries and all four vanishing lower-left entries.
- `Papers.arxiv_2410_06445.det_walkerRicciOpMatrix_sub_smul`,
  `det_ricciOp_walkerMetric_sub_smul`, `charpoly_walkerRicciOpMatrix`,
  `charpoly_ricciOp_walkerMetric`, `walkerRicciEigenvaluePlus`, `walkerRicciEigenvalueMinus`,
  `hasEigenvalue_ricciOp_walkerMetric_iff`, `hasEigenvalue_ricciOp_walkerMetric_iff_of_single`,
  `hasEigenvalue_ricciOp_walkerMetric_iff_of_two`,
  `rootMultiplicity_charpoly_ricciOp_plus_of_two`, and
  `rootMultiplicity_charpoly_ricciOp_minus_of_two`:
  the characteristic polynomial $[(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2]^2$ of
  $Q$, the single-eigenvalue characterization when $\rho_{13} = \rho_{24}$ and $\rho_{14} = 0$,
  and the repaired two-eigenvalue characterization with root multiplicity $2$ when
  $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$.
- `Papers.arxiv_2410_06445.counterexample_printed_eigenvalue_formula`:
  concrete witness on $O = \top$ with $a(x) = 2 x_1 x_2$ at $x = 0$ showing $\rho_{13} = 0$,
  $\rho_{24} = 0$, $\rho_{14} = 1 \neq 0$, true Ricci eigenvalues $\pm 1$, and failure of the
  printed formula omitting the factor $4$ before $\rho_{14}^2$.
- `Papers.arxiv_2410_06445.isDiagonalizable_tangentSpace_iff`,
  `isDiagonalizable_ricciOp_iff_matrix`, and `isDiagonalizable_ricciOp_iff_fin4_basis`:
  eigenbasis and coordinate-matrix equivalences for `Module.End.IsDiagonalizable` on the Walker
  Ricci operator $Q$.
- `Papers.arxiv_2410_06445.IsWalkerSingleEigenDiagRicci`, `IsWalkerSingleEigenDiagPDE`,
  `IsWalkerTwoEigenDiagRicci`, `IsWalkerRicciDiagPDE`,
  `isDiagonalizable_ricciOp_iff_single_ricci`, `isDiagonalizable_ricciOp_iff_single_pde`,
  `isDiagonalizable_ricciOp_iff_two_ricci`, `isDiagonalizable_ricciOp_iff_two_pde`,
  `isWalkerTwoEigenDiagRicci_iff_pde`, `IsWalkerSingleEigenDiagPDE.isWalkerTwoEigenDiagRicci`,
  `isDiagonalizable_ricciOp_walkerMetric_iff`,
  `ricciDiagPDE_of_isDiagonalizable_ricciOp`, `pderiv_eq_of_isDiagonalizable_ricciOp`,
  `forall_ricciDiagPDE_of_isDiagonalizable_ricciOp`, and
  `forall_pderiv_eq_of_isDiagonalizable_ricciOp`:
  complete single-eigenvalue and two-eigenvalue diagonalizability characterizations, equivalence
  between the Ricci-component and second-order PDE obstructions, and the necessary PDE system for
  diagonalizability of $Q$.
- `Papers.arxiv_2410_06445.isDiagonalizable_ricciOp_two_eigen_witness`,
  `not_isDiagonalizable_ricciOp_of_ricciDiagPDE_at_zero`, and
  `not_forall_isDiagonalizable_ricciOp_of_forall_ricciDiagPDE`:
  non-vacuity witness for the two-eigenvalue diagonalizable regime and pointwise and manifold-wide
  sharpness witnesses showing that the necessary PDE system does not suffice for diagonalizability.

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`):
- Section 2, `\label{eq25}` (lines 209–218): coordinate components $Q_{ij}$ of the Ricci operator.
- Section 2 (lines 219–224): characteristic polynomial
  $[(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2]^2$ and single-eigenvalue case
  $\lambda = \rho_{13} = \frac{1}{2} a_{11}$.
- Section 2, `\label{eq26}` (lines 224–231): single-eigenvalue diagonalizability conditions.
- Section 2 (lines 232–236): two-eigenvalue formula and multiplicity $2$.
- Section 2, `(2.7)` and `\label{eq28}` (lines 236–250): two-eigenvalue Ricci-component and
  second-order PDE diagonalizability conditions, and implication `(2.6) → (2.7)`.
- Section 2, Proposition 2.1 (lines 252–255): diagonalizability of $Q$ implies `\label{eq28}`.

## Formalization Notes

In `arXiv:2410.06445v1`, Section 2, line 234, the displayed formula for the eigenvalues of the
Ricci operator $Q$ in the case $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$ reads
$\lambda_\varepsilon = \frac{1}{2}(\rho_{13} + \rho_{24} +
\varepsilon \sqrt{(\rho_{13} - \rho_{24})^2 + \rho_{14}^2})$, omitting the factor $4$ before
$\rho_{14}^2$ in the discriminant of the quadratic $(\rho_{13} - \lambda)(\rho_{24} - \lambda) -
\rho_{14}^2 = 0$ from line 221. For $a(x) = 2 x_1 x_2$ on $O = \mathbb{R}^4$ at $x = 0$, one has
$\rho_{13} = \rho_{24} = 0$ and $\rho_{14} = 1 \neq 0$; the actual eigenvalues of $Q$ are $\pm 1$,
whereas the printed expression evaluates to $\pm \frac{1}{2}$, neither of which is an eigenvalue
(`counterexample_printed_eigenvalue_formula`). The sharp repaired eigenvalue characterization with
$4 \rho_{14}^2$ under the radical is proved in `hasEigenvalue_ricciOp_walkerMetric_iff_of_two`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Polynomial Set
  TopologicalSpace VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2410_06445

private theorem differentiableAt_of_contDiffOn {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-! ### 1. Coordinate matrix of the Ricci operator -/

private theorem walkerRicciEntry_eq_ricci {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    walkerRicciEntry a x.1 0 0 = 0 ∧
    walkerRicciEntry a x.1 0 1 = 0 ∧
    walkerRicciEntry a x.1 1 1 = 0 ∧
    walkerRicciEntry a x.1 0 2 = (1 / 2) * pderiv2 a 0 0 x.1 ∧
    walkerRicciEntry a x.1 0 3 = (1 / 2) * pderiv2 a 0 1 x.1 ∧
    walkerRicciEntry a x.1 1 2 = (1 / 2) * pderiv2 a 0 1 x.1 ∧
    walkerRicciEntry a x.1 1 3 = (1 / 2) * pderiv2 a 1 1 x.1 ∧
    walkerRicciEntry a x.1 2 2 = (1 / 2) * (pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 +
      a x.1 * pderiv2 a 1 1 x.1 - 2 * pderiv2 a 1 3 x.1) ∧
    walkerRicciEntry a x.1 2 3 =
      (1 / 2) * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 + pderiv2 a 1 2 x.1) ∧
    walkerRicciEntry a x.1 3 3 = (1 / 2) * (pderiv1 a 0 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 -
      2 * pderiv2 a 0 2 x.1 + a x.1 * pderiv2 a 1 1 x.1) := by
  simp only [← ricciTensor_walkerMetric_coordField O a ha x]
  exact ⟨ricciTensor_0_0 O a ha x, ricciTensor_0_1 O a ha x, ricciTensor_1_1 O a ha x,
    ricciTensor_0_2 O a ha x, ricciTensor_0_3 O a ha x, ricciTensor_1_2 O a ha x,
    ricciTensor_1_3 O a ha x, ricciTensor_2_2 O a ha x, ricciTensor_2_3 O a ha x,
    ricciTensor_3_3 O a ha x⟩

/-- Coordinate $4 \times 4$ matrix of the Ricci operator $Q$ of the Walker metric $g_a$ at $x$ with
respect to $(\partial_1, \partial_2, \partial_3, \partial_4)$, having block upper-triangular form
$\begin{pmatrix} A & B \\ 0 & A \end{pmatrix}$. -/
def walkerRicciOpMatrix (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r13 := walkerRicciEntry a x 0 2
  let r14 := walkerRicciEntry a x 0 3
  let r24 := walkerRicciEntry a x 1 3
  let r33 := walkerRicciEntry a x 2 2
  let r34 := walkerRicciEntry a x 2 3
  let r44 := walkerRicciEntry a x 3 3
  Matrix.of
    ![![r13, r14, r33 - a x * r13, r34 - a x * r14],
      ![r14, r24, r34 - a x * r14, r44 - a x * r24],
      ![0, 0, r13, r14],
      ![0, 0, r14, r24]]

/-- Definitional unfolding of `walkerRicciOpMatrix`. -/
theorem walkerRicciOpMatrix_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    walkerRicciOpMatrix a x =
      let r13 := walkerRicciEntry a x 0 2
      let r14 := walkerRicciEntry a x 0 3
      let r24 := walkerRicciEntry a x 1 3
      let r33 := walkerRicciEntry a x 2 2
      let r34 := walkerRicciEntry a x 2 3
      let r44 := walkerRicciEntry a x 3 3
      Matrix.of
        ![![r13, r14, r33 - a x * r13, r34 - a x * r14],
          ![r14, r24, r34 - a x * r14, r44 - a x * r24],
          ![0, 0, r13, r14],
          ![0, 0, r14, r24]] := by rfl

/-- Factorization of `walkerRicciOpMatrix` as `walkerInvMatrix (a x.1)` times the symmetric Ricci
matrix `Matrix.of (walkerRicciEntry a x.1)`. -/
theorem walkerRicciOpMatrix_eq_walkerInvMatrix_mul (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    walkerRicciOpMatrix a x.1 = walkerInvMatrix (a x.1) * Matrix.of (walkerRicciEntry a x.1) := by
  obtain ⟨h00, h01, h11, _, h03, h12, _, _, _, _⟩ := walkerRicciEntry_eq_ricci ha x
  have h10 : walkerRicciEntry a x.1 1 0 = 0 := by rw [walkerRicciEntry_comm, h01]
  have h20 : walkerRicciEntry a x.1 2 0 = walkerRicciEntry a x.1 0 2 := walkerRicciEntry_comm ..
  have h30 : walkerRicciEntry a x.1 3 0 = walkerRicciEntry a x.1 0 3 := walkerRicciEntry_comm ..
  have h21 : walkerRicciEntry a x.1 2 1 = walkerRicciEntry a x.1 0 3 := by
    rw [walkerRicciEntry_comm, h12, ← h03]
  have h31 : walkerRicciEntry a x.1 3 1 = walkerRicciEntry a x.1 1 3 := walkerRicciEntry_comm ..
  have h32 : walkerRicciEntry a x.1 3 2 = walkerRicciEntry a x.1 2 3 := walkerRicciEntry_comm ..
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerRicciOpMatrix_def, walkerInvMatrix_def, Matrix.mul_apply, Fin.sum_univ_four,
      h00, h01, h10, h11, h12, h03, h20, h30, h21, h31, h32] <;> ring

private theorem coordBasis_repr_sum_coordField (O : Opens (Fin 4 → ℝ)) (x : O)
    (f : Fin 4 → ℝ) (i : Fin 4) :
    (coordBasis O x).repr (∑ k : Fin 4, f k • coordField O k x) i = f i := by
  rw [Fin.sum_univ_four]; fin_cases i <;> simp

/-- **Action of the Ricci operator `ricciOp` of `walkerMetric` on coordinate vector fields**:
$Q(\partial_j) = \sum_i Q_{ij} \partial_i$. -/
theorem ricciOp_walkerMetric_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (j : Fin 4) :
    (walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x (coordField O j x) =
      ∑ i : Fin 4, walkerRicciOpMatrix a x.1 i j • coordField O i x := by
  let g := walkerMetric O a ha
  let cov := g.leviCivitaConnection
  let lhs := g.ricciOp cov x (coordField O j x)
  let rhs := ∑ i : Fin 4, walkerRicciOpMatrix a x.1 i j • coordField O i x
  suffices h : ∀ k : Fin 4, g x lhs (coordField O k x) = g x rhs (coordField O k x) by
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 (lhs - rhs) fun w ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, eq_sum_coordField O x w, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.map_sub, sub_apply, h k, sub_self, smul_zero]
  intro k
  obtain ⟨h00, h01, h11, _, h03, h12, _, _, _, _⟩ := walkerRicciEntry_eq_ricci ha x
  have h10 : walkerRicciEntry a x.1 1 0 = 0 := by rw [walkerRicciEntry_comm, h01]
  have h20 : walkerRicciEntry a x.1 2 0 = walkerRicciEntry a x.1 0 2 := walkerRicciEntry_comm ..
  have h30 : walkerRicciEntry a x.1 3 0 = walkerRicciEntry a x.1 0 3 := walkerRicciEntry_comm ..
  have h21 : walkerRicciEntry a x.1 2 1 = walkerRicciEntry a x.1 0 3 := by
    rw [walkerRicciEntry_comm, h12, ← h03]
  have h31 : walkerRicciEntry a x.1 3 1 = walkerRicciEntry a x.1 1 3 := walkerRicciEntry_comm ..
  have h32 : walkerRicciEntry a x.1 3 2 = walkerRicciEntry a x.1 2 3 := walkerRicciEntry_comm ..
  have hlhs : g x lhs (coordField O k x) = walkerRicciEntry a x.1 j k := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_ricciOp_apply,
      ricciTensor_walkerMetric_coordField]
  rw [hlhs]
  simp only [rhs, g, map_sum, sum_apply, map_smul, smul_apply, walkerMetric_coordField, smul_eq_mul]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, walkerRicciOpMatrix_def, walkerGramMatrix_def,
      h00, h01, h10, h11, h12, h03, h20, h30, h21, h31, h32] <;> ring

/-- **Coordinate matrix representation of `ricciOp` for `walkerMetric`** in `coordBasis O x`. -/
@[simp]
theorem toMatrix_ricciOp_walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) =
      walkerRicciOpMatrix a x.1 := by
  ext i j
  rw [LinearMap.toMatrix_apply, coordBasis_apply, ricciOp_walkerMetric_coordField,
    coordBasis_repr_sum_coordField]

/-- Component $Q_{11} = \rho_{13}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_0_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 0 0 =
      walkerRicciEntry a x.1 0 2 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{12} = \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 0 1 =
      walkerRicciEntry a x.1 0 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{13} = \rho_{33} - a \rho_{13}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 0 2 =
      walkerRicciEntry a x.1 2 2 - a x.1 * walkerRicciEntry a x.1 0 2 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{14} = \rho_{34} - a \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 0 3 =
      walkerRicciEntry a x.1 2 3 - a x.1 * walkerRicciEntry a x.1 0 3 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{21} = \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_1_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 1 0 =
      walkerRicciEntry a x.1 0 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{22} = \rho_{24}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_1_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 1 1 =
      walkerRicciEntry a x.1 1 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{23} = \rho_{34} - a \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 1 2 =
      walkerRicciEntry a x.1 2 3 - a x.1 * walkerRicciEntry a x.1 0 3 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{24} = \rho_{44} - a \rho_{24}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 1 3 =
      walkerRicciEntry a x.1 3 3 - a x.1 * walkerRicciEntry a x.1 1 3 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Vanishing lower-left component $Q_{31} = 0$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_2_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 2 0 = 0 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Vanishing lower-left component $Q_{32} = 0$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_2_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 2 1 = 0 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{33} = \rho_{13}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 2 2 =
      walkerRicciEntry a x.1 0 2 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{34} = \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 2 3 =
      walkerRicciEntry a x.1 0 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Vanishing lower-left component $Q_{41} = 0$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_3_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 3 0 = 0 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Vanishing lower-left component $Q_{42} = 0$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_3_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 3 1 = 0 := by
  rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{43} = \rho_{14}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_3_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 3 2 =
      walkerRicciEntry a x.1 0 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-- Component $Q_{44} = \rho_{24}$ of the Ricci operator of $g_a$. -/
theorem toMatrix_ricciOp_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    LinearMap.toMatrix (coordBasis O x) (coordBasis O x)
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) 3 3 =
      walkerRicciEntry a x.1 1 3 := by rw [toMatrix_ricciOp_walkerMetric]; rfl

/-! ### 2. Characteristic polynomial, eigenvalues, and source discrepancy witness -/

private theorem det_blockUpper4 {R : Type*} [CommRing R] (a11 a12 a21 a22 b11 b12 b21 b22 : R) :
    (Matrix.of
      ![![a11, a12, b11, b12], ![a21, a22, b21, b22],
        ![0, 0, a11, a12], ![0, 0, a21, a22]]).det =
      (a11 * a22 - a12 * a21) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
    Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.lt_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.det_fin_two]
  norm_num
  ring

/-- Determinant of `walkerRicciOpMatrix a x - μ • 1`:
$\det(Q - \mu I) = [(\rho_{13} - \mu)(\rho_{24} - \mu) - \rho_{14}^2]^2$. -/
theorem det_walkerRicciOpMatrix_sub_smul (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (μ : ℝ) :
    (walkerRicciOpMatrix a x - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      ((walkerRicciEntry a x 0 2 - μ) * (walkerRicciEntry a x 1 3 - μ) -
        walkerRicciEntry a x 0 3 ^ 2) ^ 2 := by
  have hmat :
      walkerRicciOpMatrix a x - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.of
          ![![walkerRicciEntry a x 0 2 - μ, walkerRicciEntry a x 0 3,
              walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2,
              walkerRicciEntry a x 2 3 - a x * walkerRicciEntry a x 0 3],
            ![walkerRicciEntry a x 0 3, walkerRicciEntry a x 1 3 - μ,
              walkerRicciEntry a x 2 3 - a x * walkerRicciEntry a x 0 3,
              walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 1 3],
            ![0, 0, walkerRicciEntry a x 0 2 - μ, walkerRicciEntry a x 0 3],
            ![0, 0, walkerRicciEntry a x 0 3, walkerRicciEntry a x 1 3 - μ]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [walkerRicciOpMatrix_def]
  rw [hmat, det_blockUpper4]; ring

/-- Intrinsic determinant of $Q - \mu \mathrm{Id}$ for the Ricci operator of `walkerMetric`. -/
theorem det_ricciOp_walkerMetric_sub_smul (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (μ : ℝ) :
    LinearMap.det
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x -
          μ • LinearMap.id) =
      ((walkerRicciEntry a x.1 0 2 - μ) * (walkerRicciEntry a x.1 1 3 - μ) -
        walkerRicciEntry a x.1 0 3 ^ 2) ^ 2 := by
  rw [← LinearMap.det_toMatrix (coordBasis O x), map_sub, map_smul, LinearMap.toMatrix_id,
    toMatrix_ricciOp_walkerMetric, det_walkerRicciOpMatrix_sub_smul]

/-- Characteristic polynomial of `walkerRicciOpMatrix a x`. -/
theorem charpoly_walkerRicciOpMatrix (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    (walkerRicciOpMatrix a x).charpoly =
      ((C (walkerRicciEntry a x 0 2) - X) * (C (walkerRicciEntry a x 1 3) - X) -
        C (walkerRicciEntry a x 0 3 ^ 2)) ^ 2 := by
  have hcm :
      Matrix.charmatrix (walkerRicciOpMatrix a x) =
        Matrix.of
          ![![X - C (walkerRicciEntry a x 0 2), -C (walkerRicciEntry a x 0 3),
              -C (walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2),
              -C (walkerRicciEntry a x 2 3 - a x * walkerRicciEntry a x 0 3)],
            ![-C (walkerRicciEntry a x 0 3), X - C (walkerRicciEntry a x 1 3),
              -C (walkerRicciEntry a x 2 3 - a x * walkerRicciEntry a x 0 3),
              -C (walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 1 3)],
            ![0, 0, X - C (walkerRicciEntry a x 0 2), -C (walkerRicciEntry a x 0 3)],
            ![0, 0, -C (walkerRicciEntry a x 0 3), X - C (walkerRicciEntry a x 1 3)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [walkerRicciOpMatrix_def]
  change (Matrix.charmatrix (walkerRicciOpMatrix a x)).det = _
  rw [hcm, det_blockUpper4]; simp only [map_pow]; ring

/-- **Characteristic polynomial of the Ricci operator of `walkerMetric`**:
$\chi_Q(\lambda) = [(\rho_{13} - \lambda)(\rho_{24} - \lambda) - \rho_{14}^2]^2$. -/
theorem charpoly_ricciOp_walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly =
      ((C (walkerRicciEntry a x.1 0 2) - X) * (C (walkerRicciEntry a x.1 1 3) - X) -
        C (walkerRicciEntry a x.1 0 3 ^ 2)) ^ 2 := by
  rw [← LinearMap.charpoly_toMatrix _ (coordBasis O x), toMatrix_ricciOp_walkerMetric,
    charpoly_walkerRicciOpMatrix]

/-- Upper eigenvalue $\lambda_+$ of the Ricci operator of $g_a$ at $x$:
$\frac{1}{2}\bigl(\rho_{13} + \rho_{24} + \sqrt{(\rho_{13} - \rho_{24})^2 + 4\rho_{14}^2}\bigr)$. -/
def walkerRicciEigenvaluePlus (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 +
    Real.sqrt ((walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
      4 * walkerRicciEntry a x 0 3 ^ 2)) / 2

/-- Lower eigenvalue $\lambda_-$ of the Ricci operator of $g_a$ at $x$:
$\frac{1}{2}\bigl(\rho_{13} + \rho_{24} - \sqrt{(\rho_{13} - \rho_{24})^2 + 4\rho_{14}^2}\bigr)$. -/
def walkerRicciEigenvalueMinus (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 -
    Real.sqrt ((walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
      4 * walkerRicciEntry a x 0 3 ^ 2)) / 2

/-- Definitional unfolding of `walkerRicciEigenvaluePlus`. -/
theorem walkerRicciEigenvaluePlus_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    walkerRicciEigenvaluePlus a x =
      (walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 +
        Real.sqrt ((walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
          4 * walkerRicciEntry a x 0 3 ^ 2)) / 2 := by rfl

/-- Definitional unfolding of `walkerRicciEigenvalueMinus`. -/
theorem walkerRicciEigenvalueMinus_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    walkerRicciEigenvalueMinus a x =
      (walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 -
        Real.sqrt ((walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
          4 * walkerRicciEntry a x 0 3 ^ 2)) / 2 := by rfl

/-- Trace Vieta identity $\lambda_+ + \lambda_- = \rho_{13} + \rho_{24}$. -/
theorem walkerRicciEigenvaluePlus_add_minus (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    walkerRicciEigenvaluePlus a x + walkerRicciEigenvalueMinus a x =
      walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 := by
  rw [walkerRicciEigenvaluePlus_def, walkerRicciEigenvalueMinus_def]; ring

/-- Determinant Vieta identity $\lambda_+ \lambda_- = \rho_{13} \rho_{24} - \rho_{14}^2$. -/
theorem walkerRicciEigenvaluePlus_mul_minus (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    walkerRicciEigenvaluePlus a x * walkerRicciEigenvalueMinus a x =
      walkerRicciEntry a x 0 2 * walkerRicciEntry a x 1 3 - walkerRicciEntry a x 0 3 ^ 2 := by
  rw [walkerRicciEigenvaluePlus_def, walkerRicciEigenvalueMinus_def]
  set d := (walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
    4 * walkerRicciEntry a x 0 3 ^ 2
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
  calc
    ((walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 + Real.sqrt d) / 2) *
        ((walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3 - Real.sqrt d) / 2) =
      ((walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3) ^ 2 - Real.sqrt d ^ 2) / 4 := by ring
    _ = ((walkerRicciEntry a x 0 2 + walkerRicciEntry a x 1 3) ^ 2 - d) / 4 := by rw [hsq]
    _ = walkerRicciEntry a x 0 2 * walkerRicciEntry a x 1 3 -
        walkerRicciEntry a x 0 3 ^ 2 := by dsimp [d]; ring

/-- Complete linear factorization of `(ricciOp x).charpoly` over $\mathbb{R}$:
$\chi_Q(X) = (X - \lambda_+)^2 (X - \lambda_-)^2$. -/
theorem charpoly_ricciOp_walkerMetric_factored (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly =
      (X - C (walkerRicciEigenvaluePlus a x.1)) ^ 2 *
        (X - C (walkerRicciEigenvalueMinus a x.1)) ^ 2 := by
  rw [charpoly_ricciOp_walkerMetric]
  have hsum : C (walkerRicciEntry a x.1 0 2) + C (walkerRicciEntry a x.1 1 3) =
      C (walkerRicciEigenvaluePlus a x.1) + C (walkerRicciEigenvalueMinus a x.1) := by
    rw [← map_add, ← map_add, walkerRicciEigenvaluePlus_add_minus]
  have hprod : C (walkerRicciEntry a x.1 0 2) * C (walkerRicciEntry a x.1 1 3) -
      C (walkerRicciEntry a x.1 0 3 ^ 2) =
      C (walkerRicciEigenvaluePlus a x.1) * C (walkerRicciEigenvalueMinus a x.1) := by
    rw [← map_mul, ← map_sub, ← map_mul, walkerRicciEigenvaluePlus_mul_minus]
  have hquad : (C (walkerRicciEntry a x.1 0 2) - X) * (C (walkerRicciEntry a x.1 1 3) - X) -
      C (walkerRicciEntry a x.1 0 3 ^ 2) =
      (X - C (walkerRicciEigenvaluePlus a x.1)) * (X - C (walkerRicciEigenvalueMinus a x.1)) := by
    calc
      (C (walkerRicciEntry a x.1 0 2) - X) * (C (walkerRicciEntry a x.1 1 3) - X) -
          C (walkerRicciEntry a x.1 0 3 ^ 2) =
        X ^ 2 - (C (walkerRicciEntry a x.1 0 2) + C (walkerRicciEntry a x.1 1 3)) * X +
          (C (walkerRicciEntry a x.1 0 2) * C (walkerRicciEntry a x.1 1 3) -
            C (walkerRicciEntry a x.1 0 3 ^ 2)) := by ring
      _ = (X - C (walkerRicciEigenvaluePlus a x.1)) *
          (X - C (walkerRicciEigenvalueMinus a x.1)) := by rw [hsum, hprod]; ring
  rw [hquad, mul_pow]

/-- Unconditional eigenvalue characterization of `ricciOp` via `walkerRicciEigenvaluePlus` and
`walkerRicciEigenvalueMinus`. -/
theorem hasEigenvalue_ricciOp_walkerMetric_iff (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (μ : ℝ) :
    Module.End.HasEigenvalue
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) μ ↔
      μ = walkerRicciEigenvaluePlus a x.1 ∨ μ = walkerRicciEigenvalueMinus a x.1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_ricciOp_walkerMetric_factored]
  simp [IsRoot.def, sub_eq_zero]

/-- In the single-eigenvalue regime $\rho_{13} = \rho_{24}$ and $\rho_{14} = 0$, the characteristic
polynomial of $Q$ is $(X - \rho_{13})^4$. -/
theorem charpoly_ricciOp_walkerMetric_of_single (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) :
    ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly =
      (X - C (walkerRicciEntry a x.1 0 2)) ^ 4 := by
  rw [charpoly_ricciOp_walkerMetric, ← h13, h14]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, sub_zero]; ring

/-- **Single-eigenvalue characterization**: when $\rho_{13} = \rho_{24}$ and $\rho_{14} = 0$,
$\rho_{13}$ is the unique eigenvalue of $Q$. -/
theorem hasEigenvalue_ricciOp_walkerMetric_iff_of_single (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) (μ : ℝ) :
    Module.End.HasEigenvalue
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) μ ↔
      μ = walkerRicciEntry a x.1 0 2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_ricciOp_walkerMetric_of_single O a ha x h13 h14]
  simp [IsRoot.def, sub_eq_zero]

/-- **Single-eigenvalue characterization in terms of $a_{11}$**: when $\rho_{13} = \rho_{24}$ and
$\rho_{14} = 0$, $\frac{1}{2} a_{11}$ is the unique eigenvalue of $Q$. -/
theorem hasEigenvalue_ricciOp_walkerMetric_iff_pderiv2_of_single (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) (μ : ℝ) :
    Module.End.HasEigenvalue
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) μ ↔
      μ = (1 / 2) * pderiv2 a 0 0 x.1 := by
  rw [hasEigenvalue_ricciOp_walkerMetric_iff_of_single O a ha x h13 h14 μ,
    ← ricciTensor_walkerMetric_coordField O a ha x 0 2, ricciTensor_0_2]

/-- In the single-eigenvalue regime, $\rho_{13}$ has algebraic multiplicity $4$ in `Q.charpoly`. -/
theorem rootMultiplicity_charpoly_ricciOp_of_single (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) :
    Polynomial.rootMultiplicity (walkerRicciEntry a x.1 0 2)
      (((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly) =
      4 := by
  rw [charpoly_ricciOp_walkerMetric_of_single O a ha x h13 h14,
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- When $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$, the two Ricci eigenvalues $\lambda_+$
and $\lambda_-$ are strictly distinct. -/
theorem walkerRicciEigenvaluePlus_ne_minus {a : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h : walkerRicciEntry a x 0 2 ≠ walkerRicciEntry a x 1 3 ∨ walkerRicciEntry a x 0 3 ≠ 0) :
    walkerRicciEigenvaluePlus a x ≠ walkerRicciEigenvalueMinus a x := by
  have hpos : 0 < (walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3) ^ 2 +
      4 * walkerRicciEntry a x 0 3 ^ 2 := by
    rcases h with hne | hne
    · have hsub : walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3 ≠ 0 := sub_ne_zero.mpr hne
      positivity
    · positivity
  have hsqrt := Real.sqrt_pos.mpr hpos
  rw [walkerRicciEigenvaluePlus_def, walkerRicciEigenvalueMinus_def]; linarith

/-- **Sharp two-eigenvalue characterization**: when $\rho_{13} \neq \rho_{24}$ or
$\rho_{14} \neq 0$, `walkerRicciEigenvaluePlus` and `walkerRicciEigenvalueMinus` are distinct and
are precisely the eigenvalues of $Q$ (with $4\rho_{14}^2$ under the square root). -/
theorem hasEigenvalue_ricciOp_walkerMetric_iff_of_two (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
      walkerRicciEntry a x.1 0 3 ≠ 0) (μ : ℝ) :
    walkerRicciEigenvaluePlus a x.1 ≠ walkerRicciEigenvalueMinus a x.1 ∧
      (Module.End.HasEigenvalue
          ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) μ ↔
        μ = (walkerRicciEntry a x.1 0 2 + walkerRicciEntry a x.1 1 3 +
              Real.sqrt ((walkerRicciEntry a x.1 0 2 - walkerRicciEntry a x.1 1 3) ^ 2 +
                4 * walkerRicciEntry a x.1 0 3 ^ 2)) / 2 ∨
          μ = (walkerRicciEntry a x.1 0 2 + walkerRicciEntry a x.1 1 3 -
                Real.sqrt ((walkerRicciEntry a x.1 0 2 - walkerRicciEntry a x.1 1 3) ^ 2 +
                  4 * walkerRicciEntry a x.1 0 3 ^ 2)) / 2) :=
  ⟨walkerRicciEigenvaluePlus_ne_minus h,
    by rw [← walkerRicciEigenvaluePlus_def, ← walkerRicciEigenvalueMinus_def,
      hasEigenvalue_ricciOp_walkerMetric_iff O a ha x μ]⟩

/-- When $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$, the upper eigenvalue $\lambda_+$ has
root multiplicity $2$ in `(ricciOp x).charpoly`. -/
theorem rootMultiplicity_charpoly_ricciOp_plus_of_two (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
      walkerRicciEntry a x.1 0 3 ≠ 0) :
    Polynomial.rootMultiplicity (walkerRicciEigenvaluePlus a x.1)
      (((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly) =
      2 := by
  have hne := walkerRicciEigenvaluePlus_ne_minus h
  have hp : ((X - C (walkerRicciEigenvaluePlus a x.1)) ^ 2 *
      (X - C (walkerRicciEigenvalueMinus a x.1)) ^ 2 : ℝ[X]) ≠ 0 :=
    ((monic_X_sub_C _).pow 2 |>.mul ((monic_X_sub_C _).pow 2)).ne_zero
  have hnr : ¬ ((X - C (walkerRicciEigenvalueMinus a x.1)) ^ 2).IsRoot
      (walkerRicciEigenvaluePlus a x.1) := by simp [IsRoot.def, sub_eq_zero, hne]
  rw [charpoly_ricciOp_walkerMetric_factored, Polynomial.rootMultiplicity_mul hp,
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hnr, add_zero]

/-- When $\rho_{13} \neq \rho_{24}$ or $\rho_{14} \neq 0$, the lower eigenvalue $\lambda_-$ has
root multiplicity $2$ in `(ricciOp x).charpoly`. -/
theorem rootMultiplicity_charpoly_ricciOp_minus_of_two (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
      walkerRicciEntry a x.1 0 3 ≠ 0) :
    Polynomial.rootMultiplicity (walkerRicciEigenvalueMinus a x.1)
      (((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x).charpoly) =
      2 := by
  have hne := (walkerRicciEigenvaluePlus_ne_minus h).symm
  have hp : ((X - C (walkerRicciEigenvaluePlus a x.1)) ^ 2 *
      (X - C (walkerRicciEigenvalueMinus a x.1)) ^ 2 : ℝ[X]) ≠ 0 :=
    ((monic_X_sub_C _).pow 2 |>.mul ((monic_X_sub_C _).pow 2)).ne_zero
  have hnr : ¬ ((X - C (walkerRicciEigenvaluePlus a x.1)) ^ 2).IsRoot
      (walkerRicciEigenvalueMinus a x.1) := by simp [IsRoot.def, sub_eq_zero, hne]
  rw [charpoly_ricciOp_walkerMetric_factored, Polynomial.rootMultiplicity_mul hp,
    Polynomial.rootMultiplicity_eq_zero hnr, Polynomial.rootMultiplicity_X_sub_C_pow, zero_add]

private theorem pderiv_two_mul_x0_x1 :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ 2 * x 0 * x 1
    (∀ y, pderiv1 a 0 y = 2 * y 1) ∧ (∀ y, pderiv1 a 1 y = 2 * y 0) ∧
    (∀ y, pderiv2 a 0 0 y = 0) ∧ (∀ y, pderiv2 a 0 1 y = 2) ∧
    (∀ y, pderiv2 a 0 2 y = 0) ∧ (∀ y, pderiv2 a 0 3 y = 0) ∧
    (∀ y, pderiv2 a 1 1 y = 0) ∧ (∀ y, pderiv2 a 1 2 y = 0) ∧
    (∀ y, pderiv2 a 1 3 y = 0) := by
  intro a
  have hd0 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ 2 * z 0) y :=
    (differentiableAt_const 2).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hd1 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  have hp0 : ∀ y, pderiv1 a 0 y = 2 * y 1 := fun y ↦ by
    dsimp [a]; rw [pderiv1_mul (hd0 y) (hd1 y), pderiv1_smul, pderiv1_coord_self,
      pderiv1_coord_ne (by decide)]; ring
  have hp1 : ∀ y, pderiv1 a 1 y = 2 * y 0 := fun y ↦ by
    dsimp [a]; rw [pderiv1_mul (hd0 y) (hd1 y), pderiv1_smul, pderiv1_coord_ne (by decide),
      pderiv1_coord_self]; ring
  exact ⟨hp0, hp1,
    fun y ↦ by rw [pderiv2_apply, funext hp0, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero],
    fun y ↦ by rw [pderiv2_apply, funext hp0, pderiv1_smul, pderiv1_coord_self, mul_one],
    fun y ↦ by rw [pderiv2_apply, funext hp0, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero],
    fun y ↦ by rw [pderiv2_apply, funext hp0, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero],
    fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero],
    fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero],
    fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_smul, pderiv1_coord_ne (by decide), mul_zero]⟩

/-- **Counterexample to the radical omitting the factor $4$**: on $O = \top$ with smooth
$a(x) = 2 x_1 x_2$ at $x = 0$, one has $\rho_{13} = 0$, $\rho_{24} = 0$, and
$\rho_{14} = 1 \neq 0$; the eigenvalues of `ricciOp` at $0$ are $1$ and $-1$, whereas
$\frac{1}{2}(\rho_{13} + \rho_{24} + \varepsilon \sqrt{(\rho_{13} - \rho_{24})^2 + \rho_{14}^2})$
for $\varepsilon \in \{1, -1\}$ evaluates to $\pm \frac{1}{2}$ and is not an eigenvalue. -/
theorem counterexample_printed_eigenvalue_formula :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ 2 * x 0 * x 1
    have ha : ContDiff ℝ ∞ a :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
    let p0 : (⊤ : Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
    let Q := (walkerMetricUniv a ha).ricciOp (walkerMetricUniv a ha).leviCivitaConnection p0
    walkerRicciEntry a p0.1 0 2 = 0 ∧
    walkerRicciEntry a p0.1 1 3 = 0 ∧
    walkerRicciEntry a p0.1 0 3 = 1 ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue Q μ ↔ μ = 1 ∨ μ = -1) ∧
    (∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ¬ Module.End.HasEigenvalue Q
        ((walkerRicciEntry a p0.1 0 2 + walkerRicciEntry a p0.1 1 3 +
          ε * Real.sqrt ((walkerRicciEntry a p0.1 0 2 - walkerRicciEntry a p0.1 1 3) ^ 2 +
            walkerRicciEntry a p0.1 0 3 ^ 2)) / 2)) := by
  intro a ha p0 Q
  obtain ⟨_, _, hp00, hp01, _, _, hp11, _, _⟩ := pderiv_two_mul_x0_x1
  obtain ⟨_, _, _, e02, e03, _, e13, _, _, _⟩ := walkerRicciEntry_eq_ricci ha.contDiffOn p0
  have hr13 : walkerRicciEntry a p0.1 0 2 = 0 := by rw [e02, hp00]; ring
  have hr24 : walkerRicciEntry a p0.1 1 3 = 0 := by rw [e13, hp11]; ring
  have hr14 : walkerRicciEntry a p0.1 0 3 = 1 := by rw [e03, hp01]; ring
  have hplus : walkerRicciEigenvaluePlus a p0.1 = 1 := by
    rw [walkerRicciEigenvaluePlus_def, hr13, hr24, hr14]; norm_num
  have hminus : walkerRicciEigenvalueMinus a p0.1 = -1 := by
    rw [walkerRicciEigenvalueMinus_def, hr13, hr24, hr14]; norm_num
  have heig : ∀ μ : ℝ, Module.End.HasEigenvalue Q μ ↔ μ = 1 ∨ μ = -1 := fun μ ↦ by
    dsimp only [Q]
    rw [walkerMetricUniv_def, hasEigenvalue_ricciOp_walkerMetric_iff ⊤ a ha.contDiffOn p0 μ,
      hplus, hminus]
  refine ⟨hr13, hr24, hr14, heig, fun ε hε ↦ ?_⟩
  rw [heig, hr13, hr24, hr14]
  rcases hε with rfl | rfl <;> norm_num

/-! ### 3. Coordinate-matrix and eigenbasis bridges for `Module.End.IsDiagonalizable` -/

private theorem toLin'_toMatrix_eq_conj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b₀ : Module.Basis (Fin 4) ℝ V) (L : Module.End ℝ V) :
    Matrix.toLin' (LinearMap.toMatrix b₀ b₀ L) = b₀.equivFun.conj L := by
  apply LinearMap.ext; intro u
  have hmv := LinearMap.toMatrix_mulVec_repr b₀ b₀ L (b₀.equivFun.symm u)
  have hrepr : (b₀.repr (b₀.equivFun.symm u) : Fin 4 → ℝ) = u :=
    b₀.equivFun.apply_symm_apply u
  rw [hrepr] at hmv
  simpa [Matrix.toLin'_apply, LinearEquiv.conj_apply_apply, b₀.equivFun_apply] using hmv

private theorem isDiagonalizable_iff_toMatrix_fin4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b₀ : Module.Basis (Fin 4) ℝ V) (L : Module.End ℝ V) :
    Module.End.IsDiagonalizable L ↔ (LinearMap.toMatrix b₀ b₀ L).IsDiagonalizable := by
  rw [Matrix.isDiagonalizable_iff_isDiagonalizable_toLin', toLin'_toMatrix_eq_conj,
    LinearEquiv.isDiagonalizable_conj_iff]

/-- On `TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x`, `Module.End.IsDiagonalizable L` is equivalent to the
existence of a `Fin 4`-indexed basis of eigenvectors. -/
theorem isDiagonalizable_tangentSpace_iff (O : Opens (Fin 4 → ℝ)) (x : O)
    (L : Module.End ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)) :
    Module.End.IsDiagonalizable L ↔
      ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
        ∀ i : Fin 4, ∃ μ : ℝ, L (b i) = μ • b i := by
  let bf := coordBasis O x
  constructor
  · intro hdiag
    obtain ⟨b, d, hd⟩ := Matrix.isDiagonalizable_iff_exists_basis.mp
      ((isDiagonalizable_iff_toMatrix_fin4 bf L).mp hdiag)
    refine ⟨b.map bf.equivFun.symm, fun i ↦ ⟨d i, ?_⟩⟩
    apply bf.equivFun.injective
    have hrepr : (bf.repr (bf.equivFun.symm (b i)) : Fin 4 → ℝ) = b i :=
      bf.equivFun.apply_symm_apply _
    have hmul : (LinearMap.toMatrix bf bf L) *ᵥ b i =
        bf.equivFun (L (bf.equivFun.symm (b i))) := by
      conv_lhs => rw [← hrepr]
      rw [LinearMap.toMatrix_mulVec_repr, bf.equivFun_apply]
    rw [Module.Basis.map_apply, ← hmul, hd i, map_smul, LinearEquiv.apply_symm_apply]
  · rintro ⟨b, hb⟩
    choose d hd using hb
    exact b.isDiagonalizable_of_apply_eq_smul hd

/-- Diagonalizability of `ricciOp` at $x \in O$ is equivalent to matrix similarity
diagonalizability of `walkerRicciOpMatrix a x.1`. -/
theorem isDiagonalizable_ricciOp_iff_matrix (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      (walkerRicciOpMatrix a x.1).IsDiagonalizable := by
  rw [isDiagonalizable_iff_toMatrix_fin4 (coordBasis O x), toMatrix_ricciOp_walkerMetric]

/-- Diagonalizability of `ricciOp` at $x \in O$ is equivalent to the existence of a `Fin 4`
eigenbasis of `walkerRicciOpMatrix a x.1` in `Fin 4 → ℝ`. -/
theorem isDiagonalizable_ricciOp_iff_fin4_basis (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      ∃ b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ),
        ∀ i : Fin 4, ∃ μ : ℝ, (walkerRicciOpMatrix a x.1) *ᵥ b i = μ • b i := by
  rw [isDiagonalizable_ricciOp_iff_matrix, Matrix.isDiagonalizable_iff_exists_basis]
  exact ⟨fun ⟨b, d, hd⟩ ↦ ⟨b, fun i ↦ ⟨d i, hd i⟩⟩,
    fun ⟨b, hb⟩ ↦ by choose d hd using hb; exact ⟨b, d, hd⟩⟩

private theorem isDiagonalizable_iff_eq_smul_id_of_single_eigenvalue {V : Type*}
    [AddCommGroup V] [Module ℝ V] (L : Module.End ℝ V) (μ₀ : ℝ)
    (heig : ∀ μ : ℝ, Module.End.HasEigenvalue L μ → μ = μ₀) :
    Module.End.IsDiagonalizable L ↔ L = μ₀ • LinearMap.id := by
  constructor
  · intro hdiag
    have hle : (⨆ μ : ℝ, Module.End.eigenspace L μ) ≤ Module.End.eigenspace L μ₀ := by
      refine iSup_le fun μ v hv ↦ ?_
      by_cases hv0 : v = 0
      · rw [hv0]; exact Submodule.zero_mem _
      · rwa [heig μ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)] at hv
    rw [Module.End.isDiagonalizable_iff.mp hdiag, top_le_iff] at hle
    ext v
    have hv : v ∈ Module.End.eigenspace L μ₀ := hle ▸ trivial
    simpa [Module.End.mem_eigenspace_iff] using hv
  · rintro rfl
    exact (Module.End.isDiagonalizable_id (R := ℝ) (V := V)).smul μ₀

private theorem isDiagonalizable_iff_comp_eq_zero_of_two_eigenvalues {V : Type*}
    [AddCommGroup V] [Module ℝ V] (L : Module.End ℝ V) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (heig : ∀ μ : ℝ, Module.End.HasEigenvalue L μ → μ = μ₁ ∨ μ = μ₂) :
    Module.End.IsDiagonalizable L ↔
      (L - μ₁ • (LinearMap.id : V →ₗ[ℝ] V)).comp (L - μ₂ • (LinearMap.id : V →ₗ[ℝ] V)) = 0 := by
  constructor
  · intro hdiag
    let f := (L - μ₁ • (LinearMap.id : V →ₗ[ℝ] V)).comp (L - μ₂ • (LinearMap.id : V →ₗ[ℝ] V))
    have hle : (⨆ μ : ℝ, Module.End.eigenspace L μ) ≤ LinearMap.ker f := by
      refine iSup_le fun μ v hv ↦ ?_
      by_cases hv0 : v = 0
      · rw [hv0]; exact Submodule.zero_mem _
      · have hμ := Module.End.mem_eigenspace_iff.mp hv
        have hhas : Module.End.HasEigenvalue L μ :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩
        rw [LinearMap.mem_ker]
        dsimp only [f]
        have hs1 : (L - μ₂ • (LinearMap.id : V →ₗ[ℝ] V)) v = (μ - μ₂) • v := by
          rw [LinearMap.sub_apply, hμ, LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul]
        rw [LinearMap.comp_apply, hs1, map_smul, LinearMap.sub_apply, hμ,
          LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul, smul_smul]
        rcases heig μ hhas with rfl | rfl <;> simp
    rw [Module.End.isDiagonalizable_iff.mp hdiag, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
  · intro hcomp
    rw [Module.End.isDiagonalizable_iff, eq_top_iff]
    intro v _
    have hsub1 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsub2 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    let v₁ : V := (μ₁ - μ₂)⁻¹ • (L v - μ₂ • v)
    let v₂ : V := (μ₂ - μ₁)⁻¹ • (L v - μ₁ • v)
    have hvsum : v₁ + v₂ = v := by
      have hneg : (μ₁ - μ₂) * (μ₂ - μ₁)⁻¹ = -1 := by
        rw [show μ₁ - μ₂ = -(μ₂ - μ₁) by ring, neg_mul, mul_inv_cancel₀ hsub2]
      have hlin : (μ₁ - μ₂) • (v₁ + v₂) = (μ₁ - μ₂) • v := by
        dsimp only [v₁, v₂]
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hsub1, hneg, one_smul, neg_one_smul,
          ← sub_eq_add_neg, sub_sub_sub_cancel_left, sub_smul]
      exact smul_right_injective V hsub1 hlin
    have h0 : L (L v - μ₂ • v) - μ₁ • (L v - μ₂ • v) = 0 := by
      simpa [LinearMap.comp_apply, LinearMap.sub_apply] using LinearMap.congr_fun hcomp v
    have heig1 : v₁ ∈ Module.End.eigenspace L μ₁ := by
      rw [Module.End.mem_eigenspace_iff]
      dsimp [v₁]; rw [map_smul, sub_eq_zero.mp h0, smul_comm]
    have heig2 : v₂ ∈ Module.End.eigenspace L μ₂ := by
      rw [Module.End.mem_eigenspace_iff]
      have hcomm : L (L v - μ₁ • v) - μ₂ • (L v - μ₁ • v) = 0 := by
        calc
          L (L v - μ₁ • v) - μ₂ • (L v - μ₁ • v) = L (L v - μ₂ • v) - μ₁ • (L v - μ₂ • v) := by
            simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm μ₁ μ₂]; abel
          _ = 0 := h0
      dsimp [v₂]; rw [map_smul, sub_eq_zero.mp hcomm, smul_comm]
    rw [← hvsum]
    exact add_mem (Submodule.mem_iSup_of_mem μ₁ heig1) (Submodule.mem_iSup_of_mem μ₂ heig2)

/-! ### 4. Diagonalizability criteria for the Walker Ricci operator -/

/-- Ricci-component single-eigenvalue diagonalizability condition at $x$:
$\rho_{13} - \rho_{24} = 0$, $\rho_{14} = 0$, $\rho_{33} - a \rho_{13} = 0$, $\rho_{34} = 0$, and
$\rho_{44} - a \rho_{13} = 0$. -/
def IsWalkerSingleEigenDiagRicci (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3 = 0 ∧
  walkerRicciEntry a x 0 3 = 0 ∧
  walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2 = 0 ∧
  walkerRicciEntry a x 2 3 = 0 ∧
  walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 0 2 = 0

/-- Definitional unfolding of `IsWalkerSingleEigenDiagRicci`. -/
theorem isWalkerSingleEigenDiagRicci_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    IsWalkerSingleEigenDiagRicci a x ↔
      walkerRicciEntry a x 0 2 - walkerRicciEntry a x 1 3 = 0 ∧
      walkerRicciEntry a x 0 3 = 0 ∧
      walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2 = 0 ∧
      walkerRicciEntry a x 2 3 = 0 ∧
      walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 0 2 = 0 := Iff.rfl

/-- Five-equation second-order PDE system characterizing diagonalizability of $Q$ in the
single-eigenvalue regime:
$a_{11} - a_{22} = 0$, $a_{12} = 0$, $a_2^2 + a a_{11} - 2 a_{24} = 0$,
$a_1 a_2 - a_{14} - a_{23} = 0$, and $a_1^2 + a a_{11} - 2 a_{13} = 0$. -/
def IsWalkerSingleEigenDiagPDE (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  pderiv2 a 0 0 x - pderiv2 a 1 1 x = 0 ∧
  pderiv2 a 0 1 x = 0 ∧
  pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 1 3 x = 0 ∧
  pderiv1 a 0 x * pderiv1 a 1 x - pderiv2 a 0 3 x - pderiv2 a 1 2 x = 0 ∧
  pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x = 0

/-- Definitional unfolding of `IsWalkerSingleEigenDiagPDE`. -/
theorem isWalkerSingleEigenDiagPDE_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    IsWalkerSingleEigenDiagPDE a x ↔
      pderiv2 a 0 0 x - pderiv2 a 1 1 x = 0 ∧
      pderiv2 a 0 1 x = 0 ∧
      pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 1 3 x = 0 ∧
      pderiv1 a 0 x * pderiv1 a 1 x - pderiv2 a 0 3 x - pderiv2 a 1 2 x = 0 ∧
      pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x = 0 := Iff.rfl

/-- Equivalence between the Ricci-component single-eigenvalue condition and the five-equation PDE
system on $a$. -/
theorem isWalkerSingleEigenDiagRicci_iff_pde (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    IsWalkerSingleEigenDiagRicci a x.1 ↔ IsWalkerSingleEigenDiagPDE a x.1 := by
  obtain ⟨_, _, _, e02, e03, _, e13, e22, e23, e33⟩ := walkerRicciEntry_eq_ricci ha x
  rw [isWalkerSingleEigenDiagRicci_def, isWalkerSingleEigenDiagPDE_def,
    e02, e03, e13, e22, e23, e33]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ha22 : pderiv2 a 1 1 x.1 = pderiv2 a 0 0 x.1 := by linarith
    refine ⟨by linarith, by linarith, ?_, by linarith, ?_⟩
    · rw [ha22] at h3; linarith
    · rw [ha22] at h5; linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ha22 : pderiv2 a 1 1 x.1 = pderiv2 a 0 0 x.1 := by linarith
    refine ⟨by linarith, by linarith, ?_, by linarith, ?_⟩
    · rw [ha22]; linarith
    · rw [ha22]; linarith

/-- **Single-eigenvalue diagonalizability in Ricci components**: when $\rho_{13} = \rho_{24}$ and
$\rho_{14} = 0$, `ricciOp` at $x$ is diagonalizable if and only if
`IsWalkerSingleEigenDiagRicci a x.1` holds. -/
theorem isDiagonalizable_ricciOp_iff_single_ricci (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      IsWalkerSingleEigenDiagRicci a x.1 := by
  let Q := (walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x
  have heig : ∀ μ : ℝ, Module.End.HasEigenvalue Q μ → μ = walkerRicciEntry a x.1 0 2 :=
    fun μ hμ ↦ (hasEigenvalue_ricciOp_walkerMetric_iff_of_single O a ha x h13 h14 μ).mp hμ
  rw [isDiagonalizable_iff_eq_smul_id_of_single_eigenvalue Q _ heig]
  have hmat_iff : Q = walkerRicciEntry a x.1 0 2 • LinearMap.id ↔
      walkerRicciOpMatrix a x.1 = walkerRicciEntry a x.1 0 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [← (LinearMap.toMatrix (coordBasis O x) (coordBasis O x)).injective.eq_iff,
      toMatrix_ricciOp_walkerMetric, map_smul, LinearMap.toMatrix_id]
  rw [hmat_iff, isWalkerSingleEigenDiagRicci_def]
  constructor
  · intro hm
    have h22 : walkerRicciEntry a x.1 2 2 - a x.1 * walkerRicciEntry a x.1 0 2 = 0 := by
      simpa [walkerRicciOpMatrix_def, h14, ← h13] using congrFun (congrFun hm 0) 2
    have h23 : walkerRicciEntry a x.1 2 3 = 0 := by
      simpa [walkerRicciOpMatrix_def, h14, ← h13] using congrFun (congrFun hm 0) 3
    have h33 : walkerRicciEntry a x.1 3 3 - a x.1 * walkerRicciEntry a x.1 0 2 = 0 := by
      simpa [walkerRicciOpMatrix_def, h14, ← h13] using congrFun (congrFun hm 1) 3
    exact ⟨by linarith, h14, h22, h23, h33⟩
  · rintro ⟨_, _, hb11, hr34, hb22⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [walkerRicciOpMatrix_def, h14, ← h13, hb11, hr34, hb22]

/-- **Single-eigenvalue diagonalizability in second-order PDE form**: when $\rho_{13} = \rho_{24}$
and $\rho_{14} = 0$, `ricciOp` at $x$ is diagonalizable if and only if
`IsWalkerSingleEigenDiagPDE a x.1` holds. -/
theorem isDiagonalizable_ricciOp_iff_single_pde (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3)
    (h14 : walkerRicciEntry a x.1 0 3 = 0) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      IsWalkerSingleEigenDiagPDE a x.1 := by
  rw [isDiagonalizable_ricciOp_iff_single_ricci O a ha x h13 h14,
    isWalkerSingleEigenDiagRicci_iff_pde O a ha x]

/-- Two-equation Ricci-component diagonalizability condition in the two-eigenvalue regime:
$2 \rho_{14} \rho_{34} - 2 a \rho_{14}^2 - \rho_{13} \rho_{44} + 2 a \rho_{13} \rho_{24} -
\rho_{24} \rho_{33} = 0$ and $\rho_{44} - a \rho_{24} + \rho_{33} - a \rho_{13} = 0$. -/
def IsWalkerTwoEigenDiagRicci (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  2 * walkerRicciEntry a x 0 3 * walkerRicciEntry a x 2 3 -
    2 * a x * walkerRicciEntry a x 0 3 ^ 2 -
    walkerRicciEntry a x 0 2 * walkerRicciEntry a x 3 3 +
    2 * a x * walkerRicciEntry a x 0 2 * walkerRicciEntry a x 1 3 -
    walkerRicciEntry a x 1 3 * walkerRicciEntry a x 2 2 = 0 ∧
  walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 1 3 +
    walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2 = 0

/-- Definitional unfolding of `IsWalkerTwoEigenDiagRicci`. -/
theorem isWalkerTwoEigenDiagRicci_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    IsWalkerTwoEigenDiagRicci a x ↔
      2 * walkerRicciEntry a x 0 3 * walkerRicciEntry a x 2 3 -
        2 * a x * walkerRicciEntry a x 0 3 ^ 2 -
        walkerRicciEntry a x 0 2 * walkerRicciEntry a x 3 3 +
        2 * a x * walkerRicciEntry a x 0 2 * walkerRicciEntry a x 1 3 -
        walkerRicciEntry a x 1 3 * walkerRicciEntry a x 2 2 = 0 ∧
      walkerRicciEntry a x 3 3 - a x * walkerRicciEntry a x 1 3 +
        walkerRicciEntry a x 2 2 - a x * walkerRicciEntry a x 0 2 = 0 := Iff.rfl

/-- Two-equation second-order PDE system necessary for diagonalizability of the Ricci operator of
$g_a$ (and necessary and sufficient in the two-eigenvalue regime). -/
def IsWalkerRicciDiagPDE (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  pderiv1 a 0 x ^ 2 - 2 * pderiv2 a 0 2 x + a x * pderiv2 a 1 1 x +
    pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 1 3 x = 0 ∧
  pderiv2 a 0 1 x * (-pderiv1 a 0 x * pderiv1 a 1 x + pderiv2 a 0 3 x + pderiv2 a 1 2 x -
      a x * pderiv2 a 0 1 x) -
    (1 / 2) * pderiv2 a 0 0 x * (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x) -
    (1 / 2) * pderiv2 a 1 1 x * (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 1 1 x - 2 * pderiv2 a 1 3 x) =
      0

/-- Definitional unfolding of `IsWalkerRicciDiagPDE`. -/
theorem isWalkerRicciDiagPDE_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    IsWalkerRicciDiagPDE a x ↔
      pderiv1 a 0 x ^ 2 - 2 * pderiv2 a 0 2 x + a x * pderiv2 a 1 1 x +
        pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 1 3 x = 0 ∧
      pderiv2 a 0 1 x * (-pderiv1 a 0 x * pderiv1 a 1 x + pderiv2 a 0 3 x + pderiv2 a 1 2 x -
          a x * pderiv2 a 0 1 x) -
        (1 / 2) * pderiv2 a 0 0 x *
          (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x) -
        (1 / 2) * pderiv2 a 1 1 x *
          (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 1 1 x - 2 * pderiv2 a 1 3 x) = 0 := Iff.rfl

/-- **Equivalence between the Ricci-component system and the second-order PDE system** on $a$. -/
theorem isWalkerTwoEigenDiagRicci_iff_pde (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    IsWalkerTwoEigenDiagRicci a x.1 ↔ IsWalkerRicciDiagPDE a x.1 := by
  obtain ⟨_, _, _, e02, e03, _, e13, e22, e23, e33⟩ := walkerRicciEntry_eq_ricci ha x
  rw [isWalkerTwoEigenDiagRicci_def, isWalkerRicciDiagPDE_def]
  set q1 := 2 * walkerRicciEntry a x.1 0 3 * walkerRicciEntry a x.1 2 3 -
    2 * a x.1 * walkerRicciEntry a x.1 0 3 ^ 2 -
    walkerRicciEntry a x.1 0 2 * walkerRicciEntry a x.1 3 3 +
    2 * a x.1 * walkerRicciEntry a x.1 0 2 * walkerRicciEntry a x.1 1 3 -
    walkerRicciEntry a x.1 1 3 * walkerRicciEntry a x.1 2 2
  set q2 := walkerRicciEntry a x.1 3 3 - a x.1 * walkerRicciEntry a x.1 1 3 +
    walkerRicciEntry a x.1 2 2 - a x.1 * walkerRicciEntry a x.1 0 2
  have hq2 : 2 * q2 =
      pderiv1 a 0 x.1 ^ 2 - 2 * pderiv2 a 0 2 x.1 + a x.1 * pderiv2 a 1 1 x.1 +
        pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 - 2 * pderiv2 a 1 3 x.1 := by
    dsimp [q2]; rw [e02, e13, e22, e33]; ring
  have hq1 : 2 * q1 =
      pderiv2 a 0 1 x.1 * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 +
          pderiv2 a 1 2 x.1 - a x.1 * pderiv2 a 0 1 x.1) -
        (1 / 2) * pderiv2 a 0 0 x.1 *
          (pderiv1 a 0 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 - 2 * pderiv2 a 0 2 x.1) -
        (1 / 2) * pderiv2 a 1 1 x.1 *
          (pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 1 1 x.1 - 2 * pderiv2 a 1 3 x.1) := by
    dsimp [q1]; rw [e02, e03, e13, e22, e23, e33]; ring
  rw [← hq2, ← hq1]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h2, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Single-eigenvalue PDE conditions imply `IsWalkerRicciDiagPDE`**. -/
theorem IsWalkerSingleEigenDiagPDE.isWalkerRicciDiagPDE {a : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h : IsWalkerSingleEigenDiagPDE a x) :
    IsWalkerRicciDiagPDE a x := by
  rw [isWalkerRicciDiagPDE_def]
  obtain ⟨h1, h2, h3, _, h5⟩ := h
  have ha22 : pderiv2 a 1 1 x = pderiv2 a 0 0 x := by linarith
  exact ⟨by rw [ha22]; linarith, by rw [h2, ha22, h5, h3]; ring⟩

/-- **Single-eigenvalue PDE conditions imply the two-eigenvalue Ricci equations**. -/
theorem IsWalkerSingleEigenDiagPDE.isWalkerTwoEigenDiagRicci {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O) {x : O}
    (h : IsWalkerSingleEigenDiagPDE a x.1) :
    IsWalkerTwoEigenDiagRicci a x.1 :=
  (isWalkerTwoEigenDiagRicci_iff_pde O a ha x).mpr h.isWalkerRicciDiagPDE

private theorem walkerRicciOpMatrix_quadratic_eq_zero_iff (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (h : walkerRicciEntry a x 0 2 ≠ walkerRicciEntry a x 1 3 ∨ walkerRicciEntry a x 0 3 ≠ 0) :
    (walkerRicciOpMatrix a x - walkerRicciEigenvaluePlus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
        (walkerRicciOpMatrix a x -
          walkerRicciEigenvalueMinus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 ↔
      IsWalkerTwoEigenDiagRicci a x := by
  set M := walkerRicciOpMatrix a x
  set r13 := walkerRicciEntry a x 0 2
  set r14 := walkerRicciEntry a x 0 3
  set r24 := walkerRicciEntry a x 1 3
  set r33 := walkerRicciEntry a x 2 2
  set r34 := walkerRicciEntry a x 2 3
  set r44 := walkerRicciEntry a x 3 3
  set e1 := 2 * r14 * r34 - 2 * a x * r14 ^ 2 - r13 * r44 + 2 * a x * r13 * r24 - r24 * r33
  set e2 := r44 - a x * r24 + r33 - a x * r13
  have hexpand :
      (M - walkerRicciEigenvaluePlus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
          (M - walkerRicciEigenvalueMinus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        Matrix.of
          ![![0, 0, e1 + r13 * e2, r14 * e2], ![0, 0, r14 * e2, e1 + r24 * e2],
            ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    have h11 : (1 : Matrix (Fin 4) (Fin 4) ℝ) * 1 = 1 := mul_one 1
    have hpoly :
        (M - walkerRicciEigenvaluePlus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
            (M - walkerRicciEigenvalueMinus a x • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
          M * M - (r13 + r24) • M + (r13 * r24 - r14 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        mul_one, one_mul, h11, mul_comm (walkerRicciEigenvalueMinus a x),
        ← walkerRicciEigenvaluePlus_mul_minus a x, ← walkerRicciEigenvaluePlus_add_minus a x,
        add_smul]
      abel
    rw [hpoly]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, walkerRicciOpMatrix_def, r13, r14, r24, r33, r34, r44, e1, e2] <;> ring
  rw [hexpand, isWalkerTwoEigenDiagRicci_def]
  change Matrix.of _ = 0 ↔ e1 = 0 ∧ e2 = 0
  constructor
  · intro hm
    have h02 : e1 + r13 * e2 = 0 := congrFun (congrFun hm 0) 2
    have h03 : r14 * e2 = 0 := congrFun (congrFun hm 0) 3
    have h13 : e1 + r24 * e2 = 0 := congrFun (congrFun hm 1) 3
    have hdiff : (r13 - r24) * e2 = 0 := by linarith
    have he2 : e2 = 0 := by
      rcases h with hne | hne
      · exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
      · exact (mul_eq_zero.mp h03).resolve_left hne
    exact ⟨by rw [he2, mul_zero, add_zero] at h02; exact h02, he2⟩
  · rintro ⟨he1, he2⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [he1, he2]

/-- **Two-eigenvalue diagonalizability in Ricci components**: when $\rho_{13} \neq \rho_{24}$ or
$\rho_{14} \neq 0$, `ricciOp` at $x$ is diagonalizable if and only if
`IsWalkerTwoEigenDiagRicci a x.1` holds. -/
theorem isDiagonalizable_ricciOp_iff_two_ricci (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
      walkerRicciEntry a x.1 0 3 ≠ 0) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      IsWalkerTwoEigenDiagRicci a x.1 := by
  let Q := (walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x
  have hne := walkerRicciEigenvaluePlus_ne_minus h
  have heig : ∀ μ : ℝ, Module.End.HasEigenvalue Q μ →
      μ = walkerRicciEigenvaluePlus a x.1 ∨ μ = walkerRicciEigenvalueMinus a x.1 :=
    fun μ hμ ↦ (hasEigenvalue_ricciOp_walkerMetric_iff O a ha x μ).mp hμ
  rw [isDiagonalizable_iff_comp_eq_zero_of_two_eigenvalues Q hne heig,
    ← (LinearMap.toMatrix (coordBasis O x) (coordBasis O x)).map_eq_zero_iff,
    LinearMap.toMatrix_comp (coordBasis O x) (coordBasis O x) (coordBasis O x),
    map_sub, map_sub, map_smul, map_smul, LinearMap.toMatrix_id, toMatrix_ricciOp_walkerMetric,
    walkerRicciOpMatrix_quadratic_eq_zero_iff a x.1 h]

/-- **Two-eigenvalue diagonalizability in second-order PDE form**: when $\rho_{13} \neq \rho_{24}$
or $\rho_{14} \neq 0$, `ricciOp` at $x$ is diagonalizable if and only if
`IsWalkerRicciDiagPDE a x.1` holds. -/
theorem isDiagonalizable_ricciOp_iff_two_pde (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (h : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
      walkerRicciEntry a x.1 0 3 ≠ 0) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      IsWalkerRicciDiagPDE a x.1 := by
  rw [isDiagonalizable_ricciOp_iff_two_ricci O a ha x h,
    isWalkerTwoEigenDiagRicci_iff_pde O a ha x]

/-- **Pointwise characterization of diagonalizability of `ricciOp`** across both spectral
regimes. -/
theorem isDiagonalizable_ricciOp_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    Module.End.IsDiagonalizable
        ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x) ↔
      (walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3 ∧
          walkerRicciEntry a x.1 0 3 = 0 ∧ IsWalkerSingleEigenDiagPDE a x.1) ∨
        ((walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
            walkerRicciEntry a x.1 0 3 ≠ 0) ∧ IsWalkerRicciDiagPDE a x.1) := by
  by_cases hs : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3 ∧
      walkerRicciEntry a x.1 0 3 = 0
  · rw [isDiagonalizable_ricciOp_iff_single_pde O a ha x hs.1 hs.2]
    simp [hs.1, hs.2]
  · have htwo : walkerRicciEntry a x.1 0 2 ≠ walkerRicciEntry a x.1 1 3 ∨
        walkerRicciEntry a x.1 0 3 ≠ 0 := by
      by_contra hc; push Not at hc; exact hs hc
    rw [isDiagonalizable_ricciOp_iff_two_pde O a ha x htwo]
    have hnot : ¬ (walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3 ∧
        walkerRicciEntry a x.1 0 3 = 0 ∧ IsWalkerSingleEigenDiagPDE a x.1) :=
      fun ⟨h1, h2, _⟩ ↦ hs ⟨h1, h2⟩
    simp [htwo, hnot]

/-- **Pointwise necessary PDE condition for a diagonalizable Walker Ricci operator**: if the Ricci
operator of `walkerMetric O a ha` at $x$ is diagonalizable, then `IsWalkerRicciDiagPDE a x.1`
holds. -/
theorem ricciDiagPDE_of_isDiagonalizable_ricciOp {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} {x : O}
    (h : Module.End.IsDiagonalizable
      ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x)) :
    IsWalkerRicciDiagPDE a x.1 := by
  rcases (isDiagonalizable_ricciOp_walkerMetric_iff O a ha x).mp h with
    ⟨_, _, hpde⟩ | ⟨_, hpde⟩
  · exact hpde.isWalkerRicciDiagPDE
  · exact hpde

/-- **Pointwise necessary PDE condition in explicit partial-derivative form**: if `ricciOp` of
`walkerMetric O a ha` at $x$ is diagonalizable, then both second-order PDE equations hold at
`x.1`. -/
theorem pderiv_eq_of_isDiagonalizable_ricciOp {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} {x : O}
    (h : Module.End.IsDiagonalizable
      ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x)) :
    pderiv1 a 0 x.1 ^ 2 - 2 * pderiv2 a 0 2 x.1 + a x.1 * pderiv2 a 1 1 x.1 +
      pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 - 2 * pderiv2 a 1 3 x.1 = 0 ∧
    pderiv2 a 0 1 x.1 * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 +
        pderiv2 a 1 2 x.1 - a x.1 * pderiv2 a 0 1 x.1) -
      (1 / 2) * pderiv2 a 0 0 x.1 *
        (pderiv1 a 0 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 - 2 * pderiv2 a 0 2 x.1) -
      (1 / 2) * pderiv2 a 1 1 x.1 *
        (pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 1 1 x.1 - 2 * pderiv2 a 1 3 x.1) = 0 :=
  ricciDiagPDE_of_isDiagonalizable_ricciOp h

/-- **Manifold-wide necessary PDE condition for a diagonalizable Walker Ricci operator**: if
`ricciOp` of `walkerMetric O a ha` is diagonalizable at every point of $O$, then
`IsWalkerRicciDiagPDE a x` holds for every $x \in O$. -/
theorem forall_ricciDiagPDE_of_isDiagonalizable_ricciOp {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O}
    (h : ∀ x : O, Module.End.IsDiagonalizable
      ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x)) :
    ∀ x ∈ O, IsWalkerRicciDiagPDE a x :=
  fun x hx ↦ ricciDiagPDE_of_isDiagonalizable_ricciOp (h ⟨x, hx⟩)

/-- **Manifold-wide necessary PDE condition in explicit partial-derivative form**: if `ricciOp` of
`walkerMetric O a ha` is diagonalizable everywhere on $O$, then the defining function $a$ satisfies
both second-order PDE equations at every point of $O$. -/
theorem forall_pderiv_eq_of_isDiagonalizable_ricciOp {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O}
    (h : ∀ x : O, Module.End.IsDiagonalizable
      ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x)) :
    ∀ x ∈ O,
      pderiv1 a 0 x ^ 2 - 2 * pderiv2 a 0 2 x + a x * pderiv2 a 1 1 x +
        pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 1 3 x = 0 ∧
      pderiv2 a 0 1 x * (-pderiv1 a 0 x * pderiv1 a 1 x + pderiv2 a 0 3 x +
          pderiv2 a 1 2 x - a x * pderiv2 a 0 1 x) -
        (1 / 2) * pderiv2 a 0 0 x *
          (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x) -
        (1 / 2) * pderiv2 a 1 1 x *
          (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 1 1 x - 2 * pderiv2 a 1 3 x) = 0 :=
  fun x hx ↦ pderiv_eq_of_isDiagonalizable_ricciOp (h ⟨x, hx⟩)

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- **Non-degenerate two-eigenvalue diagonalizable witness**: on $O = \top$ with smooth
$a(x) = 2 x_1 x_2$ at $x = 0$, the off-diagonal Ricci entry satisfies $\rho_{14} = 1 \neq 0$,
`ricciOp` has two distinct eigenvalues $1$ and $-1$, and `Module.End.IsDiagonalizable` holds. -/
theorem isDiagonalizable_ricciOp_two_eigen_witness :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ 2 * x 0 * x 1
    have ha : ContDiff ℝ ∞ a :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
    let p0 : (⊤ : Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
    walkerRicciEntry a p0.1 0 3 = 1 ∧
    Module.End.IsDiagonalizable
      ((walkerMetricUniv a ha).ricciOp (walkerMetricUniv a ha).leviCivitaConnection p0) := by
  intro a ha p0
  obtain ⟨hp0, hp1, hp00, hp01, hp02, hp03, hp11, hp12, hp13⟩ := pderiv_two_mul_x0_x1
  obtain ⟨_, _, _, _, e03, _, _, _, _, _⟩ := walkerRicciEntry_eq_ricci ha.contDiffOn p0
  have hr14 : walkerRicciEntry a p0.1 0 3 = 1 := by rw [e03, hp01]; ring
  refine ⟨hr14, ?_⟩
  rw [walkerMetricUniv_def, isDiagonalizable_ricciOp_iff_two_pde ⊤ a ha.contDiffOn p0
      (Or.inr (by rw [hr14]; exact one_ne_zero)), isWalkerRicciDiagPDE_def]
  rw [hp0, hp1, hp00, hp01, hp02, hp03, hp11, hp12, hp13]
  dsimp [a, p0]; norm_num

/-- **Pointwise sharpness witness**: on $O = \top$ with smooth $a(x) = x_1 x_4$ at $x = 0$, the
defining function $a$ satisfies `IsWalkerRicciDiagPDE` at $0$, yet `ricciOp` at $0$ is a non-zero
two-step nilpotent operator and is not diagonalizable. -/
theorem not_isDiagonalizable_ricciOp_of_ricciDiagPDE_at_zero :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 3
    have ha : ContDiff ℝ ∞ a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
    let p0 : (⊤ : Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
    let Q := (walkerMetricUniv a ha).ricciOp (walkerMetricUniv a ha).leviCivitaConnection p0
    IsWalkerRicciDiagPDE a p0.1 ∧ Q ≠ 0 ∧ Q.comp Q = 0 ∧ ¬ Module.End.IsDiagonalizable Q := by
  intro a ha p0 Q
  have hd0 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hd3 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 3) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).differentiableAt
  have hp0 : ∀ y, pderiv1 a 0 y = y 3 := fun y ↦ by
    dsimp [a]; rw [pderiv1_mul (hd0 y) (hd3 y), pderiv1_coord_self,
      pderiv1_coord_ne (by decide)]; ring
  have hp1 : ∀ y, pderiv1 a 1 y = 0 := fun y ↦ by
    dsimp [a]; rw [pderiv1_mul (hd0 y) (hd3 y), pderiv1_coord_ne (by decide),
      pderiv1_coord_ne (by decide)]; ring
  have hp00 : ∀ y, pderiv2 a 0 0 y = 0 := fun y ↦ by
    rw [pderiv2_apply, funext hp0, pderiv1_coord_ne (by decide)]
  have hp01 : ∀ y, pderiv2 a 0 1 y = 0 := fun y ↦ by
    rw [pderiv2_apply, funext hp0, pderiv1_coord_ne (by decide)]
  have hp02 : ∀ y, pderiv2 a 0 2 y = 0 := fun y ↦ by
    rw [pderiv2_apply, funext hp0, pderiv1_coord_ne (by decide)]
  have hp03 : ∀ y, pderiv2 a 0 3 y = 1 := fun y ↦ by
    rw [pderiv2_apply, funext hp0, pderiv1_coord_self]
  have hp11 : ∀ y, pderiv2 a 1 1 y = 0 := fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_const]
  have hp12 : ∀ y, pderiv2 a 1 2 y = 0 := fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_const]
  have hp13 : ∀ y, pderiv2 a 1 3 y = 0 := fun y ↦ by rw [pderiv2_apply, funext hp1, pderiv1_const]
  have hpde : IsWalkerRicciDiagPDE a p0.1 := by
    rw [isWalkerRicciDiagPDE_def, hp0, hp1, hp00, hp01, hp02, hp03, hp11, hp12, hp13]
    dsimp [p0, a]; norm_num
  obtain ⟨_, _, _, e02, e03, _, e13, e22, e23, e33⟩ := walkerRicciEntry_eq_ricci ha.contDiffOn p0
  have hr02 : walkerRicciEntry a p0.1 0 2 = 0 := by rw [e02, hp00]; ring
  have hr03 : walkerRicciEntry a p0.1 0 3 = 0 := by rw [e03, hp01]; ring
  have hr13 : walkerRicciEntry a p0.1 1 3 = 0 := by rw [e13, hp11]; ring
  have hr22 : walkerRicciEntry a p0.1 2 2 = 0 := by
    rw [e22, hp1, hp00, hp11, hp13]; dsimp [p0, a]; ring
  have hr23 : walkerRicciEntry a p0.1 2 3 = 1 / 2 := by
    rw [e23, hp0, hp1, hp03, hp12]; dsimp [p0]; ring
  have hr33 : walkerRicciEntry a p0.1 3 3 = 0 := by
    rw [e33, hp0, hp00, hp02, hp11]; dsimp [p0, a]; ring
  have hmat : walkerRicciOpMatrix a p0.1 =
      Matrix.of ![![0, 0, 0, (1 : ℝ) / 2], ![0, 0, (1 : ℝ) / 2, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [walkerRicciOpMatrix_def, hr02, hr03, hr13, hr22, hr23, hr33]
  have htoM : LinearMap.toMatrix (coordBasis ⊤ p0) (coordBasis ⊤ p0) Q =
      walkerRicciOpMatrix a p0.1 := by
    dsimp only [Q]; rw [walkerMetricUniv_def, toMatrix_ricciOp_walkerMetric]
  have hQne : Q ≠ 0 := fun h0 ↦ by
    have hm := congrFun (congrFun
      (congrArg (LinearMap.toMatrix (coordBasis ⊤ p0) (coordBasis ⊤ p0)) h0) 0) 3
    rw [htoM, hmat] at hm; norm_num at hm
  have hQsq : Q.comp Q = 0 := by
    apply (LinearMap.toMatrix (coordBasis ⊤ p0) (coordBasis ⊤ p0)).injective
    rw [map_zero, LinearMap.toMatrix_comp (coordBasis ⊤ p0) (coordBasis ⊤ p0) (coordBasis ⊤ p0),
      htoM, hmat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hnotdiag : ¬ Module.End.IsDiagonalizable Q := by
    dsimp only [Q]
    rw [walkerMetricUniv_def, isDiagonalizable_ricciOp_iff_single_pde ⊤ a ha.contDiffOn p0
        (hr02.trans hr13.symm) hr03, isWalkerSingleEigenDiagPDE_def]
    rintro ⟨_, _, _, h4, _⟩
    rw [hp0, hp1, hp03, hp12] at h4; dsimp [p0] at h4; norm_num at h4
  exact ⟨hpde, hQne, hQsq, hnotdiag⟩

/-- **Manifold-wide sharpness witness**: on the nonempty open half-space
$O = \{x \in \mathbb{R}^4 \mid 0 < x_3 + x_4\}$ with smooth defining function
$a(x) = -2 x_1 / (x_3 + x_4)$, the PDE system `IsWalkerRicciDiagPDE a x` holds at **every** point
$x \in O$, yet `ricciOp` is non-diagonalizable at **every** point of $O$. -/
theorem not_forall_isDiagonalizable_ricciOp_of_forall_ricciDiagPDE :
    let O : Opens (Fin 4 → ℝ) :=
      ⟨{x : Fin 4 → ℝ | 0 < x 2 + x 3},
        isOpen_lt continuous_const
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).continuous.add
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).continuous)⟩
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ -2 * x 0 * (x 2 + x 3)⁻¹
    have ha : ContDiffOn ℝ ∞ a O :=
      ((contDiffOn_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffOn).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.add
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff).contDiffOn.inv
          fun _ hx ↦ ne_of_gt hx))
    Nonempty O ∧
    (∀ x ∈ O, IsWalkerRicciDiagPDE a x) ∧
    (∀ x : O, ¬ Module.End.IsDiagonalizable
      ((walkerMetric O a ha).ricciOp (walkerMetric O a ha).leviCivitaConnection x)) := by
  intro O a ha
  let s : (Fin 4 → ℝ) → ℝ := fun x ↦ x 2 + x 3
  let invs : (Fin 4 → ℝ) → ℝ := fun x ↦ (s x)⁻¹
  have hs_cont : ContDiff ℝ ∞ s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
  have hinvs_cont : ContDiffOn ℝ ∞ invs O := hs_cont.contDiffOn.inv fun _ hx ↦ ne_of_gt hx
  have hps (i : Fin 4) (y : Fin 4 → ℝ) : pderiv1 s i y = if i = 2 ∨ i = 3 then 1 else 0 := by
    have hd2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 2) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).differentiableAt
    have hd3 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 3) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).differentiableAt
    dsimp [s]; rw [pderiv1_add hd2 hd3]; fin_cases i <;> simp [pderiv1_coord]
  have hpinvs {y : Fin 4 → ℝ} (hy : y ∈ O) (i : Fin 4) :
      pderiv1 invs i y = -(if i = 2 ∨ i = 3 then 1 else 0) * invs y ^ 2 := by
    have hsy : s y ≠ 0 := ne_of_gt hy
    have hds : DifferentiableAt ℝ s y := hs_cont.differentiable (by simp) y
    have hdi : DifferentiableAt ℝ invs y := differentiableAt_of_contDiffOn O.isOpen hinvs_cont hy
    have hev : (fun z ↦ s z * invs z) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [O.isOpen.mem_nhds hy] with z hz using mul_inv_cancel₀ (ne_of_gt hz)
    have hprod := pderiv1_congr_of_eventuallyEq hev i
    rw [pderiv1_const, pderiv1_mul hds hdi, hps i y] at hprod
    apply mul_left_cancel₀ hsy
    have hcancel : s y * invs y = 1 := mul_inv_cancel₀ hsy
    calc
      s y * pderiv1 invs i y = -(if i = 2 ∨ i = 3 then 1 else 0) * invs y := by linarith
      _ = -(if i = 2 ∨ i = 3 then 1 else 0) * (s y * invs y) * invs y := by rw [hcancel, mul_one]
      _ = s y * (-(if i = 2 ∨ i = 3 then 1 else 0) * invs y ^ 2) := by ring
  have hd0 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ -2 * z 0) y :=
    (differentiableAt_const (-2)).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hp0 {y : Fin 4 → ℝ} (hy : y ∈ O) : pderiv1 a 0 y = -2 * invs y := by
    change pderiv1 (fun z ↦ (-2 * z 0) * invs z) 0 y = _
    rw [pderiv1_mul (hd0 y) (differentiableAt_of_contDiffOn O.isOpen hinvs_cont hy),
      pderiv1_smul, pderiv1_coord_self, hpinvs hy 0]; simp
  have hp1 {y : Fin 4 → ℝ} (hy : y ∈ O) : pderiv1 a 1 y = 0 := by
    change pderiv1 (fun z ↦ (-2 * z 0) * invs z) 1 y = _
    rw [pderiv1_mul (hd0 y) (differentiableAt_of_contDiffOn O.isOpen hinvs_cont hy),
      pderiv1_smul, pderiv1_coord_ne (by decide), hpinvs hy 1]; simp
  have hp20 {y : Fin 4 → ℝ} (hy : y ∈ O) (j : Fin 4) :
      pderiv2 a 0 j y = 2 * (if j = 2 ∨ j = 3 then 1 else 0) * invs y ^ 2 := by
    rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq
      (by filter_upwards [O.isOpen.mem_nhds hy] with z hz using hp0 hz) j,
      pderiv1_smul, hpinvs hy j]; ring
  have hp21 {y : Fin 4 → ℝ} (hy : y ∈ O) (j : Fin 4) : pderiv2 a 1 j y = 0 := by
    rw [pderiv2_apply, pderiv1_congr_of_eventuallyEq
      (by filter_upwards [O.isOpen.mem_nhds hy] with z hz using hp1 hz) j, pderiv1_const]
  refine ⟨⟨⟨fun _ ↦ 1, by change (0 : ℝ) < 1 + 1; norm_num⟩⟩, fun y hy ↦ ?_, fun x ↦ ?_⟩
  · rw [isWalkerRicciDiagPDE_def, hp0 hy, hp1 hy, hp20 hy 0, hp20 hy 1, hp20 hy 2, hp20 hy 3,
      hp21 hy 1, hp21 hy 2, hp21 hy 3]
    simp; ring
  · obtain ⟨_, _, _, e02, e03, _, e13, _, _, _⟩ := walkerRicciEntry_eq_ricci ha x
    have hr13 : walkerRicciEntry a x.1 0 2 = walkerRicciEntry a x.1 1 3 := by
      rw [e02, e13, hp20 x.2 0, hp21 x.2 1]; simp
    have hr14 : walkerRicciEntry a x.1 0 3 = 0 := by rw [e03, hp20 x.2 1]; simp
    rw [isDiagonalizable_ricciOp_iff_single_pde O a ha x hr13 hr14,
      isWalkerSingleEigenDiagPDE_def]
    rintro ⟨_, _, _, h4, _⟩
    rw [hp0 x.2, hp1 x.2, hp20 x.2 3, hp21 x.2 2] at h4
    have hinvs0 : invs x.1 = 0 := by simpa using h4
    exact inv_ne_zero (ne_of_gt x.2) hinvs0

end Papers.arxiv_2410_06445

end
