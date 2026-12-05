module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2402_16517.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Semi-Discrete Discontinuous Galerkin Spatial Formulation and Stabilized Numerical Fluxes

Semi-discrete symmetric interior-penalty discontinuous Galerkin (SIPG) discretization of
convection–diffusion conservation laws, interface average/jump calculus, Rusanov stabilized
numerical fluxes, mass conservation, and 1D periodic strong-to-weak consistency for Matteo Caldana,
Paola F. Antonietti, and Luca Dede', *"Discovering Artificial Viscosity Models for Discontinuous
Galerkin approximation of Conservation Laws using Physics-Informed Machine Learning"*
(`arXiv:2402.16517`, *Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **DG interface averages and jumps**:
  `scalarAvg`, `scalarJump`, `scalarBoundaryJump`, `vecAvg`, `vecOuterProd`, `vecOuterJump`,
  `vecBoundaryOuterJump`, `symOuterProd`, `symOuterJump`, `matAvg`, `matJump`, `matBoundaryJump`,
  `dg_interface_product_identity`.
* **Stabilized numerical flux and Rusanov monotonicity**:
  `stabilizedFlux`, `stabilizedFlux_self`, `stabilizedFlux_swap`,
  `stabilizedFlux_upwind_id_1d`, `stabilizedFlux_upwind_linearTransport`,
  `rusanovScalarFlux`, `rusanovScalarFlux_eq_stabilizedFlux_1d`,
  `rusanovScalarFlux_mono_left`, `rusanovScalarFlux_anti_right`.
* **Semi-discrete SIPG weak formulation**:
  `OrientedFace.jump`, `OrientedFace.viscGradAvg`, `OrientedFace.viscAvg`, `dgViscousForm`,
  `dgConvectiveForm`, `IsSemiDiscreteDGSol`, `dgViscousForm_zero_visc`,
  `dgViscousForm_symm_const_visc`, `dgViscousForm_const_right`, `dgConvectiveForm_const_right`,
  `semiDiscreteDG_mass_conservation`, `strong_sol_1d_periodic_weak_consistency`.

## Source correspondence

* `main.tex`, Section 2.1 (`lines 157–219`).

## Formalization Notes

* Line 160 of `main.tex` writes $\boldsymbol q \odot \boldsymbol n = \frac{1}{2}(\boldsymbol v
  \otimes \boldsymbol n + \boldsymbol n \otimes \boldsymbol v)$ with dummy letter $\boldsymbol v$
  for $\boldsymbol q$; for general state dimension $m \neq d$, contracting against
  $\nabla \boldsymbol v_h \in \mathbb{R}^{m \times d}$ and $\boldsymbol f(\boldsymbol u_h) \in
  \mathbb{R}^{m \times d}$ in `\label{eq:flux}` and `\label{eq:weak_form}` uses the rectangular
  outer product $\boldsymbol q \otimes \boldsymbol n \in \mathbb{R}^{m \times d}$ (`vecOuterProd`),
  while for $m = d$ the symmetrized outer product `symOuterProd` is also formalized and agrees
  identically at $d = 1$.
* Line 204 of `main.tex` writes $\sum_{K \in \mathcal{K}_h} \int_\Omega$ in the volume term of
  $\mathscr{A}_h$, where elementwise integration $\int_K$ matching $\mathscr{B}_h$ (line 213) is
  the intended broken SIPG integral.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_16517

/-! ### 1. Discontinuous Galerkin Interface Averages and Jumps -/

section InterfaceOperators

/-- Interior-face arithmetic average `{{v}} = (v⁻ + v⁺) / 2` of scalar traces (`main.tex:165`). -/
def scalarAvg (vMinus vPlus : ℝ) : ℝ := (vMinus + vPlus) / 2
theorem scalarAvg_def (vMinus vPlus : ℝ) : scalarAvg vMinus vPlus = (vMinus + vPlus) / 2 := rfl
@[simp, grind =] theorem scalarAvg_self (v : ℝ) : scalarAvg v v = v := by rw [scalarAvg_def]; ring
theorem scalarAvg_comm (vMinus vPlus : ℝ) :
    scalarAvg vPlus vMinus = scalarAvg vMinus vPlus := by rw [scalarAvg_def, scalarAvg_def]; ring
/-- Interior-face normal jump `⟦v⟧ = v⁺ n⁺ + v⁻ n⁻ ∈ ℝ^d` of scalar traces (`main.tex:165`). -/
def scalarJump {d : ℕ} (vMinus vPlus : ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := vPlus • nPlus + vMinus • nMinus
theorem scalarJump_def {d : ℕ} (vMinus vPlus : ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    scalarJump vMinus vPlus nMinus nPlus = vPlus • nPlus + vMinus • nMinus := rfl
@[simp, grind =] theorem scalarJump_apply {d : ℕ} (vMinus vPlus : ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    scalarJump vMinus vPlus nMinus nPlus j = vPlus * nPlus j + vMinus * nMinus j := rfl
@[simp] theorem scalarJump_self_of_neg {d : ℕ} (v : ℝ) {nMinus nPlus : EuclideanSpace ℝ (Fin d)}
    (hn : nPlus = -nMinus) : scalarJump v v nMinus nPlus = 0 := by
  rw [scalarJump_def, hn, smul_neg, neg_add_cancel]
/-- Boundary-face normal jump `⟦v⟧ = v n ∈ ℝ^d` of a scalar trace (`main.tex:175`). -/
def scalarBoundaryJump {d : ℕ} (v : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := v • n
theorem scalarBoundaryJump_def {d : ℕ} (v : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    scalarBoundaryJump v n = v • n := rfl
@[simp, grind =] theorem scalarBoundaryJump_apply {d : ℕ} (v : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin d) : scalarBoundaryJump v n j = v * n j := rfl
/-- Interior-face arithmetic average `{{q}} = (1 / 2) (q⁻ + q⁺) ∈ ℝ^m` (`main.tex:167`). -/
def vecAvg {m : ℕ} (qMinus qPlus : Fin m → ℝ) : Fin m → ℝ := fun r ↦ (qMinus r + qPlus r) / 2
theorem vecAvg_def {m : ℕ} (qMinus qPlus : Fin m → ℝ) :
    vecAvg qMinus qPlus = fun r ↦ (qMinus r + qPlus r) / 2 := rfl
@[simp, grind =] theorem vecAvg_apply {m : ℕ} (qMinus qPlus : Fin m → ℝ) (r : Fin m) :
    vecAvg qMinus qPlus r = (qMinus r + qPlus r) / 2 := rfl
@[simp] theorem vecAvg_self {m : ℕ} (q : Fin m → ℝ) : vecAvg q q = q := by ext r; simp
theorem vecAvg_comm {m : ℕ} (qMinus qPlus : Fin m → ℝ) :
    vecAvg qPlus qMinus = vecAvg qMinus qPlus := by ext r; simp; ring
/-- Rectangular outer product `q ⊗ n ∈ ℝ^{m × d}` (`q : Fin m → ℝ`, `n : ℝ^d`). -/
def vecOuterProd {m d : ℕ} (q : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ := Matrix.of fun r j ↦ q r * n j
theorem vecOuterProd_def {m d : ℕ} (q : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vecOuterProd q n = Matrix.of fun r j ↦ q r * n j := rfl
@[simp, grind =] theorem vecOuterProd_apply {m d : ℕ} (q : Fin m → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) : vecOuterProd q n r j = q r * n j := rfl
@[simp] theorem vecOuterProd_zero_left {m d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    vecOuterProd (0 : Fin m → ℝ) n = 0 := by ext r j; simp
@[simp] theorem vecOuterProd_neg_right {m d : ℕ} (q : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vecOuterProd q (-n) = -vecOuterProd q n := by ext r j; simp
/-- Interior-face outer-product jump `⟦q⟧ = q⁺ ⊗ n⁺ + q⁻ ⊗ n⁻ ∈ ℝ^{m × d}` (`main.tex:168`). -/
def vecOuterJump {m d : ℕ} (qMinus qPlus : Fin m → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ := vecOuterProd qPlus nPlus + vecOuterProd qMinus nMinus
theorem vecOuterJump_def {m d : ℕ} (qMinus qPlus : Fin m → ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    vecOuterJump qMinus qPlus nMinus nPlus =
      vecOuterProd qPlus nPlus + vecOuterProd qMinus nMinus := rfl
@[simp, grind =] theorem vecOuterJump_apply {m d : ℕ} (qMinus qPlus : Fin m → ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    vecOuterJump qMinus qPlus nMinus nPlus r j = qPlus r * nPlus j + qMinus r * nMinus j := rfl
theorem vecOuterJump_swap {m d : ℕ} (qMinus qPlus : Fin m → ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    vecOuterJump qPlus qMinus nPlus nMinus = vecOuterJump qMinus qPlus nMinus nPlus := add_comm _ _
@[simp] theorem vecOuterJump_self_of_neg {m d : ℕ} (q : Fin m → ℝ)
    {nMinus nPlus : EuclideanSpace ℝ (Fin d)} (hn : nPlus = -nMinus) :
    vecOuterJump q q nMinus nPlus = 0 := by
  rw [vecOuterJump_def, hn, vecOuterProd_neg_right, neg_add_cancel]
/-- Boundary-face outer-product jump `⟦q⟧ = q ⊗ n ∈ ℝ^{m × d}` (`main.tex:175`). -/
def vecBoundaryOuterJump {m d : ℕ} (q : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ := vecOuterProd q n
theorem vecBoundaryOuterJump_def {m d : ℕ} (q : Fin m → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vecBoundaryOuterJump q n = vecOuterProd q n := rfl
@[simp, grind =] theorem vecBoundaryOuterJump_apply {m d : ℕ} (q : Fin m → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    vecBoundaryOuterJump q n r j = q r * n j := rfl
/-- Equal-dimension symmetric outer product `q ⊙ n = (1 / 2) (q ⊗ n + n ⊗ q)` (`main.tex:160`). -/
def symOuterProd {d : ℕ} (q : Fin d → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (vecOuterProd q n + (vecOuterProd q n).transpose)
theorem symOuterProd_def {d : ℕ} (q : Fin d → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    symOuterProd q n = (1 / 2 : ℝ) • (vecOuterProd q n + (vecOuterProd q n).transpose) := rfl
@[simp, grind =] theorem symOuterProd_apply {d : ℕ} (q : Fin d → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    symOuterProd q n i j = (q i * n j + q j * n i) / 2 := by simp [symOuterProd_def]; ring
/-- `symOuterProd q n` is a symmetric `d × d` matrix. -/
theorem symOuterProd_isSymm {d : ℕ} (q : Fin d → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    (symOuterProd q n).IsSymm := by ext i j; simp [Matrix.transpose_apply]; ring
/-- In one spatial dimension (`d = 1`), `symOuterProd` coincides with `vecOuterProd`. -/
theorem symOuterProd_eq_vecOuterProd_1d (q : Fin 1 → ℝ) (n : EuclideanSpace ℝ (Fin 1)) :
    symOuterProd q n = vecOuterProd q n := by ext i j; fin_cases i; fin_cases j; simp
/-- Equal-dimension interior symmetric outer-product jump `q⁺ ⊙ n⁺ + q⁻ ⊙ n⁻` (`main.tex:168`). -/
def symOuterJump {d : ℕ} (qMinus qPlus : Fin d → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := symOuterProd qPlus nPlus + symOuterProd qMinus nMinus
theorem symOuterJump_def {d : ℕ} (qMinus qPlus : Fin d → ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    symOuterJump qMinus qPlus nMinus nPlus =
      symOuterProd qPlus nPlus + symOuterProd qMinus nMinus := rfl
@[simp, grind =] theorem symOuterJump_apply {d : ℕ} (qMinus qPlus : Fin d → ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    symOuterJump qMinus qPlus nMinus nPlus i j =
      (qPlus i * nPlus j + qPlus j * nPlus i) / 2 +
        (qMinus i * nMinus j + qMinus j * nMinus i) / 2 := by simp [symOuterJump_def]
/-- Interior-face arithmetic average `{{ψ}} = (1 / 2) (ψ⁻ + ψ⁺) ∈ ℝ^{m × d}` (`main.tex:169`). -/
def matAvg {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (ψMinus + ψPlus)
theorem matAvg_def {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ) :
    matAvg ψMinus ψPlus = (1 / 2 : ℝ) • (ψMinus + ψPlus) := rfl
@[simp, grind =] theorem matAvg_apply {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ)
    (r : Fin m) (j : Fin d) :
    matAvg ψMinus ψPlus r j = (ψMinus r j + ψPlus r j) / 2 := by simp [matAvg_def]; ring
@[simp] theorem matAvg_self {m d : ℕ} (ψ : Matrix (Fin m) (Fin d) ℝ) : matAvg ψ ψ = ψ := by
  ext r j; simp
theorem matAvg_comm {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ) :
    matAvg ψPlus ψMinus = matAvg ψMinus ψPlus := by ext r j; simp; ring
/-- Interior-face normal jump `⟦ψ⟧ = ψ⁻ n⁻ + ψ⁺ n⁺ ∈ ℝ^m` of matrix traces (`main.tex:170`). -/
def matJump {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  ψMinus.mulVec (fun j ↦ nMinus j) + ψPlus.mulVec (fun j ↦ nPlus j)
theorem matJump_def {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    matJump ψMinus ψPlus nMinus nPlus =
      ψMinus.mulVec (fun j ↦ nMinus j) + ψPlus.mulVec (fun j ↦ nPlus j) := rfl
@[simp, grind =] theorem matJump_apply {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    matJump ψMinus ψPlus nMinus nPlus r =
      (∑ j : Fin d, ψMinus r j * nMinus j) + ∑ j : Fin d, ψPlus r j * nPlus j := by
  simp [matJump_def, Matrix.mulVec, dotProduct]
@[simp] theorem matJump_self_of_neg {m d : ℕ} (ψ : Matrix (Fin m) (Fin d) ℝ)
    {nMinus nPlus : EuclideanSpace ℝ (Fin d)} (hn : nPlus = -nMinus) :
    matJump ψ ψ nMinus nPlus = 0 := by ext r; simp [hn]
/-- Boundary-face normal trace `⟦ψ⟧ = ψ n ∈ ℝ^m` of a matrix field (`main.tex:175`). -/
def matBoundaryJump {m d : ℕ} (ψ : Matrix (Fin m) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ := ψ.mulVec (fun j ↦ n j)
theorem matBoundaryJump_def {m d : ℕ} (ψ : Matrix (Fin m) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : matBoundaryJump ψ n = ψ.mulVec (fun j ↦ n j) := rfl
@[simp, grind =] theorem matBoundaryJump_apply {m d : ℕ} (ψ : Matrix (Fin m) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    matBoundaryJump ψ n r = ∑ j : Fin d, ψ r j * n j := by
  simp [matBoundaryJump_def, Matrix.mulVec, dotProduct]
/-- **DG Interface Product Identity**: on any interior interface with opposite outward normals
`nPlus = -nMinus`, the sum of one-sided normal flux contractions decomposes into
`{{ψ}} : ⟦v⟧ + ⟦ψ⟧ · {{v}}`. -/
theorem dg_interface_product_identity {m d : ℕ} (ψMinus ψPlus : Matrix (Fin m) (Fin d) ℝ)
    (vMinus vPlus : Fin m → ℝ) {nMinus nPlus : EuclideanSpace ℝ (Fin d)} (hn : nPlus = -nMinus) :
    (∑ r : Fin m, (ψPlus.mulVec (fun j ↦ nPlus j) r * vPlus r +
        ψMinus.mulVec (fun j ↦ nMinus j) r * vMinus r)) =
      frobeniusInner (matAvg ψMinus ψPlus) (vecOuterJump vMinus vPlus nMinus nPlus) +
        ∑ r : Fin m, matJump ψMinus ψPlus nMinus nPlus r * vecAvg vMinus vPlus r := by
  rw [frobeniusInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, matAvg_apply, vecOuterJump_apply, matJump_apply,
    vecAvg_apply, hn, PiLp.neg_apply, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
end InterfaceOperators

/-! ### 2. Stabilized Numerical Flux and Rusanov Monotonicity -/

section NumericalFlux
/-- Stabilized numerical flux `{{q}}_α = {{f(q)}} + (α / 2) ⟦q⟧ ∈ ℝ^{m × d}` from Eq. (2)
(`main.tex:181`). -/
def stabilizedFlux {m d : ℕ} (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (α : ℝ)
    (qMinus qPlus : Fin m → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  matAvg (f qMinus) (f qPlus) + (α / 2) • vecOuterJump qMinus qPlus nMinus nPlus
theorem stabilizedFlux_def {m d : ℕ} (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (α : ℝ)
    (qMinus qPlus : Fin m → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    stabilizedFlux f α qMinus qPlus nMinus nPlus =
      matAvg (f qMinus) (f qPlus) + (α / 2) • vecOuterJump qMinus qPlus nMinus nPlus := rfl
@[simp, grind =] theorem stabilizedFlux_apply {m d : ℕ}
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (α : ℝ)
    (qMinus qPlus : Fin m → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    stabilizedFlux f α qMinus qPlus nMinus nPlus r j = (f qMinus r j + f qPlus r j) / 2 +
      (α / 2) * (qPlus r * nPlus j + qMinus r * nMinus j) := by simp [stabilizedFlux_def]
/-- **Numerical Flux Consistency**: when `nPlus = -nMinus`, `stabilizedFlux` evaluated on equal
interior/exterior states `q` reproduces `f q`. -/
@[simp] theorem stabilizedFlux_self {m d : ℕ} (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (α : ℝ) (q : Fin m → ℝ) {nMinus nPlus : EuclideanSpace ℝ (Fin d)} (hn : nPlus = -nMinus) :
    stabilizedFlux f α q q nMinus nPlus = f q := by
  rw [stabilizedFlux_def, matAvg_self, vecOuterJump_self_of_neg q hn, smul_zero, add_zero]
/-- **Interface Orientation Symmetry**: swapping `(q⁻, n⁻)` and `(q⁺, n⁺)` leaves
`stabilizedFlux` invariant. -/
theorem stabilizedFlux_swap {m d : ℕ} (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (α : ℝ)
    (qMinus qPlus : Fin m → ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin d)) :
    stabilizedFlux f α qPlus qMinus nPlus nMinus =
      stabilizedFlux f α qMinus qPlus nMinus nPlus := by
  rw [stabilizedFlux_def, stabilizedFlux_def, matAvg_comm, vecOuterJump_swap]
/-- **1D Identity-Flux Upwind Recovery** (`main.tex:184`): for `d = 1, m = 1`, `f(q) = q`,
`α = 1`, `n⁻ = e₀`, `n⁺ = -e₀`, `stabilizedFlux` recovers the upwind state `q⁻`. -/
theorem stabilizedFlux_upwind_id_1d (qMinus qPlus : Fin 1 → ℝ) :
    stabilizedFlux (fun q : Fin 1 → ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ q 0) 1 qMinus qPlus
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 = qMinus 0 := by
  simp [stabilizedFlux_apply]; ring
/-- **Multidimensional Linear-Transport Upwind Recovery** (`main.tex:184`): for scalar transport
`f(q) = q ⊗ β` along a unit normal `‖n⁻‖ = 1` with `n⁺ = -n⁻` and `α = ⟪β, n⁻⟫`, the normal
numerical flux equals the upwind normal flux `⟪β, n⁻⟫ * q⁻`. -/
theorem stabilizedFlux_upwind_linearTransport {d : ℕ} (β nMinus nPlus : EuclideanSpace ℝ (Fin d))
    (qMinus qPlus : Fin 1 → ℝ) (hn_unit : ‖nMinus‖ = 1) (hn_opp : nPlus = -nMinus) :
    (stabilizedFlux (fun q : Fin 1 → ℝ ↦ Matrix.of fun _ j ↦ β j * q 0)
        (inner ℝ β nMinus) qMinus qPlus nMinus nPlus).mulVec (fun j ↦ nMinus j) 0 =
      inner ℝ β nMinus * qMinus 0 := by
  have hnorm_sq : ∑ j : Fin d, nMinus j * nMinus j = 1 := by
    have h1 : ‖nMinus‖ ^ 2 = 1 := by rw [hn_unit, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs, sq] using h1
  have hinner : inner ℝ β nMinus = ∑ j : Fin d, β j * nMinus j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  simp only [Matrix.mulVec, dotProduct, stabilizedFlux_apply, Matrix.of_apply, hn_opp,
    PiLp.neg_apply]
  have hsum :
      (∑ j : Fin d, ((β j * qMinus 0 + β j * qPlus 0) / 2 +
          inner ℝ β nMinus / 2 * (qPlus 0 * -nMinus j + qMinus 0 * nMinus j)) * nMinus j) =
        ((qMinus 0 + qPlus 0) / 2) * (∑ j : Fin d, β j * nMinus j) +
          (inner ℝ β nMinus / 2 * (qMinus 0 - qPlus 0)) * (∑ j : Fin d, nMinus j * nMinus j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hnorm_sq, ← hinner]; ring
/-- Scalar 1D Rusanov (local Lax–Friedrichs) normal numerical flux
`F_Rus(u⁻, u⁺) = (f(u⁻) + f(u⁺)) / 2 - (λ / 2) (u⁺ - u⁻)` (`main.tex:184, 217`). -/
def rusanovScalarFlux (f : ℝ → ℝ) (lam uMinus uPlus : ℝ) : ℝ :=
  (f uMinus + f uPlus) / 2 - (lam / 2) * (uPlus - uMinus)
theorem rusanovScalarFlux_def (f : ℝ → ℝ) (lam uMinus uPlus : ℝ) :
    rusanovScalarFlux f lam uMinus uPlus =
      (f uMinus + f uPlus) / 2 - (lam / 2) * (uPlus - uMinus) := rfl
@[simp, grind =] theorem rusanovScalarFlux_self (f : ℝ → ℝ) (lam u : ℝ) :
    rusanovScalarFlux f lam u u = f u := by rw [rusanovScalarFlux_def]; ring
/-- Conservation (skew-symmetry under orientation reversal `f ↦ -f` and state swap). -/
theorem rusanovScalarFlux_conservation (f : ℝ → ℝ) (lam uMinus uPlus : ℝ) :
    rusanovScalarFlux f lam uMinus uPlus +
      rusanovScalarFlux (fun u ↦ -f u) lam uPlus uMinus = 0 := by
  simp only [rusanovScalarFlux_def]; ring

/-- Agreement between `rusanovScalarFlux` and the `(0, 0)` component of `stabilizedFlux` in 1D
with right-pointing normal `n⁻ = e₀` and `n⁺ = -e₀`. -/
theorem rusanovScalarFlux_eq_stabilizedFlux_1d (f : ℝ → ℝ) (lam uMinus uPlus : ℝ) :
    rusanovScalarFlux f lam uMinus uPlus =
      stabilizedFlux (fun q : Fin 1 → ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ f (q 0)) lam
        (fun _ ↦ uMinus) (fun _ ↦ uPlus) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 := by
  simp [rusanovScalarFlux_def, stabilizedFlux_apply]; ring

/-- **Rusanov Monotonicity in Left State**: when `f : ℝ → ℝ` is differentiable and
`∀ ξ, |f'(ξ)| ≤ λ`, `u⁻ ↦ rusanovScalarFlux f λ u⁻ u⁺` is monotone nondecreasing. -/
theorem rusanovScalarFlux_mono_left {f : ℝ → ℝ} {lam : ℝ} (hf : Differentiable ℝ f)
    (hlam : ∀ ξ : ℝ, |deriv f ξ| ≤ lam) (uPlus : ℝ) :
    Monotone (fun uMinus ↦ rusanovScalarFlux f lam uMinus uPlus) := by
  intro a b hab; rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, -, hmv⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff : f b - f a = deriv f ξ * (b - a) := by field_simp [hba] at hmv; linarith
  have hmul : -lam * (b - a) ≤ deriv f ξ * (b - a) :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hlam ξ)).1 (sub_pos.mpr hlt).le
  simp only [rusanovScalarFlux_def]; linarith

/-- **Rusanov Monotonicity in Right State**: when `f : ℝ → ℝ` is differentiable and
`∀ ξ, |f'(ξ)| ≤ λ`, `u⁺ ↦ rusanovScalarFlux f λ u⁻ u⁺` is antitone nonincreasing. -/
theorem rusanovScalarFlux_anti_right {f : ℝ → ℝ} {lam : ℝ} (hf : Differentiable ℝ f)
    (hlam : ∀ ξ : ℝ, |deriv f ξ| ≤ lam) (uMinus : ℝ) :
    Antitone (fun uPlus ↦ rusanovScalarFlux f lam uMinus uPlus) := by
  intro a b hab; rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, -, hmv⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff : f b - f a = deriv f ξ * (b - a) := by field_simp [hba] at hmv; linarith
  have hmul : deriv f ξ * (b - a) ≤ lam * (b - a) :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hlam ξ)).2 (sub_pos.mpr hlt).le
  simp only [rusanovScalarFlux_def]; linarith

end NumericalFlux

/-! ### 3. Semi-Discrete SIPG Weak Formulation -/

section SemiDiscreteDG

/-- Face outer-product jump `⟦w⟧(x) ∈ ℝ^{m × d}` of `w` at `x ∈ F` (`main.tex:168, 175`). -/
def OrientedFace.jump {d m : ℕ} (F : OrientedFace d m) (w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  vecOuterJump (F.traceMinus w x) (F.tracePlus w x) F.normalMinus F.normalPlus
theorem OrientedFace.jump_def {d m : ℕ} (F : OrientedFace d m)
    (w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    F.jump w x = vecOuterJump (F.traceMinus w x) (F.tracePlus w x) F.normalMinus F.normalPlus := rfl
/-- Face viscous-gradient average `{{μ(u) ∇w}}(x) ∈ ℝ^{m × d}` of `(u, w)` at `x ∈ F`. -/
def OrientedFace.viscGradAvg {d m : ℕ} (F : OrientedFace d m) (μ : (Fin m → ℝ) → ℝ)
    (u w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  matAvg (μ (F.traceMinus u x) • F.gradTraceMinus w x)
    (μ (F.tracePlus u x) • F.gradTracePlus w x)
theorem OrientedFace.viscGradAvg_def {d m : ℕ} (F : OrientedFace d m) (μ : (Fin m → ℝ) → ℝ)
    (u w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    F.viscGradAvg μ u w x = matAvg (μ (F.traceMinus u x) • F.gradTraceMinus w x)
      (μ (F.tracePlus u x) • F.gradTracePlus w x) := rfl
/-- Face viscosity scale `(μ(u⁻(x)) + μ(u⁺(x))) / 2` used in the SIPG penalty integral on `F`. -/
def OrientedFace.viscAvg {d m : ℕ} (F : OrientedFace d m) (μ : (Fin m → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scalarAvg (μ (F.traceMinus u x)) (μ (F.tracePlus u x))
theorem OrientedFace.viscAvg_def {d m : ℕ} (F : OrientedFace d m) (μ : (Fin m → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    F.viscAvg μ u x = scalarAvg (μ (F.traceMinus u x)) (μ (F.tracePlus u x)) := rfl

/-- Semi-discrete symmetric interior-penalty viscous form `𝒜_h(u_h, v_h)` (`main.tex:204–209`). -/
def dgViscousForm {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ :=
  (∑ K ∈ cells, ∫ x in K,
      μ (u x) * frobeniusInner (spatialGradMatrix u x) (spatialGradMatrix v x) ∂vol) +
    ((penaltyFaces.map fun F ↦ (τ * (k : ℝ) ^ 2 / F.faceArea) *
        ∫ x in F.face, F.viscAvg μ u x * frobeniusInner (F.jump u x) (F.jump v x)
          ∂F.surfaceMeasure).sum) -
    (interiorFaces.map fun F ↦ ∫ x in F.face,
      (frobeniusInner (F.viscGradAvg μ u u x) (F.jump v x) +
        frobeniusInner (F.jump u x) (F.viscGradAvg μ u v x)) ∂F.surfaceMeasure).sum
theorem dgViscousForm_def {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    dgViscousForm vol cells interiorFaces penaltyFaces τ k μ u v =
      (∑ K ∈ cells, ∫ x in K,
          μ (u x) * frobeniusInner (spatialGradMatrix u x) (spatialGradMatrix v x) ∂vol) +
        ((penaltyFaces.map fun F ↦ (τ * (k : ℝ) ^ 2 / F.faceArea) *
            ∫ x in F.face, F.viscAvg μ u x * frobeniusInner (F.jump u x) (F.jump v x)
              ∂F.surfaceMeasure).sum) -
        (interiorFaces.map fun F ↦ ∫ x in F.face,
          (frobeniusInner (F.viscGradAvg μ u u x) (F.jump v x) +
            frobeniusInner (F.jump u x) (F.viscGradAvg μ u v x)) ∂F.surfaceMeasure).sum := rfl
/-- Semi-discrete convective form `ℬ_h(u_h, v_h)` (`main.tex:213–217`). -/
def dgConvectiveForm {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ :=
  (∑ K ∈ cells, ∫ x in K, frobeniusInner (f (u x)) (spatialGradMatrix v x) ∂vol) -
    (interiorFaces.map fun F ↦ ∫ x in F.face,
      frobeniusInner (stabilizedFlux f (lam F x) (F.traceMinus u x) (F.tracePlus u x)
        F.normalMinus F.normalPlus) (F.jump v x) ∂F.surfaceMeasure).sum
theorem dgConvectiveForm_def {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    dgConvectiveForm vol cells interiorFaces f lam u v =
      (∑ K ∈ cells, ∫ x in K, frobeniusInner (f (u x)) (spatialGradMatrix v x) ∂vol) -
        (interiorFaces.map fun F ↦ ∫ x in F.face,
          frobeniusInner (stabilizedFlux f (lam F x) (F.traceMinus u x) (F.tracePlus u x)
            F.normalMinus F.normalPlus) (F.jump v x) ∂F.surfaceMeasure).sum := rfl
/-- Semi-discrete DG solution of Eq. (3) (`\label{eq:weak_form}`, `main.tex:191–198`). -/
def IsSemiDiscreteDGSol {d m : ℕ} (domain : Set (EuclideanSpace ℝ (Fin d)))
    (vol : Measure (EuclideanSpace ℝ (Fin d))) (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (T τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ)
    (u₀h : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (uh : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  0 < T ∧ (∀ x ∈ domain, uh 0 x = u₀h x) ∧ ∀ t ∈ Set.Ioc 0 T,
    uh t ∈ brokenVecPolySubmodule cells m k ∧
    (∀ x ∈ domain, ∀ r : Fin m, DifferentiableAt ℝ (fun s ↦ uh s x r) t) ∧
    ∀ vh ∈ brokenVecPolySubmodule cells m k,
      IntegrableOn (fun x ↦ ∑ r : Fin m, deriv (fun s ↦ uh s x r) t * vh x r) domain vol ∧
      (∫ x in domain, (∑ r : Fin m, deriv (fun s ↦ uh s x r) t * vh x r) ∂vol) +
        dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (uh t) vh -
        dgConvectiveForm vol cells interiorFaces f lam (uh t) vh + boundaryForm (uh t) vh = 0
@[grind =] theorem isSemiDiscreteDGSol_iff {d m : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {interiorFaces penaltyFaces : List (OrientedFace d m)} {T τ : ℝ} {k : ℕ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ}
    {boundaryForm :
      (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ}
    {u₀h : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {uh : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ} :
    IsSemiDiscreteDGSol domain vol cells interiorFaces penaltyFaces T τ k μ f lam
        boundaryForm u₀h uh ↔
      0 < T ∧ (∀ x ∈ domain, uh 0 x = u₀h x) ∧ ∀ t ∈ Set.Ioc 0 T,
        uh t ∈ brokenVecPolySubmodule cells m k ∧
        (∀ x ∈ domain, ∀ r : Fin m, DifferentiableAt ℝ (fun s ↦ uh s x r) t) ∧
        ∀ vh ∈ brokenVecPolySubmodule cells m k,
          IntegrableOn (fun x ↦ ∑ r : Fin m, deriv (fun s ↦ uh s x r) t * vh x r) domain vol ∧
          (∫ x in domain, (∑ r : Fin m, deriv (fun s ↦ uh s x r) t * vh x r) ∂vol) +
            dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (uh t) vh -
            dgConvectiveForm vol cells interiorFaces f lam (uh t) vh +
            boundaryForm (uh t) vh = 0 := Iff.rfl
/-- In the inviscid limit `μ = 0`, the semi-discrete SIPG viscous form `𝒜_h` vanishes. -/
@[simp] theorem dgViscousForm_zero_visc {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    dgViscousForm vol cells interiorFaces penaltyFaces τ k (fun _ ↦ 0) u v = 0 := by
  simp [dgViscousForm_def, OrientedFace.viscAvg_def, OrientedFace.viscGradAvg_def]
/-- For spatially constant viscosity `μ ≡ μ₀`, the SIPG viscous form `𝒜_h` is symmetric. -/
theorem dgViscousForm_symm_const_visc {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ) (μ₀ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    dgViscousForm vol cells interiorFaces penaltyFaces τ k (fun _ ↦ μ₀) u v =
      dgViscousForm vol cells interiorFaces penaltyFaces τ k (fun _ ↦ μ₀) v u := by
  simp only [dgViscousForm_def, OrientedFace.viscAvg_def, scalarAvg_self]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun K _ ↦ ?_
      simp_rw [frobeniusInner_comm (spatialGradMatrix u _) (spatialGradMatrix v _)]
    · congr 1; refine List.map_congr_left fun F _ ↦ ?_
      simp_rw [frobeniusInner_comm (F.jump u _) (F.jump v _)]
  · congr 1; refine List.map_congr_left fun F _ ↦ ?_
    have hfun : (fun x ↦ frobeniusInner (F.viscGradAvg (fun _ ↦ μ₀) u u x) (F.jump v x) +
          frobeniusInner (F.jump u x) (F.viscGradAvg (fun _ ↦ μ₀) u v x)) = fun x ↦
          frobeniusInner (F.viscGradAvg (fun _ ↦ μ₀) v v x) (F.jump u x) +
          frobeniusInner (F.jump v x) (F.viscGradAvg (fun _ ↦ μ₀) v u x) := funext fun x ↦ by
      simp only [OrientedFace.viscGradAvg_def]
      rw [frobeniusInner_comm (F.jump u x), frobeniusInner_comm (F.jump v x), add_comm]
    rw [hfun]
private lemma orientedFace_jump_const_eq_zero {d m : ℕ} (F : OrientedFace d m)
    {v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {c : Fin m → ℝ}
    (hn : F.normalPlus = -F.normalMinus) (hm : ∀ x, F.traceMinus v x = c)
    (hp' : ∀ x, F.tracePlus v x = c) (x : EuclideanSpace ℝ (Fin d)) : F.jump v x = 0 := by
  rw [OrientedFace.jump_def, hm x, hp' x, vecOuterJump_self_of_neg c hn]
private lemma penaltyFaces_sum_eq_zero {d m : ℕ} (penaltyFaces : List (OrientedFace d m))
    (τ : ℝ) (k : ℕ) (μ : (Fin m → ℝ) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (c : Fin m → ℝ) (hpen : ∀ F ∈ penaltyFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus v x = c) ∧ ∀ x, F.tracePlus v x = c) :
    (penaltyFaces.map fun F ↦ (τ * (k : ℝ) ^ 2 / F.faceArea) *
        ∫ x in F.face, F.viscAvg μ u x * frobeniusInner (F.jump u x) (F.jump v x)
          ∂F.surfaceMeasure).sum = 0 :=
  List.sum_eq_zero fun _ hy ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hy; obtain ⟨hn, hm, hp'⟩ := hpen F hF
    simp [orientedFace_jump_const_eq_zero F hn hm hp']
private lemma interiorFaces_visc_sum_eq_zero {d m : ℕ} (interiorFaces : List (OrientedFace d m))
    (μ : (Fin m → ℝ) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (c : Fin m → ℝ)
    (hint : ∀ F ∈ interiorFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus v x = c) ∧ (∀ x, F.tracePlus v x = c) ∧
      (∀ x, F.gradTraceMinus v x = 0) ∧ ∀ x, F.gradTracePlus v x = 0) :
    (interiorFaces.map fun F ↦ ∫ x in F.face,
      (frobeniusInner (F.viscGradAvg μ u u x) (F.jump v x) +
        frobeniusInner (F.jump u x) (F.viscGradAvg μ u v x)) ∂F.surfaceMeasure).sum = 0 :=
  List.sum_eq_zero fun _ hy ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hy; obtain ⟨hn, hm, hp', hgm, hgp⟩ := hint F hF
    have hg : ∀ x, F.viscGradAvg μ u v x = 0 := fun x ↦ by
      simp [OrientedFace.viscGradAvg_def, hgm x, hgp x]
    simp [orientedFace_jump_const_eq_zero F hn hm hp', hg]
private lemma interiorFaces_conv_sum_eq_zero {d m : ℕ} (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (c : Fin m → ℝ)
    (hint : ∀ F ∈ interiorFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus v x = c) ∧ ∀ x, F.tracePlus v x = c) :
    (interiorFaces.map fun F ↦ ∫ x in F.face,
      frobeniusInner (stabilizedFlux f (lam F x) (F.traceMinus u x) (F.tracePlus u x)
        F.normalMinus F.normalPlus) (F.jump v x) ∂F.surfaceMeasure).sum = 0 :=
  List.sum_eq_zero fun _ hy ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hy; obtain ⟨hn, hm, hp'⟩ := hint F hF
    simp [orientedFace_jump_const_eq_zero F hn hm hp']
/-- **Viscous Annihilation of Constant Test Functions**: on interior/periodic faces where
`F.normalPlus = -F.normalMinus`, constant traces equal `c`, and constant gradient traces vanish,
`dgViscousForm` annihilates `(fun _ ↦ c)` in its second argument. -/
theorem dgViscousForm_const_right {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (interiorFaces penaltyFaces : List (OrientedFace d m)) (τ : ℝ) (k : ℕ)
    (μ : (Fin m → ℝ) → ℝ) (u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (c : Fin m → ℝ)
    (hpen : ∀ F ∈ penaltyFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus (fun _ ↦ c) x = c) ∧ ∀ x, F.tracePlus (fun _ ↦ c) x = c)
    (hint : ∀ F ∈ interiorFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus (fun _ ↦ c) x = c) ∧ (∀ x, F.tracePlus (fun _ ↦ c) x = c) ∧
      (∀ x, F.gradTraceMinus (fun _ ↦ c) x = 0) ∧ ∀ x, F.gradTracePlus (fun _ ↦ c) x = 0) :
    dgViscousForm vol cells interiorFaces penaltyFaces τ k μ u (fun _ ↦ c) = 0 := by
  rw [dgViscousForm_def, penaltyFaces_sum_eq_zero penaltyFaces τ k μ u _ c hpen,
    interiorFaces_visc_sum_eq_zero interiorFaces μ u _ c hint]; simp
/-- **Convective Annihilation of Constant Test Functions**: when every face in `interiorFaces`
satisfies `F.normalPlus = -F.normalMinus` and maps `(fun _ ↦ c)` to `c` from both sides,
`dgConvectiveForm` vanishes identically on `(fun _ ↦ c)`. -/
theorem dgConvectiveForm_const_right {d m : ℕ} (vol : Measure (EuclideanSpace ℝ (Fin d)))
    (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (interiorFaces : List (OrientedFace d m))
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (c : Fin m → ℝ)
    (hint : ∀ F ∈ interiorFaces, F.normalPlus = -F.normalMinus ∧
      (∀ x, F.traceMinus (fun _ ↦ c) x = c) ∧ ∀ x, F.tracePlus (fun _ ↦ c) x = c) :
    dgConvectiveForm vol cells interiorFaces f lam u (fun _ ↦ c) = 0 := by
  rw [dgConvectiveForm_def, interiorFaces_conv_sum_eq_zero interiorFaces f lam u _ c hint]; simp

/-- **Semi-Discrete Conservation of Mass**: for any semi-discrete DG solution `uh` on a closed or
periodic mesh (`boundaryForm _ _ = 0`) with open measurable cells covering `domain` and interior
face trace preservation, the spatial integral of `(u̇_h)_r₀` over `domain` vanishes on `(0, T]`. -/
theorem semiDiscreteDG_mass_conservation {d m : ℕ} {domain : Set (EuclideanSpace ℝ (Fin d))}
    {vol : Measure (EuclideanSpace ℝ (Fin d))} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {interiorFaces penaltyFaces : List (OrientedFace d m)} {T τ : ℝ} {k : ℕ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {lam : OrientedFace d m → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀h : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    {uh : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hsol : IsSemiDiscreteDGSol domain vol cells interiorFaces penaltyFaces T τ k μ f lam
      (fun _ _ ↦ 0) u₀h uh)
    (hdom : domain = ⋃ K ∈ cells, K)
    (hopen : ∀ K ∈ cells, IsOpen K) (hmeas : ∀ K ∈ cells, MeasurableSet K)
    (hpen : ∀ F ∈ penaltyFaces, F.normalPlus = -F.normalMinus ∧
      ∀ vh : EuclideanSpace ℝ (Fin d) → Fin m → ℝ, ∀ c : Fin m → ℝ,
        (∀ x ∈ domain, vh x = c) → (∀ x, F.traceMinus vh x = c) ∧ ∀ x, F.tracePlus vh x = c)
    (hint : ∀ F ∈ interiorFaces, F.normalPlus = -F.normalMinus ∧
      ∀ vh : EuclideanSpace ℝ (Fin d) → Fin m → ℝ, ∀ c : Fin m → ℝ,
        (∀ x ∈ domain, vh x = c) →
          (∀ x, F.traceMinus vh x = c) ∧ (∀ x, F.tracePlus vh x = c) ∧
          (∀ x, F.gradTraceMinus vh x = 0) ∧ ∀ x, F.gradTracePlus vh x = 0)
    (r₀ : Fin m) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    ∫ x in domain, deriv (fun s ↦ uh s x r₀) t ∂vol = 0 := by
  classical
  let c : Fin m → ℝ := Pi.single r₀ 1
  let vh : EuclideanSpace ℝ (Fin d) → Fin m → ℝ := fun x ↦ if x ∈ domain then c else 0
  have hvh_dom : ∀ x ∈ domain, vh x = c := fun x hx ↦ by simp [vh, hx]
  have hvh_mem : vh ∈ brokenVecPolySubmodule cells m k := by
    rw [mem_brokenVecPolySubmodule_iff]; intro r; rw [mem_brokenPolySubmodule_iff]
    refine ⟨fun x hx ↦ ?_, fun K hK ↦ ⟨MvPolynomial.C (c r), by simp, fun x hx ↦ ?_⟩⟩
    · have hx_not : x ∉ domain := by rw [hdom]; simpa using hx
      simp [vh, hx_not]
    · simp [vh, hdom ▸ Set.mem_biUnion hK hx]
  have hvh_grad : ∀ K ∈ cells, ∀ x ∈ K, spatialGradMatrix vh x = 0 := by
    intro K hK x hx; ext r j
    rw [spatialGradMatrix_apply, coordPartial_def, Matrix.zero_apply]
    have hK_nhds : K ∈ nhds (coordSlice x j 0) := by
      rw [coordSlice_zero]; exact (hopen K hK).mem_nhds hx
    have hslice_cont : Continuous (coordSlice x j) := by
      rw [funext (coordSlice_def x j)]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ s in nhds (0 : ℝ), vh (coordSlice x j s) r = c r := by
      filter_upwards [hslice_cont.continuousAt.preimage_mem_nhds hK_nhds] with s hs
      rw [hvh_dom _ (hdom ▸ Set.mem_biUnion hK hs)]
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  have hvol_zero : ∀ M : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin d) ℝ,
      (∑ K ∈ cells, ∫ x in K, frobeniusInner (M x) (spatialGradMatrix vh x) ∂vol) = 0 := fun M ↦
    Finset.sum_eq_zero fun K hK ↦ by
      have heq : EqOn (fun x ↦ frobeniusInner (M x) (spatialGradMatrix vh x)) (fun _ ↦ 0) K :=
        fun x hx ↦ by simp [hvh_grad K hK x hx]
      rw [setIntegral_congr_fun (hmeas K hK) heq, integral_zero]
  have hA : dgViscousForm vol cells interiorFaces penaltyFaces τ k μ (uh t) vh = 0 := by
    rw [dgViscousForm_def,
      penaltyFaces_sum_eq_zero penaltyFaces τ k μ (uh t) vh c
        (fun F hF ↦ ⟨(hpen F hF).1, (hpen F hF).2 vh c hvh_dom⟩),
      interiorFaces_visc_sum_eq_zero interiorFaces μ (uh t) vh c
        (fun F hF ↦ ⟨(hint F hF).1, (hint F hF).2 vh c hvh_dom⟩)]
    have hvol := hvol_zero (fun x ↦ μ (uh t x) • spatialGradMatrix (uh t) x)
    have hrewrite : (∑ K ∈ cells, ∫ x in K,
          μ (uh t x) * frobeniusInner (spatialGradMatrix (uh t) x) (spatialGradMatrix vh x) ∂vol) =
        ∑ K ∈ cells, ∫ x in K,
          frobeniusInner (μ (uh t x) • spatialGradMatrix (uh t) x) (spatialGradMatrix vh x) ∂vol :=
      Finset.sum_congr rfl fun K hK ↦ setIntegral_congr_fun (hmeas K hK) fun x _ ↦ by
        simp [frobeniusInner_def, Finset.mul_sum, mul_assoc]
    rw [hrewrite, hvol]; ring
  have hB : dgConvectiveForm vol cells interiorFaces f lam (uh t) vh = 0 := by
    rw [dgConvectiveForm_def,
      interiorFaces_conv_sum_eq_zero interiorFaces f lam (uh t) vh c
        (fun F hF ↦ ⟨(hint F hF).1, (hint F hF).2 vh c hvh_dom |>.1,
          (hint F hF).2 vh c hvh_dom |>.2.1⟩),
      hvol_zero (fun x ↦ f (uh t x)), sub_zero]
  have hdom_meas : MeasurableSet domain := hdom ▸ Finset.measurableSet_biUnion cells hmeas
  have hbal := ((hsol.2.2 t ht).2.2 vh hvh_mem).2
  rw [hA, hB, add_zero, sub_zero, add_zero] at hbal
  have hint_eq : (∫ x in domain, (∑ r : Fin m, deriv (fun s ↦ uh s x r) t * vh x r) ∂vol) =
      ∫ x in domain, deriv (fun s ↦ uh s x r₀) t ∂vol :=
    setIntegral_congr_fun hdom_meas fun x hx ↦ by simp [hvh_dom x hx, c, Pi.single_apply]
  rwa [← hint_eq]

private lemma pt1D_coordSlice_zero (ξ s : ℝ) : coordSlice (pt1D ξ) 0 s = pt1D (ξ + s) := by
  ext i; fin_cases i; simp [coordSlice_def, pt1D_def]
private lemma hasDerivAt_of_differentiableCoordAt_1d {g : EuclideanSpace ℝ (Fin 1) → ℝ} {ξ : ℝ}
    (hg : DifferentiableCoordAt g (pt1D ξ) 0) :
    HasDerivAt (fun s ↦ g (pt1D s)) (coordPartial g 0 (pt1D ξ)) ξ := by
  rw [differentiableCoordAt_iff] at hg
  have hd : HasDerivAt (fun s ↦ g (coordSlice (pt1D ξ) 0 s))
      (coordPartial g 0 (pt1D ξ)) 0 := by rw [coordPartial_def]; exact hg.hasDerivAt
  have hd' : HasDerivAt (fun s ↦ g (coordSlice (pt1D ξ) 0 s))
      (coordPartial g 0 (pt1D ξ)) (ξ - ξ) := by simpa [sub_self] using hd
  have hcomp := (hd'.comp_of_eq ξ ((hasDerivAt_id ξ).sub_const ξ) rfl).congr_deriv (mul_one _)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]; rw [pt1D_coordSlice_zero, add_sub_cancel]
private lemma uniformPeriodic_node_match {N : ℕ} (hN : 1 ≤ N) {α : Type*}
    {g : EuclideanSpace ℝ (Fin 1) → α} (hper : HasSpatialPeriod (fun _ ↦ 1) g) (j : Fin N) :
    g (pt1D (uniformIntervalNode N (((j.1 + 1) % N)))) =
      g (pt1D (uniformIntervalNode N (j.1 + 1))) := by
  by_cases hlt : j.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : j.1 + 1 = N := by omega
    rw [heq, Nat.mod_self, uniformIntervalNode_def, uniformIntervalNode_def]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_zero, zero_div, div_self hN_ne]
    have hp := hper (pt1D 0) (0 : Fin 1)
    have hpt : coordSlice (pt1D 0) 0 1 = pt1D 1 := by
      ext i; fin_cases i; simp [coordSlice_def, pt1D_def]
    rw [hpt] at hp; exact hp.symm

private lemma fin_mod_succ_bijective {N : ℕ} (hN : 1 ≤ N) :
    Function.Bijective (fun j : Fin N ↦ (⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
  have hm : (j₁.1 + 1) % N = (j₂.1 + 1) % N := congrArg Fin.val h
  by_cases h1 : j₁.1 + 1 < N <;> by_cases h2 : j₂.1 + 1 < N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, show j₂.1 + 1 = N by omega, Nat.mod_self] at hm; omega
  · rw [show j₁.1 + 1 = N by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm; omega
  · exact Fin.ext (by omega)

private lemma periodic_sum_cancel {N m : ℕ} (jNext : Fin N → Fin N)
    {v₁ v₂ v₃ : ℝ} {muVal uX fVal vA vB vN fluxA fluxB : Fin N → Fin m → ℝ}
    (hvol : v₁ + v₂ - v₃ = ∑ j : Fin N, ∑ r : Fin m, (-fluxB j r * vB j r + fluxA j r * vA j r))
    (hflux : ∀ j r, fluxB j r = -(muVal j r * uX j r) + fVal j r)
    (hshift : (∑ j : Fin N, ∑ r : Fin m, fluxB j r * vN j r) =
      ∑ j : Fin N, ∑ r : Fin m, fluxA j r * vA j r) :
    v₁ + (v₂ - ∑ j : Fin N, ∑ r : Fin m, muVal j r * uX j r * (vB j r - vN j r)) -
      (v₃ - ∑ j : Fin N, ∑ r : Fin m, fVal j r * (vB j r - vN j r)) = 0 := by
  have _ := jNext
  rw [show v₁ + (v₂ - ∑ j, ∑ r, muVal j r * uX j r * (vB j r - vN j r)) -
      (v₃ - ∑ j, ∑ r, fVal j r * (vB j r - vN j r)) =
      (v₁ + v₂ - v₃) + ((∑ j, ∑ r, fVal j r * (vB j r - vN j r)) -
        ∑ j, ∑ r, muVal j r * uX j r * (vB j r - vN j r)) by ring, hvol]
  have htel :
      (∑ j : Fin N, ∑ r : Fin m, (-fluxB j r * vB j r + fluxA j r * vA j r)) +
        ((∑ j : Fin N, ∑ r : Fin m, fVal j r * (vB j r - vN j r)) -
          ∑ j : Fin N, ∑ r : Fin m, muVal j r * uX j r * (vB j r - vN j r)) =
      (∑ j : Fin N, ∑ r : Fin m, fluxA j r * vA j r) -
        ∑ j : Fin N, ∑ r : Fin m, fluxB j r * vN j r := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hflux j r]; ring
  rw [htel, hshift, sub_self]

/-- **1D Periodic Strong-to-Weak Consistency**: any classical strong solution `u` of Eq. (1) on
`ℝ^1` that is spatially `1`-periodic with continuous spatial derivatives of `u` and of
`-μ(u) ∂_x u + f(u)` at `t ∈ (0, T]` satisfies the exact semi-discrete DG weak balance on any
`N`-cell uniform partition (`1 ≤ N`) against every broken polynomial test function `p j r`. -/
theorem strong_sol_1d_periodic_weak_consistency {N m : ℕ} (hN : 1 ≤ N) {T : ℝ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin 1) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → Fin m → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → Fin m → ℝ}
    (hstrong : IsStrongConvectionDiffusionSol Set.univ T μ f u₀ u)
    (hper_u : ∀ t, HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ u x t))
    (hper_du : ∀ t, HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ spatialGradMatrix (fun z ↦ u z t) x))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hu_cont : ∀ r : Fin m, Continuous (fun ξ : ℝ ↦ coordPartial (fun z ↦ u z t r) 0 (pt1D ξ)))
    (hflux_cont : ∀ r : Fin m, Continuous (fun ξ : ℝ ↦
      coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0 (pt1D ξ)))
    (hf_cont : ∀ r : Fin m, Continuous (fun ξ : ℝ ↦ f (u (pt1D ξ) t) r 0))
    (hμ_cont : Continuous (fun ξ : ℝ ↦ μ (u (pt1D ξ) t)))
    (p : Fin N → Fin m → Polynomial ℝ) (lam : Fin N → ℝ) :
    let a : Fin N → ℝ := fun j ↦ uniformIntervalNode N j.1
    let b : Fin N → ℝ := fun j ↦ uniformIntervalNode N (j.1 + 1)
    let jNext : Fin N → Fin N := fun j ↦ ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
    let vVal : Fin N → ℝ → Fin m → ℝ := fun j ξ r ↦ (p j r).eval ξ
    let dvVal : Fin N → ℝ → Fin m → ℝ := fun j ξ r ↦ (p j r).derivative.eval ξ
    (∑ j : Fin N, ∫ ξ in a j..b j,
        ∑ r : Fin m, deriv (fun s ↦ u (pt1D ξ) s r) t * vVal j ξ r) +
      ((∑ j : Fin N, ∫ ξ in a j..b j,
          μ (u (pt1D ξ) t) *
            ∑ r : Fin m, coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) * dvVal j ξ r) -
        ∑ j : Fin N,
          (frobeniusInner
              (matAvg (μ (u (pt1D (b j)) t) • spatialGradMatrix (fun z ↦ u z t) (pt1D (b j)))
                (μ (u (pt1D (a (jNext j))) t) •
                  spatialGradMatrix (fun z ↦ u z t) (pt1D (a (jNext j)))))
              (vecOuterJump (vVal j (b j)) (vVal (jNext j) (a (jNext j))) (pt1D 1) (-pt1D 1)) +
            frobeniusInner
              (vecOuterJump (u (pt1D (b j)) t) (u (pt1D (a (jNext j))) t) (pt1D 1) (-pt1D 1))
              (matAvg (μ (u (pt1D (b j)) t) • Matrix.of fun r _ ↦ dvVal j (b j) r)
                (μ (u (pt1D (a (jNext j))) t) •
                  Matrix.of fun r _ ↦ dvVal (jNext j) (a (jNext j)) r)))) -
      ((∑ j : Fin N, ∫ ξ in a j..b j, ∑ r : Fin m, f (u (pt1D ξ) t) r 0 * dvVal j ξ r) -
        ∑ j : Fin N,
          frobeniusInner
            (stabilizedFlux f (lam j) (u (pt1D (b j)) t) (u (pt1D (a (jNext j))) t)
              (pt1D 1) (-pt1D 1))
            (vecOuterJump (vVal j (b j)) (vVal (jNext j) (a (jNext j)))
              (pt1D 1) (-pt1D 1))) = 0 := by
  intro a b jNext vVal dvVal
  have hu_node : ∀ j, u (pt1D (a (jNext j))) t = u (pt1D (b j)) t :=
    fun j ↦ uniformPeriodic_node_match hN (hper_u t) j
  have hdu_node : ∀ j, spatialGradMatrix (fun z ↦ u z t) (pt1D (a (jNext j))) =
      spatialGradMatrix (fun z ↦ u z t) (pt1D (b j)) :=
    fun j ↦ uniformPeriodic_node_match hN (hper_du t) j
  have hpde : ∀ ξ r, deriv (fun s ↦ u (pt1D ξ) s r) t =
      -coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0 (pt1D ξ) := fun ξ r ↦ by
    have heq := (hstrong.2.2 (pt1D ξ) (mem_univ _) t ht r).2.2
    rw [Fin.sum_univ_one] at heq; linarith
  have hi1 : ∀ j r, IntervalIntegrable
      (fun ξ ↦ -coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0 (pt1D ξ) *
        vVal j ξ r) volume (a j) (b j) :=
    fun j r ↦ ((hflux_cont r).neg.mul (p j r).continuous).intervalIntegrable _ _
  have hi2 : ∀ j r, IntervalIntegrable
      (fun ξ ↦ μ (u (pt1D ξ) t) * coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) * dvVal j ξ r)
      volume (a j) (b j) :=
    fun j r ↦ ((hμ_cont.mul (hu_cont r)).mul (p j r).derivative.continuous).intervalIntegrable _ _
  have hi3 : ∀ j r, IntervalIntegrable (fun ξ ↦ f (u (pt1D ξ) t) r 0 * dvVal j ξ r)
      volume (a j) (b j) :=
    fun j r ↦ ((hf_cont r).mul (p j r).derivative.continuous).intervalIntegrable _ _
  have hibp : ∀ j r, (∫ ξ in a j..b j,
        (-coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0 (pt1D ξ) * vVal j ξ r +
        μ (u (pt1D ξ) t) * coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) * dvVal j ξ r -
        f (u (pt1D ξ) t) r 0 * dvVal j ξ r)) =
      -convectionDiffusionFlux μ f u (pt1D (b j)) t r 0 * vVal j (b j) r +
        convectionDiffusionFlux μ f u (pt1D (a j)) t r 0 * vVal j (a j) r := fun j r ↦ by
    let Φ : ℝ → ℝ := fun ξ ↦ -convectionDiffusionFlux μ f u (pt1D ξ) t r 0 * vVal j ξ r
    have hΦ : ∀ ξ, HasDerivAt Φ (-coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0
          (pt1D ξ) * vVal j ξ r + μ (u (pt1D ξ) t) * coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) *
          dvVal j ξ r - f (u (pt1D ξ) t) r 0 * dvVal j ξ r) ξ := fun ξ ↦ by
      have hdF : HasDerivAt (fun s ↦ -convectionDiffusionFlux μ f u (pt1D s) t r 0)
          (-coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0 (pt1D ξ)) ξ :=
        (hasDerivAt_of_differentiableCoordAt_1d
          ((hstrong.2.2 (pt1D ξ) (mem_univ _) t ht r).2.1 0).2).neg
      exact (hdF.mul ((p j r).hasDerivAt ξ)).congr_deriv
        (by rw [convectionDiffusionFlux_apply]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hΦ ξ)
      (((hi1 j r).add (hi2 j r)).sub (hi3 j r))
    dsimp only [Φ] at hftc; linarith
  have hvol_comb : (∑ j, ∫ ξ in a j..b j, ∑ r, deriv (fun s ↦ u (pt1D ξ) s r) t * vVal j ξ r) +
      (∑ j, ∫ ξ in a j..b j, μ (u (pt1D ξ) t) *
        ∑ r, coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) * dvVal j ξ r) -
      (∑ j, ∫ ξ in a j..b j, ∑ r, f (u (pt1D ξ) t) r 0 * dvVal j ξ r) =
      ∑ j, ∑ r, (-convectionDiffusionFlux μ f u (pt1D (b j)) t r 0 * vVal j (b j) r +
        convectionDiffusionFlux μ f u (pt1D (a j)) t r 0 * vVal j (a j) r) := by
    have h1 : ∀ j, (∫ ξ in a j..b j, ∑ r, deriv (fun s ↦ u (pt1D ξ) s r) t * vVal j ξ r) =
        ∑ r, ∫ ξ in a j..b j, -coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r 0) 0
          (pt1D ξ) * vVal j ξ r := fun j ↦ by
      simp_rw [hpde]; exact intervalIntegral.integral_finsetSum fun r _ ↦ hi1 j r
    have h2 : ∀ j, (∫ ξ in a j..b j, μ (u (pt1D ξ) t) *
          ∑ r, coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) * dvVal j ξ r) =
        ∑ r, ∫ ξ in a j..b j, μ (u (pt1D ξ) t) * coordPartial (fun z ↦ u z t r) 0 (pt1D ξ) *
          dvVal j ξ r := fun j ↦ by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      exact intervalIntegral.integral_finsetSum fun r _ ↦ hi2 j r
    have h3 : ∀ j, (∫ ξ in a j..b j, ∑ r, f (u (pt1D ξ) t) r 0 * dvVal j ξ r) =
        ∑ r, ∫ ξ in a j..b j, f (u (pt1D ξ) t) r 0 * dvVal j ξ r :=
      fun j ↦ intervalIntegral.integral_finsetSum fun r _ ↦ hi3 j r
    simp_rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← intervalIntegral.integral_add (hi1 j r) (hi2 j r),
      ← intervalIntegral.integral_sub ((hi1 j r).add (hi2 j r)) (hi3 j r), hibp j r]
  have hface_visc : (∑ j, (frobeniusInner (matAvg
          (μ (u (pt1D (b j)) t) • spatialGradMatrix (fun z ↦ u z t) (pt1D (b j)))
          (μ (u (pt1D (a (jNext j))) t) •
            spatialGradMatrix (fun z ↦ u z t) (pt1D (a (jNext j)))))
          (vecOuterJump (vVal j (b j)) (vVal (jNext j) (a (jNext j))) (pt1D 1) (-pt1D 1)) +
        frobeniusInner
          (vecOuterJump (u (pt1D (b j)) t) (u (pt1D (a (jNext j))) t) (pt1D 1) (-pt1D 1))
          (matAvg (μ (u (pt1D (b j)) t) • Matrix.of fun r _ ↦ dvVal j (b j) r)
            (μ (u (pt1D (a (jNext j))) t) •
              Matrix.of fun r _ ↦ dvVal (jNext j) (a (jNext j)) r)))) =
      ∑ j, ∑ r, μ (u (pt1D (b j)) t) * coordPartial (fun z ↦ u z t r) 0 (pt1D (b j)) *
        (vVal j (b j) r - vVal (jNext j) (a (jNext j)) r) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hu_node j, hdu_node j, matAvg_self, vecOuterJump_self_of_neg _ rfl,
        frobeniusInner_zero_left, add_zero, frobeniusInner_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fin.sum_univ_one]
      simp only [Matrix.smul_apply, smul_eq_mul, spatialGradMatrix_apply, vecOuterJump_apply,
        PiLp.neg_apply, pt1D_apply_zero]; ring
  have hface_conv : (∑ j, frobeniusInner (stabilizedFlux f (lam j) (u (pt1D (b j)) t)
        (u (pt1D (a (jNext j))) t) (pt1D 1) (-pt1D 1))
        (vecOuterJump (vVal j (b j)) (vVal (jNext j) (a (jNext j))) (pt1D 1) (-pt1D 1))) =
      ∑ j, ∑ r, f (u (pt1D (b j)) t) r 0 * (vVal j (b j) r - vVal (jNext j) (a (jNext j)) r) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hu_node j, stabilizedFlux_self f (lam j) _ rfl, frobeniusInner_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fin.sum_univ_one]
      simp only [vecOuterJump_apply, PiLp.neg_apply, pt1D_apply_zero]; ring
  have hshift_sum : (∑ j, ∑ r, convectionDiffusionFlux μ f u (pt1D (b j)) t r 0 *
        vVal (jNext j) (a (jNext j)) r) =
      ∑ j, ∑ r, convectionDiffusionFlux μ f u (pt1D (a j)) t r 0 * vVal j (a j) r := by
    have hflux_per : ∀ j r, convectionDiffusionFlux μ f u (pt1D (b j)) t r 0 =
        convectionDiffusionFlux μ f u (pt1D (a (jNext j))) t r 0 := fun j r ↦ by
      have hgrad_r := congrFun (congrFun (hdu_node j) r) 0
      simp only [spatialGradMatrix_apply] at hgrad_r
      simp only [convectionDiffusionFlux_apply, hu_node j, hgrad_r]
    simp_rw [hflux_per]
    exact Fintype.sum_bijective jNext (fin_mod_succ_bijective hN) _ _ fun _ ↦ rfl
  rw [hface_visc, hface_conv]
  exact periodic_sum_cancel jNext hvol_comb
    (fun j r ↦ by simp [convectionDiffusionFlux_apply]) hshift_sum

end SemiDiscreteDG

end Papers.arxiv_2402_16517
