module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Phase Space Coordinates, Symplectic Forms, and Quadratic Hamiltonians

Core definitions and foundational equivalences for Chung-Ru Lee, *Determination of the Hamiltonian
from the Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v1`):

- **Phase space coordinates**: `PhaseSpace n := (Fin n ⊕ Fin n) → ℝ` storing $\xi = (\mathbf{p},
  \mathbf{x})^T$, with momentum/position projections `momentumCoord`, `positionCoord`, assembly
  `phaseVec`, `2 × 2` block extraction `block11`–`block22`, and derivative helpers
  `hasDerivAt_mulVec`, `hasDerivAt_phaseVec`, `hasDerivAt_momentumCoord`,
  `hasDerivAt_positionCoord`.
- **Constant symplectic forms and matrix representation**: `symplecticMatrix ω` representing a
  linear symplectic form `ω : TauCeti.SymplecticForm (PhaseSpace n)` by
  $\underline{\omega}_{ij} = \omega(e_i, e_j)$, inverse construction `symplecticFormOfMatrix`,
  the canonical symplectic structure `canonicalSymplecticMatrix` / `canonicalSymplecticForm`
  ($\omega = \sum_i dp_i \wedge dx_i$), the fundamental Hamiltonian vector field `hamiltonianVec`
  defined by $i_{\mathbf{X}_H}\omega = -dH$ (`main.tex` eq. `\label{eq:fundamental}`) and related
  to `TauCeti.SymplecticForm.hamiltonianVectorField` by `hamiltonianVec ω H =
  -ω.hamiltonianVectorField H`, Lee's Poisson bracket `poissonBracket ω F G` satisfying
  $\{\xi_i, H\}_\omega = (\mathbf{X}_H)_i$, quadratic Hamiltonians
  `quadraticHamiltonian S ξ = (1 / 2) * (ξ ⬝ᵥ S *ᵥ ξ)` with half-Hessian matrix
  `underlineH S = (1 / 2) • S`, and the fundamental linear Hamiltonian vector field identity
  `hamiltonianVec_quadraticHamiltonian`:
  $\mathbf{X}_H(\xi) = (2\,\underline{\omega}^{-1}\underline{H})\,\xi =
  (\underline{\omega}^{-1} S)\,\xi$.

## Main declarations

- `Papers.arxiv_2406_10925.PhaseSpace`, `Papers.arxiv_2406_10925.phaseVec`,
  `Papers.arxiv_2406_10925.momentumCoord`, `Papers.arxiv_2406_10925.positionCoord`
- `Papers.arxiv_2406_10925.block11`, `Papers.arxiv_2406_10925.block12`,
  `Papers.arxiv_2406_10925.block21`, `Papers.arxiv_2406_10925.block22`
- `Papers.arxiv_2406_10925.symplecticMatrix`,
  `Papers.arxiv_2406_10925.symplecticFormOfMatrix`,
  `Papers.arxiv_2406_10925.canonicalSymplecticMatrix`,
  `Papers.arxiv_2406_10925.canonicalSymplecticForm`
- `Papers.arxiv_2406_10925.hamiltonianVec`, `Papers.arxiv_2406_10925.poissonBracket`,
  `Papers.arxiv_2406_10925.quadraticHamiltonian`, `Papers.arxiv_2406_10925.underlineH`,
  `Papers.arxiv_2406_10925.hamiltonianVec_quadraticHamiltonian`

## Source correspondence

- `main.tex`:
  - Lines 134–140, 180–187:
    `symplecticMatrix`, `hamiltonianVec`, `poissonBracket`, `quadraticHamiltonian`,
    `underlineH`, `hamiltonianVec_quadraticHamiltonian`, `poissonBracket_coord`.
  - Lines 214–223, 271: `PhaseSpace`, `canonicalSymplecticForm`, `canonicalSymplecticMatrix`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Phase space coordinates and `2 × 2` block extraction -/

/-- Phase space $\mathbb{R}^{2n}$ parameterized in block coordinates
$\xi = (\mathbf{p}, \mathbf{x})$ over `Fin n ⊕ Fin n`, where `Sum.inl i` indexes momentum $p_i$ and
`Sum.inr i` indexes position $x_i$. -/
abbrev PhaseSpace (n : ℕ) : Type := (Fin n ⊕ Fin n) → ℝ

/-- Assemble a phase-space vector $\xi = (\mathbf{p}, \mathbf{x})$ from momentum `p : Fin n → ℝ`
and position `x : Fin n → ℝ`. -/
def phaseVec {n : ℕ} (p x : Fin n → ℝ) : PhaseSpace n :=
  Sum.elim p x

theorem phaseVec_def {n : ℕ} (p x : Fin n → ℝ) : phaseVec p x = Sum.elim p x := by rfl

@[simp]
theorem phaseVec_inl {n : ℕ} (p x : Fin n → ℝ) (i : Fin n) :
    phaseVec p x (Sum.inl i) = p i := by rfl

@[simp]
theorem phaseVec_inr {n : ℕ} (p x : Fin n → ℝ) (i : Fin n) :
    phaseVec p x (Sum.inr i) = x i := by rfl

/-- Extract the momentum component $\mathbf{p} \in \mathbb{R}^n$ of $\xi \in \mathbb{R}^{2n}$. -/
def momentumCoord {n : ℕ} (ξ : PhaseSpace n) : Fin n → ℝ :=
  fun i ↦ ξ (Sum.inl i)

theorem momentumCoord_def {n : ℕ} (ξ : PhaseSpace n) :
    momentumCoord ξ = fun i ↦ ξ (Sum.inl i) := by rfl

@[simp]
theorem momentumCoord_apply {n : ℕ} (ξ : PhaseSpace n) (i : Fin n) :
    momentumCoord ξ i = ξ (Sum.inl i) := by rfl

/-- Extract the position component $\mathbf{x} \in \mathbb{R}^n$ of $\xi \in \mathbb{R}^{2n}$. -/
def positionCoord {n : ℕ} (ξ : PhaseSpace n) : Fin n → ℝ :=
  fun i ↦ ξ (Sum.inr i)

theorem positionCoord_def {n : ℕ} (ξ : PhaseSpace n) :
    positionCoord ξ = fun i ↦ ξ (Sum.inr i) := by rfl

@[simp]
theorem positionCoord_apply {n : ℕ} (ξ : PhaseSpace n) (i : Fin n) :
    positionCoord ξ i = ξ (Sum.inr i) := by rfl

@[simp]
theorem momentumCoord_phaseVec {n : ℕ} (p x : Fin n → ℝ) :
    momentumCoord (phaseVec p x) = p := by rfl

@[simp]
theorem positionCoord_phaseVec {n : ℕ} (p x : Fin n → ℝ) :
    positionCoord (phaseVec p x) = x := by rfl

@[simp]
theorem phaseVec_momentum_position {n : ℕ} (ξ : PhaseSpace n) :
    phaseVec (momentumCoord ξ) (positionCoord ξ) = ξ := by
  ext k; cases k <;> rfl

@[simp]
theorem phaseVec_add {n : ℕ} (p₁ x₁ p₂ x₂ : Fin n → ℝ) :
    phaseVec (p₁ + p₂) (x₁ + x₂) = phaseVec p₁ x₁ + phaseVec p₂ x₂ := by
  ext k; cases k <;> rfl

@[simp]
theorem phaseVec_sub {n : ℕ} (p₁ x₁ p₂ x₂ : Fin n → ℝ) :
    phaseVec (p₁ - p₂) (x₁ - x₂) = phaseVec p₁ x₁ - phaseVec p₂ x₂ := by
  ext k; cases k <;> rfl

@[simp]
theorem phaseVec_neg {n : ℕ} (p x : Fin n → ℝ) :
    phaseVec (-p) (-x) = -phaseVec p x := by
  ext k; cases k <;> rfl

@[simp]
theorem phaseVec_smul {n : ℕ} (c : ℝ) (p x : Fin n → ℝ) :
    phaseVec (c • p) (c • x) = c • phaseVec p x := by
  ext k; cases k <;> rfl

@[simp]
theorem phaseVec_zero {n : ℕ} : phaseVec (0 : Fin n → ℝ) 0 = 0 := by
  ext k; cases k <;> rfl

@[simp]
theorem dotProduct_phaseVec {n : ℕ} (p₁ x₁ p₂ x₂ : Fin n → ℝ) :
    phaseVec p₁ x₁ ⬝ᵥ phaseVec p₂ x₂ = p₁ ⬝ᵥ p₂ + x₁ ⬝ᵥ x₂ := by
  simp [dotProduct, Fintype.sum_sum_type, phaseVec]

theorem phaseVec_eq_iff {n : ℕ} {p₁ x₁ p₂ x₂ : Fin n → ℝ} :
    phaseVec p₁ x₁ = phaseVec p₂ x₂ ↔ p₁ = p₂ ∧ x₁ = x₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg momentumCoord h, by simpa using congrArg positionCoord h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Top-left $n \times n$ block $M_{11}$ of a $2n \times 2n$ block matrix. -/
def block11 {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.toBlocks₁₁

theorem block11_def {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    block11 M = M.toBlocks₁₁ := by rfl

/-- Top-right $n \times n$ block $M_{12}$ of a $2n \times 2n$ block matrix. -/
def block12 {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.toBlocks₁₂

theorem block12_def {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    block12 M = M.toBlocks₁₂ := by rfl

/-- Bottom-left $n \times n$ block $M_{21}$ of a $2n \times 2n$ block matrix. -/
def block21 {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.toBlocks₂₁

theorem block21_def {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    block21 M = M.toBlocks₂₁ := by rfl

/-- Bottom-right $n \times n$ block $M_{22}$ of a $2n \times 2n$ block matrix. -/
def block22 {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  M.toBlocks₂₂

theorem block22_def {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    block22 M = M.toBlocks₂₂ := by rfl

@[simp]
theorem block11_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (i j : Fin n) : block11 M i j = M (Sum.inl i) (Sum.inl j) := by rfl

@[simp]
theorem block12_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (i j : Fin n) : block12 M i j = M (Sum.inl i) (Sum.inr j) := by rfl

@[simp]
theorem block21_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (i j : Fin n) : block21 M i j = M (Sum.inr i) (Sum.inl j) := by rfl

@[simp]
theorem block22_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (i j : Fin n) : block22 M i j = M (Sum.inr i) (Sum.inr j) := by rfl

@[simp]
theorem block11_fromBlocks {n : ℕ} {R : Type*} (A B C D : Matrix (Fin n) (Fin n) R) :
    block11 (fromBlocks A B C D) = A := by rfl

@[simp]
theorem block12_fromBlocks {n : ℕ} {R : Type*} (A B C D : Matrix (Fin n) (Fin n) R) :
    block12 (fromBlocks A B C D) = B := by rfl

@[simp]
theorem block21_fromBlocks {n : ℕ} {R : Type*} (A B C D : Matrix (Fin n) (Fin n) R) :
    block21 (fromBlocks A B C D) = C := by rfl

@[simp]
theorem block22_fromBlocks {n : ℕ} {R : Type*} (A B C D : Matrix (Fin n) (Fin n) R) :
    block22 (fromBlocks A B C D) = D := by rfl

theorem fromBlocks_blocks {n : ℕ} {R : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    fromBlocks (block11 M) (block12 M) (block21 M) (block22 M) = M := by
  exact fromBlocks_toBlocks M

@[simp]
theorem fromBlocks_mulVec_phaseVec {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (p x : Fin n → ℝ) :
    fromBlocks A B C D *ᵥ phaseVec p x = phaseVec (A *ᵥ p + B *ᵥ x) (C *ᵥ p + D *ᵥ x) := by
  simp [phaseVec, fromBlocks_mulVec]

theorem momentumCoord_mulVec {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (p x : Fin n → ℝ) :
    momentumCoord (M *ᵥ phaseVec p x) = block11 M *ᵥ p + block12 M *ᵥ x := by
  conv_lhs => rw [← fromBlocks_blocks M, fromBlocks_mulVec_phaseVec, momentumCoord_phaseVec]

theorem positionCoord_mulVec {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (p x : Fin n → ℝ) :
    positionCoord (M *ᵥ phaseVec p x) = block21 M *ᵥ p + block22 M *ᵥ x := by
  conv_lhs => rw [← fromBlocks_blocks M, fromBlocks_mulVec_phaseVec, positionCoord_phaseVec]

/-- Time derivative of a linear matrix-vector product `s ↦ A *ᵥ f s`. -/
theorem hasDerivAt_mulVec {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℝ) {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ f') t := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := A.mulVecLin.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hf

/-- Time derivative of a combined trajectory `s ↦ phaseVec (p s) (x s)`. -/
theorem hasDerivAt_phaseVec {n : ℕ} {p x : ℝ → Fin n → ℝ} {p' x' : Fin n → ℝ} {t : ℝ}
    (hp : HasDerivAt p p' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ phaseVec (p s) (x s)) (phaseVec p' x') t := by
  rw [hasDerivAt_pi] at hp hx ⊢
  intro k
  cases k with
  | inl i => exact hp i
  | inr i => exact hx i

/-- Time derivative of the momentum projection `s ↦ momentumCoord (ξ s)`. -/
theorem hasDerivAt_momentumCoord {n : ℕ} {ξ : ℝ → PhaseSpace n} {ξ' : PhaseSpace n} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ momentumCoord (ξ s)) (momentumCoord ξ') t := by
  rw [hasDerivAt_pi] at hξ ⊢
  intro i
  exact hξ (Sum.inl i)

/-- Time derivative of the position projection `s ↦ positionCoord (ξ s)`. -/
theorem hasDerivAt_positionCoord {n : ℕ} {ξ : ℝ → PhaseSpace n} {ξ' : PhaseSpace n} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ positionCoord (ξ s)) (positionCoord ξ') t := by
  rw [hasDerivAt_pi] at hξ ⊢
  intro i
  exact hξ (Sum.inr i)

/-! ### Constant symplectic forms, quadratic Hamiltonians, and Hamiltonian vector fields -/

/-- The antisymmetric matrix $\underline{\omega}_{ij} = \omega(e_i, e_j)$ of a linear symplectic
form $\omega$ on `PhaseSpace n` (`main.tex` line 222). -/
def symplecticMatrix {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦ ω (Pi.single i 1) (Pi.single j 1)

theorem symplecticMatrix_def {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n)) :
    symplecticMatrix ω = Matrix.of fun i j ↦ ω (Pi.single i 1) (Pi.single j 1) := by rfl

@[simp]
theorem symplecticMatrix_apply {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n))
    (i j : Fin n ⊕ Fin n) :
    symplecticMatrix ω i j = ω (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Evaluating a symplectic form $\omega$ on `u, v : PhaseSpace n` equals the bilinear pairing
`u ⬝ᵥ symplecticMatrix ω *ᵥ v`. -/
theorem symplecticForm_apply_eq_dotProduct {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n))
    (u v : PhaseSpace n) :
    ω u v = u ⬝ᵥ (symplecticMatrix ω *ᵥ v) := by
  have hu : u = ∑ i : Fin n ⊕ Fin n, u i • Pi.single i (1 : ℝ) := by
    ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hv : v = ∑ j : Fin n ⊕ Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hu, hv]
  change (ω.toBilinForm (∑ i : Fin n ⊕ Fin n, u i • Pi.single i 1))
    (∑ j : Fin n ⊕ Fin n, v j • Pi.single j 1) = _
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, mulVec, symplecticMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The matrix of a symplectic form is alternating (`Ωᵀ = -Ω` and zero diagonal). -/
theorem isAlternating_symplecticMatrix {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n)) :
    (symplecticMatrix ω).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ω.isAlt (Pi.single i 1)⟩
  ext i j
  simp only [transpose_apply, symplecticMatrix_apply]
  have h0 : ω (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1) = 0 :=
    ω.isAlt (Pi.single i 1 + Pi.single j 1)
  have h1 : ω (Pi.single i 1) (Pi.single i 1) = 0 := ω.isAlt (Pi.single i 1)
  have h2 : ω (Pi.single j 1) (Pi.single j 1) = 0 := ω.isAlt (Pi.single j 1)
  change (ω.toBilinForm (Pi.single i 1 + Pi.single j 1)) (Pi.single i 1 + Pi.single j 1) = 0 at h0
  simp only [map_add, LinearMap.add_apply] at h0
  change ω (Pi.single i 1) (Pi.single i 1) + ω (Pi.single j 1) (Pi.single i 1) +
      (ω (Pi.single i 1) (Pi.single j 1) + ω (Pi.single j 1) (Pi.single j 1)) = 0 at h0
  change ω (Pi.single j 1) (Pi.single i 1) = -symplecticMatrix ω i j
  rw [symplecticMatrix_apply]
  linarith

/-- The matrix of a symplectic form on `PhaseSpace n` is invertible. -/
theorem isUnit_symplecticMatrix {n : ℕ} (ω : TauCeti.SymplecticForm (PhaseSpace n)) :
    IsUnit (symplecticMatrix ω) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  apply ω.nondegenerate.2 v
  intro u
  have h := symplecticForm_apply_eq_dotProduct ω u v
  rw [hv0, dotProduct_zero] at h
  exact h

/-- Build a `TauCeti.SymplecticForm` on `PhaseSpace n` from any invertible alternating matrix `Ω`
via $\omega(u, v) = u^T \Omega v$. -/
noncomputable def symplecticFormOfMatrix {n : ℕ}
    (Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hAlt : Ω.IsAlternating) (hUnit : IsUnit Ω) :
    TauCeti.SymplecticForm (PhaseSpace n) where
  toBilinForm := Ω.toBilin'
  isAlt := hAlt.isAlt_toBilin'
  nondegenerate := by
    obtain ⟨U, hU⟩ := hUnit
    have hinv_mul : (U⁻¹.val : Matrix _ _ ℝ) * Ω = 1 := by rw [← hU]; exact U.inv_val
    constructor
    · intro u hu
      have h0 : Ω *ᵥ u = 0 := by
        ext j
        have hskew : (Ωᵀ *ᵥ u) j = -(Ω *ᵥ u) j := by
          rw [hAlt.transpose_eq_neg, neg_mulVec, Pi.neg_apply]
        have htr : u ⬝ᵥ (Ω *ᵥ Pi.single j 1) = (Ωᵀ *ᵥ u) j := by
          rw [dotProduct_mulVec, mulVec_transpose, dotProduct_single]
          simp
        have hj := hu (Pi.single j 1)
        rw [toBilin'_apply', htr, hskew] at hj
        change (Ω *ᵥ u) j = 0
        linarith
      calc u = (1 : Matrix _ _ ℝ) *ᵥ u := (one_mulVec u).symm
        _ = (U⁻¹.val * Ω) *ᵥ u := by rw [hinv_mul]
        _ = U⁻¹.val *ᵥ (Ω *ᵥ u) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, mulVec_zero]
    · intro v hv
      have h0 : Ω *ᵥ v = 0 := by
        ext i
        have hi := hv (Pi.single i 1)
        rw [toBilin'_apply', single_dotProduct, one_mul] at hi
        exact hi
      calc v = (1 : Matrix _ _ ℝ) *ᵥ v := (one_mulVec v).symm
        _ = (U⁻¹.val * Ω) *ᵥ v := by rw [hinv_mul]
        _ = U⁻¹.val *ᵥ (Ω *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, mulVec_zero]

@[simp]
theorem symplecticFormOfMatrix_apply {n : ℕ}
    (Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hAlt : Ω.IsAlternating) (hUnit : IsUnit Ω) (u v : PhaseSpace n) :
    symplecticFormOfMatrix Ω hAlt hUnit u v = u ⬝ᵥ (Ω *ᵥ v) := by
  exact toBilin'_apply' Ω u v

@[simp]
theorem symplecticMatrix_symplecticFormOfMatrix {n : ℕ}
    (Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hAlt : Ω.IsAlternating) (hUnit : IsUnit Ω) :
    symplecticMatrix (symplecticFormOfMatrix Ω hAlt hUnit) = Ω := by
  ext i j
  rw [symplecticMatrix_apply, symplecticFormOfMatrix_apply, single_dotProduct, one_mul,
    mulVec_single]
  simp

/-- The inverse of an invertible alternating matrix over `ℝ` is alternating. -/
theorem isAlternating_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hAlt : Ω.IsAlternating) (hUnit : IsUnit Ω) :
    Ω⁻¹.IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]
  obtain ⟨U, rfl⟩ := hUnit
  have hmul1 : (U : Matrix ι ι ℝ) * (↑U⁻¹ : Matrix ι ι ℝ) = 1 := Units.mul_inv U
  have hUinv : (U : Matrix ι ι ℝ)⁻¹ = (↑U⁻¹ : Matrix ι ι ℝ) := inv_eq_right_inv hmul1
  rw [hUinv]
  have h1 : (↑U⁻¹ : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hmul1, transpose_one]
  have h2 : (U : Matrix ι ι ℝ)ᵀ = -(U : Matrix ι ι ℝ) := hAlt.transpose_eq_neg
  rw [h2] at h1
  have h3 : (-(↑U⁻¹ : Matrix ι ι ℝ)ᵀ) * (U : Matrix ι ι ℝ) = 1 := by
    calc (-(↑U⁻¹ : Matrix ι ι ℝ)ᵀ) * (U : Matrix ι ι ℝ)
        = (↑U⁻¹ : Matrix ι ι ℝ)ᵀ * -(U : Matrix ι ι ℝ) := by rw [neg_mul, mul_neg]
      _ = 1 := h1
  have heq : -(↑U⁻¹ : Matrix ι ι ℝ)ᵀ = (↑U⁻¹ : Matrix ι ι ℝ) := by
    calc -(↑U⁻¹ : Matrix ι ι ℝ)ᵀ
        = (-(↑U⁻¹ : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ)) * (↑U⁻¹ : Matrix ι ι ℝ) := by
          rw [Matrix.mul_assoc, hmul1, mul_one]
      _ = 1 * (↑U⁻¹ : Matrix ι ι ℝ) := by rw [h3]
      _ = (↑U⁻¹ : Matrix ι ι ℝ) := one_mul _
  calc (↑U⁻¹ : Matrix ι ι ℝ)ᵀ = -(-(↑U⁻¹ : Matrix ι ι ℝ)ᵀ) := (neg_neg _).symm
    _ = -(↑U⁻¹ : Matrix ι ι ℝ) := by rw [heq]

/-- The canonical symplectic matrix $\underline{\omega}_{\mathrm{can}} =
\begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$ representing $\sum_{i=1}^n dp_i \wedge dx_i$ on
$\xi = (\mathbf{p}, \mathbf{x})$ (`main.tex` line 271). -/
def canonicalSymplecticMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 1 (-1) 0

theorem canonicalSymplecticMatrix_def (n : ℕ) :
    canonicalSymplecticMatrix n = fromBlocks 0 1 (-1) 0 := by rfl

theorem isAlternating_canonicalSymplecticMatrix (n : ℕ) :
    (canonicalSymplecticMatrix n).IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]
  ext i j
  cases i <;> cases j <;> simp [canonicalSymplecticMatrix, Matrix.one_apply, eq_comm]

theorem canonicalSymplecticMatrix_mul_neg (n : ℕ) :
    canonicalSymplecticMatrix n * (-canonicalSymplecticMatrix n) = 1 := by
  simp [canonicalSymplecticMatrix, fromBlocks_neg, fromBlocks_multiply]

theorem neg_mul_canonicalSymplecticMatrix (n : ℕ) :
    (-canonicalSymplecticMatrix n) * canonicalSymplecticMatrix n = 1 := by
  simp [canonicalSymplecticMatrix, fromBlocks_neg, fromBlocks_multiply]

theorem isUnit_canonicalSymplecticMatrix (n : ℕ) :
    IsUnit (canonicalSymplecticMatrix n) :=
  ⟨⟨canonicalSymplecticMatrix n, -canonicalSymplecticMatrix n,
    canonicalSymplecticMatrix_mul_neg n, neg_mul_canonicalSymplecticMatrix n⟩, rfl⟩

@[simp]
theorem inv_canonicalSymplecticMatrix (n : ℕ) :
    (canonicalSymplecticMatrix n)⁻¹ = fromBlocks 0 (-1) 1 0 := by
  have h : -canonicalSymplecticMatrix n = fromBlocks 0 (-1) 1 0 := by
    ext i j; cases i <;> cases j <;> simp [canonicalSymplecticMatrix]
  rw [← h]
  exact inv_eq_right_inv (canonicalSymplecticMatrix_mul_neg n)

/-- The canonical linear symplectic form $\omega_{\mathrm{can}} = \sum_{i=1}^n dp_i \wedge dx_i$ on
`PhaseSpace n`, satisfying
$\omega_{\mathrm{can}}((p_1,x_1), (p_2,x_2)) = p_1 \cdot x_2 - x_1 \cdot p_2$. -/
noncomputable def canonicalSymplecticForm (n : ℕ) : TauCeti.SymplecticForm (PhaseSpace n) :=
  symplecticFormOfMatrix (canonicalSymplecticMatrix n)
    (isAlternating_canonicalSymplecticMatrix n) (isUnit_canonicalSymplecticMatrix n)

@[simp]
theorem canonicalSymplecticForm_phaseVec {n : ℕ} (p₁ x₁ p₂ x₂ : Fin n → ℝ) :
    canonicalSymplecticForm n (phaseVec p₁ x₁) (phaseVec p₂ x₂) = p₁ ⬝ᵥ x₂ - x₁ ⬝ᵥ p₂ := by
  rw [canonicalSymplecticForm, symplecticFormOfMatrix_apply, canonicalSymplecticMatrix_def,
    fromBlocks_mulVec_phaseVec, dotProduct_phaseVec]
  simp [neg_mulVec, one_mulVec, sub_eq_add_neg]

@[simp]
theorem symplecticMatrix_canonicalSymplecticForm (n : ℕ) :
    symplecticMatrix (canonicalSymplecticForm n) = canonicalSymplecticMatrix n :=
  symplecticMatrix_symplecticFormOfMatrix _ _ _

/-- The Hamiltonian vector field $\mathbf{X}_H$ determined by the fundamental equation of
Hamiltonian mechanics $i_{\mathbf{X}_H}\omega = -dH$, i.e. $\omega(\mathbf{X}_H(\xi), v) =
-dH_\xi(v)$ (`main.tex` eq. `\label{eq:fundamental}`). This equals
`-ω.hamiltonianVectorField H ξ` for `TauCeti.SymplecticForm.hamiltonianVectorField` (which uses
the opposite convention $i_{X_H}\omega = dH$). -/
noncomputable def hamiltonianVec {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    PhaseSpace n :=
  -ω.hamiltonianVectorField H ξ

theorem hamiltonianVec_def {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    hamiltonianVec ω H ξ = -ω.hamiltonianVectorField H ξ := by rfl

/-- Fundamental equation of Hamiltonian mechanics (`main.tex` eq. `\label{eq:fundamental}`):
$\omega(\mathbf{X}_H(\xi), v) = -dH_\xi(v)$ for every tangent vector $v$. -/
@[simp]
theorem apply_hamiltonianVec {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ v : PhaseSpace n) :
    ω (hamiltonianVec ω H ξ) v = -fderiv ℝ H ξ v := by
  change ω.toBilinForm (-ω.hamiltonianVectorField H ξ) v = -fderiv ℝ H ξ v
  rw [map_neg, LinearMap.neg_apply]
  exact congrArg Neg.neg (ω.apply_hamiltonianVectorField H ξ v)

/-- Uniqueness characterization of `hamiltonianVec`: $u = \mathbf{X}_H(\xi)$ iff
$\omega(u, v) = -dH_\xi(v)$ for all $v$. -/
theorem eq_hamiltonianVec_iff {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ u : PhaseSpace n) :
    u = hamiltonianVec ω H ξ ↔ ∀ v, ω u v = -fderiv ℝ H ξ v := by
  constructor
  · rintro rfl v; exact apply_hamiltonianVec ω H ξ v
  · intro hu
    have hneg : -u = ω.hamiltonianVectorField H ξ := by
      rw [ω.eq_hamiltonianVectorField_iff]
      intro v
      change ω.toBilinForm (-u) v = fderiv ℝ H ξ v
      rw [map_neg, LinearMap.neg_apply]
      have hv := hu v
      linarith
    calc u = -(-u) := (neg_neg u).symm
      _ = -ω.hamiltonianVectorField H ξ := by rw [hneg]
      _ = hamiltonianVec ω H ξ := rfl

/-- Explicit matrix formula for `hamiltonianVec`: if `g : PhaseSpace n` is the Euclidean gradient
of $H$ at $\xi$ (meaning $dH_\xi(v) = g \cdot v$ for all $v$), then
$\mathbf{X}_H(\xi) = \underline{\omega}^{-1} g$. -/
theorem hamiltonianVec_eq_inv_mulVec {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ g : PhaseSpace n)
    (hg : ∀ v, fderiv ℝ H ξ v = g ⬝ᵥ v) :
    hamiltonianVec ω H ξ = (symplecticMatrix ω)⁻¹ *ᵥ g := by
  symm
  rw [eq_hamiltonianVec_iff]
  intro v
  rw [symplecticForm_apply_eq_dotProduct, hg]
  obtain ⟨U, hU⟩ := isUnit_symplecticMatrix ω
  have hAlt := (isAlternating_symplecticMatrix ω).transpose_eq_neg
  have hmulU : (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
      (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.mul_inv U
  have hinv : (symplecticMatrix ω)⁻¹ = (↑U⁻¹ : Matrix _ _ ℝ) := by
    rw [← hU]; exact inv_eq_right_inv hmulU
  have hmul : (symplecticMatrix ω)ᵀ * (symplecticMatrix ω)⁻¹ = -1 := by
    rw [hAlt, hinv, ← hU, neg_mul, hmulU]
  calc ((symplecticMatrix ω)⁻¹ *ᵥ g) ⬝ᵥ (symplecticMatrix ω *ᵥ v)
      = ((symplecticMatrix ω)ᵀ *ᵥ ((symplecticMatrix ω)⁻¹ *ᵥ g)) ⬝ᵥ v := by
        rw [dotProduct_mulVec, mulVec_transpose]
    _ = (((symplecticMatrix ω)ᵀ * (symplecticMatrix ω)⁻¹) *ᵥ g) ⬝ᵥ v := by
        rw [mulVec_mulVec]
    _ = ((-1 : Matrix _ _ ℝ) *ᵥ g) ⬝ᵥ v := by rw [hmul]
    _ = -(g ⬝ᵥ v) := by rw [neg_mulVec, one_mulVec, neg_dotProduct]

/-- Canonical Hamilton equations (`main.tex` lines 137–139, 271): under $\omega_{\mathrm{can}}$, if
$\partial_{\mathbf{p}} H = g_p$ and $\partial_{\mathbf{x}} H = g_x$, then
$\mathbf{X}_H(\xi) = (-\partial_{\mathbf{x}} H, \partial_{\mathbf{p}} H)$. -/
theorem hamiltonianVec_canonical_eq {n : ℕ} (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n)
    (gp gx : Fin n → ℝ) (hg : ∀ v, fderiv ℝ H ξ v = phaseVec gp gx ⬝ᵥ v) :
    hamiltonianVec (canonicalSymplecticForm n) H ξ = phaseVec (-gx) gp := by
  rw [hamiltonianVec_eq_inv_mulVec (canonicalSymplecticForm n) H ξ (phaseVec gp gx) hg,
    symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix,
    fromBlocks_mulVec_phaseVec]
  simp [neg_mulVec, one_mulVec]

/-- Poisson bracket $\{F, G\}_\omega(\xi) = dF_\xi(\mathbf{X}_G(\xi)) = -\omega(\mathbf{X}_F(\xi),
\mathbf{X}_G(\xi)) = (\nabla F)^T \underline{\omega}^{-1} \nabla G$ matching `main.tex` eqs. (178)
and (182) ($\dot{\xi}_i = \{\xi_i, H\}$). -/
noncomputable def poissonBracket {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (F G : PhaseSpace n → ℝ) (ξ : PhaseSpace n) : ℝ :=
  fderiv ℝ F ξ (hamiltonianVec ω G ξ)

theorem poissonBracket_def {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (F G : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    poissonBracket ω F G ξ = fderiv ℝ F ξ (hamiltonianVec ω G ξ) := by rfl

theorem poissonBracket_eq_neg_tauCeti {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (F G : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    poissonBracket ω F G ξ = -ω.poissonBracket F G ξ := by
  rw [poissonBracket_def, hamiltonianVec_def, map_neg, ω.poissonBracket_eq_fderiv]

/-- Coordinate form of Hamilton's equations (`main.tex` eq. `\label{eq:hamiltonian}`):
$\{\xi_i, H\}_\omega(\xi) = (\mathbf{X}_H(\xi))_i$ for every phase-space coordinate $i$. -/
@[simp]
theorem poissonBracket_coord {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n)
    (i : Fin n ⊕ Fin n) :
    poissonBracket ω (fun η ↦ η i) H ξ = hamiltonianVec ω H ξ i := by
  rw [poissonBracket_def]
  have hf : fderiv ℝ (fun η : PhaseSpace n ↦ η i) ξ = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) i).fderiv
  rw [hf, ContinuousLinearMap.proj_apply]

/-- Coordinate Poisson bracket formula $\{\xi_i, \xi_j\}_\omega = (\underline{\omega}^{-1})_{ij}$
(`main.tex` line 178). -/
theorem poissonBracket_coords_eq_inv {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (ξ : PhaseSpace n) (i j : Fin n ⊕ Fin n) :
    poissonBracket ω (fun η ↦ η i) (fun η ↦ η j) ξ = (symplecticMatrix ω)⁻¹ i j := by
  rw [poissonBracket_coord]
  have hj : ∀ v : PhaseSpace n, fderiv ℝ (fun η : PhaseSpace n ↦ η j) ξ v = Pi.single j 1 ⬝ᵥ v := by
    intro v
    have hf : fderiv ℝ (fun η : PhaseSpace n ↦ η j) ξ = ContinuousLinearMap.proj j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) j).fderiv
    rw [hf, ContinuousLinearMap.proj_apply, single_dotProduct, one_mul]
  rw [hamiltonianVec_eq_inv_mulVec ω _ ξ (Pi.single j 1) hj, mulVec_single]
  simp

/-- Quadratic Hamiltonian $H(\xi) = \frac{1}{2} \xi^T S \xi$ associated to a matrix
$S \in M_{2n}(\mathbb{R})$. -/
noncomputable def quadraticHamiltonian {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ξ : PhaseSpace n) : ℝ :=
  (1 / 2 : ℝ) * (ξ ⬝ᵥ (S *ᵥ ξ))

theorem quadraticHamiltonian_def {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ξ : PhaseSpace n) :
    quadraticHamiltonian S ξ = (1 / 2 : ℝ) * (ξ ⬝ᵥ (S *ᵥ ξ)) := by rfl

/-- The half-Hessian matrix $\underline{H} = \frac{1}{2} S$ of `quadraticHamiltonian S` for
symmetric $S$ (`main.tex` line 222: $\underline{H}_{ij} = \frac{1}{2}\partial_j \partial_i H$). -/
noncomputable def underlineH {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 / 2 : ℝ) • S

theorem underlineH_def {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    underlineH S = (1 / 2 : ℝ) • S := by rfl

@[simp]
theorem two_smul_underlineH {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (2 : ℝ) • underlineH S = S := by
  simp [underlineH, smul_smul]

/-- Continuous linear map $v \mapsto (S\xi) \cdot v$ representing $dH_\xi$ for
$H(\xi) = \frac{1}{2}\xi^T S\xi$ when $S$ is symmetric. -/
noncomputable def quadGradCLM {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ξ : PhaseSpace n) :
    PhaseSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (S *ᵥ ξ) ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add (S *ᵥ ξ) u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] }

@[simp]
theorem quadGradCLM_apply {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ξ v : PhaseSpace n) :
    quadGradCLM S ξ v = (S *ᵥ ξ) ⬝ᵥ v := by rfl

/-- Fréchet derivative of a symmetric quadratic Hamiltonian $H(\xi) = \frac{1}{2}\xi^T S \xi$:
$dH_\xi(v) = (S\xi) \cdot v$. -/
theorem hasFDerivAt_quadraticHamiltonian {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S.IsSymm) (ξ : PhaseSpace n) :
    HasFDerivAt (quadraticHamiltonian S) (quadGradCLM S ξ) ξ := by
  have hfn : quadraticHamiltonian S =
      fun η : PhaseSpace n ↦
        (1 / 2 : ℝ) * ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, S i j * (η i * η j) := by
    ext η
    simp only [quadraticHamiltonian_def, dotProduct, mulVec]
    congr 1
    calc ∑ i : Fin n ⊕ Fin n, η i * ∑ j : Fin n ⊕ Fin n, S i j * η j
        = ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, η i * (S i j * η j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, S i j * (η i * η j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hfn]
  have hterm : ∀ (i j : Fin n ⊕ Fin n),
      HasFDerivAt (fun η : PhaseSpace n ↦ S i j * (η i * η j))
        (S i j • ((ξ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i +
          (ξ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) ξ := by
    intro i j
    have hi : HasFDerivAt (fun η : PhaseSpace n ↦ η i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) i).hasFDerivAt
    have hj : HasFDerivAt (fun η : PhaseSpace n ↦ η j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n ↦ ℝ) j).hasFDerivAt
    refine ((hi.mul hj).const_mul (S i j)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hinner : ∀ i : Fin n ⊕ Fin n,
      HasFDerivAt (fun η : PhaseSpace n ↦ ∑ j : Fin n ⊕ Fin n, S i j * (η i * η j))
        (∑ j : Fin n ⊕ Fin n,
          S i j • ((ξ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i +
            (ξ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) ξ :=
    fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  have hsum : HasFDerivAt
      (fun η : PhaseSpace n ↦ ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, S i j * (η i * η j))
      (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        S i j • ((ξ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i +
          (ξ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) ξ :=
    HasFDerivAt.fun_sum fun i _ ↦ hinner i
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, quadGradCLM_apply, dotProduct, mulVec]
  have hsum1 :
      (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, S i j * (ξ j * v i + ξ i * v j)) =
      (∑ i, ∑ j, S i j * ξ j * v i) + ∑ i, ∑ j, S i j * ξ i * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 :
      (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, S i j * ξ i * v j) =
      ∑ j : Fin n ⊕ Fin n, ∑ i : Fin n ⊕ Fin n, S j i * ξ i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : S i j = S j i := by simpa [transpose_apply] using congr_fun (congr_fun hS j) i
    rw [hji]
  have hfact : ∀ i : Fin n ⊕ Fin n,
      (∑ j : Fin n ⊕ Fin n, S i j * ξ j * v i) = (∑ j : Fin n ⊕ Fin n, S i j * ξ j) * v i := by
    intro i; rw [Finset.sum_mul]
  rw [hsum1, hsum2]
  simp_rw [hfact]
  ring

theorem fderiv_quadraticHamiltonian_apply {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S.IsSymm) (ξ v : PhaseSpace n) :
    fderiv ℝ (quadraticHamiltonian S) ξ v = (S *ᵥ ξ) ⬝ᵥ v := by
  have hf := (hasFDerivAt_quadraticHamiltonian hS ξ).fderiv
  rw [hf, quadGradCLM_apply]

/-- Matrix factorization of the Hamiltonian vector field (`main.tex` line 221):
$\mathbf{X}_H(\xi) = (\underline{\omega}^{-1} S)\,\xi =
(2\,\underline{\omega}^{-1}\underline{H})\,\xi$. -/
theorem hamiltonianVec_quadraticHamiltonian {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n))
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S.IsSymm) (ξ : PhaseSpace n) :
    hamiltonianVec ω (quadraticHamiltonian S) ξ = ((symplecticMatrix ω)⁻¹ * S) *ᵥ ξ := by
  rw [hamiltonianVec_eq_inv_mulVec ω (quadraticHamiltonian S) ξ (S *ᵥ ξ)
    (fderiv_quadraticHamiltonian_apply hS ξ), mulVec_mulVec]

theorem hamiltonianVec_quadraticHamiltonian_underlineH {n : ℕ}
    (ω : TauCeti.SymplecticForm (PhaseSpace n))
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S.IsSymm) (ξ : PhaseSpace n) :
    hamiltonianVec ω (quadraticHamiltonian S) ξ =
      ((2 : ℝ) • ((symplecticMatrix ω)⁻¹ * underlineH S)) *ᵥ ξ := by
  rw [hamiltonianVec_quadraticHamiltonian ω hS ξ, ← mul_smul_comm, two_smul_underlineH]

end Papers.arxiv_2406_10925
