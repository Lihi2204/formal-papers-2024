module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2409_08793.FOM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Local, Energy-Conserving Reduced-Order Model

Formalization of Section 4 ("Space-local, energy-conserving reduced-order model") and the implicit
midpoint / Crank–Nicolson ROM time-integration step of Section 5.5 of Toby van Gastelen, Wouter
Edeling, and Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order
Models* (`arXiv:2409.08793`), under standard Lean axioms:

1. **Gram matrix and reduced basis projector**:
   - Gram matrix `S = Φᵀ * Φ ∈ ℝ^{r × r}` (`romGramMatrix`), symmetry, positive semidefiniteness,
     positive definiteness when `Φ` has injective column action (`Function.Injective Φ.mulVec`),
     and reduction to `S = 1` for orthonormal G-POD and L-POD bases.
   - Oblique/orthogonal basis projector `P = Φ * S⁻¹ * Φᵀ` (`romProjector`) and POD coefficient
     extraction `a = S⁻¹ * Φᵀ *ᵥ c` (`romPodCoeff`), proving idempotence `P * P = P`, symmetry
     `Pᵀ = P`, reproduction `P * Φ = Φ`, left-inversion `romPodCoeff Φ (Φ *ᵥ a) = a`, and
     equivalence with Euclidean least-squares minimization.
2. **Galerkin projection and ROM ODE**:
   - Galerkin residual `r(u_r) = du_r/dt + c D u_r` (`galerkinResidual`), reduced operator
     `A = Φᵀ * D * Φ` (`romReducedOperator`), equivalence between the Galerkin orthogonality
     condition `S⁻¹ Φᵀ r(Φ a) = 0` and the reduced ODE `da^ROM/dt = -c S⁻¹ A a^ROM`
     (`IsROMSolution`), and closed-form matrix-exponential global IVP existence and uniqueness
     (`romExpSol`, `isROMSolution_romExpSol`, `isROMSolution_eq_romExpSol`,
     `existsUnique_isROMSolution`).
3. **Energy conservation of the Galerkin ROM**:
   - Exact preservation of skew-symmetry `(Φᵀ * D * Φ)ᵀ = -(Φᵀ * D * Φ)` via congruence, exact
     semi-discrete energy conservation `dE_r^ROM/dt = 0` (`E_r^ROM(t) = E_r^ROM(0)`) for both
     orthogonal (G-POD, L-POD) and non-orthogonal (LO-POD) bases, Euclidean norm invariance
     `‖Φ a(t)‖₂ = ‖Φ a(0)‖₂`, discharged closed-form energy conservation along `romExpSol`
     (`romEnergy_romExpSol_conserved`, `romEnergy_romExpSol_conserved_of_injective`,
     `romEnergy_romExpSol_conserved_of_orthonormal`, `romEnergy_romExpSol_conserved_centralDiff`,
     `romReconstructed_normSq_romExpSol_conserved`), and exact discrete-time energy conservation
     under the implicit midpoint / Crank–Nicolson time integration scheme.

## Main declarations

* `Papers.arxiv_2409_08793.romGramMatrix`, `Papers.arxiv_2409_08793.romGramMatrix_posSemidef`,
  `Papers.arxiv_2409_08793.romGramMatrix_posDef`, `Papers.arxiv_2409_08793.romProjector`,
  `Papers.arxiv_2409_08793.romPodCoeff`, `Papers.arxiv_2409_08793.romProjector_idem`,
  `Papers.arxiv_2409_08793.romPodCoeff_isLeastSquaresSol`.
* `Papers.arxiv_2409_08793.galerkinResidual`, `Papers.arxiv_2409_08793.romReducedOperator`,
  `Papers.arxiv_2409_08793.romEvolutionMatrix`, `Papers.arxiv_2409_08793.IsROMSolution`,
  `Papers.arxiv_2409_08793.romExpSol`, `Papers.arxiv_2409_08793.romExpSol_zero`,
  `Papers.arxiv_2409_08793.isROMSolution_romExpSol`,
  `Papers.arxiv_2409_08793.isROMSolution_eq_romExpSol`,
  `Papers.arxiv_2409_08793.existsUnique_isROMSolution`,
  `Papers.arxiv_2409_08793.galerkin_projection_iff_rom_ode`.
* `Papers.arxiv_2409_08793.romEnergy`, `Papers.arxiv_2409_08793.romReducedOperator_skewSymm`,
  `Papers.arxiv_2409_08793.hasDerivAt_romEnergy`,
  `Papers.arxiv_2409_08793.hasDerivAt_romEnergy_eq_zero`,
  `Papers.arxiv_2409_08793.romEnergy_conserved`,
  `Papers.arxiv_2409_08793.romEnergy_romExpSol_conserved`,
  `Papers.arxiv_2409_08793.romEnergy_romExpSol_conserved_of_injective`,
  `Papers.arxiv_2409_08793.romEnergy_romExpSol_conserved_of_orthonormal`,
  `Papers.arxiv_2409_08793.romEnergy_romExpSol_conserved_centralDiff`,
  `Papers.arxiv_2409_08793.romReconstructed_normSq_romExpSol_conserved`,
  `Papers.arxiv_2409_08793.IsCrankNicolsonROMStep`,
  `Papers.arxiv_2409_08793.crankNicolson_romEnergy_conserved`.

## Source correspondence

* `main.tex`, Section  (lines 567–583):
  * Gram matrix `S = Φᵀ Φ`, `\eqref{eq:projector}`, `\eqref{eq:POD_coefficient_vector}`:
    `romGramMatrix`, `romProjector`, `romPodCoeff`, `romProjector_idem`,
    `romPodCoeff_isLeastSquaresSol`.
* `main.tex`, Section
  (lines 585–606):
  * Galerkin residual, `\eqref{eq:ROM}`, and `A = Φᵀ D Φ`: `galerkinResidual`,
    `romReducedOperator`, `romEvolutionMatrix`, `IsROMSolution`, `romExpSol`,
    `isROMSolution_romExpSol`, `isROMSolution_eq_romExpSol`, `existsUnique_isROMSolution`,
    `galerkin_projection_iff_rom_ode`.
* `main.tex`, Section 4.3 (lines 609–626) & Section 5.5 (line 757):
  * `\eqref{eq:change_in_energy}` and Crank–Nicolson conservation: `romEnergy`,
    `hasDerivAt_romEnergy`, `hasDerivAt_romEnergy_eq_zero`, `romEnergy_conserved`,
    `romEnergy_romExpSol_conserved`, `romEnergy_romExpSol_conserved_of_injective`,
    `romEnergy_romExpSol_conserved_of_orthonormal`, `romEnergy_romExpSol_conserved_centralDiff`,
    `romReconstructed_normSq_romExpSol_conserved`, `IsCrankNicolsonROMStep`,
    `crankNicolson_romEnergy_conserved`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2409_08793

private lemma dotProduct_mulVec_left {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n r ℝ) (x : r → ℝ) (y : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

private lemma transpose_mulVec_mulVec {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (x : r → ℝ) :
    Φᵀ *ᵥ (Φ *ᵥ x) = (Φᵀ * Φ) *ᵥ x :=
  Matrix.mulVec_mulVec x Φᵀ Φ

/-! ### 1. Gram Matrix and Reduced Basis Projector -/

section GramAndProjector

variable {n r : Type*} [Fintype n]

/-- Gram matrix `S = Φᵀ * Φ ∈ ℝ^{r × r}` of a reduced basis `Φ ∈ ℝ^{n × r}`. -/
def romGramMatrix (Φ : Matrix n r ℝ) : Matrix r r ℝ := Φᵀ * Φ

/-- Definitional expansion of `romGramMatrix`. -/
theorem romGramMatrix_def (Φ : Matrix n r ℝ) : romGramMatrix Φ = Φᵀ * Φ := rfl

/-- Symmetry of the Gram matrix `Sᵀ = S`. -/
theorem romGramMatrix_transpose (Φ : Matrix n r ℝ) :
    (romGramMatrix Φ)ᵀ = romGramMatrix Φ := by
  simp [romGramMatrix, Matrix.transpose_mul]

/-- `Matrix.IsSymm` formulation for the Gram matrix `S`. -/
theorem romGramMatrix_isSymm (Φ : Matrix n r ℝ) :
    (romGramMatrix Φ).IsSymm := romGramMatrix_transpose Φ

/-- For any reduced basis `Φ`, the Gram matrix `S = Φᵀ * Φ` is positive semidefinite. -/
theorem romGramMatrix_posSemidef [Finite r] (Φ : Matrix n r ℝ) :
    (romGramMatrix Φ).PosSemidef := by
  classical
  have h1 : (1 : Matrix n n ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  simpa [romGramMatrix] using Dynamics.congruence_posSemidef h1 Φ

/-- When the columns of `Φ` are linearly independent (`Function.Injective Φ.mulVec`), the Gram
matrix `S = Φᵀ * Φ` is strictly positive definite. -/
theorem romGramMatrix_posDef [Fintype r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    (romGramMatrix Φ).PosDef := by
  classical
  simpa [romGramMatrix] using Dynamics.congruence_posDef Matrix.PosDef.one hΦ

/-- For an orthonormal basis (`Φᵀ * Φ = 1`, such as G-POD or L-POD), the Gram matrix is the
identity `S = 1`. -/
theorem romGramMatrix_eq_one_of_orthonormal [DecidableEq r] {Φ : Matrix n r ℝ} (hΦ : Φᵀ * Φ = 1) :
    romGramMatrix Φ = 1 := hΦ

/-- Invertibility (`IsUnit`) of the Gram matrix `S = Φᵀ * Φ` when `Φ` has full column rank. -/
theorem romGramMatrix_isUnit [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    IsUnit (romGramMatrix Φ) := (romGramMatrix_posDef hΦ).isUnit

/-- Left cancellation `(romGramMatrix Φ)⁻¹ * romGramMatrix Φ = 1` under full column rank. -/
theorem romGramMatrix_inv_mul [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    (romGramMatrix Φ)⁻¹ * romGramMatrix Φ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (romGramMatrix_isUnit hΦ))

/-- Right cancellation `romGramMatrix Φ * (romGramMatrix Φ)⁻¹ = 1` under full column rank. -/
theorem romGramMatrix_mul_inv [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    romGramMatrix Φ * (romGramMatrix Φ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (romGramMatrix_isUnit hΦ))

/-- Symmetry of the inverse Gram matrix `S⁻¹`. -/
theorem romGramMatrix_inv_transpose [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) :
    ((romGramMatrix Φ)⁻¹)ᵀ = (romGramMatrix Φ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, romGramMatrix_transpose]

/-- Positive definiteness of the inverse Gram matrix `S⁻¹` under full column rank. -/
theorem romGramMatrix_inv_posDef [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    (romGramMatrix Φ)⁻¹.PosDef := (romGramMatrix_posDef hΦ).inv

/-- Reduced basis projector `P = Φ * S⁻¹ * Φᵀ ∈ ℝ^{n × n}` onto the column space of `Φ`. -/
noncomputable def romProjector [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) : Matrix n n ℝ :=
  Φ * (romGramMatrix Φ)⁻¹ * Φᵀ

/-- Definitional expansion of `romProjector`. -/
theorem romProjector_def [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) :
    romProjector Φ = Φ * (romGramMatrix Φ)⁻¹ * Φᵀ := rfl

/-- Reduced coordinate vector `a = S⁻¹ * Φᵀ *ᵥ c ∈ ℝ^r` associated with full-order state `c`. -/
noncomputable def romPodCoeff [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) (c : n → ℝ) : r → ℝ :=
  ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ c

/-- Definitional expansion of `romPodCoeff`. -/
theorem romPodCoeff_def [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) (c : n → ℝ) :
    romPodCoeff Φ c = ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ c := rfl

/-- The projected state `P *ᵥ c` equals the reconstruction `Φ *ᵥ (romPodCoeff Φ c)`. -/
theorem romProjector_mulVec_eq [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) (c : n → ℝ) :
    romProjector Φ *ᵥ c = Φ *ᵥ romPodCoeff Φ c := by
  simp [romProjector, romPodCoeff, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- For an orthonormal basis (`Φᵀ * Φ = 1`, e.g., G-POD or L-POD), `P` simplifies to `Φ * Φᵀ`. -/
theorem romProjector_eq_mul_transpose_of_orthonormal [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Φᵀ * Φ = 1) :
    romProjector Φ = Φ * Φᵀ := by
  simp [romProjector, romGramMatrix, hΦ]

/-- Symmetry of the orthogonal projector `Pᵀ = P`. -/
theorem romProjector_transpose [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) :
    (romProjector Φ)ᵀ = romProjector Φ := by
  simp only [romProjector, Matrix.transpose_mul, Matrix.transpose_transpose,
    romGramMatrix_inv_transpose, Matrix.mul_assoc]

/-- Reproduction of the reduced basis columns `P * Φ = Φ`. -/
theorem romProjector_mul_basis [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    romProjector Φ * Φ = Φ := by
  calc Φ * (romGramMatrix Φ)⁻¹ * Φᵀ * Φ
      = Φ * ((romGramMatrix Φ)⁻¹ * romGramMatrix Φ) := by
          simp [romGramMatrix, Matrix.mul_assoc]
    _ = Φ * (1 : Matrix r r ℝ) := by rw [romGramMatrix_inv_mul hΦ]
    _ = Φ := Matrix.mul_one Φ

/-- Transpose reproduction `Φᵀ * P = Φᵀ`. -/
theorem basis_transpose_mul_romProjector [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    Φᵀ * romProjector Φ = Φᵀ := by
  have h := congrArg Matrix.transpose (romProjector_mul_basis hΦ)
  simpa [Matrix.transpose_mul, romProjector_transpose] using h

/-- Idempotence of the reduced basis projector `P * P = P`. -/
theorem romProjector_idem [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    romProjector Φ * romProjector Φ = romProjector Φ := by
  calc (Φ * (romGramMatrix Φ)⁻¹ * Φᵀ) * (Φ * (romGramMatrix Φ)⁻¹ * Φᵀ)
      = (Φ * (romGramMatrix Φ)⁻¹ * Φᵀ * Φ) * (romGramMatrix Φ)⁻¹ * Φᵀ := by
          simp [Matrix.mul_assoc]
    _ = (romProjector Φ * Φ) * (romGramMatrix Φ)⁻¹ * Φᵀ := rfl
    _ = Φ * (romGramMatrix Φ)⁻¹ * Φᵀ := by rw [romProjector_mul_basis hΦ]

/-- Left-inverse property `romPodCoeff Φ (Φ *ᵥ a) = a` for any reduced coordinates `a`. -/
theorem romPodCoeff_mulVec_basis [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) (a : r → ℝ) :
    romPodCoeff Φ (Φ *ᵥ a) = a := by
  simp only [romPodCoeff, Matrix.mulVec_mulVec]
  have hmul : (romGramMatrix Φ)⁻¹ * Φᵀ * Φ = 1 := by
    simpa [romGramMatrix, Matrix.mul_assoc] using romGramMatrix_inv_mul hΦ
  rw [hmul, Matrix.one_mulVec]

/-- Normal equations `(Φᵀ * Φ) *ᵥ (romPodCoeff Φ c) = Φᵀ *ᵥ c`. -/
theorem romGramMatrix_mulVec_romPodCoeff [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) (c : n → ℝ) :
    romGramMatrix Φ *ᵥ romPodCoeff Φ c = Φᵀ *ᵥ c := by
  simp only [romPodCoeff, Matrix.mulVec_mulVec]
  have hmul : romGramMatrix Φ * ((romGramMatrix Φ)⁻¹ * Φᵀ) = Φᵀ := by
    rw [← Matrix.mul_assoc, romGramMatrix_mul_inv hΦ, Matrix.one_mul]
  rw [hmul]

/-- `romPodCoeff Φ c` solves the Euclidean linear least-squares problem
`min_a ‖Φ *ᵥ a - c‖₂` under full column rank. -/
theorem romPodCoeff_isLeastSquaresSol [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) (c : n → ℝ) :
    Φ.IsLeastSquaresSol (WithLp.toLp 2 c) (WithLp.toLp 2 (romPodCoeff Φ c)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simpa [romGramMatrix] using romGramMatrix_mulVec_romPodCoeff hΦ c

/-- Orthogonality of the projection residual `c - P *ᵥ c` to the column space of `Φ`:
`Φᵀ *ᵥ (c - P *ᵥ c) = 0`. -/
theorem basis_transpose_mulVec_sub_romProjector [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) (c : n → ℝ) :
    Φᵀ *ᵥ (c - romProjector Φ *ᵥ c) = 0 := by
  rw [Matrix.mulVec_sub, romProjector_mulVec_eq]
  have hnorm : (Φᵀ * Φ) *ᵥ romPodCoeff Φ c = Φᵀ *ᵥ c :=
    romGramMatrix_mulVec_romPodCoeff hΦ c
  rw [transpose_mulVec_mulVec, hnorm, sub_self]

end GramAndProjector

/-! ### 2. Galerkin Projection and ROM ODE -/

section GalerkinROM

variable {n r : Type*} [Fintype n]

/-- Semi-discrete advection residual `r(u_r) = du_r + c D u_r ∈ ℝ^n`. -/
def galerkinResidual (c : ℝ) (D : Matrix n n ℝ) (u_r du_r : n → ℝ) : n → ℝ :=
  du_r + c • (D *ᵥ u_r)

/-- Definitional expansion of `galerkinResidual`. -/
theorem galerkinResidual_def (c : ℝ) (D : Matrix n n ℝ) (u_r du_r : n → ℝ) :
    galerkinResidual c D u_r du_r = du_r + c • (D *ᵥ u_r) := rfl

/-- Reduced advection operator `A = Φᵀ * D * Φ ∈ ℝ^{r × r}`. -/
def romReducedOperator (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) : Matrix r r ℝ :=
  Φᵀ * D * Φ

/-- Definitional expansion of `romReducedOperator`. -/
theorem romReducedOperator_def (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) :
    romReducedOperator Φ D = Φᵀ * D * Φ := rfl

/-- ROM evolution matrix `-c • (S⁻¹ * A) ∈ ℝ^{r × r}` governing the Galerkin reduced dynamics
`da^ROM/dt = -c S⁻¹ A a^ROM`. -/
noncomputable def romEvolutionMatrix [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) : Matrix r r ℝ :=
  -c • ((romGramMatrix Φ)⁻¹ * romReducedOperator Φ D)

/-- Definitional expansion of `romEvolutionMatrix`. -/
theorem romEvolutionMatrix_def [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) :
    romEvolutionMatrix c Φ D = -c • ((romGramMatrix Φ)⁻¹ * romReducedOperator Φ D) := rfl

/-- For an orthonormal basis (`Φᵀ * Φ = 1`), the ROM evolution matrix simplifies to `-c • A`. -/
theorem romEvolutionMatrix_eq_of_orthonormal [Fintype r] [DecidableEq r] (c : ℝ)
    {Φ : Matrix n r ℝ} (hΦ : Φᵀ * Φ = 1) (D : Matrix n n ℝ) :
    romEvolutionMatrix c Φ D = -c • romReducedOperator Φ D := by
  simp [romEvolutionMatrix, romGramMatrix, hΦ]

/-- A differentiable trajectory `a : ℝ → r → ℝ` solves the Galerkin reduced-order model ODE
`da^ROM/dt = -c S⁻¹ A a^ROM` on `ℝ`. -/
def IsROMSolution [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ) (D : Matrix n n ℝ)
    (a : ℝ → r → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s ↦ a s) (romEvolutionMatrix c Φ D *ᵥ a t) t

/-- Definitional unfolding of `IsROMSolution`. -/
theorem isROMSolution_def [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a : ℝ → r → ℝ) :
    IsROMSolution c Φ D a ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ a s) (romEvolutionMatrix c Φ D *ᵥ a t) t := Iff.rfl

/-- Characterization of `IsROMSolution` as pointwise `HasDerivAt`. -/
@[simp, grind =]
theorem isROMSolution_iff [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a : ℝ → r → ℝ) :
    IsROMSolution c Φ D a ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ a s) (romEvolutionMatrix c Φ D *ᵥ a t) t := Iff.rfl

/-- Closed-form matrix-exponential ROM solution `t ↦ exp(t • (-c S⁻¹ A)) *ᵥ a₀` for
`da^ROM/dt = -c S⁻¹ A a^ROM`. -/
noncomputable def romExpSol [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) : ℝ → r → ℝ :=
  matrixExpSol (romEvolutionMatrix c Φ D) a₀

/-- Definitional expansion of `romExpSol`. -/
theorem romExpSol_def [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) :
    romExpSol c Φ D a₀ = matrixExpSol (romEvolutionMatrix c Φ D) a₀ :=
  rfl

/-- Initial value of `romExpSol` at `t = 0`: `romExpSol c Φ D a₀ 0 = a₀`. -/
@[simp]
theorem romExpSol_zero [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) :
    romExpSol c Φ D a₀ 0 = a₀ :=
  matrixExpSol_zero (romEvolutionMatrix c Φ D) a₀

/-- Global existence: `romExpSol c Φ D a₀` solves the Galerkin reduced-order model ODE
`da^ROM/dt = -c S⁻¹ A a^ROM` for all `c`, `Φ`, `D`, and `a₀`. -/
theorem isROMSolution_romExpSol [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) :
    IsROMSolution c Φ D (romExpSol c Φ D a₀) :=
  hasDerivAt_matrixExpSol (romEvolutionMatrix c Φ D) a₀

/-- Global uniqueness: every trajectory `a` satisfying `IsROMSolution c Φ D a` equals
`romExpSol c Φ D (a 0)` at all times `t : ℝ`. -/
theorem isROMSolution_eq_romExpSol [Fintype r] [DecidableEq r] {c : ℝ} {Φ : Matrix n r ℝ}
    {D : Matrix n n ℝ} {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    a t = romExpSol c Φ D (a 0) t :=
  eq_matrixExpSol_of_hasDerivAt ha t

/-- Global IVP existence and uniqueness for the Galerkin reduced-order model: for any `c`, `Φ`,
`D`, and initial reduced coordinates `a₀`, there exists a unique global trajectory `a` with
`IsROMSolution c Φ D a` and `a 0 = a₀`. -/
theorem existsUnique_isROMSolution [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) :
    ∃! a : ℝ → r → ℝ, IsROMSolution c Φ D a ∧ a 0 = a₀ := by
  refine ⟨romExpSol c Φ D a₀, ⟨isROMSolution_romExpSol c Φ D a₀, romExpSol_zero c Φ D a₀⟩, ?_⟩
  rintro a ⟨ha, ha0⟩
  ext t
  rw [isROMSolution_eq_romExpSol ha t, ha0]

/-- Equivalence between the Galerkin projection condition `S⁻¹ Φᵀ r(Φ a) = 0` and the ROM ODE
right-hand side `da = -c S⁻¹ A a`. -/
theorem galerkin_projection_iff_rom_ode [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) (c : ℝ) (D : Matrix n n ℝ) (a da : r → ℝ) :
    ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ galerkinResidual c D (Φ *ᵥ a) (Φ *ᵥ da) = 0 ↔
      da = romEvolutionMatrix c Φ D *ᵥ a := by
  have hleft :
      ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ galerkinResidual c D (Φ *ᵥ a) (Φ *ᵥ da) =
        da - romEvolutionMatrix c Φ D *ᵥ a := by
    simp only [galerkinResidual, Matrix.mulVec_add, Matrix.mulVec_smul,
      romEvolutionMatrix, neg_smul, Matrix.smul_mulVec, neg_mulVec, sub_eq_add_neg]
    congr 1
    · rw [Matrix.mulVec_mulVec]
      have hmul : (romGramMatrix Φ)⁻¹ * Φᵀ * Φ = 1 := by
        simpa [romGramMatrix, Matrix.mul_assoc] using romGramMatrix_inv_mul hΦ
      rw [hmul, Matrix.one_mulVec]
    · simp only [romReducedOperator, Matrix.mulVec_mulVec, Matrix.mul_assoc, neg_neg]
  rw [hleft, sub_eq_zero]

/-- Reconstructed ROM state trajectory `u_r^ROM(t) = Φ *ᵥ a(t)` satisfies
`du_r^ROM/dt = Φ *ᵥ (da^ROM/dt) = -c Φ S⁻¹ A a^ROM(t)`. -/
theorem isROMSolution_reconstructed_hasDerivAt [Fintype r] [DecidableEq r] {c : ℝ}
    {Φ : Matrix n r ℝ} {D : Matrix n n ℝ} {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    HasDerivAt (fun s ↦ Φ *ᵥ a s) (Φ *ᵥ (romEvolutionMatrix c Φ D *ᵥ a t)) t := by
  have hclm : HasFDerivAt (Dynamics.mulVecCLM Φ) (Dynamics.mulVecCLM Φ) (a t) :=
    (Dynamics.mulVecCLM Φ).hasFDerivAt
  have hcomp := hclm.comp_hasDerivAt t (ha t)
  simpa [Function.comp_def, Dynamics.mulVecCLM_def] using hcomp

end GalerkinROM

/-! ### 3. Energy Conservation of the Galerkin ROM -/

section EnergyConservation

variable {n r : Type*} [Fintype n]

/-- Discrete ROM kinetic energy `E_r^ROM(a) = (h / 2) (u_r^ROM)ᵀ u_r^ROM`
with `u_r^ROM = Φ *ᵥ a`. -/
noncomputable def romEnergy [Fintype r] (h : ℝ) (Φ : Matrix n r ℝ) (a : r → ℝ) : ℝ :=
  discreteEnergy h (Φ *ᵥ a)

/-- Definitional expansion of `romEnergy`. -/
theorem romEnergy_def [Fintype r] (h : ℝ) (Φ : Matrix n r ℝ) (a : r → ℝ) :
    romEnergy h Φ a = discreteEnergy h (Φ *ᵥ a) := rfl

/-- Expression of the ROM energy in terms of the Gram matrix `S = Φᵀ * Φ`:
`E_r^ROM(a) = (h / 2) (a ⬝ᵥ (S *ᵥ a))`. -/
theorem romEnergy_eq_gram_quadraticForm [Fintype r] (h : ℝ) (Φ : Matrix n r ℝ) (a : r → ℝ) :
    romEnergy h Φ a = (h / 2) * (a ⬝ᵥ (romGramMatrix Φ *ᵥ a)) := by
  rw [romEnergy_def, discreteEnergy_def, romGramMatrix_def]
  congr 1
  rw [dotProduct_mulVec_left, transpose_mulVec_mulVec]

/-- Congruence preserves skew-symmetry: if `Dᵀ = -D`, then the reduced operator
`A = Φᵀ * D * Φ` satisfies `Aᵀ = -A`. -/
theorem romReducedOperator_skewSymm {D : Matrix n n ℝ} (hD : Dᵀ = -D) (Φ : Matrix n r ℝ) :
    (romReducedOperator Φ D)ᵀ = -(romReducedOperator Φ D) :=
  Dynamics.congruence_skewSymm hD Φ

/-- Exact time derivative of the ROM energy along any Galerkin ROM trajectory:
`dE_r^ROM/dt = -c h (a^ROM)ᵀ A a^ROM`, holding for both orthogonal and non-orthogonal reduced
bases `Φ` whenever `S = Φᵀ * Φ` is invertible. -/
theorem hasDerivAt_romEnergy [Fintype r] [DecidableEq r] (h c : ℝ) {Φ : Matrix n r ℝ}
    (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} {a : ℝ → r → ℝ}
    (ha : IsROMSolution c Φ D a) (t : ℝ) :
    HasDerivAt (fun s ↦ romEnergy h Φ (a s))
      (-c * h * (a t ⬝ᵥ (romReducedOperator Φ D *ᵥ a t))) t := by
  have hu := isROMSolution_reconstructed_hasDerivAt ha t
  have hE : HasDerivAt (fun s ↦ discreteEnergy h (Φ *ᵥ a s))
      (h * ((Φ *ᵥ a t) ⬝ᵥ (Φ *ᵥ (romEvolutionMatrix c Φ D *ᵥ a t)))) t :=
    hasDerivAt_discreteEnergy (h := h) hu
  have hval :
      h * ((Φ *ᵥ a t) ⬝ᵥ (Φ *ᵥ (romEvolutionMatrix c Φ D *ᵥ a t))) =
        -c * h * (a t ⬝ᵥ (romReducedOperator Φ D *ᵥ a t)) := by
    rw [dotProduct_mulVec_left, transpose_mulVec_mulVec]
    have hcancel :
        (Φᵀ * Φ) * romEvolutionMatrix c Φ D = -c • romReducedOperator Φ D := by
      simp only [romEvolutionMatrix, Matrix.mul_smul, ← Matrix.mul_assoc]
      have hSS : (Φᵀ * Φ) * (romGramMatrix Φ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (romGramMatrix Φ) ((Matrix.isUnit_iff_isUnit_det _).mp hS)
      rw [hSS, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hcancel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  simpa only [romEnergy_def, hval] using hE

/-- Instantaneous energy conservation `dE_r^ROM/dt = 0` for any Galerkin ROM constructed from a
skew-symmetric FOM operator `Dᵀ = -D`. -/
theorem hasDerivAt_romEnergy_eq_zero [Fintype r] [DecidableEq r] (h c : ℝ) {Φ : Matrix n r ℝ}
    (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    HasDerivAt (fun s ↦ romEnergy h Φ (a s)) 0 t := by
  have h0 : a t ⬝ᵥ (romReducedOperator Φ D *ᵥ a t) = 0 :=
    skewSymm_dotProduct_mulVec_self (romReducedOperator_skewSymm hD Φ) (a t)
  simpa [h0] using hasDerivAt_romEnergy h c hS ha t

/-- Global time-invariance of the ROM kinetic energy `E_r^ROM(a(t)) = E_r^ROM(a(0))` for all
`t : ℝ`, holding for both orthogonal (G-POD, L-POD) and non-orthogonal (LO-POD) bases. -/
theorem romEnergy_conserved [Fintype r] [DecidableEq r] (h c : ℝ) {Φ : Matrix n r ℝ}
    (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    romEnergy h Φ (a t) = romEnergy h Φ (a 0) := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s ↦ romEnergy h Φ (a s))
    (fun s _ ↦ hasDerivAt_romEnergy_eq_zero h c hS hD ha s) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hsub
  linarith

/-- Corollary for full-column-rank reduced bases (`Function.Injective Φ.mulVec`). -/
theorem romEnergy_conserved_of_injective [Fintype r] [DecidableEq r] (h c : ℝ)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    romEnergy h Φ (a t) = romEnergy h Φ (a 0) :=
  romEnergy_conserved h c (romGramMatrix_isUnit hΦ) hD ha t

/-- Corollary for orthonormal reduced bases (`Φᵀ * Φ = 1`, e.g., G-POD and L-POD). -/
theorem romEnergy_conserved_of_orthonormal [Fintype r] [DecidableEq r] (h c : ℝ) {Φ : Matrix n r ℝ}
    (hΦ : Φᵀ * Φ = 1) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    romEnergy h Φ (a t) = romEnergy h Φ (a 0) :=
  romEnergy_conserved h c (by simp [romGramMatrix, hΦ]) hD ha t

/-- Exact ROM energy conservation for the 1D central-difference FOM operator `centralDiffMatrix N`
(`N ≥ 1`). -/
theorem romEnergy_conserved_centralDiff [Fintype r] [DecidableEq r] (N : ℕ) [NeZero N] (h c : ℝ)
    {Φ : Matrix (ZMod N) r ℝ} (hS : IsUnit (romGramMatrix Φ))
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ (centralDiffMatrix N h) a) (t : ℝ) :
    romEnergy h Φ (a t) = romEnergy h Φ (a 0) :=
  romEnergy_conserved h c hS (centralDiffMatrix_transpose N h) ha t

/-- Squared Euclidean norm invariance `(Φ *ᵥ a(t)) ⬝ᵥ (Φ *ᵥ a(t)) = (Φ *ᵥ a(0)) ⬝ᵥ (Φ *ᵥ a(0))`
of the reconstructed ROM state trajectory. -/
theorem romReconstructed_normSq_conserved [Fintype r] [DecidableEq r] (c : ℝ) {Φ : Matrix n r ℝ}
    (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) (t : ℝ) :
    (Φ *ᵥ a t) ⬝ᵥ (Φ *ᵥ a t) = (Φ *ᵥ a 0) ⬝ᵥ (Φ *ᵥ a 0) := by
  have hE := romEnergy_conserved 2 c hS hD ha t
  simpa [romEnergy_def, discreteEnergy_def] using hE

/-- Discharged closed-form ROM energy conservation along `romExpSol`:
`romEnergy h Φ (romExpSol c Φ D a₀ t) = romEnergy h Φ a₀` for all `t : ℝ`. -/
theorem romEnergy_romExpSol_conserved [Fintype r] [DecidableEq r] (h c : ℝ) {Φ : Matrix n r ℝ}
    (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D) (a₀ : r → ℝ) (t : ℝ) :
    romEnergy h Φ (romExpSol c Φ D a₀ t) = romEnergy h Φ a₀ := by
  have hcons := romEnergy_conserved h c hS hD (isROMSolution_romExpSol c Φ D a₀) t
  rwa [romExpSol_zero] at hcons

/-- Discharged closed-form ROM energy conservation for full-column-rank reduced bases
(`Function.Injective Φ.mulVec`). -/
theorem romEnergy_romExpSol_conserved_of_injective [Fintype r] [DecidableEq r] (h c : ℝ)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    (a₀ : r → ℝ) (t : ℝ) :
    romEnergy h Φ (romExpSol c Φ D a₀ t) = romEnergy h Φ a₀ :=
  romEnergy_romExpSol_conserved h c (romGramMatrix_isUnit hΦ) hD a₀ t

/-- Discharged closed-form ROM energy conservation for orthonormal reduced bases (`Φᵀ * Φ = 1`,
e.g., G-POD and L-POD). -/
theorem romEnergy_romExpSol_conserved_of_orthonormal [Fintype r] [DecidableEq r] (h c : ℝ)
    {Φ : Matrix n r ℝ} (hΦ : Φᵀ * Φ = 1) {D : Matrix n n ℝ} (hD : Dᵀ = -D) (a₀ : r → ℝ)
    (t : ℝ) :
    romEnergy h Φ (romExpSol c Φ D a₀ t) = romEnergy h Φ a₀ :=
  romEnergy_romExpSol_conserved h c (by simp [romGramMatrix, hΦ]) hD a₀ t

/-- Discharged closed-form ROM energy conservation for the periodic central-difference FOM
operator `centralDiffMatrix N h` (`N ≥ 1`). -/
theorem romEnergy_romExpSol_conserved_centralDiff [Fintype r] [DecidableEq r] (N : ℕ) [NeZero N]
    (h c : ℝ) {Φ : Matrix (ZMod N) r ℝ} (hS : IsUnit (romGramMatrix Φ)) (a₀ : r → ℝ) (t : ℝ) :
    romEnergy h Φ (romExpSol c Φ (centralDiffMatrix N h) a₀ t) = romEnergy h Φ a₀ :=
  romEnergy_romExpSol_conserved h c hS (centralDiffMatrix_transpose N h) a₀ t

/-- Discharged closed-form squared Euclidean norm invariance
`(Φ *ᵥ romExpSol c Φ D a₀ t) ⬝ᵥ (Φ *ᵥ romExpSol c Φ D a₀ t) = (Φ *ᵥ a₀) ⬝ᵥ (Φ *ᵥ a₀)` of the
reconstructed ROM state trajectory. -/
theorem romReconstructed_normSq_romExpSol_conserved [Fintype r] [DecidableEq r] (c : ℝ)
    {Φ : Matrix n r ℝ} (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    (a₀ : r → ℝ) (t : ℝ) :
    (Φ *ᵥ romExpSol c Φ D a₀ t) ⬝ᵥ (Φ *ᵥ romExpSol c Φ D a₀ t) = (Φ *ᵥ a₀) ⬝ᵥ (Φ *ᵥ a₀) := by
  have hcons := romReconstructed_normSq_conserved c hS hD (isROMSolution_romExpSol c Φ D a₀) t
  rwa [romExpSol_zero] at hcons

/-- One time step of the implicit midpoint / Crank–Nicolson scheme for the linear ROM ODE
`da/dt = -c S⁻¹ A a`:
`a₁ - a₀ = dt • (romEvolutionMatrix c Φ D *ᵥ ((1 / 2 : ℝ) • (a₀ + a₁)))`. -/
def IsCrankNicolsonROMStep [Fintype r] [DecidableEq r] (c dt : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ a₁ : r → ℝ) : Prop :=
  a₁ - a₀ = dt • (romEvolutionMatrix c Φ D *ᵥ ((1 / 2 : ℝ) • (a₀ + a₁)))

/-- Definitional unfolding of `IsCrankNicolsonROMStep`. -/
theorem isCrankNicolsonROMStep_def [Fintype r] [DecidableEq r] (c dt : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ a₁ : r → ℝ) :
    IsCrankNicolsonROMStep c dt Φ D a₀ a₁ ↔
      a₁ - a₀ = dt • (romEvolutionMatrix c Φ D *ᵥ ((1 / 2 : ℝ) • (a₀ + a₁))) := Iff.rfl

/-- Characterization of `IsCrankNicolsonROMStep` as the midpoint update equation. -/
@[simp, grind =]
theorem isCrankNicolsonROMStep_iff [Fintype r] [DecidableEq r] (c dt : ℝ) (Φ : Matrix n r ℝ)
    (D : Matrix n n ℝ) (a₀ a₁ : r → ℝ) :
    IsCrankNicolsonROMStep c dt Φ D a₀ a₁ ↔
      a₁ - a₀ = dt • (romEvolutionMatrix c Φ D *ᵥ ((1 / 2 : ℝ) • (a₀ + a₁))) := Iff.rfl

/-- Exact discrete-time energy conservation `E_r^ROM(a₁) = E_r^ROM(a₀)` under Crank–Nicolson /
implicit midpoint integration when `Dᵀ = -D` and `S = Φᵀ * Φ` is invertible. -/
theorem crankNicolson_romEnergy_conserved [Fintype r] [DecidableEq r] (h c dt : ℝ)
    {Φ : Matrix n r ℝ} (hS : IsUnit (romGramMatrix Φ)) {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {a₀ a₁ : r → ℝ} (hstep : IsCrankNicolsonROMStep c dt Φ D a₀ a₁) :
    romEnergy h Φ a₁ = romEnergy h Φ a₀ := by
  let S := romGramMatrix Φ
  let A := romReducedOperator Φ D
  have hSsym : Sᵀ = S := romGramMatrix_transpose Φ
  have hdiff :
      a₁ ⬝ᵥ (S *ᵥ a₁) - a₀ ⬝ᵥ (S *ᵥ a₀) = (a₀ + a₁) ⬝ᵥ (S *ᵥ (a₁ - a₀)) := by
    have hsym_cross : a₁ ⬝ᵥ (S *ᵥ a₀) = a₀ ⬝ᵥ (S *ᵥ a₁) := by
      calc a₁ ⬝ᵥ (S *ᵥ a₀) = a₁ ⬝ᵥ (Sᵀᵀ *ᵥ a₀) := by rw [Matrix.transpose_transpose]
        _ = (Sᵀ *ᵥ a₁) ⬝ᵥ a₀ := (dotProduct_mulVec_left Sᵀ a₁ a₀).symm
        _ = (S *ᵥ a₁) ⬝ᵥ a₀ := by rw [hSsym]
        _ = a₀ ⬝ᵥ (S *ᵥ a₁) := dotProduct_comm _ _
    simp only [Matrix.mulVec_sub, dotProduct_sub, add_dotProduct]
    linarith
  have hStepS : S *ᵥ (a₁ - a₀) = (-c * dt * (1 / 2 : ℝ)) • (A *ᵥ (a₀ + a₁)) := by
    rw [hstep, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hcancel : S * romEvolutionMatrix c Φ D = -c • A := by
      simp only [S, A, romEvolutionMatrix, Matrix.mul_smul, ← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv (romGramMatrix Φ) ((Matrix.isUnit_iff_isUnit_det _).mp hS),
        Matrix.one_mul]
    rw [hcancel, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1; ring
  have hskew : (a₀ + a₁) ⬝ᵥ (A *ᵥ (a₀ + a₁)) = 0 :=
    skewSymm_dotProduct_mulVec_self (romReducedOperator_skewSymm hD Φ) (a₀ + a₁)
  have hquad : a₁ ⬝ᵥ (S *ᵥ a₁) - a₀ ⬝ᵥ (S *ᵥ a₀) = 0 := by
    rw [hdiff, hStepS, dotProduct_smul, hskew, smul_zero]
  rw [romEnergy_eq_gram_quadraticForm, romEnergy_eq_gram_quadraticForm]
  have hq : a₁ ⬝ᵥ (S *ᵥ a₁) = a₀ ⬝ᵥ (S *ᵥ a₀) := sub_eq_zero.mp hquad
  change (h / 2) * (a₁ ⬝ᵥ (S *ᵥ a₁)) = (h / 2) * (a₀ ⬝ᵥ (S *ᵥ a₀))
  rw [hq]

end EnergyConservation

end Papers.arxiv_2409_08793
