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

public import Papers.arxiv_2409_08793.AdvectionDiffusion2D
public import Papers.arxiv_2409_08793.ROM
public import Papers.arxiv_2409_08793.SparsityAndError
public import Papers.arxiv_2409_08793.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Semi-Discrete 2D Advection-Diffusion Galerkin Reduced-Order Model

Formalization of the semi-discrete 2D advection-diffusion Galerkin reduced-order model reduction
and energy dissipation analysis in Sections 4 and 5.5 (`main.tex:585–626, 737–760`) of Toby van
Gastelen, Wouter Edeling, and Benjamin Sanderse, *Modeling Advection-Dominated Flows with
Space-Local Reduced-Order Models* (`arXiv:2409.08793`), under standard Lean axioms:

1. **Semi-discrete 2D advection-diffusion Galerkin ROM reduction**:
   `advectionDiffusionResidual`, `romAdvectionDiffusionEvolutionMatrix` (including orthonormal
   simplification `romAdvectionDiffusionEvolutionMatrix_eq_of_orthonormal`),
   `IsAdvectionDiffusionROMSol`, and the Galerkin orthogonality equivalence
   `galerkin_projection_iff_advectionDiffusion_rom_ode`.
2. **Closed-form matrix-exponential global IVP existence and uniqueness**:
   `advectionDiffusionROMExpSol`, `isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol`,
   `isAdvectionDiffusionROMSol_eq_advectionDiffusionROMExpSol`, and
   `existsUnique_isAdvectionDiffusionROMSol`.
3. **2D ROM energy dissipation and zero-viscosity conservation**:
   `romEnergy2D` (`romEnergy2D_eq_gram_quadraticForm`), `romReducedOperator_posSemidef`, exact
   dissipation rate `hasDerivAt_romEnergy2D_advectionDiffusion`, monotonic energy decay
   `antitone_romEnergy2D_advectionDiffusion` (and closed-form corollaries
   `antitone_romEnergy2D_advectionDiffusionROMExpSol`,
   `antitone_romEnergy2D_advectionDiffusionROMExpSol_of_injective`), and zero-viscosity
   conservation (`romEnergy2D_advectionDiffusion_conserved_zero_visc`,
   `romEnergy2D_advectionDiffusionROMExpSol_conserved_zero_visc`).
4. **Projected 2D operator trajectory equivalence**:
   `isAdvectionDiffusionFOMSol_projected_of_isAdvectionDiffusionROMSol` and closed-form
   matrix-exponential lifting `advectionDiffusionFOMExpSol_projected_basis_mulVec`.
5. **Concrete non-vacuity witness**:
   `witnessLPODInitCoeffFour`, `isAdvectionDiffusionROMSol_witnessLPODFour`,
   `antitone_romEnergy2D_witnessLPODFour`, and
   `romEnergy2D_witnessLPODFour_conserved_zero_visc`.

## Main declarations

* `Papers.arxiv_2409_08793.advectionDiffusionResidual`,
  `Papers.arxiv_2409_08793.romAdvectionDiffusionEvolutionMatrix`,
  `Papers.arxiv_2409_08793.IsAdvectionDiffusionROMSol`,
  `Papers.arxiv_2409_08793.galerkin_projection_iff_advectionDiffusion_rom_ode`.
* `Papers.arxiv_2409_08793.advectionDiffusionROMExpSol`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionROMSol_eq_advectionDiffusionROMExpSol`,
  `Papers.arxiv_2409_08793.existsUnique_isAdvectionDiffusionROMSol`.
* `Papers.arxiv_2409_08793.romEnergy2D`,
  `Papers.arxiv_2409_08793.romReducedOperator_posSemidef`,
  `Papers.arxiv_2409_08793.hasDerivAt_romEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.antitone_romEnergy2D_advectionDiffusion`,
  `Papers.arxiv_2409_08793.romEnergy2D_advectionDiffusion_conserved_zero_visc`,
  `Papers.arxiv_2409_08793.antitone_romEnergy2D_advectionDiffusionROMExpSol`,
  `Papers.arxiv_2409_08793.antitone_romEnergy2D_advectionDiffusionROMExpSol_of_injective`,
  `Papers.arxiv_2409_08793.romEnergy2D_advectionDiffusionROMExpSol_conserved_zero_visc`.
* `Papers.arxiv_2409_08793.isAdvectionDiffusionFOMSol_projected_of_isAdvectionDiffusionROMSol`,
  `Papers.arxiv_2409_08793.advectionDiffusionFOMExpSol_projected_basis_mulVec`.
* `Papers.arxiv_2409_08793.witnessLPODInitCoeffFour`,
  `Papers.arxiv_2409_08793.isAdvectionDiffusionROMSol_witnessLPODFour`,
  `Papers.arxiv_2409_08793.antitone_romEnergy2D_witnessLPODFour`,
  `Papers.arxiv_2409_08793.romEnergy2D_witnessLPODFour_conserved_zero_visc`.

## Source correspondence

* `main.tex`, Section
  (lines 585–626) and Section 5.5 (lines 737–760): Galerkin projection of the semi-discrete 2D
  advection-diffusion system `du/dt + (D_adv + ν L_diff) u = 0`, energy dissipation rate,
  projected operator equivalence, and L-POD instantiation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Matrix
open scoped Matrix

private lemma dotProduct_mulVec_left_ad2d {ι r : Type*} [Fintype ι] [Fintype r]
    (M : Matrix ι r ℝ) (x : r → ℝ) (y : ι → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

private lemma hasDerivAt_mulVec_ad2d {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {u : ℝ → n → ℝ} {u' : n → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M *ᵥ u s) (M *ᵥ u') t := by
  rw [hasDerivAt_pi] at hu ⊢
  exact fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ (hu j).const_mul (M i j)

/-! ### 1. Semi-Discrete 2D Advection-Diffusion Galerkin ROM Reduction -/

section GalerkinReduction2D

/-- Semi-discrete 2D advection-diffusion residual `r(u_r) = du_r + (D_adv + ν • L_diff) *ᵥ u_r`. -/
def advectionDiffusionResidual {ι : Type*} [Fintype ι] (D_adv L_diff : Matrix ι ι ℝ)
    (ν : ℝ) (u_r du_r : ι → ℝ) : ι → ℝ :=
  du_r + (D_adv + ν • L_diff) *ᵥ u_r

/-- Definitional expansion of `advectionDiffusionResidual`. -/
theorem advectionDiffusionResidual_def {ι : Type*} [Fintype ι] (D_adv L_diff : Matrix ι ι ℝ)
    (ν : ℝ) (u_r du_r : ι → ℝ) :
    advectionDiffusionResidual D_adv L_diff ν u_r du_r =
      du_r + (D_adv + ν • L_diff) *ᵥ u_r := rfl

/-- Galerkin ROM evolution matrix `-S⁻¹ * (A_adv + ν • A_diff)` governing the semi-discrete 2D
advection-diffusion reduced-order ODE. -/
noncomputable def romAdvectionDiffusionEvolutionMatrix {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) : Matrix r r ℝ :=
  -((romGramMatrix Φ)⁻¹ * (romReducedOperator Φ D_adv + ν • romReducedOperator Φ L_diff))

/-- Definitional expansion of `romAdvectionDiffusionEvolutionMatrix`. -/
theorem romAdvectionDiffusionEvolutionMatrix_def {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) :
    romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν =
      -((romGramMatrix Φ)⁻¹ *
        (romReducedOperator Φ D_adv + ν • romReducedOperator Φ L_diff)) := rfl

/-- Simplification of `romAdvectionDiffusionEvolutionMatrix` to `-(A_adv + ν • A_diff)` when `Φ`
has orthonormal columns (`Φᵀ * Φ = 1`, e.g., G-POD or L-POD). -/
theorem romAdvectionDiffusionEvolutionMatrix_eq_of_orthonormal {ι r : Type*} [Fintype ι]
    [Fintype r] [DecidableEq r] {Φ : Matrix ι r ℝ} (hΦ : Φᵀ * Φ = 1)
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) :
    romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν =
      -(romReducedOperator Φ D_adv + ν • romReducedOperator Φ L_diff) := by
  simp [romAdvectionDiffusionEvolutionMatrix_def, romGramMatrix_def, hΦ]

/-- Differentiable trajectory predicate `da/dt = romAdvectionDiffusionEvolutionMatrix *ᵥ a` for
the semi-discrete 2D advection-diffusion Galerkin ROM. -/
def IsAdvectionDiffusionROMSol {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a : ℝ → r → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt a (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a t) t

/-- Definitional unfolding of `IsAdvectionDiffusionROMSol`. -/
theorem isAdvectionDiffusionROMSol_def {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a : ℝ → r → ℝ) :
    IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a =
      (∀ t : ℝ, HasDerivAt a (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a t) t) :=
  rfl

/-- Characterization of `IsAdvectionDiffusionROMSol` as pointwise `HasDerivAt`. -/
@[simp, grind =]
theorem isAdvectionDiffusionROMSol_iff {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a : ℝ → r → ℝ) :
    IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a ↔
      ∀ t : ℝ, HasDerivAt a (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a t) t :=
  Iff.rfl

/-- Equivalence between the Galerkin projection condition `S⁻¹ Φᵀ r(Φ a, Φ da) = 0` and the 2D
advection-diffusion ROM ODE `da = -S⁻¹ (A_adv + ν A_diff) a` under full column rank. -/
theorem galerkin_projection_iff_advectionDiffusion_rom_ode {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] {Φ : Matrix ι r ℝ} (hΦ : Function.Injective Φ.mulVec)
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a da : r → ℝ) :
    ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ
        advectionDiffusionResidual D_adv L_diff ν (Φ *ᵥ a) (Φ *ᵥ da) = 0 ↔
      da = romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a := by
  have hleft :
      ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ
          advectionDiffusionResidual D_adv L_diff ν (Φ *ᵥ a) (Φ *ᵥ da) =
        da - romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a := by
    simp only [advectionDiffusionResidual_def, Matrix.mulVec_add,
      romAdvectionDiffusionEvolutionMatrix_def, Matrix.neg_mulVec, sub_eq_add_neg]
    congr 1
    · rw [Matrix.mulVec_mulVec]
      have hmul : (romGramMatrix Φ)⁻¹ * Φᵀ * Φ = 1 := by
        simpa [romGramMatrix_def, Matrix.mul_assoc] using romGramMatrix_inv_mul hΦ
      rw [hmul, Matrix.one_mulVec]
    · simp only [romReducedOperator_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, neg_neg]
  rw [hleft, sub_eq_zero]

end GalerkinReduction2D

/-! ### 2. Closed-Form Matrix-Exponential Global IVP Existence and Uniqueness -/

section ExpSol2D

/-- Closed-form matrix-exponential solution `t ↦ exp(t • M_ROM) *ᵥ a₀` for the semi-discrete 2D
advection-diffusion Galerkin ROM. -/
noncomputable def advectionDiffusionROMExpSol {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ)
    (a₀ : r → ℝ) : ℝ → r → ℝ :=
  matrixExpSol (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν) a₀

/-- Definitional expansion of `advectionDiffusionROMExpSol`. -/
theorem advectionDiffusionROMExpSol_def {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a₀ : r → ℝ) :
    advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ =
      matrixExpSol (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν) a₀ := rfl

/-- Initial value `advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ 0 = a₀` at `t = 0`. -/
@[simp]
theorem advectionDiffusionROMExpSol_zero {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a₀ : r → ℝ) :
    advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ 0 = a₀ :=
  matrixExpSol_zero (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν) a₀

/-- Global existence: `advectionDiffusionROMExpSol` solves `IsAdvectionDiffusionROMSol` on `ℝ`. -/
theorem isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol {ι r : Type*} [Fintype ι]
    [Fintype r] [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ)
    (a₀ : r → ℝ) :
    IsAdvectionDiffusionROMSol Φ D_adv L_diff ν
      (advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀) :=
  hasDerivAt_matrixExpSol (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν) a₀

/-- Global uniqueness: every solution `a` of `IsAdvectionDiffusionROMSol` agrees with
`advectionDiffusionROMExpSol Φ D_adv L_diff ν (a 0)` for all `t : ℝ`. -/
theorem isAdvectionDiffusionROMSol_eq_advectionDiffusionROMExpSol {ι r : Type*} [Fintype ι]
    [Fintype r] [DecidableEq r] {Φ : Matrix ι r ℝ} {D_adv L_diff : Matrix ι ι ℝ} {ν : ℝ}
    {a : ℝ → r → ℝ} (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a) (t : ℝ) :
    a t = advectionDiffusionROMExpSol Φ D_adv L_diff ν (a 0) t :=
  eq_matrixExpSol_of_hasDerivAt ha t

/-- Global initial-value existence and uniqueness for the semi-discrete 2D advection-diffusion
Galerkin ROM. -/
theorem existsUnique_isAdvectionDiffusionROMSol {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a₀ : r → ℝ) :
    ∃! a : ℝ → r → ℝ, IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a ∧ a 0 = a₀ := by
  refine ⟨advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀,
    ⟨isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀,
      advectionDiffusionROMExpSol_zero Φ D_adv L_diff ν a₀⟩, ?_⟩
  rintro a ⟨ha, ha0⟩
  ext t
  rw [isAdvectionDiffusionROMSol_eq_advectionDiffusionROMExpSol ha t, ha0]

end ExpSol2D

/-! ### 3. 2D ROM Energy Dissipation and Zero-Viscosity Conservation -/

section EnergyDissipation2D

/-- Cell-weighted 2D ROM energy `((hx * hy) / 2) * ((Φ *ᵥ a) ⬝ᵥ (Φ *ᵥ a))`. -/
noncomputable def romEnergy2D {ι r : Type*} [Fintype ι] [Fintype r] (hx hy : ℝ)
    (Φ : Matrix ι r ℝ) (a : r → ℝ) : ℝ :=
  discreteEnergy2D hx hy (Φ *ᵥ a)

/-- Definitional expansion of `romEnergy2D`. -/
theorem romEnergy2D_def {ι r : Type*} [Fintype ι] [Fintype r] (hx hy : ℝ)
    (Φ : Matrix ι r ℝ) (a : r → ℝ) :
    romEnergy2D hx hy Φ a = discreteEnergy2D hx hy (Φ *ᵥ a) := rfl

/-- Gram-matrix quadratic form `((hx * hy) / 2) * (a ⬝ᵥ (S *ᵥ a))` for `romEnergy2D`. -/
theorem romEnergy2D_eq_gram_quadraticForm {ι r : Type*} [Fintype ι] [Fintype r] (hx hy : ℝ)
    (Φ : Matrix ι r ℝ) (a : r → ℝ) :
    romEnergy2D hx hy Φ a = ((hx * hy) / 2) * (a ⬝ᵥ (romGramMatrix Φ *ᵥ a)) := by
  rw [romEnergy2D_def, discreteEnergy2D_def, romGramMatrix_def]
  congr 1
  rw [dotProduct_mulVec_left_ad2d, Matrix.mulVec_mulVec]

/-- Galerkin congruence `Φᵀ * L_diff * Φ` preserves positive semidefiniteness of `L_diff`. -/
theorem romReducedOperator_posSemidef {ι r : Type*} [Fintype ι] [Finite r]
    {L_diff : Matrix ι ι ℝ} (hL : L_diff.PosSemidef) (Φ : Matrix ι r ℝ) :
    (romReducedOperator Φ L_diff).PosSemidef :=
  Dynamics.congruence_posSemidef hL Φ

/-- Exact 2D ROM energy dissipation rate: for skew-symmetric advection `D_advᵀ = -D_adv` and
invertible Gram matrix `S = Φᵀ * Φ`, `dE_r/dt = -(hx * hy) * ν * (a ⬝ᵥ (A_diff *ᵥ a))`. -/
theorem hasDerivAt_romEnergy2D_advectionDiffusion {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] (hx hy : ℝ) {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv)
    {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ)) {ν : ℝ} {a : ℝ → r → ℝ}
    (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a) (t : ℝ) :
    HasDerivAt (fun s ↦ romEnergy2D hx hy Φ (a s))
      (-(hx * hy) * ν * (a t ⬝ᵥ (romReducedOperator Φ L_diff *ᵥ a t))) t := by
  have hu := hasDerivAt_mulVec_ad2d Φ (ha t)
  have hE := hasDerivAt_discreteEnergy (h := hx * hy) hu
  have hval :
      (hx * hy) *
          ((Φ *ᵥ a t) ⬝ᵥ (Φ *ᵥ (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a t))) =
        -(hx * hy) * ν * (a t ⬝ᵥ (romReducedOperator Φ L_diff *ᵥ a t)) := by
    rw [dotProduct_mulVec_left_ad2d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hcancel :
        (Φᵀ * Φ) * romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν =
          -(romReducedOperator Φ D_adv + ν • romReducedOperator Φ L_diff) := by
      simp only [romAdvectionDiffusionEvolutionMatrix_def, Matrix.mul_neg, ← Matrix.mul_assoc]
      have hSS : (Φᵀ * Φ) * (romGramMatrix Φ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (romGramMatrix Φ) ((Matrix.isUnit_iff_isUnit_det _).mp hS)
      rw [hSS, Matrix.one_mul]
    rw [hcancel, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul,
      skewSymm_dotProduct_mulVec_self (romReducedOperator_skewSymm hD Φ) (a t), zero_add]
    ring
  simpa only [romEnergy2D_def, discreteEnergy2D_eq_discreteEnergy, hval] using hE

/-- Instantaneous 2D ROM energy dissipation `dE_r/dt ≤ 0` when `D_advᵀ = -D_adv`,
`L_diff.PosSemidef`, `IsUnit (romGramMatrix Φ)`, `0 ≤ ν`, and `0 ≤ hx * hy`. -/
theorem deriv_romEnergy2D_advectionDiffusion_nonpos {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv)
    (hL : L_diff.PosSemidef) {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ))
    {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) {a : ℝ → r → ℝ}
    (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a) (t : ℝ) :
    deriv (fun s ↦ romEnergy2D hx hy Φ (a s)) t ≤ 0 := by
  rw [(hasDerivAt_romEnergy2D_advectionDiffusion hx hy hD hS ha t).deriv]
  have hpsd : 0 ≤ a t ⬝ᵥ (romReducedOperator Φ L_diff *ᵥ a t) := by
    simpa only [star_trivial] using
      (romReducedOperator_posSemidef hL Φ).dotProduct_mulVec_nonneg (a t)
  linarith [mul_nonneg (mul_nonneg hxy hν) hpsd]

/-- Global monotonic dissipation (`Antitone`) of `romEnergy2D` along any
`IsAdvectionDiffusionROMSol` when `D_advᵀ = -D_adv`, `L_diff.PosSemidef`, `0 ≤ ν`, and
`0 ≤ hx * hy`. -/
theorem antitone_romEnergy2D_advectionDiffusion {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv)
    (hL : L_diff.PosSemidef) {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ))
    {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) {a : ℝ → r → ℝ}
    (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a) :
    Antitone (fun t ↦ romEnergy2D hx hy Φ (a t)) :=
  antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_romEnergy2D_advectionDiffusion hx hy hD hS ha t).differentiableAt)
    (deriv_romEnergy2D_advectionDiffusion_nonpos hD hL hS hν hxy ha)

/-- Exact 2D ROM energy conservation `E_r(a(t)) = E_r(a(0))` in the inviscid limit `ν = 0` when
`D_advᵀ = -D_adv` and `IsUnit (romGramMatrix Φ)`. -/
theorem romEnergy2D_advectionDiffusion_conserved_zero_visc {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv)
    {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ)) {hx hy : ℝ} {a : ℝ → r → ℝ}
    (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff 0 a) (t : ℝ) :
    romEnergy2D hx hy Φ (a t) = romEnergy2D hx hy Φ (a 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_romEnergy2D_advectionDiffusion hx hy hD hS ha s).differentiableAt)
    (fun s ↦ by rw [(hasDerivAt_romEnergy2D_advectionDiffusion hx hy hD hS ha s).deriv]; ring) t 0

/-- Discharged monotonic 2D ROM energy dissipation along `advectionDiffusionROMExpSol`. -/
theorem antitone_romEnergy2D_advectionDiffusionROMExpSol {ι r : Type*} [Fintype ι] [Fintype r]
    [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ} (hD : D_advᵀ = -D_adv)
    (hL : L_diff.PosSemidef) {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ))
    {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy) (a₀ : r → ℝ) :
    Antitone (fun t ↦
      romEnergy2D hx hy Φ (advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ t)) :=
  antitone_romEnergy2D_advectionDiffusion hD hL hS hν hxy
    (isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀)

/-- Discharged monotonic 2D ROM energy dissipation along `advectionDiffusionROMExpSol` for any
full-column-rank reduced basis (`Function.Injective Φ.mulVec`). -/
theorem antitone_romEnergy2D_advectionDiffusionROMExpSol_of_injective {ι r : Type*}
    [Fintype ι] [Fintype r] [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ}
    (hD : D_advᵀ = -D_adv) (hL : L_diff.PosSemidef) {Φ : Matrix ι r ℝ}
    (hΦ : Function.Injective Φ.mulVec) {hx hy ν : ℝ} (hν : 0 ≤ ν) (hxy : 0 ≤ hx * hy)
    (a₀ : r → ℝ) :
    Antitone (fun t ↦
      romEnergy2D hx hy Φ (advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ t)) :=
  antitone_romEnergy2D_advectionDiffusionROMExpSol hD hL (romGramMatrix_isUnit hΦ) hν hxy a₀

/-- Discharged zero-viscosity 2D ROM energy conservation along `advectionDiffusionROMExpSol`. -/
theorem romEnergy2D_advectionDiffusionROMExpSol_conserved_zero_visc {ι r : Type*}
    [Fintype ι] [Fintype r] [DecidableEq r] {D_adv L_diff : Matrix ι ι ℝ}
    (hD : D_advᵀ = -D_adv) {Φ : Matrix ι r ℝ} (hS : IsUnit (romGramMatrix Φ))
    (hx hy : ℝ) (a₀ : r → ℝ) (t : ℝ) :
    romEnergy2D hx hy Φ (advectionDiffusionROMExpSol Φ D_adv L_diff 0 a₀ t) =
      romEnergy2D hx hy Φ a₀ := by
  have hcons := romEnergy2D_advectionDiffusion_conserved_zero_visc hD hS (hx := hx) (hy := hy)
    (isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol Φ D_adv L_diff 0 a₀) t
  rwa [advectionDiffusionROMExpSol_zero] at hcons

end EnergyDissipation2D

/-! ### 4. Projected 2D Operator Trajectory Equivalence -/

section ProjectedTrajectory2D

private lemma basis_mul_romAdvectionDiffusionEvolutionMatrix {ι r : Type*} [Fintype ι]
    [Fintype r] [DecidableEq r] (Φ : Matrix ι r ℝ) (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) :
    Φ * romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν =
      -((projectedFOMOperator Φ D_adv + ν • projectedFOMOperator Φ L_diff) * Φ) := by
  by_cases hdet : IsUnit (romGramMatrix Φ).det
  · have hPΦ : romProjector Φ * Φ = Φ := by
      rw [romProjector_def]
      calc Φ * (romGramMatrix Φ)⁻¹ * Φᵀ * Φ
          = Φ * ((romGramMatrix Φ)⁻¹ * romGramMatrix Φ) := by
              simp [romGramMatrix_def, Matrix.mul_assoc]
        _ = Φ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    calc Φ * romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν
        = -(Φ * ((romGramMatrix Φ)⁻¹ *
            (romReducedOperator Φ D_adv + ν • romReducedOperator Φ L_diff))) := by
            rw [romAdvectionDiffusionEvolutionMatrix_def, Matrix.mul_neg]
      _ = -((projectedFOMOperator Φ D_adv + ν • projectedFOMOperator Φ L_diff) * Φ) := by
            congr 1
            rw [projectedFOMOperator_def, projectedFOMOperator_def, Matrix.add_mul, Matrix.smul_mul,
              Matrix.mul_assoc (romProjector Φ * D_adv), hPΦ,
              Matrix.mul_assoc (romProjector Φ * L_diff), hPΦ]
            simp [romReducedOperator_def, romProjector_def, Matrix.mul_add, Matrix.mul_smul,
              Matrix.mul_assoc]
  · simp [romAdvectionDiffusionEvolutionMatrix_def, projectedFOMOperator_def, romProjector_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]

/-- Forward ROM-to-projected-FOM trajectory equivalence for the semi-discrete 2D
advection-diffusion equation: if `a` solves `IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a`, then
`u(t) = Φ *ᵥ a(t)` solves `IsAdvectionDiffusionFOMSol (P D_adv P) (P L_diff P) ν`. -/
theorem isAdvectionDiffusionFOMSol_projected_of_isAdvectionDiffusionROMSol
    {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r] {Φ : Matrix ι r ℝ}
    {D_adv L_diff : Matrix ι ι ℝ} {ν : ℝ} {a : ℝ → r → ℝ}
    (ha : IsAdvectionDiffusionROMSol Φ D_adv L_diff ν a) :
    IsAdvectionDiffusionFOMSol (projectedFOMOperator Φ D_adv) (projectedFOMOperator Φ L_diff) ν
      (fun t ↦ Φ *ᵥ a t) := fun t ↦ by
  have hvec :
      Φ *ᵥ (romAdvectionDiffusionEvolutionMatrix Φ D_adv L_diff ν *ᵥ a t) =
        -((projectedFOMOperator Φ D_adv + ν • projectedFOMOperator Φ L_diff) *ᵥ (Φ *ᵥ a t)) := by
    rw [Matrix.mulVec_mulVec, basis_mul_romAdvectionDiffusionEvolutionMatrix, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec]
  simpa only [hvec] using hasDerivAt_mulVec_ad2d Φ (ha t)

/-- Closed-form matrix-exponential trajectory equivalence: lifting `advectionDiffusionROMExpSol`
by `Φ` reproduces `advectionDiffusionFOMExpSol` for the projected operators `(P D_adv P)` and
`(P L_diff P)` initialized at `Φ *ᵥ a₀`. -/
theorem advectionDiffusionFOMExpSol_projected_basis_mulVec {ι r : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype r] [DecidableEq r] (Φ : Matrix ι r ℝ)
    (D_adv L_diff : Matrix ι ι ℝ) (ν : ℝ) (a₀ : r → ℝ) (t : ℝ) :
    advectionDiffusionFOMExpSol (projectedFOMOperator Φ D_adv) (projectedFOMOperator Φ L_diff) ν
        (Φ *ᵥ a₀) t =
      Φ *ᵥ advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀ t := by
  have hsol := isAdvectionDiffusionFOMSol_projected_of_isAdvectionDiffusionROMSol
    (isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol Φ D_adv L_diff ν a₀)
  have heq := isAdvectionDiffusionFOMSol_eq_advectionDiffusionFOMExpSol hsol t
  simpa only [advectionDiffusionROMExpSol_zero] using heq.symm

end ProjectedTrajectory2D

/-! ### 5. Concrete Non-Vacuity Witness -/

section WitnessLPOD2D

/-- Unit initial reduced coefficient vector `e_{(0, 0)}` on `Fin 2 × Fin 1`. -/
def witnessLPODInitCoeffFour : Fin 2 × Fin 1 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0

/-- Definitional expansion of `witnessLPODInitCoeffFour`. -/
theorem witnessLPODInitCoeffFour_def (p : Fin 2 × Fin 1) :
    witnessLPODInitCoeffFour p = if p = (0, 0) then 1 else 0 := rfl

/-- Non-vacuity witness: the matrix-exponential L-POD trajectory on `ZMod 4` solves
`IsAdvectionDiffusionROMSol witnessLPODBasis (centralDiffMatrix 4 1) witnessLaplacianFour ν`. -/
theorem isAdvectionDiffusionROMSol_witnessLPODFour (ν : ℝ) :
    IsAdvectionDiffusionROMSol witnessLPODBasis (centralDiffMatrix 4 1) witnessLaplacianFour ν
      (advectionDiffusionROMExpSol witnessLPODBasis (centralDiffMatrix 4 1) witnessLaplacianFour
        ν witnessLPODInitCoeffFour) :=
  isAdvectionDiffusionROMSol_advectionDiffusionROMExpSol witnessLPODBasis
    (centralDiffMatrix 4 1) witnessLaplacianFour ν witnessLPODInitCoeffFour

/-- Monotonic 2D ROM energy dissipation along the L-POD witness trajectory when `0 ≤ ν`. -/
theorem antitone_romEnergy2D_witnessLPODFour {ν : ℝ} (hν : 0 ≤ ν) :
    Antitone (fun t ↦ romEnergy2D 1 1 witnessLPODBasis
      (advectionDiffusionROMExpSol witnessLPODBasis (centralDiffMatrix 4 1)
        witnessLaplacianFour ν witnessLPODInitCoeffFour t)) :=
  antitone_romEnergy2D_advectionDiffusionROMExpSol (centralDiffMatrix_transpose 4 1)
    witnessLaplacianFour_posSemidef
    (by simp [romGramMatrix_def, witnessLPODBasis_orthonormal]) hν (by norm_num)
    witnessLPODInitCoeffFour

/-- Exact zero-viscosity 2D ROM energy conservation along the L-POD witness trajectory. -/
theorem romEnergy2D_witnessLPODFour_conserved_zero_visc (t : ℝ) :
    romEnergy2D 1 1 witnessLPODBasis
        (advectionDiffusionROMExpSol witnessLPODBasis (centralDiffMatrix 4 1)
          witnessLaplacianFour 0 witnessLPODInitCoeffFour t) =
      romEnergy2D 1 1 witnessLPODBasis witnessLPODInitCoeffFour :=
  romEnergy2D_advectionDiffusionROMExpSol_conserved_zero_visc (centralDiffMatrix_transpose 4 1)
    (by simp [romGramMatrix_def, witnessLPODBasis_orthonormal]) 1 1 witnessLPODInitCoeffFour t

end WitnessLPOD2D

end Papers.arxiv_2409_08793
