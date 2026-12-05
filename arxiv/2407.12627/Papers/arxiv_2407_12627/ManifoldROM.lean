module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_12627.FiniteVolume

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entropy-Stable Nonlinear Manifold Galerkin Reduced Order Models

Formalization of Sections 3.1–3.2 (`sections/ROM.tex`, lines 1–112) and the entropy-rate split
of Section 5.2 (`sections/Experiments.tex`, lines 259–267) of Klein, Sanderse, Costa, Pecnik, and
Henkes (`arXiv:2407.12627v1`) under standard Lean axioms:

1. **$\Omega_h$-weighted pseudoinverse and tangent-space projection** (`ROM.tex`, lines 25–37):
   `omegaDagger`, `omegaPlus`, SPD/invertibility of `Jᵀ * omegaH n Δx * J`, and idempotence,
   $\Omega_h$-symmetry, and orthogonality of `J * omegaDagger Δx J`.
2. **Ritz–Galerkin bridge and residual minimization** (`ROM.tex`, lines 25–37): `Matrix.ritzCoeff`
   / `Matrix.ritzProjection` bridge, `isLeast_galerkin_residual`, `galerkin_residual_eq_iff`,
   and `galerkin_normal_eq_iff`.
3. **Entropy-stable nonlinear manifold ROM** (`ROM.tex`, lines 47–95, eqs. (17)–(21);
   `Experiments.tex`, lines 259–267): `manifoldProjectedEntropyVars`, `manifoldEntropyConsRate`,
   `manifoldEntropyDissRate`, `manifold_galerkin_entropy_rate`, `manifold_rom_entropy_stability`,
   `manifold_rom_entropy_rate_split`, `manifold_rom_entropy_conservation`, and
   `manifold_galerkin_rom_entropy_stability`.
4. **Linear ROM recovery and convexity remark** (`ROM.tex`, lines 94, 104–107):
   `manifold_rom_recovers_chan`, `convexOn_discreteTotalEntropy_affine`, and
   `not_convexOn_discreteTotalEntropy_nonlinear`.
-/

public section

namespace Papers.arxiv_2407_12627

open scoped Matrix InnerProductSpace RealInnerProductSpace
open NumericalAnalysis.SummationByParts

/-! ### 1. $\Omega_h$-Weighted Pseudoinverse and Tangent-Space Projector -/

/-- $\Omega_h$-weighted Moore–Penrose pseudoinverse `J† = (Jᵀ Ω_h J)⁻¹ Jᵀ Ω_h` of a full-rank
Jacobian matrix `J` (`ROM.tex`, line 33). -/
noncomputable def omegaDagger {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin n × Fin N) ℝ :=
  (Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ * omegaH n Δx
theorem omegaDagger_def {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    omegaDagger Δx J = (Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ * omegaH n Δx := by rfl
@[simp] theorem omegaDagger_apply {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (j : Fin r) (p : Fin n × Fin N) :
    omegaDagger Δx J j p = ((Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ) j p * Δx p.2 := by
  rw [omegaDagger_def, omegaH_eq_diagonal, Matrix.mul_diagonal]

/-- Weighted projection matrix `J⁺ = J† Ω_h⁻¹ = (Jᵀ Ω_h J)⁻¹ Jᵀ` (`ROM.tex`, line 33). -/
noncomputable def omegaPlus {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin n × Fin N) ℝ :=
  (Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ
theorem omegaPlus_def {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    omegaPlus Δx J = (Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ := by rfl
@[simp] theorem omegaPlus_apply {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (j : Fin r) (p : Fin n × Fin N) :
    omegaPlus Δx J j p = ((Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ) j p := by rfl

/-- Fundamental matrix factorization `J⁺ Ω_h = J†`. -/
theorem omegaPlus_mul_omegaH_eq_omegaDagger {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    omegaPlus Δx J * omegaH n Δx = omegaDagger Δx J := by
  rw [omegaPlus_def, omegaDagger_def]

/-- Matrix-vector action identity `J† w = J⁺ (Ω_h w)`. -/
theorem omegaDagger_mulVec_eq_omegaPlus_mulVec {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (w : Fin n × Fin N → ℝ) :
    omegaDagger Δx J *ᵥ w = omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ w) := by
  rw [← omegaPlus_mul_omegaH_eq_omegaDagger, Matrix.mulVec_mulVec]

/-- Transpose symmetry identity `(Ω_h J J⁺)ᵀ = J J†` (`ROM.tex`, line 63). -/
theorem omegaH_mul_self_mul_omegaPlus_transpose {n N r : ℕ} (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    (omegaH n Δx * J * omegaPlus Δx J)ᵀ = J * omegaDagger Δx J := by
  have hGramSymm : (Jᵀ * omegaH n Δx * J)ᵀ = Jᵀ * omegaH n Δx * J := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_omegaH n Δx).eq, Matrix.mul_assoc]
  rw [omegaPlus_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hGramSymm, (isSymm_omegaH n Δx).eq,
    omegaDagger_def]
  simp only [Matrix.mul_assoc]

section GramInvertibility

variable {n N r : ℕ} {Δx : Fin N → ℝ} {J : Matrix (Fin n × Fin N) (Fin r) ℝ}

/-- Strict positive definiteness of `Jᵀ Ω_h J` for `Δx_i > 0` and full-column-rank `J`. -/
theorem posDef_transpose_mul_omegaH_mul (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) : (Jᵀ * omegaH n Δx * J).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_omegaH n hΔx).conjTranspose_mul_mul_same hJ

/-- Invertibility (`IsUnit`) of `Jᵀ Ω_h J` for positive cell widths and full-column-rank `J`. -/
theorem isUnit_transpose_mul_omegaH_mul (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) : IsUnit (Jᵀ * omegaH n Δx * J) :=
  (posDef_transpose_mul_omegaH_mul hΔx hJ).isUnit

/-- Invertibility (`IsUnit`) of the mass matrix `Ω_h` for positive cell widths `Δx_i > 0`. -/
theorem isUnit_omegaH (hΔx : ∀ i : Fin N, 0 < Δx i) : IsUnit (omegaH n Δx) :=
  (posDef_omegaH n hΔx).isUnit

/-- Inverse-mass relation `J† Ω_h⁻¹ = J⁺` (`ROM.tex`, line 33). -/
theorem omegaDagger_mul_inv_omegaH_eq_omegaPlus (hΔx : ∀ i : Fin N, 0 < Δx i) :
    omegaDagger Δx J * (omegaH n Δx)⁻¹ = omegaPlus Δx J := by
  rw [← omegaPlus_mul_omegaH_eq_omegaDagger, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_omegaH hΔx)),
    Matrix.mul_one]

/-- Left-inverse identity `J† J = I_r` for positive cell widths and full-column-rank `J`. -/
theorem omegaDagger_mul_self_eq_one (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) : omegaDagger Δx J * J = 1 := by
  rw [omegaDagger_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ (omegaH n Δx) J]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_omegaH_mul hΔx hJ))

/-- Left-inverse identity `J⁺ Ω_h J = I_r` for positive cell widths and full-column-rank `J`. -/
theorem omegaPlus_mul_omegaH_mul_self (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) : omegaPlus Δx J * omegaH n Δx * J = 1 := by
  rw [omegaPlus_mul_omegaH_eq_omegaDagger, omegaDagger_mul_self_eq_one hΔx hJ]

/-- The tangent-space projector `J J†` fixes `J` on the right: `(J J†) J = J`. -/
theorem mul_omegaDagger_mul_self (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) : J * omegaDagger Δx J * J = J := by
  rw [Matrix.mul_assoc, omegaDagger_mul_self_eq_one hΔx hJ, Matrix.mul_one]

/-- Idempotence `(J J†)² = J J†` of the $\Omega_h$-orthogonal tangent-space projector. -/
theorem mul_omegaDagger_idempotent (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) :
    (J * omegaDagger Δx J) * (J * omegaDagger Δx J) = J * omegaDagger Δx J := by
  calc (J * omegaDagger Δx J) * (J * omegaDagger Δx J)
      = (J * (omegaDagger Δx J * J)) * omegaDagger Δx J := by simp only [Matrix.mul_assoc]
    _ = J * omegaDagger Δx J := by rw [omegaDagger_mul_self_eq_one hΔx hJ, Matrix.mul_one]

/-- Symmetry of `Ω_h (J J†)`. -/
theorem isSymm_omegaH_mul_mul_omegaDagger (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    (omegaH n Δx * (J * omegaDagger Δx J)).IsSymm := by
  rw [← omegaPlus_mul_omegaH_eq_omegaDagger]
  change (_ = _)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.transpose_mul,
    omegaH_mul_self_mul_omegaPlus_transpose, (isSymm_omegaH n Δx).eq,
    ← omegaPlus_mul_omegaH_eq_omegaDagger]
  simp only [Matrix.mul_assoc]

/-- $\Omega_h$-self-adjointness `(J J†)ᵀ Ω_h = Ω_h (J J†)` of the tangent-space projector. -/
theorem transpose_mul_omegaH_mul_omegaDagger (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) :
    (J * omegaDagger Δx J)ᵀ * omegaH n Δx = omegaH n Δx * (J * omegaDagger Δx J) := by
  conv_lhs => rw [← (isSymm_omegaH n Δx).eq]
  rw [← Matrix.transpose_mul, (isSymm_omegaH_mul_mul_omegaDagger Δx J).eq]

private lemma dotProduct_mulVec_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-- Inner-product self-adjointness `uᵀ Ω_h (J J† v) = (J J† u)ᵀ Ω_h v`. -/
theorem dotProduct_omegaH_mul_omegaDagger_symm (Δx : Fin N → ℝ)
    (J : Matrix (Fin n × Fin N) (Fin r) ℝ) (u v : Fin n × Fin N → ℝ) :
    u ⬝ᵥ (omegaH n Δx *ᵥ ((J * omegaDagger Δx J) *ᵥ v)) =
      ((J * omegaDagger Δx J) *ᵥ u) ⬝ᵥ (omegaH n Δx *ᵥ v) := by
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    transpose_mul_omegaH_mul_omegaDagger]

/-- Normal-equation orthogonality `Jᵀ Ω_h (v - J J† v) = 0`. -/
theorem transpose_mulVec_omegaH_sub_mul_omegaDagger (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (v : Fin n × Fin N → ℝ) :
    Jᵀ *ᵥ (omegaH n Δx *ᵥ (v - (J * omegaDagger Δx J) *ᵥ v)) = 0 := by
  have hinv := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_omegaH_mul hΔx hJ))
  have hmat : (Jᵀ * omegaH n Δx) * (J * omegaDagger Δx J) = Jᵀ * omegaH n Δx := by
    rw [omegaDagger_def]
    calc (Jᵀ * omegaH n Δx) * (J * ((Jᵀ * omegaH n Δx * J)⁻¹ * Jᵀ * omegaH n Δx))
        = ((Jᵀ * omegaH n Δx * J) * (Jᵀ * omegaH n Δx * J)⁻¹) * (Jᵀ * omegaH n Δx) := by
          simp only [Matrix.mul_assoc]
      _ = Jᵀ * omegaH n Δx := by rw [hinv, Matrix.one_mul]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hmat, sub_self]

/-- Tangent-space $\Omega_h$-orthogonality `(J c)ᵀ Ω_h (v - J J† v) = 0`. -/
theorem orthog_omegaH_sub_mul_omegaDagger (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (c : Fin r → ℝ) (v : Fin n × Fin N → ℝ) :
    (J *ᵥ c) ⬝ᵥ (omegaH n Δx *ᵥ (v - (J * omegaDagger Δx J) *ᵥ v)) = 0 := by
  rw [dotProduct_mulVec_left, transpose_mulVec_omegaH_sub_mul_omegaDagger hΔx hJ, dotProduct_zero]

end GramInvertibility

/-! ### 2. Ritz Projection Bridge and Galerkin Residual Minimization -/

section RitzAndMinimization

variable {n N r : ℕ} {Δx : Fin N → ℝ} {J : Matrix (Fin n × Fin N) (Fin r) ℝ}

private lemma weightedNorm_eq_energyNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    Matrix.weightedNorm M (WithLp.toLp 2 v) = M.energyNorm (WithLp.toLp 2 v) := by
  rw [Matrix.weightedNorm_def, Matrix.energyNorm_def, RCLike.re_to_real]

/-- Identification of `J⁺ b` with `Matrix.ritzCoeff (omegaH n Δx) J b`. -/
theorem omegaPlus_mulVec_eq_ritzCoeff (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (b : Fin n × Fin N → ℝ) :
    omegaPlus Δx J *ᵥ b = Matrix.ritzCoeff (omegaH n Δx) J b := by
  rw [omegaPlus_def, ← Matrix.mulVec_mulVec,
    (posDef_omegaH n hΔx).ritzCoeff_eq_inv_of_injective hJ]

/-- Identification of `J† w` with `Matrix.ritzCoeff (omegaH n Δx) J (Ω_h w)`. -/
theorem omegaDagger_mulVec_eq_ritzCoeff (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (w : Fin n × Fin N → ℝ) :
    omegaDagger Δx J *ᵥ w = Matrix.ritzCoeff (omegaH n Δx) J (omegaH n Δx *ᵥ w) := by
  rw [omegaDagger_mulVec_eq_omegaPlus_mulVec, omegaPlus_mulVec_eq_ritzCoeff hΔx hJ]

/-- Identification of `J (J⁺ b)` with `Matrix.ritzProjection (omegaH n Δx) J b`. -/
theorem mul_omegaPlus_mulVec_eq_ritzProjection (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (b : Fin n × Fin N → ℝ) :
    J *ᵥ (omegaPlus Δx J *ᵥ b) = Matrix.ritzProjection (omegaH n Δx) J b := by
  rw [Matrix.ritzProjection_def, omegaPlus_mulVec_eq_ritzCoeff hΔx hJ]

/-- Identification of `(J J†) w` with `Matrix.ritzProjection (omegaH n Δx) J (Ω_h w)`. -/
theorem mul_omegaDagger_mulVec_eq_ritzProjection (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (w : Fin n × Fin N → ℝ) :
    (J * omegaDagger Δx J) *ᵥ w =
      Matrix.ritzProjection (omegaH n Δx) J (omegaH n Δx *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.ritzProjection_def, omegaDagger_mulVec_eq_ritzCoeff hΔx hJ]

/-- Pythagorean $\Omega_h$-norm splitting of the manifold Galerkin residual `J a' + b` around
`a* = -J⁺ (Ω_h b)` (`ROM.tex`, lines 25–33). -/
theorem weightedNorm_galerkin_residual_sq_eq (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (b : Fin n × Fin N → ℝ) (a' : Fin r → ℝ) :
    let aStar : Fin r → ℝ := -(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b))
    Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ a' + b)) ^ 2 =
      Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ aStar + b)) ^ 2 +
        Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ (a' - aStar))) ^ 2 := by
  intro aStar
  have hω : (omegaH n Δx).PosDef := posDef_omegaH n hΔx
  have hp : J *ᵥ aStar = Matrix.ritzProjection (omegaH n Δx) J (omegaH n Δx *ᵥ (-b)) := by
    rw [show aStar = -(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b)) from rfl, Matrix.mulVec_neg,
      ← omegaDagger_mulVec_eq_omegaPlus_mulVec, Matrix.mulVec_mulVec,
      mul_omegaDagger_mulVec_eq_ritzProjection hΔx hJ, Matrix.mulVec_neg,
      Matrix.ritzProjection_neg]
  have heq₁ : J *ᵥ a' + b = -((-b) - J *ᵥ a') := by abel
  have heq₂ : J *ᵥ aStar + b =
      -((-b) - Matrix.ritzProjection (omegaH n Δx) J (omegaH n Δx *ᵥ (-b))) := by rw [← hp]; abel
  have heq₃ : J *ᵥ (a' - aStar) =
      -(Matrix.ritzProjection (omegaH n Δx) J (omegaH n Δx *ᵥ (-b)) - J *ᵥ a') := by
    rw [← hp, Matrix.mulVec_sub]; abel
  simp only [heq₁, heq₂, heq₃, WithLp.toLp_neg, Matrix.weightedNorm_neg,
    weightedNorm_eq_energyNorm, Matrix.energyNorm_sq_eq_energyQuad hω.posSemidef]
  exact hω.energyQuad_sub_mulVec_eq_add J (-b) a'

/-- Exact `IsLeast` residual minimization in the $\Omega_h$-norm: `a' = -J⁺ (Ω_h b)` minimizes
`‖J a' + b‖_{Ω_h}` over `a' : Fin r → ℝ` (`ROM.tex`, lines 29–33). -/
theorem isLeast_galerkin_residual (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (b : Fin n × Fin N → ℝ) :
    IsLeast
      {v : ℝ | ∃ a' : Fin r → ℝ,
        v = Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ a' + b))}
      (Matrix.weightedNorm (omegaH n Δx)
        (WithLp.toLp 2 (J *ᵥ (-(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b))) + b))) := by
  let aStar := -(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b))
  refine ⟨⟨aStar, rfl⟩, ?_⟩; rintro _ ⟨a', rfl⟩
  have hsq := weightedNorm_galerkin_residual_sq_eq hΔx hJ b a'
  have hle : Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ aStar + b)) ^ 2 ≤
      Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ a' + b)) ^ 2 := by
    rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [Matrix.weightedNorm_nonneg (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ aStar + b)),
    Matrix.weightedNorm_nonneg (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ a' + b))]

/-- Residual minimization for the FOM residual `J a' + Ω_h⁻¹ r₀` (`ROM.tex`, lines 27–37):
`a' = -J⁺ r₀` achieves the minimum $\Omega_h$-norm. -/
theorem isLeast_galerkin_residual_inv_omegaH (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (r₀ : Fin n × Fin N → ℝ) :
    IsLeast
      {v : ℝ | ∃ a' : Fin r → ℝ,
        v = Matrix.weightedNorm (omegaH n Δx)
          (WithLp.toLp 2 (J *ᵥ a' + (omegaH n Δx)⁻¹ *ᵥ r₀))}
      (Matrix.weightedNorm (omegaH n Δx)
        (WithLp.toLp 2 (J *ᵥ (-(omegaPlus Δx J *ᵥ r₀)) + (omegaH n Δx)⁻¹ *ᵥ r₀))) := by
  have hcancel : omegaH n Δx *ᵥ ((omegaH n Δx)⁻¹ *ᵥ r₀) = r₀ := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_omegaH hΔx)),
      Matrix.one_mulVec]
  simpa only [hcancel] using isLeast_galerkin_residual hΔx hJ ((omegaH n Δx)⁻¹ *ᵥ r₀)

/-- Uniqueness of the $\Omega_h$-norm Galerkin residual minimizer for full-column-rank `J`. -/
theorem galerkin_residual_eq_iff (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (b : Fin n × Fin N → ℝ) (a' : Fin r → ℝ) :
    Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ a' + b)) =
        Matrix.weightedNorm (omegaH n Δx)
          (WithLp.toLp 2 (J *ᵥ (-(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b))) + b)) ↔
      a' = -(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b)) := by
  let aStar := -(omegaPlus Δx J *ᵥ (omegaH n Δx *ᵥ b))
  refine ⟨fun heq ↦ ?_, fun ha ↦ by rw [ha]⟩
  have hsq := weightedNorm_galerkin_residual_sq_eq hΔx hJ b a'; rw [heq] at hsq
  have hnorm0 : Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ (a' - aStar))) = 0 := by
    nlinarith [sq_nonneg (Matrix.weightedNorm (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ (a' - aStar)))),
      Matrix.weightedNorm_nonneg (omegaH n Δx) (WithLp.toLp 2 (J *ᵥ (a' - aStar)))]
  have hmul0 : J *ᵥ (a' - aStar) = 0 := by
    simpa only [WithLp.toLp_eq_zero] using
      (Matrix.weightedNorm_eq_zero_iff_of_posDef (posDef_omegaH n hΔx)).mp hnorm0
  exact sub_eq_zero.mp (hJ (hmul0.trans (Matrix.mulVec_zero J).symm))

/-- Equivalence between `(Jᵀ Ω_h J) a' + Jᵀ r₀ = 0` (`ROM.tex`, line 31) and
`a' = -J⁺ r₀` (`ROM.tex`, eq. (17)). -/
theorem galerkin_normal_eq_iff (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective J.mulVec) (r₀ : Fin n × Fin N → ℝ) (a' : Fin r → ℝ) :
    (Jᵀ * omegaH n Δx * J) *ᵥ a' + Jᵀ *ᵥ r₀ = 0 ↔ a' = -(omegaPlus Δx J *ᵥ r₀) := by
  have hUnit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_omegaH_mul hΔx hJ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((Jᵀ * omegaH n Δx * J)⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← omegaPlus_def] at hmul
  · rw [h, Matrix.mulVec_neg, omegaPlus_def, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (Jᵀ * omegaH n Δx * J), Matrix.mul_nonsing_inv _ hUnit,
      Matrix.one_mul, neg_add_cancel]

end RitzAndMinimization

/-! ### 3. Entropy-Stable Nonlinear Manifold Galerkin ROM -/

/-- Tangent-space projected entropy variables `η̃_r(a) = J(a) J(a)† η_h(φ(a))`
(`ROM.tex`, lines 63, 70). -/
noncomputable def manifoldProjectedEntropyVars {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ) : Fin n × Fin N → ℝ :=
  (J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a)
theorem manifoldProjectedEntropyVars_def {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) :
    manifoldProjectedEntropyVars Δx η J φ =
      fun a ↦ (J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a) := by rfl
@[simp] theorem manifoldProjectedEntropyVars_apply {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ) (p : Fin n × Fin N) :
    manifoldProjectedEntropyVars Δx η J φ a p =
      ((J a * omegaDagger Δx (J a)) *ᵥ gridEntropyVars η (φ a)) p := by rfl

/-- Conservative entropy production rate `(dS_r/dt)_cons = -η̃_rᵀ Δ_v f_h^*(ũ_r)`
(`Experiments.tex`, line 261). -/
noncomputable def manifoldEntropyConsRate {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (uTilde : Fin n × Fin N → ℝ) (a : Fin r → ℝ) : ℝ :=
  -(manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ (deltaV n N *ᵥ gridFluxVec fNum uTilde))
theorem manifoldEntropyConsRate_def {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (uTilde : Fin n × Fin N → ℝ) :
    manifoldEntropyConsRate Δx η J φ fNum uTilde =
      fun a ↦ -(manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ
        (deltaV n N *ᵥ gridFluxVec fNum uTilde)) := by rfl
@[simp] theorem manifoldEntropyConsRate_apply {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (uTilde : Fin n × Fin N → ℝ) (a : Fin r → ℝ) :
    manifoldEntropyConsRate Δx η J φ fNum uTilde a =
      -(manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ
        (deltaV n N *ᵥ gridFluxVec fNum uTilde)) := by rfl

/-- Dissipative entropy production rate `(dS_r/dt)_diss = η̃_rᵀ Δ_v D Δ_i η̃_r`
(`Experiments.tex`, line 265). -/
noncomputable def manifoldEntropyDissRate {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (a : Fin r → ℝ) : ℝ :=
  manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ
    (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ a)))
theorem manifoldEntropyDissRate_def {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) :
    manifoldEntropyDissRate Δx η J φ D = fun a ↦
      manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ a))) := by rfl
@[simp] theorem manifoldEntropyDissRate_apply {n N r : ℕ} [NeZero N] (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ)
    (D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ) (a : Fin r → ℝ) :
    manifoldEntropyDissRate Δx η J φ D a =
      manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ a))) := by rfl

/-- Time derivative of the reduced total entropy `S_r[a(t)] = S_h[φ(a(t))]`:
`d/dt S_r[a] = η_h(φ(a))ᵀ Ω_h J(a) a'` (`ROM.tex`, eq. (18)). -/
theorem hasDerivAt_manifold_discreteTotalEntropy {n N r : ℕ} (Δx : Fin N → ℝ)
    {s : (Fin n → ℝ) → ℝ} {η : (Fin n → ℝ) → Fin n → ℝ}
    {φ : (Fin r → ℝ) → Fin n × Fin N → ℝ}
    {J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ}
    {a : ℝ → Fin r → ℝ} {a' : Fin r → ℝ} {t : ℝ} (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ)))
      (gridEntropyVars η (φ (a t)) ⬝ᵥ (omegaH n Δx *ᵥ (J (a t) *ᵥ a'))) t := by
  have hcomp : HasDerivAt (fun τ ↦ φ (a τ)) (J (a t) *ᵥ a') t :=
    hasDerivAt_pi.mpr fun p ↦ by simpa using hasDerivAt_pi.mp (hφ.comp_hasDerivAt t ha) p
  exact hasDerivAt_discreteTotalEntropy Δx hcomp hs hη

/-- Adjoint projection identity `η_rᵀ Ω_h J J⁺ w = η̃_rᵀ w` (`ROM.tex`, lines 60–63). -/
theorem manifold_projection_dotProduct {n N r : ℕ} (Δx : Fin N → ℝ)
    (η : (Fin n → ℝ) → Fin n → ℝ) (J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ)
    (φ : (Fin r → ℝ) → Fin n × Fin N → ℝ) (a : Fin r → ℝ) (w : Fin n × Fin N → ℝ) :
    gridEntropyVars η (φ a) ⬝ᵥ (omegaH n Δx *ᵥ (J a *ᵥ (omegaPlus Δx (J a) *ᵥ w))) =
      manifoldProjectedEntropyVars Δx η J φ a ⬝ᵥ w := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (omegaH n Δx),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.mul_assoc (omegaH n Δx) (J a) (omegaPlus Δx (J a)),
    omegaH_mul_self_mul_omegaPlus_transpose, manifoldProjectedEntropyVars_def]

section ManifoldROMTheorems

variable {n N r : ℕ} [NeZero N] {Δx : Fin N → ℝ} {Ω : Set (Fin n → ℝ)}
  {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
  {η : (Fin n → ℝ) → Fin n → ℝ} {fEC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
  {φ : (Fin r → ℝ) → Fin n × Fin N → ℝ}
  {J : (Fin r → ℝ) → Matrix (Fin n × Fin N) (Fin r) ℝ}
  {a : ℝ → Fin r → ℝ} {a' : Fin r → ℝ} {t : ℝ} {uTilde : Fin n × Fin N → ℝ}

/-- Entropy evolution of the standard nonlinear manifold Galerkin ROM without entropy projection
(`ROM.tex`, eqs. (17)–(19)): `d/dt S_r[a] = -η̃_rᵀ Δ_v f_r^*(a) + η̃_rᵀ Δ_v D Δ_i η_r(a)`. -/
theorem manifold_galerkin_entropy_rate
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hJ : Function.Injective (J (a t)).mulVec)
    (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v)
    (hrom : a' + omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fNum (φ (a t))) =
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t)))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ)))
      (-(manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (deltaV n N *ᵥ gridFluxVec fNum (φ (a t)))) +
        manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t)))))) t := by
  have hderiv := hasDerivAt_manifold_discreteTotalEntropy Δx ha hφ hs hη
  have ha' : a' = -(omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fNum (φ (a t)))) +
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t))))) := by
    rw [← hrom]; abel
  have hidem : (J (a t) * omegaDagger Δx (J (a t))) * J (a t) = J (a t) := by
    rw [Matrix.mul_assoc, omegaDagger_mul_self_eq_one hΔx hJ, Matrix.mul_one]
  have ha'' : J (a t) *ᵥ a' =
      (J (a t) * omegaDagger Δx (J (a t))) *ᵥ (J (a t) *ᵥ a') := by
    rw [Matrix.mulVec_mulVec, hidem]
  have hrate : gridEntropyVars η (φ (a t)) ⬝ᵥ (omegaH n Δx *ᵥ (J (a t) *ᵥ a')) =
      -(manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (deltaV n N *ᵥ gridFluxVec fNum (φ (a t)))) +
        manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t))))) := by
    have ha''' : J (a t) *ᵥ a' =
        -(J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fNum (φ (a t))))) +
          J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
            (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t)))))) := by
      calc J (a t) *ᵥ a'
          = (J (a t) * omegaDagger Δx (J (a t))) *ᵥ (J (a t) *ᵥ a') := ha''
        _ = (J (a t) * omegaDagger Δx (J (a t))) *ᵥ
            (-(J (a t) *ᵥ
                (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fNum (φ (a t))))) +
              J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
                (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t))))))) := by
            rw [ha', Matrix.mulVec_add, Matrix.mulVec_neg]
        _ = -(J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fNum (φ (a t))))) +
              J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
                (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ gridEntropyVars η (φ (a t)))))) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
              ← Matrix.mul_assoc, hidem]
    rw [ha''', Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
      manifold_projection_dotProduct, manifold_projection_dotProduct]
  rwa [hrate] at hderiv

/-- Vanishing of `(dS_r/dt)_cons = 0` when `η_h(ũ_r) = η̃_r` (`Experiments.tex`, line 261). -/
theorem manifoldEntropyConsRate_eq_zero (hEC : IsEntropyConservativeFlux Ω f F η fEC)
    (huTilde : gridEntropyVars η uTilde = manifoldProjectedEntropyVars Δx η J φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω) :
    manifoldEntropyConsRate Δx η J φ fEC uTilde (a t) = 0 := by
  rw [manifoldEntropyConsRate_apply, ← huTilde]
  exact conservative_entropy_production_eq_zero hEC hmem

/-- Quadratic-form identity `(dS_r/dt)_diss = -(Δ_i η̃_r)ᵀ D (Δ_i η̃_r)`
(`ROM.tex`, eq. (21); `Experiments.tex`, line 265). -/
theorem manifoldEntropyDissRate_eq_neg_quad (D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ)
    (a₀ : Fin r → ℝ) :
    manifoldEntropyDissRate Δx η J φ D a₀ =
      -(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ a₀ ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ a₀))) :=
  dissipative_entropy_production_eq_neg_quad D (manifoldProjectedEntropyVars Δx η J φ a₀)

/-- Nonpositivity of `(dS_r/dt)_diss ≤ 0` when `D` is positive semidefinite
(`Experiments.tex`, lines 265–267). -/
theorem manifoldEntropyDissRate_nonpos {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hD : D.PosSemidef) (a₀ : Fin r → ℝ) : manifoldEntropyDissRate Δx η J φ D a₀ ≤ 0 :=
  dissipative_entropy_production_nonpos hD (manifoldProjectedEntropyVars Δx η J φ a₀)

/-- Main theorem: semi-discrete entropy stability of the entropy-projected nonlinear manifold
Galerkin ROM (`ROM.tex`, eqs. (20)–(21)). -/
theorem manifold_rom_entropy_stability {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hJ : Function.Injective (J (a t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (huTilde : gridEntropyVars η uTilde = manifoldProjectedEntropyVars Δx η J φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v)
    (hrom : a' + omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ)))
        (-(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) t ∧
      -(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t)))) ≤ 0 := by
  have hderiv := hasDerivAt_manifold_discreteTotalEntropy Δx ha hφ hs hη
  have ha' : a' = -(omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde)) +
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t)))) := by
    rw [← hrom]; abel
  have hidem : (J (a t) * omegaDagger Δx (J (a t))) * J (a t) = J (a t) := by
    rw [Matrix.mul_assoc, omegaDagger_mul_self_eq_one hΔx hJ, Matrix.mul_one]
  have ha'' : J (a t) *ᵥ a' =
      -(J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
        J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
          (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) := by
    calc J (a t) *ᵥ a'
        = (J (a t) * omegaDagger Δx (J (a t)) * J (a t)) *ᵥ a' := by rw [hidem]
      _ = (J (a t) * omegaDagger Δx (J (a t))) *ᵥ (J (a t) *ᵥ a') :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (J (a t) * omegaDagger Δx (J (a t))) *ᵥ
          (-(J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
            J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
              (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ
                manifoldProjectedEntropyVars Δx η J φ (a t)))))) := by
          rw [ha', Matrix.mulVec_add, Matrix.mulVec_neg]
      _ = -(J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde))) +
            J (a t) *ᵥ (omegaPlus Δx (J (a t)) *ᵥ
              (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ
                manifoldProjectedEntropyVars Δx η J φ (a t))))) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc, hidem]
  have hrate : gridEntropyVars η (φ (a t)) ⬝ᵥ (omegaH n Δx *ᵥ (J (a t) *ᵥ a')) =
      -(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t)))) := by
    rw [ha'', Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
      manifold_projection_dotProduct, manifold_projection_dotProduct, ← huTilde,
      conservative_entropy_production_eq_zero hEC hmem, zero_add, huTilde,
      dissipative_entropy_production_eq_neg_quad]
  rw [hrate] at hderiv; refine ⟨hderiv, ?_⟩
  rw [← dissipative_entropy_production_eq_neg_quad]
  exact dissipative_entropy_production_nonpos hD (manifoldProjectedEntropyVars Δx η J φ (a t))

/-- Split entropy-production form (`Experiments.tex`, lines 259–267):
`d/dt S_r[a] = (dS_r/dt)_cons + (dS_r/dt)_diss`, `(dS_r/dt)_cons = 0`, `(dS_r/dt)_diss ≤ 0`. -/
theorem manifold_rom_entropy_rate_split {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hJ : Function.Injective (J (a t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (huTilde : gridEntropyVars η uTilde = manifoldProjectedEntropyVars Δx η J φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v)
    (hrom : a' + omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ)))
        (manifoldEntropyConsRate Δx η J φ fEC uTilde (a t) +
          manifoldEntropyDissRate Δx η J φ D (a t)) t ∧
      manifoldEntropyConsRate Δx η J φ fEC uTilde (a t) = 0 ∧
      manifoldEntropyDissRate Δx η J φ D (a t) ≤ 0 := by
  have hcons := manifoldEntropyConsRate_eq_zero hEC huTilde hmem
  have hdiss_eq := manifoldEntropyDissRate_eq_neg_quad (Δx := Δx) (η := η) (J := J) (φ := φ)
    D (a t)
  have hstab := (manifold_rom_entropy_stability hΔx hJ hEC hD ha hφ huTilde hmem hs hη hrom).1
  exact ⟨by rwa [hcons, zero_add, hdiss_eq], hcons,
    manifoldEntropyDissRate_nonpos (Δx := Δx) (η := η) (J := J) (φ := φ) hD (a t)⟩

/-- Exact semi-discrete entropy conservation `d/dt S_r[a] = 0` for `D = 0`
(`ROM.tex`, lines 90–94). -/
theorem manifold_rom_entropy_conservation
    (hΔx : ∀ i : Fin N, 0 < Δx i) (hJ : Function.Injective (J (a t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (huTilde : gridEntropyVars η uTilde = manifoldProjectedEntropyVars Δx η J φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v)
    (hrom : a' + omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) = 0) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ))) 0 t := by
  simpa using (manifold_rom_entropy_stability (D := 0) hΔx hJ hEC Matrix.PosSemidef.zero ha hφ
    huTilde hmem hs hη (by simpa using hrom)).1

/-- Normal-equation Galerkin form of entropy stability (`ROM.tex`, lines 31, 78–89). -/
theorem manifold_galerkin_rom_entropy_stability
    {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ} (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hJ : Function.Injective (J (a t)).mulVec)
    (hEC : IsEntropyConservativeFlux Ω f F η fEC) (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (hφ : HasFDerivAt φ ((J (a t)).mulVecLin.toContinuousLinearMap) (a t))
    (huTilde : gridEntropyVars η uTilde = manifoldProjectedEntropyVars Δx η J φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (φ (a t)) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (φ (a t)) i) v = η (cellState (φ (a t)) i) ⬝ᵥ v)
    (hgal : (J (a t))ᵀ *ᵥ (omegaH n Δx *ᵥ (J (a t) *ᵥ a') +
          deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      (J (a t))ᵀ *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) :
    HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (φ (a τ)))
        (-(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t))))) t ∧
      -(deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t) ⬝ᵥ
        (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t)))) ≤ 0 := by
  have hmul := congrArg (((J (a t))ᵀ * omegaH n Δx * J (a t))⁻¹ *ᵥ ·) hgal
  have hleft : ((J (a t))ᵀ * omegaH n Δx * J (a t))⁻¹ *ᵥ
      ((J (a t))ᵀ *ᵥ (omegaH n Δx *ᵥ (J (a t) *ᵥ a'))) = a' := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← omegaDagger_def, Matrix.mulVec_mulVec,
      omegaDagger_mul_self_eq_one hΔx hJ, Matrix.one_mulVec]
  have hrom : a' + omegaPlus Δx (J (a t)) *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx (J (a t)) *ᵥ
        (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η J φ (a t)))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hleft] at hmul
    simpa only [omegaPlus_def, ← Matrix.mulVec_mulVec] using hmul
  exact manifold_rom_entropy_stability hΔx hJ hEC hD ha hφ huTilde hmem hs hη hrom

end ManifoldROMTheorems

/-- Uniqueness of the entropy-projected grid state `ũ_r` in `Ω^N` when `s` is strictly convex on
`Ω` and `η = ∇s` (`ROM.tex`, eq. (20) and `Prelims.tex`, eq. (3)). -/
theorem eq_of_gridEntropyVars_eq {n N : ℕ} {Ω : Set (Fin n → ℝ)}
    {s : (Fin n → ℝ) → ℝ} {η : (Fin n → ℝ) → Fin n → ℝ} {u₁ u₂ : Fin n × Fin N → ℝ}
    (hs : StrictConvexOn ℝ Ω s) (hdiff : ∀ u ∈ Ω, DifferentiableAt ℝ s u)
    (hη : ∀ u ∈ Ω, ∀ v : Fin n → ℝ, fderiv ℝ s u v = η u ⬝ᵥ v)
    (hu₁ : ∀ i : Fin N, cellState u₁ i ∈ Ω) (hu₂ : ∀ i : Fin N, cellState u₂ i ∈ Ω)
    (heq : gridEntropyVars η u₁ = gridEntropyVars η u₂) : u₁ = u₂ := by
  have hinj := injective_grad_of_strictConvexOn hs hdiff hη
  ext ⟨k, i⟩
  rw [← cellState_apply u₁ i k, ← cellState_apply u₂ i k]
  exact congr_fun (hinj (hu₁ i) (hu₂ i) (funext fun j ↦ by
    simpa only [gridEntropyVars_apply] using congr_fun heq (j, i))) k

/-! ### 4. Recovery of Chan's Linear ROM and Convexity Remark -/

section LinearRecovery

variable {n N r : ℕ} {Δx : Fin N → ℝ} {Φ : Matrix (Fin n × Fin N) (Fin r) ℝ}

/-- When `Φᵀ Ω_h Φ = I_r`, the weighted pseudoinverse reduces to `Φ† = Φᵀ Ω_h`. -/
theorem omegaDagger_eq_of_orthonormal (hΦ : Φᵀ * omegaH n Δx * Φ = 1) :
    omegaDagger Δx Φ = Φᵀ * omegaH n Δx := by
  rw [omegaDagger_def, hΦ, inv_one, Matrix.one_mul]

/-- When `Φᵀ Ω_h Φ = I_r`, `Φ⁺` reduces to `Φᵀ`. -/
theorem omegaPlus_eq_of_orthonormal (hΦ : Φᵀ * omegaH n Δx * Φ = 1) :
    omegaPlus Δx Φ = Φᵀ := by
  rw [omegaPlus_def, hΦ, inv_one, Matrix.one_mul]

/-- When `Φᵀ Ω_h Φ = I_r`, the tangent projector `Φ Φ†` coincides with `linearROMProjector Δx Φ`.
-/
theorem mul_omegaDagger_eq_linearROMProjector (hΦ : Φᵀ * omegaH n Δx * Φ = 1) :
    Φ * omegaDagger Δx Φ = linearROMProjector Δx Φ := by
  rw [omegaDagger_eq_of_orthonormal hΦ, ← Matrix.mul_assoc, linearROMProjector_def]

/-- When `Φᵀ Ω_h Φ = I_r` and `φ(a) = Φ a`, `manifoldProjectedEntropyVars` coincides with
`linearProjectedEntropyVars` (`ROM.tex`, line 94). -/
theorem manifoldProjectedEntropyVars_eq_linear (hΦ : Φᵀ * omegaH n Δx * Φ = 1)
    (η : (Fin n → ℝ) → Fin n → ℝ) (a : Fin r → ℝ) :
    manifoldProjectedEntropyVars Δx η (fun _ ↦ Φ) (Φ *ᵥ ·) a =
      linearProjectedEntropyVars Δx η Φ a := by
  rw [manifoldProjectedEntropyVars_def, linearProjectedEntropyVars_def,
    mul_omegaDagger_eq_linearROMProjector hΦ]

/-- Exact recovery of Chan's entropy-stable linear ROM (`chan_linear_rom_entropy_stability`) as
the affine specialization `φ(a) = Φ a`, `J(a) = Φ` with `Φᵀ Ω_h Φ = I_r` (`ROM.tex`, line 94). -/
theorem manifold_rom_recovers_chan [NeZero N] {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {s F : (Fin n → ℝ) → ℝ}
    {η : (Fin n → ℝ) → Fin n → ℝ} {fEC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {D : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ}
    {a : ℝ → Fin r → ℝ} {a' : Fin r → ℝ} {t : ℝ} {uTilde : Fin n × Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 < Δx i)
    (hΦ : Φᵀ * omegaH n Δx * Φ = 1) (hEC : IsEntropyConservativeFlux Ω f F η fEC)
    (hD : D.PosSemidef) (ha : HasDerivAt a a' t)
    (huTilde : gridEntropyVars η uTilde = linearProjectedEntropyVars Δx η Φ (a t))
    (hmem : ∀ i : Fin N, cellState uTilde i ∈ Ω)
    (hs : ∀ i : Fin N, DifferentiableAt ℝ s (cellState (Φ *ᵥ a t) i))
    (hη : ∀ i : Fin N, ∀ v : Fin n → ℝ,
      fderiv ℝ s (cellState (Φ *ᵥ a t) i) v = η (cellState (Φ *ᵥ a t) i) ⬝ᵥ v)
    (hrom : a' + Φᵀ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      Φᵀ *ᵥ (deltaV n N *ᵥ (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) :
    (a' + omegaPlus Δx Φ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
        omegaPlus Δx Φ *ᵥ (deltaV n N *ᵥ
          (D *ᵥ (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η (fun _ ↦ Φ) (Φ *ᵥ ·) (a t))))) ∧
      (HasDerivAt (fun τ ↦ discreteTotalEntropy Δx s (Φ *ᵥ a τ))
          (-(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
            (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t))))) t ∧
        -(deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t) ⬝ᵥ
          (D *ᵥ (deltaI n N *ᵥ linearProjectedEntropyVars Δx η Φ (a t)))) ≤ 0) := by
  have hΦ_inj : Function.Injective Φ.mulVec := fun c₁ c₂ hc ↦ by
    have hmul := congrArg (fun v ↦ Φᵀ *ᵥ (omegaH n Δx *ᵥ v)) hc
    have hleft : ∀ c : Fin r → ℝ, Φᵀ *ᵥ (omegaH n Δx *ᵥ (Φ *ᵥ c)) = c := fun c ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]
    rwa [hleft c₁, hleft c₂] at hmul
  have hproj := manifoldProjectedEntropyVars_eq_linear hΦ η (a t)
  have hromM : a' + omegaPlus Δx Φ *ᵥ (deltaV n N *ᵥ gridFluxVec fEC uTilde) =
      omegaPlus Δx Φ *ᵥ (deltaV n N *ᵥ (D *ᵥ
        (deltaI n N *ᵥ manifoldProjectedEntropyVars Δx η (fun _ ↦ Φ) (Φ *ᵥ ·) (a t)))) := by
    rwa [omegaPlus_eq_of_orthonormal hΦ, hproj]
  have hstab := manifold_rom_entropy_stability (J := fun _ ↦ Φ) (φ := (Φ *ᵥ ·)) hΔx hΦ_inj hEC hD
    ha (Φ.mulVecLin.toContinuousLinearMap).hasFDerivAt (huTilde.trans hproj.symm) hmem hs hη hromM
  rw [hproj] at hstab; exact ⟨hromM, hstab⟩

end LinearRecovery

section ConvexityRemark

/-- Convexity of the discrete total entropy `u ↦ S_h[u]` on `Ω^N` whenever `Δx_i ≥ 0` and `s` is
convex on `Ω`. -/
theorem convexOn_discreteTotalEntropy {n N : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i) {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ℝ}
    (hs : ConvexOn ℝ Ω s) :
    ConvexOn ℝ {u : Fin n × Fin N → ℝ | ∀ i : Fin N, cellState u i ∈ Ω}
      (discreteTotalEntropy Δx s) := by
  have hcell : ∀ (a b : ℝ) (u₁ u₂ : Fin n × Fin N → ℝ) (i : Fin N),
      cellState (a • u₁ + b • u₂) i = a • cellState u₁ i + b • cellState u₂ i :=
    fun _ _ _ _ _ ↦ funext fun _ ↦ by simp only [cellState_apply, Pi.add_apply, Pi.smul_apply]
  refine ⟨fun u₁ hu₁ u₂ hu₂ a b ha hb hab i ↦ ?_, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  · rw [hcell]; exact hs.1 (hu₁ i) (hu₂ i) ha hb hab
  · simp only [discreteTotalEntropy_apply, smul_eq_mul, hcell]
    calc ∑ i : Fin N, Δx i * s (a • cellState u₁ i + b • cellState u₂ i)
        ≤ ∑ i : Fin N, Δx i * (a * s (cellState u₁ i) + b * s (cellState u₂ i)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by simpa only [smul_eq_mul] using hs.2 (hu₁ i) (hu₂ i) ha hb hab) (hΔx i)
      _ = a * ∑ i : Fin N, Δx i * s (cellState u₁ i) +
            b * ∑ i : Fin N, Δx i * s (cellState u₂ i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convexity of the reduced total entropy `a ↦ S_h[Φ a + u₀]` for any affine parameterization
`φ(a) = Φ a + u₀` when `Δx_i ≥ 0` and `s` is convex on `Ω` (`ROM.tex`, lines 104–107). -/
theorem convexOn_discreteTotalEntropy_affine {n N r : ℕ} {Δx : Fin N → ℝ}
    (hΔx : ∀ i : Fin N, 0 ≤ Δx i) {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ℝ}
    (hs : ConvexOn ℝ Ω s) (Φ : Matrix (Fin n × Fin N) (Fin r) ℝ) (u₀ : Fin n × Fin N → ℝ) :
    ConvexOn ℝ {a : Fin r → ℝ | ∀ i : Fin N, cellState (Φ *ᵥ a + u₀) i ∈ Ω}
      (fun a ↦ discreteTotalEntropy Δx s (Φ *ᵥ a + u₀)) :=
  (convexOn_discreteTotalEntropy hΔx hs).comp_affineMap
    (Φ.mulVecLin.toAffineMap + AffineMap.const ℝ (Fin r → ℝ) u₀)

/-- Strict convexity of the scalar quadratic entropy `s(u) = u₀² / 2` on `ℝ¹`. -/
theorem strictConvexOn_sq_half :
    StrictConvexOn ℝ Set.univ (fun u : Fin 1 → ℝ ↦ (u 0) ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : x 0 ≠ y 0 := fun h ↦ hxy (funext fun i ↦ by fin_cases i; exact h)
  have hid : a * (x 0) ^ 2 / 2 + b * (y 0) ^ 2 / 2 - (a * x 0 + b * y 0) ^ 2 / 2 =
      a * b * (x 0 - y 0) ^ 2 / 2 := by rw [show a = 1 - b by linarith]; ring
  have hpos : 0 < a * b * (x 0 - y 0) ^ 2 / 2 :=
    by have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); positivity
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]; linarith

/-- Non-convexity counterexample for nonlinear manifolds (`ROM.tex`, lines 104–107): even for the
strictly convex entropy `s(u) = u₀² / 2` and positive cell width `Δx = 1`, the nonlinear map
`φ(a) = a² - 1` yields a non-convex reduced entropy `a ↦ S_r[a] = (a² - 1)² / 2`. -/
theorem not_convexOn_discreteTotalEntropy_nonlinear :
    ¬ ConvexOn ℝ Set.univ (fun a : Fin 1 → ℝ ↦
      discreteTotalEntropy (fun _ : Fin 1 ↦ (1 : ℝ)) (fun u : Fin 1 → ℝ ↦ (u 0) ^ 2 / 2)
        (fun _ : Fin 1 × Fin 1 ↦ (a 0) ^ 2 - 1)) := by
  intro hconv
  have hineq := @hconv.2 (fun _ ↦ (-1 : ℝ)) (Set.mem_univ _) (fun _ ↦ (1 : ℝ))
    (Set.mem_univ _) (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [discreteTotalEntropy_apply, cellState_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hineq
  norm_num at hineq

end ConvexityRemark

end Papers.arxiv_2407_12627
