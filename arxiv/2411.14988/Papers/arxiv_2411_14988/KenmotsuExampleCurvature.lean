module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. De, U. C. De, "$\eta$-Ricci Solitons on
   Kenmotsu 3-Manifolds", arXiv:2411.14988, https://arxiv.org/abs/2411.14988. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_14988.KenmotsuExample
public import Papers.arxiv_2411_14988.Preliminaries
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Explicit Kenmotsu 3-Manifold Example: Connection, Curvature, and Solitons

Formalization of the second half of Section 7 (lines 317–373) of K. De and U. C. De,
*$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds* (`arXiv:2411.14988`), continuing from
`Papers.arxiv_2411_14988.KenmotsuExample`.

We compute all 3 Lie brackets, all 9 Levi-Civita covariant derivatives via Koszul's formula
(documenting the sign correction `∇_{e₂} e₂ = -e₃ ≠ e₃`), prove that `exampleStructure` is a
genuine Kenmotsu structure, compute all 9 curvature values and the general constant-curvature `-1`
formula, verify `Ric = -2 g`, scalar curvature `-6`, and constant sectional curvature `-1`, and
characterize all $\eta$-Ricci solitons `(g, ξ, λ, μ)` on `KenmotsuExampleManifold` as precisely
`(λ, μ) = (1, 1)` (refuting the paper's `(λ, μ) = (-1, 3)` claim and providing the repaired proper
soliton `(1, 1)`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14988.mlieBracket_e1_e3`, `mlieBracket_e1_e2`, `mlieBracket_e2_e3`:
  the three Lie bracket relations (lines 319–326).
- `Papers.arxiv_2411_14988.covDeriv_e1_e3` ... `covDeriv_e3_e1` and
  `Papers.arxiv_2411_14988.covDeriv_e2_e2_ne_e3`: all 9 Levi-Civita derivatives and the disproof
  of the sign typo `∇_{e₂} e₂ = e₃` on line 350.
- `Papers.arxiv_2411_14988.isKenmotsuStructure_exampleStructure`: proof that `exampleStructure`
  is a genuine Kenmotsu structure.
- `Papers.arxiv_2411_14988.curvature_e1_e2_e3` ... `curvature_e1_e3_e1`,
  `Papers.arxiv_2411_14988.example_curvatureTensor_eq`,
  `Papers.arxiv_2411_14988.ricci_e1_e1` ... `ricci_e3_e3`,
  `Papers.arxiv_2411_14988.example_isEinsteinWith`,
  `Papers.arxiv_2411_14988.example_scalarCurvature`,
  `Papers.arxiv_2411_14988.example_hasConstantSectionalCurvature`: curvature, Ricci, scalar,
  and sectional curvature results (lines 360–370).
- `Papers.arxiv_2411_14988.example_isEtaRicciSoliton_iff`,
  `Papers.arxiv_2411_14988.example_not_isEtaRicciSoliton_neg_one_three`,
  `Papers.arxiv_2411_14988.example_isProperEtaRicciSoliton_one_one`: exact soliton
  characterization, refutation of `(λ, μ) = (-1, 3)` (line 372), and repaired witness `(1, 1)`.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Section 7, lines 317–373 (`\label{f1}`–`\label{f6}` and surrounding computations).

## Formalization notes

- **Note 2** (Section 7, line 350, unnumbered display immediately preceding Eq. `(7.6)`): Koszul's
  formula gives `∇_{e₂} e₂ = -e₃` (`covDeriv_e2_e2`, `covDeriv_e2_e2_ne_e3`) rather than `e₃`.
- **Note 3** (Section 7, line 372): `(λ, μ) = (1, 1)` is the unique pair making
  `(g, ξ, λ, μ)` an $\eta$-Ricci soliton on `KenmotsuExampleManifold`
  (`example_isEtaRicciSoliton_iff`, `example_not_isEtaRicciSoliton_neg_one_three`,
  `example_isProperEtaRicciSoliton_one_one`), rather than `(-1, 3)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

open KenmotsuExampleManifold

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "∇" => leviCivitaConnection I3 KenmotsuExampleManifold

private def b1 : R3 := EuclideanSpace.single (0 : Fin 3) 1
private def b2 : R3 := EuclideanSpace.single (1 : Fin 3) 1
private def b3 : R3 := EuclideanSpace.single (2 : Fin 3) 1
private def ez : R3 := EuclideanSpace.single (2 : Fin 3) 1

private theorem b1_inner_b1 : inner ℝ b1 b1 = 1 := by simp [b1]
private theorem b2_inner_b2 : inner ℝ b2 b2 = 1 := by simp [b2]
private theorem b3_inner_b3 : inner ℝ b3 b3 = 1 := by simp [b3]
private theorem b1_inner_b2 : inner ℝ b1 b2 = 0 := by
  simp [b1, b2, EuclideanSpace.inner_single_left]
private theorem b1_inner_b3 : inner ℝ b1 b3 = 0 := by
  simp [b1, b3, EuclideanSpace.inner_single_left]
private theorem b2_inner_b3 : inner ℝ b2 b3 = 0 := by
  simp [b2, b3, EuclideanSpace.inner_single_left]
private theorem b2_inner_b1 : inner ℝ b2 b1 = 0 := by
  simp [b2, b1, EuclideanSpace.inner_single_left]
private theorem b3_inner_b1 : inner ℝ b3 b1 = 0 := by
  simp [b3, b1, EuclideanSpace.inner_single_left]
private theorem b3_inner_b2 : inner ℝ b3 b2 = 0 := by
  simp [b3, b2, EuclideanSpace.inner_single_left]

/-! ### 4. The three Lie bracket relations (lines 319–326) -/

private theorem mvfderiv_neg_zCoord (p : KenmotsuExampleManifold) :
    mvfderiv I3 (-zCoord) p = -mvfderiv I3 zCoord p := by
  ext v
  simp only [mvfderiv, mfderiv_neg]
  rfl

/-- Lie bracket `[e₁, e₃] = e₁`. -/
@[simp]
theorem mlieBracket_e1_e3 (p : KenmotsuExampleManifold) :
    mlieBracket I3 e1 e3 p = e1 p := by
  have he1 : e1 = zCoord • constantField b1 := e1_def
  have he3 : e3 = (-zCoord) • constantField b3 := e3_def
  rw [he1, he3]
  have hz : MDifferentiableAt I3 𝓘(ℝ) zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
  have hnz : MDifferentiableAt I3 𝓘(ℝ) (-zCoord) p :=
    contMDiff_zCoord.neg.mdifferentiableAt (by simp)
  have h1 := (contMDiff_constantField b1 p).mdifferentiableAt (by simp)
  have h3 := (contMDiff_constantField b3 p).mdifferentiableAt (by simp)
  rw [mlieBracket_smul_left hz h1, mlieBracket_smul_right hnz h3, mlieBracket_constantField,
    smul_zero, add_zero]
  have hdz1 : mvfderiv I3 zCoord p (constantField b3 p) = 1 := by
    rw [mvfderiv_zCoord, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [b3]
  have hdz2 : mvfderiv I3 (-zCoord) p (constantField b1 p) = 0 := by
    rw [mvfderiv_neg_zCoord, neg_apply, mvfderiv_zCoord, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [b1]
  change -(mvfderiv I3 zCoord p ((-zCoord p) • constantField b3 p)) • constantField b1 p +
      zCoord p • (mvfderiv I3 (-zCoord) p (constantField b1 p)) • constantField b3 p =
    zCoord p • constantField b1 p
  rw [map_smul, smul_eq_mul, hdz1, hdz2, mul_one, zero_smul, smul_zero, add_zero]
  module

/-- Lie bracket `[e₁, e₂] = 0`. -/
@[simp]
theorem mlieBracket_e1_e2 (p : KenmotsuExampleManifold) :
    mlieBracket I3 e1 e2 p = 0 := by
  have he1 : e1 = zCoord • constantField b1 := e1_def
  have he2 : e2 = zCoord • constantField b2 := e2_def
  rw [he1, he2]
  have hz : MDifferentiableAt I3 𝓘(ℝ) zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
  have h1 := (contMDiff_constantField b1 p).mdifferentiableAt (by simp)
  have h2 := (contMDiff_constantField b2 p).mdifferentiableAt (by simp)
  rw [mlieBracket_smul_left hz h1, mlieBracket_smul_right hz h2, mlieBracket_constantField,
    smul_zero, add_zero]
  have hdz1 : mvfderiv I3 zCoord p (constantField b1 p) = 0 := by
    rw [mvfderiv_zCoord, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [b1]
  have hdz2 : mvfderiv I3 zCoord p (constantField b2 p) = 0 := by
    rw [mvfderiv_zCoord, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [b2]
  change -(mvfderiv I3 zCoord p (zCoord p • constantField b2 p)) • constantField b1 p +
      zCoord p • (mvfderiv I3 zCoord p (constantField b1 p)) • constantField b2 p = 0
  rw [map_smul, smul_eq_mul, hdz1, hdz2, mul_zero, zero_smul, neg_zero, smul_zero, add_zero,
    zero_smul]

/-- Lie bracket `[e₂, e₃] = e₂`. -/
@[simp]
theorem mlieBracket_e2_e3 (p : KenmotsuExampleManifold) :
    mlieBracket I3 e2 e3 p = e2 p := by
  have he2 : e2 = zCoord • constantField b2 := e2_def
  have he3 : e3 = (-zCoord) • constantField b3 := e3_def
  rw [he2, he3]
  have hz : MDifferentiableAt I3 𝓘(ℝ) zCoord p := contMDiff_zCoord.mdifferentiableAt (by simp)
  have hnz : MDifferentiableAt I3 𝓘(ℝ) (-zCoord) p :=
    contMDiff_zCoord.neg.mdifferentiableAt (by simp)
  have h2 := (contMDiff_constantField b2 p).mdifferentiableAt (by simp)
  have h3 := (contMDiff_constantField b3 p).mdifferentiableAt (by simp)
  rw [mlieBracket_smul_left hz h2, mlieBracket_smul_right hnz h3, mlieBracket_constantField,
    smul_zero, add_zero]
  have hdz1 : mvfderiv I3 zCoord p (constantField b3 p) = 1 := by
    rw [mvfderiv_zCoord, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [b3]
  have hdz2 : mvfderiv I3 (-zCoord) p (constantField b2 p) = 0 := by
    rw [mvfderiv_neg_zCoord, neg_apply, mvfderiv_zCoord, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [b2]
  change -(mvfderiv I3 zCoord p ((-zCoord p) • constantField b3 p)) • constantField b2 p +
      zCoord p • (mvfderiv I3 (-zCoord) p (constantField b2 p)) • constantField b3 p =
    zCoord p • constantField b2 p
  rw [map_smul, smul_eq_mul, hdz1, hdz2, mul_one, zero_smul, smul_zero, add_zero]
  module

/-! ### 5. All nine Levi-Civita covariant derivatives via Koszul's formula (Erratum 2) -/

private theorem covDeriv_const_on_const (p : KenmotsuExampleManifold) (u v : R3) :
    ∇ (constantField v) p (constantField u p) =
      (zCoord p)⁻¹ • constantField (inner ℝ u v • ez - u 2 • v - v 2 • u) p := by
  apply (tangentSpaceCastModel I3 p).injective
  simp only [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact leviCivitaConnection_const_apply p u v

private theorem covDeriv_e1_apply (p : KenmotsuExampleManifold) (u : R3) :
    ∇ e1 p (constantField u p) =
      constantField (inner ℝ u b1 • ez - b1 2 • u) p := by
  have he1 : e1 = zCoord • constantField b1 := e1_def
  rw [he1, ∇.covariantDerivative_smul_section_apply
    (contMDiff_zCoord.mdifferentiableAt (by simp))
    ((contMDiff_constantField b1 p).mdifferentiableAt (by simp)) (constantField u p),
    mvfderiv_zCoord, covDeriv_const_on_const]
  apply (tangentSpaceCastModel I3 p).injective
  simp only [map_add, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    smul_smul, mul_inv_cancel₀ (zCoord_ne_zero p), one_smul]
  module

private theorem covDeriv_e2_apply (p : KenmotsuExampleManifold) (u : R3) :
    ∇ e2 p (constantField u p) =
      constantField (inner ℝ u b2 • ez - b2 2 • u) p := by
  have he2 : e2 = zCoord • constantField b2 := e2_def
  rw [he2, ∇.covariantDerivative_smul_section_apply
    (contMDiff_zCoord.mdifferentiableAt (by simp))
    ((contMDiff_constantField b2 p).mdifferentiableAt (by simp)) (constantField u p),
    mvfderiv_zCoord, covDeriv_const_on_const]
  apply (tangentSpaceCastModel I3 p).injective
  simp only [map_add, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    smul_smul, mul_inv_cancel₀ (zCoord_ne_zero p), one_smul]
  module

private theorem covDeriv_e3_apply (p : KenmotsuExampleManifold) (u : R3) :
    ∇ e3 p (constantField u p) =
      constantField (-inner ℝ u b3 • ez + b3 2 • u) p := by
  have he3 : e3 = (-zCoord) • constantField b3 := e3_def
  have hnz : MDifferentiableAt I3 𝓘(ℝ) (-zCoord) p :=
    contMDiff_zCoord.neg.mdifferentiableAt (by simp)
  rw [he3, ∇.covariantDerivative_smul_section_apply hnz
    ((contMDiff_constantField b3 p).mdifferentiableAt (by simp)) (constantField u p)]
  have hneg : mvfderiv I3 (-zCoord) p (constantField u p) = -(u 2) := by
    rw [mvfderiv_neg_zCoord, neg_apply, mvfderiv_zCoord, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hneg, covDeriv_const_on_const]
  apply (tangentSpaceCastModel I3 p).injective
  simp only [Pi.neg_apply, map_add, map_neg, map_smul, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, smul_smul, neg_mul,
    mul_inv_cancel₀ (zCoord_ne_zero p), neg_smul, one_smul]
  module

/-- `∇_{e₁} e₃ = e₁`. -/
@[simp] theorem covDeriv_e1_e3 (p : KenmotsuExampleManifold) :
    ∇ e3 p (e1 p) = e1 p := by
  rw [e1_apply, map_smul, covDeriv_e3_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb3 : b3 2 = 1 := by simp [b3]
  simp only [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  change zCoord p • (-inner ℝ b1 b3 • ez + b3 2 • b1) = zCoord p • b1
  rw [b1_inner_b3, hb3, neg_zero, zero_smul, zero_add, one_smul]

/-- `∇_{e₁} e₂ = 0`. -/
@[simp] theorem covDeriv_e1_e2 (p : KenmotsuExampleManifold) :
    ∇ e2 p (e1 p) = 0 := by
  rw [e1_apply, map_smul, covDeriv_e2_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb2 : b2 2 = 0 := by simp [b2]
  rw [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  change zCoord p • (inner ℝ b1 b2 • ez - b2 2 • b1) = 0
  rw [b1_inner_b2, hb2, zero_smul, zero_smul, sub_zero, smul_zero]

/-- `∇_{e₁} e₁ = -e₃`. -/
@[simp] theorem covDeriv_e1_e1 (p : KenmotsuExampleManifold) :
    ∇ e1 p (e1 p) = -e3 p := by
  rw [e1_apply, map_smul, covDeriv_e1_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb1 : b1 2 = 0 := by simp [b1]
  rw [map_smul, map_neg, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, e3_apply,
    map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  change zCoord p • (inner ℝ b1 b1 • ez - b1 2 • b1) = -((-zCoord p) • b3)
  rw [b1_inner_b1, hb1, one_smul, zero_smul, sub_zero]
  simp only [ez, b3]
  module

/-- `∇_{e₂} e₃ = e₂`. -/
@[simp] theorem covDeriv_e2_e3 (p : KenmotsuExampleManifold) :
    ∇ e3 p (e2 p) = e2 p := by
  rw [e2_apply, map_smul, covDeriv_e3_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb3 : b3 2 = 1 := by simp [b3]
  simp only [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  change zCoord p • (-inner ℝ b2 b3 • ez + b3 2 • b2) = zCoord p • b2
  rw [b2_inner_b3, hb3, neg_zero, zero_smul, zero_add, one_smul]

/-- `∇_{e₂} e₂ = -e₃` (with the negative sign required by Koszul's formula). -/
@[simp] theorem covDeriv_e2_e2 (p : KenmotsuExampleManifold) :
    ∇ e2 p (e2 p) = -e3 p := by
  rw [e2_apply, map_smul, covDeriv_e2_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb2 : b2 2 = 0 := by simp [b2]
  rw [map_smul, map_neg, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, e3_apply,
    map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  change zCoord p • (inner ℝ b2 b2 • ez - b2 2 • b2) = -((-zCoord p) • b3)
  rw [b2_inner_b2, hb2, one_smul, zero_smul, sub_zero]
  simp only [ez, b3]
  module

/-- At every point `p : KenmotsuExampleManifold`, `∇_{e₂} e₂ ≠ e₃`. -/
theorem covDeriv_e2_e2_ne_e3 (p : KenmotsuExampleManifold) :
    ∇ e2 p (e2 p) ≠ e3 p := by
  rw [covDeriv_e2_e2]
  intro h
  have hinner := congrArg (fun v ↦ inner ℝ v (e3 p)) h
  simp only [inner_neg_left, inner_e3_e3] at hinner
  norm_num at hinner

/-- `∇_{e₂} e₁ = 0`. -/
@[simp] theorem covDeriv_e2_e1 (p : KenmotsuExampleManifold) :
    ∇ e1 p (e2 p) = 0 := by
  rw [e2_apply, map_smul, covDeriv_e1_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb1 : b1 2 = 0 := by simp [b1]
  rw [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  change zCoord p • (inner ℝ b2 b1 • ez - b1 2 • b2) = 0
  rw [b2_inner_b1, hb1, zero_smul, zero_smul, sub_zero, smul_zero]

/-- `∇_{e₃} e₃ = 0`. -/
@[simp] theorem covDeriv_e3_e3 (p : KenmotsuExampleManifold) :
    ∇ e3 p (e3 p) = 0 := by
  rw [e3_apply, map_smul, covDeriv_e3_apply]
  apply (tangentSpaceCastModel I3 p).injective
  simp only [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  change (-zCoord p) • (-inner ℝ b3 b3 • ez + b3 2 • b3) = 0
  simp [ez, b3]

/-- `∇_{e₃} e₂ = 0`. -/
@[simp] theorem covDeriv_e3_e2 (p : KenmotsuExampleManifold) :
    ∇ e2 p (e3 p) = 0 := by
  rw [e3_apply, map_smul, covDeriv_e2_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb2 : b2 2 = 0 := by simp [b2]
  rw [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  change (-zCoord p) • (inner ℝ b3 b2 • ez - b2 2 • b3) = 0
  rw [b3_inner_b2, hb2, zero_smul, zero_smul, sub_zero, smul_zero]

/-- `∇_{e₃} e₁ = 0`. -/
@[simp] theorem covDeriv_e3_e1 (p : KenmotsuExampleManifold) :
    ∇ e1 p (e3 p) = 0 := by
  rw [e3_apply, map_smul, covDeriv_e1_apply]
  apply (tangentSpaceCastModel I3 p).injective
  have hb1 : b1 2 = 0 := by simp [b1]
  rw [map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  change (-zCoord p) • (inner ℝ b3 b1 • ez - b1 2 • b3) = 0
  rw [b3_inner_b1, hb1, zero_smul, zero_smul, sub_zero, smul_zero]

/-! ### 6. Verification that `exampleStructure` is a Kenmotsu structure -/

private theorem covDerivPhi_e_pairs (p : KenmotsuExampleManifold) :
    exampleStructure.covDerivPhi e1 e1 p = 0 ∧
    exampleStructure.covDerivPhi e1 e2 p = -e3 p ∧
    exampleStructure.covDerivPhi e1 e3 p = e2 p ∧
    exampleStructure.covDerivPhi e2 e1 p = e3 p ∧
    exampleStructure.covDerivPhi e2 e2 p = 0 ∧
    exampleStructure.covDerivPhi e2 e3 p = -e1 p ∧
    exampleStructure.covDerivPhi e3 e1 p = 0 ∧
    exampleStructure.covDerivPhi e3 e2 p = 0 ∧
    exampleStructure.covDerivPhi e3 e3 p = 0 := by
  have hφ1 : (fun q ↦ exampleStructure.φ q (e1 q)) = -e2 :=
    funext fun q ↦ exampleStructure_φ_e1 q
  have hφ2 : (fun q ↦ exampleStructure.φ q (e2 q)) = e1 :=
    funext fun q ↦ exampleStructure_φ_e2 q
  have hφ3 : (fun q ↦ exampleStructure.φ q (e3 q)) = 0 :=
    funext fun q ↦ exampleStructure_φ_e3 q
  have hneg2 : ∇ (-e2) p = -∇ e2 p :=
    ∇.isCovariantDerivativeOnUniv.neg (contMDiff_e2.mdifferentiableAt (by simp))
  have hzero : ∇ (0 : Π q, TangentSpace I3 q) p = 0 :=
    ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ1, hneg2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ3, hzero]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ1, hneg2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ3, hzero]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ1, hneg2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ2]; simp
  · rw [AlmostContactMetricStructure.covDerivPhi_def, hφ3, hzero]; simp

/-- The almost contact metric structure `exampleStructure` on `KenmotsuExampleManifold` is a
genuine Kenmotsu structure: `(∇_X φ)(Y) = ⟪φ X, Y⟫ ξ - η(Y) φ X`. -/
theorem isKenmotsuStructure_exampleStructure : IsKenmotsuStructure exampleStructure := by
  rw [isKenmotsuStructure_iff]
  intro X Y _ hY p
  let f1 : KenmotsuExampleManifold → ℝ := fun q ↦ inner ℝ (Y q) (e1 q)
  let f2 : KenmotsuExampleManifold → ℝ := fun q ↦ inner ℝ (Y q) (e2 q)
  let f3 : KenmotsuExampleManifold → ℝ := fun q ↦ inner ℝ (Y q) (e3 q)
  have hf1 : ContMDiff I3 𝓘(ℝ) ∞ f1 :=
    ContMDiff.inner_bundle (IB := I3) (F := R3)
      (E := fun q : KenmotsuExampleManifold ↦ TangentSpace I3 q) hY contMDiff_e1
  have hf2 : ContMDiff I3 𝓘(ℝ) ∞ f2 :=
    ContMDiff.inner_bundle (IB := I3) (F := R3)
      (E := fun q : KenmotsuExampleManifold ↦ TangentSpace I3 q) hY contMDiff_e2
  have hf3 : ContMDiff I3 𝓘(ℝ) ∞ f3 :=
    ContMDiff.inner_bundle (IB := I3) (F := R3)
      (E := fun q : KenmotsuExampleManifold ↦ TangentSpace I3 q) hY contMDiff_e3
  have hY_eq : Y = f1 • e1 + f2 • e2 + f3 • e3 :=
    funext fun q ↦ tangent_decomp q (Y q)
  have hX_eq : X p = inner ℝ (X p) (e1 p) • e1 p + inner ℝ (X p) (e2 p) • e2 p +
      inner ℝ (X p) (e3 p) • e3 p :=
    tangent_decomp p (X p)
  have hYp_eq : Y p = f1 p • e1 p + f2 p • e2 p + f3 p • e3 p :=
    congrFun hY_eq p
  have hlin_left : ∀ (U V W : Π q, TangentSpace I3 q) (c1 c2 c3 : ℝ),
      X p = c1 • U p + c2 • V p + c3 • W p → ∀ Z : Π q, TangentSpace I3 q,
        exampleStructure.covDerivPhi X Z p =
          c1 • exampleStructure.covDerivPhi U Z p +
            c2 • exampleStructure.covDerivPhi V Z p +
            c3 • exampleStructure.covDerivPhi W Z p := by
    intro U V W c1 c2 c3 hU Z
    simp only [AlmostContactMetricStructure.covDerivPhi_def, hU, map_add, map_smul]
    module
  have hright (U : Π q, TangentSpace I3 q) :
      exampleStructure.covDerivPhi U Y p =
        f1 p • exampleStructure.covDerivPhi U e1 p +
          f2 p • exampleStructure.covDerivPhi U e2 p +
          f3 p • exampleStructure.covDerivPhi U e3 p := by
    rw [hY_eq,
      exampleStructure.covDerivPhi_add_right U ((hf1.smul_section contMDiff_e1).add_section
        (hf2.smul_section contMDiff_e2)) (hf3.smul_section contMDiff_e3) p,
      exampleStructure.covDerivPhi_add_right U (hf1.smul_section contMDiff_e1)
        (hf2.smul_section contMDiff_e2) p,
      exampleStructure.covDerivPhi_smul_right U hf1 contMDiff_e1 p,
      exampleStructure.covDerivPhi_smul_right U hf2 contMDiff_e2 p,
      exampleStructure.covDerivPhi_smul_right U hf3 contMDiff_e3 p]
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := covDerivPhi_e_pairs p
  rw [hlin_left e1 e2 e3 _ _ _ hX_eq Y, hright e1, hright e2, hright e3,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  conv_rhs =>
    rw [hX_eq, hYp_eq]
  simp only [map_add, map_smul, exampleStructure_φ_e1, exampleStructure_φ_e2,
    exampleStructure_φ_e3, exampleStructure_ξ, exampleStructure_η_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_neg_left, inner_zero_left, inner_e1_e1, inner_e1_e2,
    inner_e1_e3, inner_e2_e1, inner_e2_e2, inner_e2_e3, inner_e3_e3]
  module

/-! ### 7. Curvature tensor values (lines 360–365) and constant sectional curvature `-1` -/

/-- `R(e₁, e₂) e₃ = 0`. -/
@[simp] theorem curvature_e1_e2_e3 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e2 p) (e3 p) = 0 := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e2 contMDiff_e3,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e3 q (e2 q)) = e2 := funext covDeriv_e2_e3
  have hb : (fun q ↦ ∇ e3 q (e1 q)) = e1 := funext covDeriv_e1_e3
  rw [ha, hb, mlieBracket_e1_e2, map_zero, covDeriv_e2_e1, covDeriv_e1_e2, sub_self, sub_zero]

/-- `R(e₂, e₃) e₃ = -e₂`. -/
@[simp] theorem curvature_e2_e3_e3 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e2 p) (e3 p) (e3 p) = -e2 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e2 contMDiff_e3 contMDiff_e3,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e3 q (e3 q)) = 0 := funext covDeriv_e3_e3
  have hb : (fun q ↦ ∇ e3 q (e2 q)) = e2 := funext covDeriv_e2_e3
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p), zero_apply,
    mlieBracket_e2_e3, covDeriv_e3_e2, covDeriv_e2_e3]
  module

/-- `R(e₁, e₃) e₃ = -e₁`. -/
@[simp] theorem curvature_e1_e3_e3 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e3 p) (e3 p) = -e1 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e3 contMDiff_e3,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e3 q (e3 q)) = 0 := funext covDeriv_e3_e3
  have hb : (fun q ↦ ∇ e3 q (e1 q)) = e1 := funext covDeriv_e1_e3
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p), zero_apply,
    mlieBracket_e1_e3, covDeriv_e3_e1, covDeriv_e1_e3]
  module

/-- `R(e₁, e₂) e₂ = -e₁`. -/
@[simp] theorem curvature_e1_e2_e2 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e2 p) (e2 p) = -e1 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e2 contMDiff_e2,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e2 q (e2 q)) = -e3 := funext covDeriv_e2_e2
  have hb : (fun q ↦ ∇ e2 q (e1 q)) = 0 := funext covDeriv_e1_e2
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.neg (contMDiff_e3.mdifferentiableAt (by simp)),
    ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p), neg_apply, zero_apply,
    mlieBracket_e1_e2, map_zero, covDeriv_e1_e3]
  module

/-- `R(e₂, e₃) e₂ = e₃`. -/
@[simp] theorem curvature_e2_e3_e2 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e2 p) (e3 p) (e2 p) = e3 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e2 contMDiff_e3 contMDiff_e2,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e2 q (e3 q)) = 0 := funext covDeriv_e3_e2
  have hb : (fun q ↦ ∇ e2 q (e2 q)) = -e3 := funext covDeriv_e2_e2
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p),
    ∇.isCovariantDerivativeOnUniv.neg (contMDiff_e3.mdifferentiableAt (by simp)),
    zero_apply, neg_apply, mlieBracket_e2_e3, covDeriv_e3_e3, covDeriv_e2_e2]
  module

/-- `R(e₁, e₃) e₂ = 0`. -/
@[simp] theorem curvature_e1_e3_e2 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e3 p) (e2 p) = 0 := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e3 contMDiff_e2,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e2 q (e3 q)) = 0 := funext covDeriv_e3_e2
  have hb : (fun q ↦ ∇ e2 q (e1 q)) = 0 := funext covDeriv_e1_e2
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p)]
  simp only [zero_apply, mlieBracket_e1_e3, covDeriv_e1_e2, sub_self]

/-- `R(e₁, e₂) e₁ = e₂`. -/
@[simp] theorem curvature_e1_e2_e1 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e2 p) (e1 p) = e2 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e2 contMDiff_e1,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e1 q (e2 q)) = 0 := funext covDeriv_e2_e1
  have hb : (fun q ↦ ∇ e1 q (e1 q)) = -e3 := funext covDeriv_e1_e1
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p),
    ∇.isCovariantDerivativeOnUniv.neg (contMDiff_e3.mdifferentiableAt (by simp)),
    zero_apply, neg_apply, mlieBracket_e1_e2, map_zero, covDeriv_e2_e3]
  module

/-- `R(e₂, e₃) e₁ = 0`. -/
@[simp] theorem curvature_e2_e3_e1 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e2 p) (e3 p) (e1 p) = 0 := by
  rw [∇.curvatureTensor_apply p contMDiff_e2 contMDiff_e3 contMDiff_e1,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e1 q (e3 q)) = 0 := funext covDeriv_e3_e1
  have hb : (fun q ↦ ∇ e1 q (e2 q)) = 0 := funext covDeriv_e2_e1
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p)]
  simp only [zero_apply, mlieBracket_e2_e3, covDeriv_e2_e1, sub_self]

/-- `R(e₁, e₃) e₁ = e₃`. -/
@[simp] theorem curvature_e1_e3_e1 (p : KenmotsuExampleManifold) :
    ∇.curvatureTensor p (e1 p) (e3 p) (e1 p) = e3 p := by
  rw [∇.curvatureTensor_apply p contMDiff_e1 contMDiff_e3 contMDiff_e1,
    ∇.curvatureOperator_apply]
  have ha : (fun q ↦ ∇ e1 q (e3 q)) = 0 := funext covDeriv_e3_e1
  have hb : (fun q ↦ ∇ e1 q (e1 q)) = -e3 := funext covDeriv_e1_e1
  rw [ha, hb, ∇.isCovariantDerivativeOnUniv.zero (Set.mem_univ p),
    ∇.isCovariantDerivativeOnUniv.neg (contMDiff_e3.mdifferentiableAt (by simp)),
    zero_apply, neg_apply, mlieBracket_e1_e3, covDeriv_e3_e3, covDeriv_e1_e1]
  module

private theorem curvature_e2_e1 (p : KenmotsuExampleManifold) (w : TangentSpace I3 p) :
    ∇.curvatureTensor p (e2 p) (e1 p) w = -∇.curvatureTensor p (e1 p) (e2 p) w := by
  rw [∇.curvatureTensor_antisymm p (e2 p) (e1 p), LinearMap.neg_apply]

private theorem curvature_e3_e1 (p : KenmotsuExampleManifold) (w : TangentSpace I3 p) :
    ∇.curvatureTensor p (e3 p) (e1 p) w = -∇.curvatureTensor p (e1 p) (e3 p) w := by
  rw [∇.curvatureTensor_antisymm p (e3 p) (e1 p), LinearMap.neg_apply]

private theorem curvature_e3_e2 (p : KenmotsuExampleManifold) (w : TangentSpace I3 p) :
    ∇.curvatureTensor p (e3 p) (e2 p) w = -∇.curvatureTensor p (e2 p) (e3 p) w := by
  rw [∇.curvatureTensor_antisymm p (e3 p) (e2 p), LinearMap.neg_apply]

/-- General curvature formula on `KenmotsuExampleManifold`:
`R(u, v) w = -(⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
theorem example_curvatureTensor_eq (p : KenmotsuExampleManifold)
    (u v w : TangentSpace I3 p) :
    ∇.curvatureTensor p u v w = -(inner ℝ v w • u - inner ℝ u w • v) := by
  conv_lhs => rw [tangent_decomp p u, tangent_decomp p v, tangent_decomp p w]
  conv_rhs => rw [tangent_decomp p u, tangent_decomp p v, tangent_decomp p w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ∇.curvatureTensor_self, LinearMap.zero_apply,
    curvature_e2_e1, curvature_e3_e1, curvature_e3_e2,
    curvature_e1_e2_e3, curvature_e2_e3_e3, curvature_e1_e3_e3,
    curvature_e1_e2_e2, curvature_e2_e3_e2, curvature_e1_e3_e2,
    curvature_e1_e2_e1, curvature_e2_e3_e1, curvature_e1_e3_e1,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_e1_e1, inner_e1_e2, inner_e1_e3, inner_e2_e1, inner_e2_e2, inner_e2_e3,
    inner_e3_e1, inner_e3_e2, inner_e3_e3]
  module

/-! ### 8. Ricci tensor, Einstein condition, scalar curvature, and sectional curvature -/

/-- `Ric(e₁, e₁) = -2`. -/
theorem ricci_e1_e1 (p : KenmotsuExampleManifold) :
    ∇.ricciTensor p (e1 p) (e1 p) = -2 := by
  rw [∇.ricciTensor_eq_sum_inner p (exampleFrame p)]
  simp only [Fin.sum_univ_three, exampleFrame_zero, exampleFrame_one, exampleFrame_two,
    example_curvatureTensor_eq, inner_neg_right, inner_sub_right, real_inner_smul_right,
    inner_e1_e1, inner_e2_e1, inner_e2_e2, inner_e3_e1, inner_e3_e3]
  ring

/-- `Ric(e₂, e₂) = -2`. -/
theorem ricci_e2_e2 (p : KenmotsuExampleManifold) :
    ∇.ricciTensor p (e2 p) (e2 p) = -2 := by
  rw [∇.ricciTensor_eq_sum_inner p (exampleFrame p)]
  simp only [Fin.sum_univ_three, exampleFrame_zero, exampleFrame_one, exampleFrame_two,
    example_curvatureTensor_eq, inner_neg_right, inner_sub_right, real_inner_smul_right,
    inner_e1_e1, inner_e1_e2, inner_e2_e2, inner_e3_e2, inner_e3_e3]
  ring

/-- `Ric(e₃, e₃) = -2`. -/
theorem ricci_e3_e3 (p : KenmotsuExampleManifold) :
    ∇.ricciTensor p (e3 p) (e3 p) = -2 := by
  rw [∇.ricciTensor_eq_sum_inner p (exampleFrame p)]
  simp only [Fin.sum_univ_three, exampleFrame_zero, exampleFrame_one, exampleFrame_two,
    example_curvatureTensor_eq, inner_neg_right, inner_sub_right, real_inner_smul_right,
    inner_e1_e1, inner_e1_e3, inner_e2_e2, inner_e2_e3, inner_e3_e3]
  ring

/-- `KenmotsuExampleManifold` is Einstein with constant `-2` (`Ric = -2 g`). -/
theorem example_isEinsteinWith : ∇.IsEinsteinWith (-2) := by
  rw [CovariantDerivative.isEinsteinWith_iff]
  intro p u v
  rw [∇.ricciTensor_eq_sum_inner p (exampleFrame p)]
  simp only [Fin.sum_univ_three, exampleFrame_zero, exampleFrame_one, exampleFrame_two,
    example_curvatureTensor_eq, inner_neg_right, inner_sub_right, real_inner_smul_right,
    inner_e1_e1, inner_e2_e2, inner_e3_e3, mul_one]
  conv_lhs =>
    rw [tangent_decomp p u, tangent_decomp p v]
  conv_rhs =>
    rw [tangent_decomp p u, tangent_decomp p v]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_e1_e1, inner_e1_e2, inner_e1_e3, inner_e2_e1, inner_e2_e2,
    inner_e2_e3, inner_e3_e1, inner_e3_e2, inner_e3_e3]
  ring

/-- The scalar curvature of `KenmotsuExampleManifold` is `-6` everywhere. -/
theorem example_scalarCurvature (p : KenmotsuExampleManifold) :
    ∇.scalarCurvature p = -6 := by
  rw [∇.scalarCurvature_eq_sum p (exampleFrame p), Fin.sum_univ_three,
    exampleFrame_zero, exampleFrame_one, exampleFrame_two,
    ricci_e1_e1, ricci_e2_e2, ricci_e3_e3]
  norm_num

/-- `KenmotsuExampleManifold` has constant sectional curvature `-1`. -/
theorem example_hasConstantSectionalCurvature :
    ∇.HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I3) (-1) :=
  ∇.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
    (isMetricCompatible_leviCivitaConnection I3) (-1) fun p u v w ↦ by
      rw [example_curvatureTensor_eq]; module

/-! ### 9. Soliton characterization and Erratum 3 (`(λ, μ) = (1, 1)` vs. `(-1, 3)`) -/

/-- Exact characterization of all $\eta$-Ricci solitons `(g, ξ, λ, μ)` on `exampleStructure`:
`(g, ξ, λ, μ)` is an $\eta$-Ricci soliton if and only if `λ = 1` and `μ = 1`. -/
theorem example_isEtaRicciSoliton_iff (lam mu : ℝ) :
    IsEtaRicciSoliton I3 (fun x u ↦ exampleStructure.η x u) exampleStructure.ξ lam mu ↔
      lam = 1 ∧ mu = 1 := by
  constructor
  · intro hsol
    have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hsum := proposition_2_1_lam_add_mu isKenmotsuStructure_exampleStructure hdim hsol
    have p0 : KenmotsuExampleManifold := Classical.arbitrary KenmotsuExampleManifold
    have h1 := kenmotsu_etaRicciSoliton_ricciTensor isKenmotsuStructure_exampleStructure hsol
      p0 (e1 p0) (e1 p0)
    rw [ricci_e1_e1, inner_e1_e1, exampleStructure_η_apply, inner_e1_e3] at h1
    have hlam : lam = 1 := by linarith
    have hmu : mu = 1 := by linarith
    exact ⟨hlam, hmu⟩
  · rintro ⟨rfl, rfl⟩
    rw [isEtaRicciSoliton_iff]
    refine ⟨exampleStructure.contMDiff_ξ, fun p u v ↦ ?_⟩
    have hric := (CovariantDerivative.isEinsteinWith_iff ∇ (-2)).mp example_isEinsteinWith p u v
    rw [kenmotsu_lieDerivMetric_ξ isKenmotsuStructure_exampleStructure p u v, hric]
    ring

/-- `(λ, μ) = (-1, 3)` is **not** an $\eta$-Ricci soliton `(g, ξ, λ, μ)` on
`(KenmotsuExampleManifold, exampleStructure)`. -/
theorem example_not_isEtaRicciSoliton_neg_one_three :
    ¬ IsEtaRicciSoliton I3 (fun x u ↦ exampleStructure.η x u) exampleStructure.ξ (-1) 3 := by
  rw [example_isEtaRicciSoliton_iff]
  norm_num

/-- `(g, ξ, 1, 1)` is a proper $\eta$-Ricci soliton on the Kenmotsu 3-manifold
`(KenmotsuExampleManifold, exampleStructure)`. -/
theorem example_isProperEtaRicciSoliton_one_one :
    IsProperEtaRicciSoliton exampleStructure exampleStructure.ξ 1 1 := by
  rw [isProperEtaRicciSoliton_iff]
  exact ⟨(example_isEtaRicciSoliton_iff 1 1).2 ⟨rfl, rfl⟩, one_ne_zero⟩

end Papers.arxiv_2411_14988
