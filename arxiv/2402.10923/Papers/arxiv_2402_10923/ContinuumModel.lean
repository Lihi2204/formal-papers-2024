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

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Order.Hom.Basic
public import TauCeti.Analysis.Matrix.Polar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Continuum Morphoelasticity, Euler–Lagrange Equilibrium, and Bilayer Neo-Hookean Growth

This module formalizes the continuum growth-elasticity theory and the planar bilayer compressible
neo-Hookean growth model in Lean with standard Lean axioms. In Lagrangian coordinates on
`EuclideanSpace ℝ (Fin d)`, a motion $\varphi$ has deformation gradient
$F = \nabla_0 \varphi = \mathrm{Matrix.deformationMatrix}\,\varphi$ decomposed multiplicatively as
$F = F_e G$ into an elastic deformation tensor $F_e = F G^{-1}$ and a growth stretch tensor $G$
with positive volumetric growth Jacobian $J_g = \det G > 0$.

## Main declarations

- `Papers.arxiv_2402_10923.growthJacobian`, `Papers.arxiv_2402_10923.IsNetGrowth`,
  `Papers.arxiv_2402_10923.IsNetAtrophy`, `Papers.arxiv_2402_10923.elasticDeformation`:
  growth Jacobian, net growth/atrophy predicates, and $F = F_e G$ via `Matrix.deformationMatrix`.
- `Papers.arxiv_2402_10923.leftGrowthStretch`, `Papers.arxiv_2402_10923.rightGrowthStretch`,
  `Papers.arxiv_2402_10923.growthPolarRotation`,
  `Papers.arxiv_2402_10923.existsUnique_leftPolarDecomposition_growth`,
  `Papers.arxiv_2402_10923.existsUnique_rightPolarDecomposition_growth`:
  stretch factors $U, V$, rotation $Q \in \mathrm{SO}(d)$, and unique polar decompositions.
- `Papers.arxiv_2402_10923.matrixGrad`, `Papers.arxiv_2402_10923.firstPiolaKirchhoff`,
  `Papers.arxiv_2402_10923.cauchyStress`, `Papers.arxiv_2402_10923.piolaTransform`,
  `Papers.arxiv_2402_10923.piolaTransform_firstPiolaKirchhoff`:
  matrix gradient, first Piola–Kirchhoff stress, Cauchy stress, and Piola transform.
- `Papers.arxiv_2402_10923.morphoelasticEnergy`, `Papers.arxiv_2402_10923.freeTractionEnergy`,
  `Papers.arxiv_2402_10923.isOpen_det_ne_zero`,
  `Papers.arxiv_2402_10923.hasFDerivAt_lagrangianDensity`,
  `Papers.arxiv_2402_10923.hasDerivAt_lagrangianDensity_along`,
  `Papers.arxiv_2402_10923.hasDerivAt_freeTractionEnergy_of_isBounded`,
  `Papers.arxiv_2402_10923.hasDerivAt_morphoelasticEnergy_of_isBounded`,
  `Papers.arxiv_2402_10923.tensorDivergence`,
  `Papers.arxiv_2402_10923.eulerLagrange_integration_by_parts`,
  `Papers.arxiv_2402_10923.tensorDivergence_eq_zero_of_forall_test_variation`:
  energies, Fréchet/Gateaux variations, integral differentiation, Gauss–Green IBP, bulk PDE.
- `Papers.arxiv_2402_10923.bilayerGrowthTensor`,
  `Papers.arxiv_2402_10923.growthStretchOrderIso`, `Papers.arxiv_2402_10923.neoHookeanEnergy`,
  `Papers.arxiv_2402_10923.contDiffOn_neoHookeanEnergy`,
  `Papers.arxiv_2402_10923.neoHookeanEnergy_eq_zero_iff`,
  `Papers.arxiv_2402_10923.neoHookeanEnergy_mul_isSO2`,
  `Papers.arxiv_2402_10923.matrixGrad_neoHookeanEnergy`,
  `Papers.arxiv_2402_10923.cauchyStress_neoHookeanEnergy`,
  `Papers.arxiv_2402_10923.cauchyStress_neoHookeanEnergy_eq_zero_iff`:
  bilayer growth tensor, stretch order iso, 2D neo-Hookean energy, $C^1$ regularity, stresses.

## Source correspondence

Section 2 (`\label{sec:computation}`, lines 243–311) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`):
Section 2.1, Section 2.2, and
Section 2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10923

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder Topology

/-! ### Multiplicative decomposition of the deformation gradient and polar decompositions -/

section Decomposition

variable {d : ℕ}

private lemma deformationMatrix_apply (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Matrix.deformationMatrix φ X i j = (fderiv ℝ φ X (EuclideanSpace.single j 1)) i := by
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (Matrix.deformationMatrix_mulVec φ X (EuclideanSpace.single j 1))

private lemma deformationMatrix_smul (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    Matrix.deformationMatrix (fun Y ↦ c • φ Y) X = c • Matrix.deformationMatrix φ X := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, deformationMatrix_apply, deformationMatrix_apply]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let _ : Invertible c := invertibleOfNonzero hc
    rw [show (fun Y ↦ c • φ Y) = c • φ from rfl, fderiv_const_smul_of_invertible c]; simp

private lemma deformationMatrix_add {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ X) (hψ : DifferentiableAt ℝ ψ X) :
    Matrix.deformationMatrix (fun Y ↦ φ Y + ψ Y) X =
      Matrix.deformationMatrix φ X + Matrix.deformationMatrix ψ X := by
  ext i j; rw [Matrix.add_apply, deformationMatrix_apply, deformationMatrix_apply,
    deformationMatrix_apply, show (fun Y ↦ φ Y + ψ Y) = φ + ψ from rfl,
    (hφ.hasFDerivAt.add hψ.hasFDerivAt).fderiv]; simp

/-- The volumetric growth Jacobian $J_g = \det G$ of $G \in \mathbb{R}^{d \times d}$. -/
def growthJacobian (G : Matrix (Fin d) (Fin d) ℝ) : ℝ := G.det

/-- Definitional determinant formula for `growthJacobian`. -/
lemma growthJacobian_def (G : Matrix (Fin d) (Fin d) ℝ) : growthJacobian G = G.det := by rfl

/-- The identity growth tensor has unit growth Jacobian $J_g = 1$. -/
@[simp, grind =] lemma growthJacobian_one :
    growthJacobian (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp [growthJacobian]

/-- Multiplicativity of the growth Jacobian under composition of growth tensors. -/
@[simp, grind =] lemma growthJacobian_mul (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ) :
    growthJacobian (G₁ * G₂) = growthJacobian G₁ * growthJacobian G₂ := Matrix.det_mul G₁ G₂

/-- Predicate asserting net local volumetric growth ($J_g > 1$). -/
def IsNetGrowth (G : Matrix (Fin d) (Fin d) ℝ) : Prop := 1 < growthJacobian G

/-- Definitional formula for `IsNetGrowth`. -/
lemma isNetGrowth_def (G : Matrix (Fin d) (Fin d) ℝ) :
    IsNetGrowth G = (1 < growthJacobian G) := by rfl

/-- Characterization of `IsNetGrowth`. -/
@[simp, grind =] lemma isNetGrowth_iff {G : Matrix (Fin d) (Fin d) ℝ} :
    IsNetGrowth G ↔ 1 < growthJacobian G := by rfl

/-- Predicate asserting net local volumetric atrophy ($0 < J_g < 1$). -/
def IsNetAtrophy (G : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < growthJacobian G ∧ growthJacobian G < 1

/-- Definitional formula for `IsNetAtrophy`. -/
lemma isNetAtrophy_def (G : Matrix (Fin d) (Fin d) ℝ) :
    IsNetAtrophy G = (0 < growthJacobian G ∧ growthJacobian G < 1) := by rfl

/-- Characterization of `IsNetAtrophy`. -/
@[simp, grind =] lemma isNetAtrophy_iff {G : Matrix (Fin d) (Fin d) ℝ} :
    IsNetAtrophy G ↔ 0 < growthJacobian G ∧ growthJacobian G < 1 := by rfl

/-- Net growth and net atrophy are mutually exclusive regimes. -/
lemma not_isNetGrowth_of_isNetAtrophy {G : Matrix (Fin d) (Fin d) ℝ} (h : IsNetAtrophy G) :
    ¬ IsNetGrowth G := by rw [isNetGrowth_iff]; exact not_lt_of_gt (isNetAtrophy_iff.mp h).2

/-- The elastic deformation tensor $F_e = F G^{-1}$ extracted from the total deformation gradient
$F$ and growth tensor $G$ via the multiplicative Kröner–Lee decomposition $F = F_e G$. -/
def elasticDeformation (F G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := F * G⁻¹

/-- Definitional formula for `elasticDeformation`. -/
lemma elasticDeformation_def (F G : Matrix (Fin d) (Fin d) ℝ) :
    elasticDeformation F G = F * G⁻¹ := by rfl

/-- Purely hyperelastic recovery: when $G = I$, the elastic deformation tensor equals $F$. -/
@[simp, grind =] lemma elasticDeformation_one (F : Matrix (Fin d) (Fin d) ℝ) :
    elasticDeformation F 1 = F := by simp [elasticDeformation]

/-- Multiplicative Kröner–Lee decomposition $F_e G = F$ for nonsingular growth tensor $G$. -/
theorem elasticDeformation_mul_growth (F : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) : elasticDeformation F G * G = F := by
  rw [elasticDeformation, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG), Matrix.mul_one]

/-- Canceling right multiplication by a nonsingular growth tensor $G$ in `elasticDeformation`. -/
@[simp] lemma elasticDeformation_mul_right (Fe : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) : elasticDeformation (Fe * G) G = Fe := by
  rw [elasticDeformation, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG), Matrix.mul_one]

/-- Equivalence between $F_e = F G^{-1}$ and the multiplicative decomposition $F = F_e G$ when
$\det G \neq 0$. -/
theorem elasticDeformation_eq_iff {Fe F G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) :
    Fe = elasticDeformation F G ↔ F = Fe * G :=
  ⟨fun h ↦ h ▸ (elasticDeformation_mul_growth F hG).symm,
   fun h ↦ h ▸ (elasticDeformation_mul_right Fe hG).symm⟩

/-- Volumetric Jacobian factorization $\det F = (\det F_e) J_g$ when $\det G \neq 0$. -/
theorem det_eq_det_elasticDeformation_mul_growthJacobian (F : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) :
    F.det = (elasticDeformation F G).det * growthJacobian G := by
  rw [growthJacobian_def, ← Matrix.det_mul, elasticDeformation_mul_growth F hG]

/-- Left growth stretch tensor $U = \sqrt{G G^{\mathsf{T}}}$ in $G = U Q$. -/
def leftGrowthStretch (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (G * Gᵀ)

/-- Definitional formula for `leftGrowthStretch`. -/
lemma leftGrowthStretch_def (G : Matrix (Fin d) (Fin d) ℝ) :
    leftGrowthStretch G = CFC.sqrt (G * Gᵀ) := by rfl

/-- Right growth stretch tensor $V = \sqrt{G^{\mathsf{T}} G}$ in $G = Q V$. -/
def rightGrowthStretch (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (Gᵀ * G)

/-- Definitional formula for `rightGrowthStretch`. -/
lemma rightGrowthStretch_def (G : Matrix (Fin d) (Fin d) ℝ) :
    rightGrowthStretch G = CFC.sqrt (Gᵀ * G) := by rfl

/-- Proper orthogonal rotation factor $Q = U^{-1} G$ of a growth tensor $G$. -/
def growthPolarRotation (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (leftGrowthStretch G)⁻¹ * G

/-- Definitional formula for `growthPolarRotation`. -/
lemma growthPolarRotation_def (G : Matrix (Fin d) (Fin d) ℝ) :
    growthPolarRotation G = (leftGrowthStretch G)⁻¹ * G := by rfl

private def toGLOfPosGrowth {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    GL (Fin d) ℝ := Matrix.GeneralLinearGroup.mk'' G (isUnit_iff_ne_zero.mpr hG.ne')

private lemma coe_toGLOfPosGrowth {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    (toGLOfPosGrowth hG : Matrix (Fin d) (Fin d) ℝ) = G := by simp [toGLOfPosGrowth]

private lemma star_real_matrix_eq_transpose (M : Matrix (Fin d) (Fin d) ℝ) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For $J_g > 0$, the left growth stretch tensor $U = \sqrt{G G^{\mathsf{T}}}$ is symmetric
positive definite. -/
theorem posDef_leftGrowthStretch {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    (leftGrowthStretch G).PosDef := by
  have h := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star (toGLOfPosGrowth hG)
  rwa [coe_toGLOfPosGrowth, star_real_matrix_eq_transpose] at h

/-- For $J_g > 0$, the right growth stretch tensor $V = \sqrt{G^{\mathsf{T}} G}$ is symmetric
positive definite. -/
theorem posDef_rightGrowthStretch {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    (rightGrowthStretch G).PosDef := by
  have hGt : 0 < growthJacobian Gᵀ := by simpa [growthJacobian] using hG
  simpa [leftGrowthStretch, rightGrowthStretch] using posDef_leftGrowthStretch hGt

/-- For $J_g > 0$, the determinant of `leftGrowthStretch G` equals $J_g$. -/
theorem det_leftGrowthStretch {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    (leftGrowthStretch G).det = growthJacobian G := by
  have hG' : 0 < G.det := hG
  simp [leftGrowthStretch, ← star_real_matrix_eq_transpose, Matrix.det_sqrt_mul_star,
    growthJacobian, abs_of_pos hG']

/-- For $J_g > 0$, the determinant of `rightGrowthStretch G` equals $J_g$. -/
theorem det_rightGrowthStretch {G : Matrix (Fin d) (Fin d) ℝ} (hG : 0 < growthJacobian G) :
    (rightGrowthStretch G).det = growthJacobian G := by
  have hGt : 0 < growthJacobian Gᵀ := by simpa [growthJacobian] using hG
  simpa [leftGrowthStretch, rightGrowthStretch, growthJacobian] using det_leftGrowthStretch hGt

private lemma growthPolarRotation_eq_polarUnitary {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) : growthPolarRotation G = ((Units.polarUnitary
      (toGLOfPosGrowth hG) : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
  let A := toGLOfPosGrowth hG
  have hmul : leftGrowthStretch G * ((Units.polarUnitary A : Matrix.unitaryGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) = G := by
    simpa [leftGrowthStretch, A, coe_toGLOfPosGrowth, star_real_matrix_eq_transpose] using
      Units.sqrt_mul_star_mul_polarUnitary A
  have hUdet : IsUnit (leftGrowthStretch G).det :=
    isUnit_iff_ne_zero.mpr ((det_leftGrowthStretch hG).trans_ne hG.ne')
  rw [growthPolarRotation]; nth_rw 2 [← hmul]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUdet, Matrix.one_mul]

/-- Left polar factorization $U Q = G$ of a growth tensor $G$ with $J_g > 0$. -/
theorem leftGrowthStretch_mul_growthPolarRotation {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) : leftGrowthStretch G * growthPolarRotation G = G := by
  rw [growthPolarRotation, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr ((det_leftGrowthStretch hG).trans_ne hG.ne')), Matrix.one_mul]

/-- For $J_g > 0$, the polar factor `growthPolarRotation G` is a proper rotation in
$\mathrm{SO}(d)$. -/
theorem growthPolarRotation_mem_specialOrthogonalGroup {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) :
    growthPolarRotation G ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  have hG' : 0 < G.det := hG
  rw [growthPolarRotation_eq_polarUnitary hG, Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Units.polarUnitary (toGLOfPosGrowth hG)).2, ?_⟩
  simp [Matrix.GeneralLinearGroup.det_polarUnitary, coe_toGLOfPosGrowth, abs_of_pos hG', hG'.ne']

/-- Right polar factorization $Q V = G$ of a growth tensor $G$ with $J_g > 0$, sharing the same
proper rotation $Q \in \mathrm{SO}(d)$ as the left polar factorization $U Q = G$. -/
theorem growthPolarRotation_mul_rightGrowthStretch {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) : growthPolarRotation G * rightGrowthStretch G = G := by
  have hGt : 0 < growthJacobian Gᵀ := by simpa [growthJacobian] using hG
  let A' := toGLOfPosGrowth hGt; let U := leftGrowthStretch G; let Q := growthPolarRotation G
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    (growthPolarRotation_mem_specialOrthogonalGroup hG).1
  have hQ_mul_tr : Q * Qᵀ = 1 := by simpa [star_real_matrix_eq_transpose] using hQ_mem.2
  have hU_symm : Uᵀ = U := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_leftGrowthStretch hG).isHermitian.eq
  let P' : Matrix (Fin d) (Fin d) ℝ := Qᵀ * U * Q
  have hP'_posDef : P'.PosDef := by
    rw [← show star Q * U * Q = P' from by rw [star_real_matrix_eq_transpose]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (Unitary.toUnits ⟨Q, hQ_mem⟩).isUnit).mpr (posDef_leftGrowthStretch hG)
  have hQt_mem : Qᵀ ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ_mem
  have hP'_mul : P' * (⟨Qᵀ, hQt_mem⟩ : Matrix.unitaryGroup (Fin d) ℝ).1 =
      (A' : Matrix (Fin d) (Fin d) ℝ) := by
    change Qᵀ * U * Q * Qᵀ = _; rw [coe_toGLOfPosGrowth, Matrix.mul_assoc (Qᵀ * U) Q Qᵀ,
      hQ_mul_tr, Matrix.mul_one, ← hU_symm, ← Matrix.transpose_mul,
      leftGrowthStretch_mul_growthPolarRotation hG]
  have huniq := (Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary A').unique
    (y₁ := (P', ⟨Qᵀ, hQt_mem⟩)) (y₂ := (CFC.sqrt ((A' : Matrix (Fin d) (Fin d) ℝ) *
      star (A' : Matrix (Fin d) (Fin d) ℝ)), Units.polarUnitary A')) ⟨hP'_posDef, hP'_mul⟩
    ⟨Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A', Units.sqrt_mul_star_mul_polarUnitary A'⟩
  have hP'_eq : rightGrowthStretch G = Qᵀ * U * Q := by
    simpa [A', coe_toGLOfPosGrowth, star_real_matrix_eq_transpose, rightGrowthStretch, P'] using
      (congrArg Prod.fst huniq).symm
  rw [hP'_eq]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Qᵀ, hQ_mul_tr, Matrix.one_mul,
    leftGrowthStretch_mul_growthPolarRotation hG]

/-- Existence and uniqueness of the left polar decomposition $G = U Q$ with $U$ symmetric positive
definite and $Q \in \mathrm{SO}(d)$ when $J_g = \det G > 0$. -/
theorem existsUnique_leftPolarDecomposition_growth {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) :
    ∃! UQ : Matrix (Fin d) (Fin d) ℝ × Matrix.specialOrthogonalGroup (Fin d) ℝ,
      UQ.1.PosDef ∧ UQ.1 * UQ.2.1 = G := by
  let A := toGLOfPosGrowth hG; refine ⟨(leftGrowthStretch G,
      ⟨growthPolarRotation G, growthPolarRotation_mem_specialOrthogonalGroup hG⟩),
    ⟨posDef_leftGrowthStretch hG, leftGrowthStretch_mul_growthPolarRotation hG⟩, ?_⟩
  rintro ⟨U', ⟨Q', hQ'⟩⟩ ⟨hU', hmul⟩
  have h1 := (Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary A).unique
    (y₁ := (U', ⟨Q', hQ'.1⟩)) (y₂ := (CFC.sqrt ((A : Matrix (Fin d) (Fin d) ℝ) *
      star (A : Matrix (Fin d) (Fin d) ℝ)), Units.polarUnitary A))
    ⟨hU', by simpa [A, coe_toGLOfPosGrowth] using hmul⟩
    ⟨Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A, Units.sqrt_mul_star_mul_polarUnitary A⟩
  exact Prod.ext (by simpa [A, coe_toGLOfPosGrowth, star_real_matrix_eq_transpose,
      leftGrowthStretch] using congrArg Prod.fst h1) (Subtype.ext ((congrArg (fun p ↦ p.2.1) h1
    ).trans (growthPolarRotation_eq_polarUnitary hG).symm))

/-- Existence and uniqueness of the right polar decomposition $G = Q V$ with
$Q \in \mathrm{SO}(d)$ and $V$ symmetric positive definite when $J_g = \det G > 0$. -/
theorem existsUnique_rightPolarDecomposition_growth {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : 0 < growthJacobian G) :
    ∃! QV : Matrix.specialOrthogonalGroup (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      QV.2.PosDef ∧ QV.1.1 * QV.2 = G := by
  have hGt : 0 < growthJacobian Gᵀ := by simpa [growthJacobian] using hG
  refine ⟨(⟨growthPolarRotation G, growthPolarRotation_mem_specialOrthogonalGroup hG⟩,
      rightGrowthStretch G),
    ⟨posDef_rightGrowthStretch hG, growthPolarRotation_mul_rightGrowthStretch hG⟩, ?_⟩
  rintro ⟨⟨Q₁, hQ₁⟩, V₁⟩ ⟨hV₁, hmul₁⟩
  have hV₁_symm : V₁ᵀ = V₁ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV₁.isHermitian.eq
  have hQ₀ := growthPolarRotation_mem_specialOrthogonalGroup hG
  have hV₀_symm : (rightGrowthStretch G)ᵀ = rightGrowthStretch G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_rightGrowthStretch hG).isHermitian.eq
  have huniq := (existsUnique_leftPolarDecomposition_growth hGt).unique
    (y₁ := (V₁, ⟨Q₁ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr hQ₁.1,
      (Matrix.det_transpose Q₁).trans hQ₁.2⟩))
    (y₂ := (rightGrowthStretch G, ⟨(growthPolarRotation G)ᵀ,
      Matrix.transpose_mem_unitaryGroup_iff.mpr hQ₀.1,
      (Matrix.det_transpose (growthPolarRotation G)).trans hQ₀.2⟩))
    ⟨hV₁, by rw [← hV₁_symm, ← Matrix.transpose_mul, hmul₁]⟩ ⟨posDef_rightGrowthStretch hG,
      by rw [← hV₀_symm, ← Matrix.transpose_mul, growthPolarRotation_mul_rightGrowthStretch hG]⟩
  exact Prod.ext (Subtype.ext (Matrix.transpose_inj.mp (congrArg (fun p ↦ p.2.1) huniq)))
    (congrArg Prod.fst huniq)

end Decomposition

/-! ### Variational formulation, stress tensors, Piola transform, and Euler–Lagrange PDE -/

section Variational

/-- Continuous linear functional $H \mapsto \langle A, H \rangle_{\mathrm{F}}$ induced by the
Frobenius inner product against $A \in \mathbb{R}^{m \times n}$. -/
@[expose] def frobInnerSL {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun H ↦ Matrix.frobInner A H, map_add' := Matrix.frobInner_add_right A,
    map_smul' := fun _ _ ↦ by simp }
  ‖A‖ fun H ↦ by simpa [Real.norm_eq_abs] using Matrix.abs_frobInner_le_norm_mul_norm A H

/-- Pointwise evaluation of `frobInnerSL`. -/
@[simp, grind =] lemma frobInnerSL_apply {m n : Type*} [Fintype m] [Fintype n]
    (A H : Matrix m n ℝ) : frobInnerSL A H = Matrix.frobInner A H := by rfl

private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  1 fun A ↦ by rw [one_mul]; exact A.norm_apply_le_frobenius_norm i j

@[simp] private lemma matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (A : Matrix m n ℝ) : matrixEntryCLM i j A = A i j := by rfl

private def matrixMulRightCLM {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ := LinearMap.mkContinuous
  { toFun := fun M ↦ M * B, map_add' := fun M₁ M₂ ↦ add_mul M₁ M₂ B,
    map_smul' := fun _ _ ↦ by simp } ‖B‖
  fun M ↦ by rw [mul_comm]; exact Matrix.frobenius_norm_mul M B

@[simp] private lemma matrixMulRightCLM_apply {d : ℕ} (B M : Matrix (Fin d) (Fin d) ℝ) :
    matrixMulRightCLM B M = M * B := by rfl

/-- Matrix Fréchet gradient $\partial W / \partial F \in \mathbb{R}^{m \times n}$ of $W$ at $F$. -/
def matrixGrad {m n : Type*} [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ → ℝ) (F : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1)

/-- Explicit matrix constructor formula for `matrixGrad`. -/
lemma matrixGrad_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ → ℝ) (F : Matrix m n ℝ) :
    matrixGrad W F = Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1) := by rfl

/-- Entrywise evaluation of `matrixGrad`. -/
@[simp, grind =] lemma matrixGrad_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ → ℝ) (F : Matrix m n ℝ) (i : m) (j : n) :
    matrixGrad W F i j = fderiv ℝ W F (Matrix.single i j 1) := by rfl

/-- Representation of `fderiv ℝ W F` as Frobenius inner product against `matrixGrad W F`. -/
theorem fderiv_eq_frobInner_matrixGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix m n ℝ → ℝ) (F H : Matrix m n ℝ) :
    fderiv ℝ W F H = Matrix.frobInner (matrixGrad W F) H := by
  have hH : H = ∑ i : m, ∑ j : n, H i j • Matrix.single i j (1 : ℝ) := by
    simpa [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single H
  conv_lhs => rw [hH]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.frobInner_eq_sum, matrixGrad_apply, mul_comm]

/-- When $W$ is differentiable at $F$, `frobInnerSL (matrixGrad W F)` is its Fréchet derivative. -/
theorem hasFDerivAt_matrixGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {W : Matrix m n ℝ → ℝ} {F : Matrix m n ℝ}
    (hW : DifferentiableAt ℝ W F) : HasFDerivAt W (frobInnerSL (matrixGrad W F)) F :=
  hW.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
    rw [frobInnerSL_apply, fderiv_eq_frobInner_matrixGrad])

/-- Uniqueness of the matrix gradient from `HasFDerivAt W (frobInnerSL A) F`. -/
lemma matrixGrad_eq_of_hasFDerivAt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {W : Matrix m n ℝ → ℝ} {F A : Matrix m n ℝ}
    (hW : HasFDerivAt W (frobInnerSL A) F) : matrixGrad W F = A := by
  ext i j; rw [matrixGrad_apply, hW.fderiv, frobInnerSL_apply, Matrix.frobInner_eq_sum]
  simp [Matrix.single_apply, ite_and]

variable {d : ℕ}

/-- First Piola–Kirchhoff stress $\Pi(F_e, G) = J_g (\partial W / \partial F_e) G^{-\mathsf{T}}$. -/
def firstPiolaKirchhoff (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Fe G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  growthJacobian G • (matrixGrad W Fe * G⁻¹ᵀ)

/-- Definitional formula for `firstPiolaKirchhoff`. -/
lemma firstPiolaKirchhoff_def (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (Fe G : Matrix (Fin d) (Fin d) ℝ) :
    firstPiolaKirchhoff W Fe G = growthJacobian G • (matrixGrad W Fe * G⁻¹ᵀ) := by rfl

/-- At unit growth $G = I$, `firstPiolaKirchhoff` reduces to `matrixGrad W Fe`. -/
@[simp, grind =] lemma firstPiolaKirchhoff_one (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Fe : Matrix (Fin d) (Fin d) ℝ) :
    firstPiolaKirchhoff W Fe 1 = matrixGrad W Fe := by simp [firstPiolaKirchhoff]

/-- Cauchy stress $\sigma(F_e) = (\det F_e)^{-1} (\partial W / \partial F_e) F_e^{\mathsf{T}}$. -/
def cauchyStress (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Fe : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Fe.det)⁻¹ • (matrixGrad W Fe * Feᵀ)

/-- Definitional formula for `cauchyStress`. -/
lemma cauchyStress_def (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (Fe : Matrix (Fin d) (Fin d) ℝ) :
    cauchyStress W Fe = (Fe.det)⁻¹ • (matrixGrad W Fe * Feᵀ) := by rfl

/-- Piola push-forward transform $\sigma = (\det F)^{-1} \Pi F^{\mathsf{T}}$. -/
def piolaTransform (F P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (F.det)⁻¹ • (P * Fᵀ)

/-- Definitional formula for `piolaTransform`. -/
lemma piolaTransform_def (F P : Matrix (Fin d) (Fin d) ℝ) :
    piolaTransform F P = (F.det)⁻¹ • (P * Fᵀ) := by rfl

/-- Pushing `firstPiolaKirchhoff W (F G⁻¹) G` forward by $F$ yields `cauchyStress W (F G⁻¹)`. -/
theorem piolaTransform_firstPiolaKirchhoff (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    {F G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) (hFe : (elasticDeformation F G).det ≠ 0) :
    piolaTransform F (firstPiolaKirchhoff W (elasticDeformation F G) G) =
      cauchyStress W (elasticDeformation F G) := by
  have hF_det := det_eq_det_elasticDeformation_mul_growthJacobian F hG
  rw [piolaTransform, cauchyStress, inv_smul_eq_iff₀ (hF_det ▸ mul_ne_zero hFe hG), hF_det,
    firstPiolaKirchhoff]
  have hF_tr : Fᵀ = Gᵀ * (elasticDeformation F G)ᵀ := by
    conv_lhs => rw [← elasticDeformation_mul_growth F hG, Matrix.transpose_mul]
  have hGinv_tr : G⁻¹ᵀ * Gᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),
      Matrix.transpose_one]
  rw [smul_mul_assoc, hF_tr, Matrix.mul_assoc (matrixGrad W (elasticDeformation F G)),
    ← Matrix.mul_assoc G⁻¹ᵀ, hGinv_tr, Matrix.one_mul, mul_comm (elasticDeformation F G).det,
    mul_smul, smul_inv_smul₀ hFe]

/-- Total morphoelastic potential energy with Neumann boundary traction measure $\sigma_N$. -/
def morphoelasticEnergy (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (σN : Measure (EuclideanSpace ℝ (Fin d))) (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ X in Ω₀, W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) * growthJacobian (G X)) -
    ∫ X, ⟪T X, φ X⟫_ℝ ∂σN

/-- Definitional formula for `morphoelasticEnergy`. -/
lemma morphoelasticEnergy_def (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (σN : Measure (EuclideanSpace ℝ (Fin d))) (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    morphoelasticEnergy Ω₀ σN W G T φ = (∫ X in Ω₀,
        W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) * growthJacobian (G X)) -
      ∫ X, ⟪T X, φ X⟫_ℝ ∂σN := by rfl

/-- Traction-free morphoelastic strain energy functional on $\Omega_0$. -/
def freeTractionEnergy (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ X in Ω₀, W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) * growthJacobian (G X)

/-- Definitional formula for `freeTractionEnergy`. -/
lemma freeTractionEnergy_def (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : freeTractionEnergy Ω₀ W G φ =
    ∫ X in Ω₀, W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) *
      growthJacobian (G X) := by rfl

/-- Under zero boundary traction $T = 0$, `morphoelasticEnergy` reduces to `freeTractionEnergy`. -/
@[simp, grind =] theorem morphoelasticEnergy_zero_traction (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (σN : Measure (EuclideanSpace ℝ (Fin d))) (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    morphoelasticEnergy Ω₀ σN W G 0 φ = freeTractionEnergy Ω₀ W G φ := by
  simp [morphoelasticEnergy, freeTractionEnergy]

/-- Hyperelastic reduction: when $G(X) = I$, `freeTractionEnergy` integrates $W(\nabla_0 \varphi)$.
-/
@[simp, grind =] theorem freeTractionEnergy_one (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
    (W : Matrix (Fin d) (Fin d) ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    freeTractionEnergy Ω₀ W (fun _ ↦ 1) φ = ∫ X in Ω₀, W (Matrix.deformationMatrix φ X) := by
  simp [freeTractionEnergy]

/-- Dirichlet fixed-boundary condition $\varphi(X) = X$ on $\Gamma_D \subseteq \mathbb{R}^d$. -/
def HasFixedBoundary (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop := ∀ X ∈ ΓD, φ X = X

/-- Characterization of `HasFixedBoundary`. -/
@[simp, grind =] lemma hasFixedBoundary_iff {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasFixedBoundary ΓD φ ↔ ∀ X ∈ ΓD, φ X = X := by rfl

/-- Perturbations preserving `HasFixedBoundary` vanish identically on $\Gamma_D$. -/
lemma hasFixedBoundary_add_iff {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : HasFixedBoundary ΓD φ) :
    HasFixedBoundary ΓD (fun X ↦ φ X + ψ X) ↔ ∀ X ∈ ΓD, ψ X = 0 := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ by simp [hasFixedBoundary_iff.mp hφ X hX, h X hX]⟩
  have h1 : φ X + ψ X = X + 0 := by rw [add_zero]; exact hasFixedBoundary_iff.mp h X hX
  rw [hasFixedBoundary_iff.mp hφ X hX] at h1; exact add_left_cancel h1

private lemma frobInner_mul_right (A H B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner A (H * B) = Matrix.frobInner (A * Bᵀ) H := by
  rw [Matrix.frobInner_def, Matrix.frobInner_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Pointwise Fréchet derivative of $M \mapsto W(M G^{-1}) J_g$ equals Frobenius inner product
against `firstPiolaKirchhoff W (F G⁻¹) G`. -/
theorem hasFDerivAt_lagrangianDensity {W : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {F G : Matrix (Fin d) (Fin d) ℝ} (hW : DifferentiableAt ℝ W (elasticDeformation F G)) :
    HasFDerivAt (fun M ↦ W (elasticDeformation M G) * growthJacobian G)
      (frobInnerSL (firstPiolaKirchhoff W (elasticDeformation F G) G)) F := by
  refine (((hasFDerivAt_matrixGrad hW).comp F (matrixMulRightCLM G⁻¹).hasFDerivAt).mul_const
    (growthJacobian G)).congr_fderiv ?_
  ext H; change growthJacobian G * (matrixGrad W (elasticDeformation F G)).frobInner (H * G⁻¹) =
    (firstPiolaKirchhoff W (elasticDeformation F G) G).frobInner H
  rw [frobInner_mul_right, firstPiolaKirchhoff, Matrix.frobInner_smul_left]

/-- Gateaux derivative of the strain-energy integrand along $\varphi + \varepsilon \psi$. -/
theorem hasDerivAt_lagrangianDensity_along {W : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ X) (hψ : DifferentiableAt ℝ ψ X)
    (hW : DifferentiableAt ℝ W (elasticDeformation (Matrix.deformationMatrix φ X) (G X))) :
    HasDerivAt (fun ε : ℝ ↦
        W (elasticDeformation (Matrix.deformationMatrix (fun Y ↦ φ Y + ε • ψ Y) X) (G X)) *
          growthJacobian (G X)) (Matrix.frobInner (firstPiolaKirchhoff W
        (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
      (Matrix.deformationMatrix ψ X)) 0 := by
  have hcurve := (hasDerivAt_const (0 : ℝ) (Matrix.deformationMatrix φ X)).fun_add
    ((hasDerivAt_id 0).smul_const (Matrix.deformationMatrix ψ X))
  rw [zero_add, one_smul] at hcurve
  have hFD : HasFDerivAt (fun M ↦ W (elasticDeformation M (G X)) * growthJacobian (G X))
      (frobInnerSL (firstPiolaKirchhoff W (elasticDeformation (Matrix.deformationMatrix φ X) (G X))
        (G X))) (Matrix.deformationMatrix φ X + (0 : ℝ) • Matrix.deformationMatrix ψ X) :=
    (show Matrix.deformationMatrix φ X + (0 : ℝ) • Matrix.deformationMatrix ψ X =
      Matrix.deformationMatrix φ X from by simp).symm ▸ hasFDerivAt_lagrangianDensity hW
  refine ((hFD.comp_hasDerivAt 0 hcurve).congr_deriv (frobInnerSL_apply _ _)).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [deformationMatrix_add (ψ := fun Y ↦ ε • ψ Y) hφ (hψ.const_smul ε), deformationMatrix_smul]

/-- The set of nonsingular $d \times d$ real matrices $\{M \mid \det M \neq 0\}$ is open. -/
theorem isOpen_det_ne_zero : IsOpen {M : Matrix (Fin d) (Fin d) ℝ | M.det ≠ 0} :=
  isOpen_ne.preimage continuous_id.matrix_det

private lemma continuousOn_matrixGrad {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (matrixGrad W) U := by
  rw [show matrixGrad W = fun M ↦ ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ W M (Matrix.single i j 1) • Matrix.single i j (1 : ℝ) from by
    ext M i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    ((hW.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).smul continuousOn_const

private lemma continuous_deformationMatrix
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (Matrix.deformationMatrix ψ) := by
  rw [show Matrix.deformationMatrix ψ = fun Y ↦ ∑ i : Fin d, ∑ j : Fin d,
      (EuclideanSpace.proj i (fderiv ℝ ψ Y (EuclideanSpace.single j 1))) •
        Matrix.single i j (1 : ℝ) from by
    ext Y i j; simp [deformationMatrix_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).smul continuous_const

private lemma continuousOn_matrix_inv {K : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG_cont : ContinuousOn G K) (hG_det : ∀ X ∈ K, (G X).det ≠ 0) :
    ContinuousOn (fun X ↦ (G X)⁻¹) K := by
  rw [show (fun X ↦ (G X)⁻¹) = fun X ↦ ((G X).det)⁻¹ • (G X).adjugate from
    funext fun X ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((continuous_id.matrix_det.comp_continuousOn hG_cont).inv₀ hG_det).smul
    (continuous_id.matrix_adjugate.comp_continuousOn hG_cont)

private lemma exists_delta_elasticDeformation_mem {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG_inv : ContinuousOn (fun X ↦ (G X)⁻¹) K)
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hFe : ∀ X ∈ K, elasticDeformation (Matrix.deformationMatrix φ X) (G X) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ K, ∀ ε ∈ closedBall (0 : ℝ) δ, elasticDeformation
      (Matrix.deformationMatrix φ X + ε • Matrix.deformationMatrix ψ X) (G X) ∈ U := by
  let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ := fun p ↦ elasticDeformation
    (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1) (G p.1)
  let Q := K ×ˢ closedBall (0 : ℝ) 1
  have hg_cont : ContinuousOn g Q :=
    ((((continuous_deformationMatrix hφ).comp continuous_fst).add (continuous_snd.smul
      ((continuous_deformationMatrix hψ).comp continuous_fst))).continuousOn).mul
      (hG_inv.comp continuousOn_fst fun _ hp ↦ hp.1)
  have hS_closed : IsClosed (Prod.snd '' (Q ∩ g ⁻¹' Uᶜ)) :=
    (((hK.prod (isCompact_closedBall 0 1)).of_isClosed_subset
      (hg_cont.preimage_isClosed_of_isClosed (hK.prod (isCompact_closedBall 0 1)).isClosed
        hU.isClosed_compl) inter_subset_left).image continuous_snd).isClosed
  have h0_notMem : (0 : ℝ) ∉ Prod.snd '' (Q ∩ g ⁻¹' Uᶜ) := by
    rintro ⟨⟨X, ε⟩, ⟨⟨hXK, _⟩, hnotU⟩, hε0⟩
    dsimp at hε0; subst hε0; exact hnotU (by simpa [g] using hFe X hXK)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hS_closed.isOpen_compl.mem_nhds h0_notMem)
  refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr) (by norm_num), fun X hXK ε hε ↦ ?_⟩
  by_contra hnotU; exact hball (mem_ball.mpr ((mem_closedBall.mp hε).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr)))) ⟨(X, ε), ⟨⟨hXK,
      closedBall_subset_closedBall ((min_le_right _ _).trans (by norm_num)) hε⟩, hnotU⟩, rfl⟩

private lemma continuousOn_firstPiola_along {K : Set (EuclideanSpace ℝ (Fin d))}
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG_cont : ContinuousOn G K) (hG_inv : ContinuousOn (fun X ↦ (G X)⁻¹) K)
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) {δ : ℝ} (hmem : ∀ X ∈ K, ∀ ε ∈ closedBall (0 : ℝ) δ, elasticDeformation
      (Matrix.deformationMatrix φ X + ε • Matrix.deformationMatrix ψ X) (G X) ∈ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ W (elasticDeformation
        (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1) (G p.1)) *
      growthJacobian (G p.1)) (K ×ˢ closedBall (0 : ℝ) δ) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Matrix.frobInner
        (firstPiolaKirchhoff W (elasticDeformation
          (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1) (G p.1)) (G p.1))
        (Matrix.deformationMatrix ψ p.1)) (K ×ˢ closedBall (0 : ℝ) δ) := by
  let Qδ := K ×ˢ closedBall (0 : ℝ) δ
  let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ := fun p ↦ elasticDeformation
    (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1) (G p.1)
  have hGinv_Qδ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (G p.1)⁻¹) Qδ :=
    hG_inv.comp continuousOn_fst fun _ hp ↦ hp.1
  have hg_Qδ : ContinuousOn g Qδ := (continuous_fst.matrix_mul continuous_snd).comp_continuousOn <|
    ((((continuous_deformationMatrix hφ).comp continuous_fst).add (continuous_snd.smul
      ((continuous_deformationMatrix hψ).comp continuous_fst))).continuousOn).prodMk hGinv_Qδ
  have hg_memU : MapsTo g Qδ U := fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
  have hJG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ growthJacobian (G p.1)) Qδ :=
    (continuous_id.matrix_det.comp_continuousOn hG_cont).comp continuousOn_fst fun _ hp ↦ hp.1
  refine ⟨(hW.continuousOn.comp hg_Qδ hg_memU).mul hJG, ?_⟩; have hPK : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ firstPiolaKirchhoff W (g p) (G p.1)) Qδ :=
    hJG.smul ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      (((continuousOn_matrixGrad hU hW).comp hg_Qδ hg_memU).prodMk
        (continuous_id.matrix_transpose.comp_continuousOn hGinv_Qδ)))
  simp_rw [Matrix.frobInner_eq_sum]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
    ((matrixEntryCLM i j).continuous.comp_continuousOn hPK).mul
      ((matrixEntryCLM i j).continuous.comp_continuousOn
        (((continuous_deformationMatrix hψ).comp continuous_fst).continuousOn))

/-- Gateaux derivative under the integral sign for `freeTractionEnergy` on a bounded measurable
domain $\Omega_0$ along $\varphi + \varepsilon \psi$. -/
theorem hasDerivAt_freeTractionEnergy_of_isBounded {Ω₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω₀) (hΩ_bdd : Bornology.IsBounded Ω₀)
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG_cont : ContinuousOn G (closure Ω₀)) (hG_det : ∀ X ∈ closure Ω₀, (G X).det ≠ 0)
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hFe : ∀ X ∈ closure Ω₀, elasticDeformation (Matrix.deformationMatrix φ X) (G X) ∈ U) :
    HasDerivAt (fun ε : ℝ ↦ freeTractionEnergy Ω₀ W G (fun X ↦ φ X + ε • ψ X))
      (∫ X in Ω₀, Matrix.frobInner (firstPiolaKirchhoff W
        (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
        (Matrix.deformationMatrix ψ X)) 0 := by
  rcases Ω₀.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp only [freeTractionEnergy, Measure.restrict_empty, integral_zero_measure]
    exact hasDerivAt_const 0 0
  let K := closure Ω₀; have hK_comp : IsCompact K := hΩ_bdd.isCompact_closure
  have _ : IsFiniteMeasure (volume.restrict Ω₀) := ⟨by simp [hΩ_bdd.measure_lt_top]⟩
  have hGinv_cont : ContinuousOn (fun X ↦ (G X)⁻¹) K := continuousOn_matrix_inv hG_cont hG_det
  obtain ⟨δ, hδ, hg_mem⟩ := exists_delta_elasticDeformation_mem hK_comp hU hGinv_cont hφ hψ hFe
  obtain ⟨hF_contQδ, hF'_contQδ⟩ :=
    continuousOn_firstPiola_along hU hW hG_cont hGinv_cont hφ hψ hg_mem
  let g : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ := fun p ↦ elasticDeformation
    (Matrix.deformationMatrix φ p.1 + p.2 • Matrix.deformationMatrix ψ p.1) (G p.1)
  let F := fun ε X ↦ W (g (X, ε)) * growthJacobian (G X)
  let F' := fun ε X ↦
    Matrix.frobInner (firstPiolaKirchhoff W (g (X, ε)) (G X)) (Matrix.deformationMatrix ψ X)
  have hF_int : ∀ {ε : ℝ}, ε ∈ closedBall (0 : ℝ) δ → Integrable (F ε) (volume.restrict Ω₀) :=
    fun hε ↦ ((hF_contQδ.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hX ↦ ⟨hX, hε⟩).integrableOn_compact hK_comp).mono_set subset_closure
  have h0_mem : (0 : ℝ) ∈ closedBall (0 : ℝ) δ := mem_closedBall_self hδ.le
  have hF'0_int : Integrable (F' 0) (volume.restrict Ω₀) :=
    ((hF'_contQδ.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hX ↦ ⟨hX, h0_mem⟩).integrableOn_compact hK_comp).mono_set subset_closure
  obtain ⟨p₀, _, hp₀_max⟩ := (hK_comp.prod (isCompact_closedBall 0 δ)).exists_isMaxOn
    (hΩ_ne.closure.prod (nonempty_closedBall.mpr hδ.le)) hF'_contQδ.norm
  have hs_nhds : closedBall (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hδ
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (eventually_of_mem hs_nhds fun ε hε ↦ (hF_int hε).aestronglyMeasurable)
    (hF_int h0_mem) hF'0_int.aestronglyMeasurable
    ((ae_restrict_mem hΩ_meas).mono fun X hX ε hε ↦ hp₀_max ⟨subset_closure hX, hε⟩)
    (integrable_const ‖F' p₀.2 p₀.1‖) ((ae_restrict_mem hΩ_meas).mono fun X hX ε hε ↦ by
      have hcurve := (hasDerivAt_const ε (Matrix.deformationMatrix φ X)).fun_add
        ((hasDerivAt_id ε).smul_const (Matrix.deformationMatrix ψ X))
      rw [zero_add, one_smul] at hcurve
      exact ((hasFDerivAt_lagrangianDensity ((hW.contDiffAt (hU.mem_nhds
        (hg_mem X (subset_closure hX) ε hε))).differentiableAt one_ne_zero)).comp_hasDerivAt ε
        hcurve).congr_deriv (frobInnerSL_apply _ _))).2
  rwa [show (fun X ↦ F' 0 X) = fun X ↦ Matrix.frobInner
      (firstPiolaKirchhoff W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
      (Matrix.deformationMatrix ψ X) from by ext X; simp [F', g],
    show (fun ε : ℝ ↦ ∫ X in Ω₀, F ε X) =
      fun ε ↦ freeTractionEnergy Ω₀ W G (fun X ↦ φ X + ε • ψ X) from funext fun ε ↦
        setIntegral_congr_fun hΩ_meas fun X _ ↦ by
          simp only [F, g]; rw [deformationMatrix_add (φ := φ) (ψ := fun Y ↦ ε • ψ Y)
            (hφ.differentiable one_ne_zero X) ((hψ.differentiable one_ne_zero X).const_smul ε),
            deformationMatrix_smul]] at hmain

/-- Gateaux derivative under the integral sign for `morphoelasticEnergy` on a bounded measurable
domain $\Omega_0$ with integrable boundary traction pairings along $\varphi + \varepsilon \psi$. -/
theorem hasDerivAt_morphoelasticEnergy_of_isBounded
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {σN : Measure (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω₀) (hΩ_bdd : Bornology.IsBounded Ω₀)
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG_cont : ContinuousOn G (closure Ω₀)) (hG_det : ∀ X ∈ closure Ω₀, (G X).det ≠ 0)
    {T φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hFe : ∀ X ∈ closure Ω₀, elasticDeformation (Matrix.deformationMatrix φ X) (G X) ∈ U)
    (hTφ : Integrable (fun X ↦ ⟪T X, φ X⟫_ℝ) σN) (hTψ : Integrable (fun X ↦ ⟪T X, ψ X⟫_ℝ) σN) :
    HasDerivAt (fun ε : ℝ ↦ morphoelasticEnergy Ω₀ σN W G T (fun X ↦ φ X + ε • ψ X))
      ((∫ X in Ω₀, Matrix.frobInner
        (firstPiolaKirchhoff W (elasticDeformation (Matrix.deformationMatrix φ X) (G X)) (G X))
        (Matrix.deformationMatrix ψ X)) - ∫ X, ⟪T X, ψ X⟫_ℝ ∂σN) 0 := by
  have htrac_eq : ∀ ε : ℝ, (∫ X, ⟪T X, φ X + ε • ψ X⟫_ℝ ∂σN) =
      (∫ X, ⟪T X, φ X⟫_ℝ ∂σN) + ε * ∫ X, ⟪T X, ψ X⟫_ℝ ∂σN := fun ε ↦ by
    rw [show (fun X ↦ ⟪T X, φ X + ε • ψ X⟫_ℝ) = fun X ↦ ⟪T X, φ X⟫_ℝ + ε * ⟪T X, ψ X⟫_ℝ from
      funext fun X ↦ by rw [inner_add_right, real_inner_smul_right],
      integral_add hTφ (hTψ.const_mul ε), integral_const_mul]
  have hlin := (hasDerivAt_const (0 : ℝ) (∫ X, ⟪T X, φ X⟫_ℝ ∂σN)).add
    ((hasDerivAt_id 0).mul_const (∫ X, ⟪T X, ψ X⟫_ℝ ∂σN))
  rw [zero_add, one_mul] at hlin
  exact ((hasDerivAt_freeTractionEnergy_of_isBounded hΩ_meas hΩ_bdd hU hW hG_cont hG_det hφ hψ
    hFe).sub (hlin.congr_of_eventuallyEq (Eventually.of_forall htrac_eq))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Row-wise Lagrangian tensor divergence $(\nabla_0 \cdot \Pi)(X) \in \mathbb{R}^d$. -/
def tensorDivergence (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ MeasureTheory.fderivDivergence (fun Y ↦ WithLp.toLp 2 (P Y i)) X

/-- Definitional formula for `tensorDivergence`. -/
lemma tensorDivergence_def (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : tensorDivergence P X = WithLp.toLp 2 fun i ↦
    MeasureTheory.fderivDivergence (fun Y ↦ WithLp.toLp 2 (P Y i)) X := by rfl

/-- Coordinate evaluation of `tensorDivergence`. -/
@[simp, grind =] lemma tensorDivergence_apply
    (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : tensorDivergence P X i =
    ∑ j : Fin d, fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1) := by
  change MeasureTheory.fderivDivergence (fun Y ↦ WithLp.toLp 2 (P Y i)) X = _
  rw [MeasureTheory.fderivDivergence_apply]

/-- A spatially uniform stress field has zero tensor divergence everywhere. -/
@[simp] lemma tensorDivergence_const (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : tensorDivergence (fun _ ↦ P₀) X = 0 := by
  ext i; simp [tensorDivergence_apply]

private lemma inner_toEuclideanLin_transpose_left (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪Matrix.toEuclideanLin A v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contDiff_toEuclideanLin_transpose_mul {r : WithTop ℕ∞}
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ r P) (hψ : ContDiff ℝ r ψ) :
    ContDiff ℝ r (fun X ↦ Matrix.toEuclideanLin (P X)ᵀ (ψ X)) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hpi : ContDiff ℝ r (fun X ↦ fun j : Fin d ↦ ∑ i : Fin d, P X i j * ψ X i) :=
    contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ ((matrixEntryCLM i j).contDiff.comp hP).mul
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hψ)
  exact (show (fun X ↦ Matrix.toEuclideanLin (P X)ᵀ (ψ X)) =
      fun X ↦ e.symm (fun j : Fin d ↦ ∑ i : Fin d, P X i j * ψ X i) from by
    ext X j; simp [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]) ▸ e.symm.contDiff.comp hpi

private lemma continuous_tensorDivergence
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hP : ContDiff ℝ 1 P) :
    Continuous (tensorDivergence P) := by
  have hcoord : Continuous (fun X i ↦ tensorDivergence P X i) := continuous_pi fun i ↦ by
    simp_rw [tensorDivergence_apply]
    exact continuous_finsetSum _ fun j _ ↦
      (((matrixEntryCLM i j).contDiff.comp hP).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hcoord

/-- Tensor divergence product rule:
$\mathrm{div}(\Pi^{\mathsf{T}} \psi) = \langle \nabla_0 \cdot \Pi, \psi \rangle +
\langle \Pi, \nabla_0 \psi \rangle_{\mathrm{F}}$ for $C^1$ fields $\Pi$ and $\psi$. -/
theorem fderivDivergence_toEuclideanLin_transpose_mul
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 1 P) (hψ : ContDiff ℝ 1 ψ) (X : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fderivDivergence (fun Y ↦ Matrix.toEuclideanLin (P Y)ᵀ (ψ Y)) X =
      ⟪tensorDivergence P X, ψ X⟫_ℝ + Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) := by
  rw [MeasureTheory.fderivDivergence_apply]
  have hψX : DifferentiableAt ℝ ψ X := hψ.differentiable one_ne_zero X
  have hψ_entry : ∀ i j : Fin d, fderiv ℝ (fun Y ↦ ψ Y i) X (EuclideanSpace.single j 1) =
      Matrix.deformationMatrix ψ X i j := fun i j ↦ by
    let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    rw [show (fun Y ↦ ψ Y i) = pi ∘ ψ from rfl,
      (pi.hasFDerivAt.comp X hψX.hasFDerivAt).fderiv, deformationMatrix_apply]; rfl
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun Y ↦ (Matrix.toEuclideanLin (P Y)ᵀ (ψ Y)) j) X (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun Y ↦ P Y i j) X (EuclideanSpace.single j 1) * ψ X i +
          P X i j * Matrix.deformationMatrix ψ X i j) := fun j ↦ by
    have hsum : HasFDerivAt (fun Y ↦ ∑ i : Fin d, P Y i j * ψ Y i)
        (∑ i : Fin d, ((ψ X i) • fderiv ℝ (fun Y ↦ P Y i j) X +
          (P X i j) • fderiv ℝ (fun Y ↦ ψ Y i) X)) X := HasFDerivAt.fun_sum fun i _ ↦ by
      have hPij : ContDiff ℝ 1 (fun Y ↦ P Y i j) := (matrixEntryCLM i j).contDiff.comp hP
      have hψi : ContDiff ℝ 1 (fun Y ↦ ψ Y i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hψ
      simpa [mul_comm, add_comm] using
        (hPij.differentiable one_ne_zero X).hasFDerivAt.fun_mul
          (hψi.differentiable one_ne_zero X).hasFDerivAt
    rw [show (fun Y ↦ (Matrix.toEuclideanLin (P Y)ᵀ (ψ Y)) j) =
        fun Y ↦ ∑ i : Fin d, P Y i j * ψ Y i from by
      ext Y; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct], hsum.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hψ_entry i j, mul_comm]
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    tensorDivergence_apply, Matrix.frobInner_eq_sum, Finset.sum_mul, mul_comm (ψ X _)]

private lemma integrableOn_continuous_of_isGaussGreenBoundaryDomain
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω₀ D) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn g Ω₀ volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hg.continuousOn.integrableOn_compact
      (Set.Subsingleton.isCompact Ω₀.subsingleton_of_subsingleton)
  let E := EuclideanSpace ℝ (Fin d)
  let t : ℝ → Set ℝ := fun r ↦ {y : ℝ | 0 ≤ y ∧ ∀ X : E, ‖X‖ ^ 2 ≤ r → ‖g X‖ ≤ y}
  have ht_conv : ∀ r : ℝ, Convex ℝ (t r) := fun r y₁ hy₁ y₂ hy₂ a b ha hb hab ↦
    ⟨add_nonneg (mul_nonneg ha hy₁.1) (mul_nonneg hb hy₂.1), fun X hX ↦ by
      calc ‖g X‖ = a * ‖g X‖ + b * ‖g X‖ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * y₁ + b * y₂ := add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 X hX) ha)
            (mul_le_mul_of_nonneg_left (hy₂.2 X hX) hb)⟩
  have ht_loc : ∀ r₀ : ℝ, ∃ c : ℝ, ∀ᶠ r in 𝓝 r₀, c ∈ t r := fun r₀ ↦ by
    let R : ℝ := |r₀| + 1
    obtain ⟨Xₘ, _, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hg.norm.continuousOn
    have hr₀ : r₀ < R := by dsimp [R]; linarith [le_abs_self r₀]
    refine ⟨max ‖g Xₘ‖ 0, eventually_of_mem (Iio_mem_nhds hr₀) fun r hr ↦
      ⟨le_max_right _ _, fun X hX ↦ (hmax ?_).trans (le_max_left _ _)⟩⟩
    rw [mem_closedBall_zero_iff]
    rcases le_or_gt ‖X‖ 1 with h1 | h1
    · dsimp [R]; linarith [abs_nonneg r₀]
    · nlinarith [mem_Iio.mp hr]
  obtain ⟨k, hk⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ ℝ) (n := (⊤ : ℕ∞)) ht_conv ht_loc
  have hk_smooth : ContDiff ℝ ∞ k := k.contMDiff.contDiff
  let Φ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(r + 1), k s
  have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ (k (r + 1)) r := fun r ↦
    ((intervalIntegral.integral_hasDerivAt_right
        (hk_smooth.continuous.intervalIntegrable (0 : ℝ) (r + 1))
        (hk_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 (r + 1)))
        hk_smooth.continuous.continuousAt).comp r ((hasDerivAt_id r).add_const 1)).congr_deriv
      (mul_one (k (r + 1)))
  have hΦ_diff : Differentiable ℝ Φ := fun r ↦ (hΦ_deriv r).differentiableAt
  have hΦ_deriv_eq : deriv Φ = fun r ↦ k (r + 1) := funext fun r ↦ (hΦ_deriv r).deriv
  have hΦ_c1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.mpr
    ⟨hΦ_diff, hΦ_deriv_eq ▸ (hk_smooth.comp (contDiff_id.add contDiff_const)).continuous⟩
  have hΦ_bound : ∀ X : E, ‖g X‖ ≤ Φ (‖X‖ ^ 2) := fun X ↦ by
    set r := ‖X‖ ^ 2
    have hadj : (∫ s in (0 : ℝ)..r, k s) + (∫ s in r..(r + 1), k s) = Φ r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hk_smooth.continuous.intervalIntegrable (0 : ℝ) r)
        (hk_smooth.continuous.intervalIntegrable r (r + 1))
    have h0r : 0 ≤ ∫ s in (0 : ℝ)..r, k s :=
      intervalIntegral.integral_nonneg (sq_nonneg ‖X‖) fun s _ ↦ (hk s).1
    have hr1 : ‖g X‖ ≤ ∫ s in r..(r + 1), k s := by
      rw [← show ∫ _ in r..(r + 1), ‖g X‖ = ‖g X‖ by simp]
      exact intervalIntegral.integral_mono_on (lt_add_one r).le
        (continuous_const.intervalIntegrable _ _) (hk_smooth.continuous.intervalIntegrable _ _)
        fun s hs ↦ (hk s).2 X hs.1
    linarith
  let F : E → E := fun Y ↦ Φ (‖Y‖ ^ 2) • Y
  have hdivF : ∀ X : E, MeasureTheory.fderivDivergence F X =
      2 * deriv Φ (‖X‖ ^ 2) * ‖X‖ ^ 2 + (d : ℝ) * Φ (‖X‖ ^ 2) := fun X ↦ by
    have hη : HasFDerivAt (fun Y : E ↦ Φ (‖Y‖ ^ 2)) (deriv Φ (‖X‖ ^ 2) • (2 • innerSL ℝ X)) X := by
      simpa [Function.comp_def] using (hΦ_diff (‖X‖ ^ 2)).hasDerivAt.comp_hasFDerivAt X
        (hasStrictFDerivAt_norm_sq X).hasFDerivAt
    have hterm : ∀ j : Fin d, fderiv ℝ (fun y : E ↦ (F y) j) X (EuclideanSpace.single j 1) =
        2 * deriv Φ (‖X‖ ^ 2) * (X j * X j) + Φ (‖X‖ ^ 2) := fun j ↦ by
      let qj : E →L[ℝ] ℝ := EuclideanSpace.proj j
      have hmul : HasFDerivAt (fun y : E ↦ (F y) j)
          (Φ (‖X‖ ^ 2) • qj + qj X • (deriv Φ (‖X‖ ^ 2) • (2 • innerSL ℝ X))) X :=
        hη.fun_mul qj.hasFDerivAt
      rw [hmul.fderiv, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        innerSL_apply_apply, show qj (EuclideanSpace.single j 1) = 1 from by
          change (EuclideanSpace.single j (1 : ℝ)) j = 1; simp,
        show qj X = X j from rfl, show ⟪X, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = X j from by
          rw [PiLp.inner_apply]; simp [EuclideanSpace.single]]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hsum_sq : ∑ j : Fin d, X j * X j = ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [MeasureTheory.fderivDivergence_apply, Finset.sum_congr rfl fun j _ ↦ hterm j,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine ((MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F
    ((hΦ_c1.comp (contDiff_norm_sq ℝ)).smul contDiff_id)).1.mono'
    hg.aestronglyMeasurable.restrict (ae_of_all _ fun X ↦ ?_)
  rw [hdivF X]; have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hderiv_nn : 0 ≤ deriv Φ (‖X‖ ^ 2) := by rw [hΦ_deriv_eq]; exact (hk _).1
  nlinarith [hΦ_bound X, sq_nonneg ‖X‖, mul_nonneg hderiv_nn (sq_nonneg ‖X‖),
    (norm_nonneg (g X)).trans (hΦ_bound X)]

/-- Gauss–Green Euler–Lagrange integration by parts for the first variation of the morphoelastic
energy on any Gauss–Green boundary domain $\Omega_0$ partitioned into a clamped Dirichlet boundary
$\Gamma_D$ (where $\psi = 0$) and a Neumann traction boundary $\Gamma_N$. -/
theorem eulerLagrange_integration_by_parts
    {Ω₀ ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω₀ D)
    (hpart : frontier Ω₀ = ΓD ∪ ΓN) (hΓN : MeasurableSet ΓN) (hdisj : Disjoint ΓD ΓN)
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 1 P) (hψ : ContDiff ℝ 1 ψ) (hψD : ∀ X ∈ ΓD, ψ X = 0)
    (hT : IntegrableOn (fun X ↦ ⟪T X, ψ X⟫_ℝ) ΓN D.boundaryMeasure) :
    (∫ X in Ω₀, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) -
        (∫ X in ΓN, ⟪T X, ψ X⟫_ℝ ∂D.boundaryMeasure) =
      -(∫ X in Ω₀, ⟪tensorDivergence P X, ψ X⟫_ℝ) +
        ∫ X in ΓN, ⟪Matrix.toEuclideanLin (P X) (D.outwardNormal X) - T X, ψ X⟫_ℝ
          ∂D.boundaryMeasure := by
  let F := fun X ↦ Matrix.toEuclideanLin (P X)ᵀ (ψ X)
  obtain ⟨_, hF_bdry_int, hGG⟩ :=
    (MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F
      (contDiff_toEuclideanLin_transpose_mul hP hψ)
  have hint_divP := integrableOn_continuous_of_isGaussGreenBoundaryDomain hD
    ((continuous_tensorDivergence hP).inner hψ.continuous)
  have hint_frob :
      IntegrableOn (fun X ↦ Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) Ω₀ volume :=
    integrableOn_continuous_of_isGaussGreenBoundaryDomain hD <| by
      simp_rw [Matrix.frobInner_eq_sum]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((matrixEntryCLM i j).continuous.comp hP.continuous).mul
          ((matrixEntryCLM i j).continuous.comp (continuous_deformationMatrix hψ))
  have hbulk : ∫ X in Ω₀, MeasureTheory.fderivDivergence F X =
      (∫ X in Ω₀, ⟪tensorDivergence P X, ψ X⟫_ℝ) +
        ∫ X in Ω₀, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) :=
    (integral_congr_ae (ae_of_all _ (fderivDivergence_toEuclideanLin_transpose_mul hP hψ))).trans
      (integral_add hint_divP hint_frob)
  rw [show (fun X ↦ ⟪F X, D.outwardNormal X⟫_ℝ) =
      fun X ↦ ⟪Matrix.toEuclideanLin (P X) (D.outwardNormal X), ψ X⟫_ℝ from
        funext fun X ↦ inner_toEuclideanLin_transpose_left (P X) (ψ X) (D.outwardNormal X),
    hpart] at hF_bdry_int hGG
  have hint_ΓN := hF_bdry_int.mono_set subset_union_right
  have hΓD_zero : ∫ X in ΓD,
      ⟪Matrix.toEuclideanLin (P X) (D.outwardNormal X), ψ X⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by simp [hψD X hX]
  rw [setIntegral_union hdisj hΓN (hF_bdry_int.mono_set subset_union_left) hint_ΓN,
    hΓD_zero, zero_add] at hGG
  have hsub : ∫ X in ΓN,
      ⟪Matrix.toEuclideanLin (P X) (D.outwardNormal X) - T X, ψ X⟫_ℝ ∂D.boundaryMeasure =
      (∫ X in ΓN, ⟪Matrix.toEuclideanLin (P X) (D.outwardNormal X), ψ X⟫_ℝ ∂D.boundaryMeasure) -
        ∫ X in ΓN, ⟪T X, ψ X⟫_ℝ ∂D.boundaryMeasure := by
    simp_rw [inner_sub_left]; exact integral_sub hint_ΓN hT
  linarith [hbulk, hGG, hsub]

/-- Strong-to-weak equilibrium implication: if the stress tensor $\Pi$ satisfies the bulk force
balance $\nabla_0 \cdot \Pi = 0$ on $\Omega_0$ and the boundary traction condition $\Pi N = T$ on
$\Gamma_N$, then the first variation vanishes for every $C^1$ test field $\psi$ vanishing on
$\Gamma_D$. -/
theorem firstVariation_eq_zero_of_strongEquilibrium
    {Ω₀ ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω₀ D)
    (hpart : frontier Ω₀ = ΓD ∪ ΓN) (hΓN : MeasurableSet ΓN) (hdisj : Disjoint ΓD ΓN)
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 1 P) (hψ : ContDiff ℝ 1 ψ) (hψD : ∀ X ∈ ΓD, ψ X = 0)
    (hT : IntegrableOn (fun X ↦ ⟪T X, ψ X⟫_ℝ) ΓN D.boundaryMeasure)
    (hbulk : ∀ X ∈ Ω₀, tensorDivergence P X = 0)
    (hbdry : ∀ X ∈ ΓN, Matrix.toEuclideanLin (P X) (D.outwardNormal X) = T X) :
    (∫ X in Ω₀, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) -
      (∫ X in ΓN, ⟪T X, ψ X⟫_ℝ ∂D.boundaryMeasure) = 0 := by
  rw [eulerLagrange_integration_by_parts hD hpart hΓN hdisj hP hψ hψD hT,
    setIntegral_eq_zero_of_forall_eq_zero (fun X hX ↦ by simp [hbulk X hX]),
    setIntegral_eq_zero_of_forall_eq_zero (fun X hX ↦ by simp [hbdry X hX]), neg_zero, zero_add]

private lemma deformationMatrix_eq_zero_of_notMem_tsupport
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hnot : X ∉ tsupport ψ) : Matrix.deformationMatrix ψ X = 0 := by
  rw [Matrix.deformationMatrix_def, fderiv_of_notMem_tsupport ℝ hnot]; simp

private lemma integral_fderivDivergence_eq_zero_of_hasCompactSupport {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (MeasureTheory.fderivDivergence F) ∧
      ∫ X, MeasureTheory.fderivDivergence F X = 0 := by
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf
    ((hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm)
  have hdiv_eq : ∀ u : Fin (n + 1) → ℝ,
      (∑ j : Fin (n + 1), fderiv ℝ f u (Pi.single j 1) j) =
        MeasureTheory.fderivDivergence F (e.symm u) := fun u ↦ by
    rw [MeasureTheory.fderivDivergence_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let qj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply,
      show e.symm (Pi.single j 1) = EuclideanSpace.single j 1 from by ext k; simp [e]] using
      DFunLike.congr_fun ((pj.hasFDerivAt.comp u (hf.differentiable one_ne_zero u).hasFDerivAt
        ).unique (((qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)).hasFDerivAt.comp
          u e.symm.hasFDerivAt)) (Pi.single j 1)
  let me := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have hmp : MeasurePreserving me volume volume := by
    simpa only [MeasurableEquiv.symm_symm] using
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  have hme_eq : ∀ u : Fin (n + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
  exact ⟨(hmp.integrable_comp_emb me.measurableEmbedding).mp
      (hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])),
    by rw [← hmp.integral_comp me.measurableEmbedding]; simpa only [Function.comp_def, hme_eq,
      ← hdiv_eq] using hfz⟩

/-- Weak-to-strong bulk Euler–Lagrange converse: on any open domain
$\Omega_0 \subseteq \mathbb{R}^{n+1}$, if $\Pi$ is $C^1$ and the internal virtual work
$\int_{\Omega_0} \langle \Pi(X), \nabla_0 \psi(X) \rangle_{\mathrm{F}}\, dX$ vanishes for every
compactly supported smooth test variation $\psi$ with $\mathrm{tsupport}\, \psi \subseteq \Omega_0$,
then the strong bulk equilibrium PDE $\nabla_0 \cdot \Pi = 0$ holds pointwise on $\Omega_0$. -/
theorem tensorDivergence_eq_zero_of_forall_test_variation {n : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω₀)
    {P : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : ContDiff ℝ 1 P)
    (hvar : ∀ ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω₀ →
        ∫ X in Ω₀, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) = 0) :
    ∀ X ∈ Ω₀, tensorDivergence P X = 0 := by
  have hsmul_zero : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω₀ →
        ∫ X, g X • tensorDivergence P X = 0 := fun g hg hgc hgs ↦ by
    ext i; let ei : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i 1
    let ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun X ↦ g X • ei
    have hψ_smooth : ContDiff ℝ ∞ ψ := hg.smul contDiff_const
    have hψ_c1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
    have hψ_supp_sub : support ψ ⊆ support g := fun X hX hg0 ↦ hX (by simp [ψ, hg0])
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hgc (hψ_supp_sub.trans subset_closure)
    have hint1 : Integrable (fun X ↦ g X * tensorDivergence P X i) :=
      (hg.continuous.mul ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ
        ).continuous.comp (continuous_tensorDivergence hP))).integrable_of_hasCompactSupport
        hgc.mul_right
    have hcont2 : Continuous (fun X ↦ Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) := by
      simp_rw [Matrix.frobInner_eq_sum]
      exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
        ((matrixEntryCLM a b).continuous.comp hP.continuous).mul
          ((matrixEntryCLM a b).continuous.comp (continuous_deformationMatrix hψ_c1))
    have hint2 : Integrable (fun X ↦ Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) :=
      hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hψ_cs
        fun X hX ↦ by by_contra hnot; exact hX (by
          simp [deformationMatrix_eq_zero_of_notMem_tsupport hnot]))
    have hdiv_pts : ∀ X, MeasureTheory.fderivDivergence
        (fun Y ↦ Matrix.toEuclideanLin (P Y)ᵀ (ψ Y)) X = g X * tensorDivergence P X i +
          Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) := fun X ↦ by
      rw [fderivDivergence_toEuclideanLin_transpose_mul hP hψ_c1 X]
      congr 1; simp [ψ, ei, inner_smul_right, PiLp.inner_apply, PiLp.single_apply]
    have hsplit : (∫ X, g X * tensorDivergence P X i) +
        (∫ X, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X)) = 0 := by
      rw [← integral_add hint1 hint2]; simp_rw [← hdiv_pts]
      exact (integral_fderivDivergence_eq_zero_of_hasCompactSupport
        (contDiff_toEuclideanLin_transpose_mul hP hψ_c1)
        (HasCompactSupport.of_support_subset_isCompact hψ_cs fun X hX ↦
          subset_closure fun hψ0 ↦ hX (by simp [hψ0]))).2
    have hvar_univ : ∫ X, Matrix.frobInner (P X) (Matrix.deformationMatrix ψ X) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX ↦ by
        simp [deformationMatrix_eq_zero_of_notMem_tsupport fun ht ↦
          hX (((closure_mono hψ_supp_sub).trans hgs) ht)]]
      exact hvar ψ hψ_smooth hψ_cs ((closure_mono hψ_supp_sub).trans hgs)
    have hproj_int : (∫ X, g X • tensorDivergence P X) i = ∫ X, g X * tensorDivergence P X i := by
      simpa [PiLp.smul_apply, smul_eq_mul] using
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integral_comp_comm
          ((hg.continuous.smul (continuous_tensorDivergence hP)).integrable_of_hasCompactSupport
            hgc.smul_right)).symm
    rw [hproj_int, PiLp.zero_apply]; linarith [hsplit, hvar_univ]
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hΩ.measurableSet).mpr
      (hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((continuous_tensorDivergence hP
        ).continuousOn.locallyIntegrableOn hΩ.measurableSet) hsmul_zero)) hΩ
    (continuous_tensorDivergence hP).continuousOn continuousOn_const

end Variational

/-! ### Bilayer isotropic growth, time reparametrization, and 2D neo-Hookean elasticity -/

section BilayerNeoHookean

/-- Piecewise isotropic bilayer growth tensor equal to $g I_2$ on $\Omega_g$ and $I_2$ outside. -/
def bilayerGrowthTensor (Ωg : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  @ite _ (X ∈ Ωg) (Classical.propDecidable (X ∈ Ωg)) (g • 1) 1

/-- Definitional formula for `bilayerGrowthTensor`. -/
lemma bilayerGrowthTensor_def (Ωg : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : bilayerGrowthTensor Ωg g X =
    @ite _ (X ∈ Ωg) (Classical.propDecidable (X ∈ Ωg)) (g • 1) 1 := by rfl

/-- Evaluation of `bilayerGrowthTensor` on $\Omega_g$. -/
@[simp, grind =] lemma bilayerGrowthTensor_of_mem {Ωg : Set (EuclideanSpace ℝ (Fin 2))} {g : ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ Ωg) :
    bilayerGrowthTensor Ωg g X = g • 1 := by classical simp [bilayerGrowthTensor, hX]

/-- Evaluation of `bilayerGrowthTensor` outside $\Omega_g$. -/
@[simp, grind =] lemma bilayerGrowthTensor_of_notMem {Ωg : Set (EuclideanSpace ℝ (Fin 2))} {g : ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∉ Ωg) :
    bilayerGrowthTensor Ωg g X = 1 := by classical simp [bilayerGrowthTensor, hX]

/-- At unit stretch $g = 1$, `bilayerGrowthTensor` equals the identity matrix everywhere. -/
@[simp, grind =] lemma bilayerGrowthTensor_one (Ωg : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2)) :
    bilayerGrowthTensor Ωg 1 X = 1 := by by_cases hX : X ∈ Ωg <;> simp [hX]

/-- Piecewise formula for the growth Jacobian of `bilayerGrowthTensor`. -/
theorem growthJacobian_bilayerGrowthTensor (Ωg : Set (EuclideanSpace ℝ (Fin 2))) (g : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : growthJacobian (bilayerGrowthTensor Ωg g X) =
    @ite _ (X ∈ Ωg) (Classical.propDecidable (X ∈ Ωg)) (g ^ 2) 1 := by
  classical by_cases hX : X ∈ Ωg <;> simp [hX, growthJacobian]

/-- On $\Omega_g$, `bilayerGrowthTensor` has growth Jacobian $g^2$. -/
@[grind =] lemma growthJacobian_bilayerGrowthTensor_of_mem
    {Ωg : Set (EuclideanSpace ℝ (Fin 2))} {g : ℝ} {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ Ωg) :
    growthJacobian (bilayerGrowthTensor Ωg g X) = g ^ 2 := by simp [hX, growthJacobian]

/-- Outside $\Omega_g$, `bilayerGrowthTensor` has growth Jacobian $1$. -/
@[grind =] lemma growthJacobian_bilayerGrowthTensor_of_notMem
    {Ωg : Set (EuclideanSpace ℝ (Fin 2))} {g : ℝ} {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∉ Ωg) :
    growthJacobian (bilayerGrowthTensor Ωg g X) = 1 := by simp [hX]

/-- For $g > 0$, `bilayerGrowthTensor` has strictly positive growth Jacobian everywhere. -/
theorem growthJacobian_bilayerGrowthTensor_pos (Ωg : Set (EuclideanSpace ℝ (Fin 2)))
    {g : ℝ} (hg : 0 < g) (X : EuclideanSpace ℝ (Fin 2)) :
    0 < growthJacobian (bilayerGrowthTensor Ωg g X) := by
  by_cases hX : X ∈ Ωg <;> [rw [growthJacobian_bilayerGrowthTensor_of_mem hX];
    rw [growthJacobian_bilayerGrowthTensor_of_notMem hX]] <;> positivity

/-- When $g > 1$, every point in $\Omega_g$ undergoes net volumetric growth. -/
theorem isNetGrowth_bilayerGrowthTensor_of_mem {Ωg : Set (EuclideanSpace ℝ (Fin 2))}
    {g : ℝ} (hg : 1 < g) {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ Ωg) :
    IsNetGrowth (bilayerGrowthTensor Ωg g X) := by
  rw [isNetGrowth_iff, growthJacobian_bilayerGrowthTensor_of_mem hX]; nlinarith

/-- When $0 < g < 1$, every point in $\Omega_g$ undergoes net volumetric atrophy. -/
theorem isNetAtrophy_bilayerGrowthTensor_of_mem {Ωg : Set (EuclideanSpace ℝ (Fin 2))}
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ Ωg) :
    IsNetAtrophy (bilayerGrowthTensor Ωg g X) := by
  rw [isNetAtrophy_iff, growthJacobian_bilayerGrowthTensor_of_mem hX]
  exact ⟨pow_pos hg0 2, by nlinarith⟩

/-- Order isomorphism `I ≃o Set.range g` induced by a strictly increasing trajectory $g$. -/
def growthStretchOrderIso {I : Type*} [LinearOrder I] (g : I → ℝ) (hg : StrictMono g) :
    I ≃o Set.range g := hg.orderIso g

/-- Pointwise evaluation of `growthStretchOrderIso`. -/
@[simp, grind =] lemma growthStretchOrderIso_apply {I : Type*} [LinearOrder I] (g : I → ℝ)
    (hg : StrictMono g) (t : I) :
    ((growthStretchOrderIso g hg t : Set.range g) : ℝ) = g t := by rfl

/-- Any strictly increasing growth trajectory induces a bijection onto its stretch range. -/
theorem growthStretchOrderIso_bijective {I : Type*} [LinearOrder I] (g : I → ℝ)
    (hg : StrictMono g) : Function.Bijective (growthStretchOrderIso g hg) :=
  (growthStretchOrderIso g hg).bijective

/-- Planar 2D compressible neo-Hookean strain-energy density with moduli $(\mu, K)$. -/
noncomputable def neoHookeanEnergy (μ K : ℝ) (Fe : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (μ / 2) * ((Fe.det)⁻¹ * (Feᵀ * Fe).trace - 2) + (K / 2) * (Fe.det - 1) ^ 2

/-- Definitional formula for `neoHookeanEnergy`. -/
lemma neoHookeanEnergy_def (μ K : ℝ) (Fe : Matrix (Fin 2) (Fin 2) ℝ) : neoHookeanEnergy μ K Fe =
    (μ / 2) * ((Fe.det)⁻¹ * (Feᵀ * Fe).trace - 2) + (K / 2) * (Fe.det - 1) ^ 2 := by rfl

/-- Planar identity $\mathrm{tr}(F_e^{\mathsf{T}} F_e) - 2 \det F_e =
(F_{e,00} - F_{e,11})^2 + (F_{e,01} + F_{e,10})^2$. -/
theorem trace_transpose_mul_self_sub_two_det (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    (Feᵀ * Fe).trace - 2 * Fe.det = (Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2 := by
  rw [Matrix.trace_mul_comm, ← Matrix.frobInner_def, Matrix.frobInner_self_fin_two,
    Matrix.det_fin_two]; ring

/-- At the identity deformation $I_2$, `neoHookeanEnergy` vanishes. -/
@[simp, grind =] lemma neoHookeanEnergy_one (μ K : ℝ) : neoHookeanEnergy μ K 1 = 0 := by
  simp [neoHookeanEnergy, Matrix.trace_one, Fintype.card_fin]

/-- Nonnegativity of `neoHookeanEnergy` for $\mu, K \ge 0$ and $\det F_e > 0$. -/
theorem neoHookeanEnergy_nonneg {μ K : ℝ} {Fe : Matrix (Fin 2) (Fin 2) ℝ}
    (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hdet : 0 < Fe.det) : 0 ≤ neoHookeanEnergy μ K Fe := by
  rw [neoHookeanEnergy, show (Fe.det)⁻¹ * (Feᵀ * Fe).trace - 2 =
      (Fe.det)⁻¹ * ((Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2) from by
    rw [← trace_transpose_mul_self_sub_two_det, mul_sub, mul_left_comm,
      inv_mul_cancel₀ hdet.ne', mul_one]]; positivity

/-- For $\mu > 0$, $K > 0$, and $\det F_e > 0$, `neoHookeanEnergy μ K Fe = 0 ↔ Fe.IsSO2`. -/
theorem neoHookeanEnergy_eq_zero_iff {μ K : ℝ} {Fe : Matrix (Fin 2) (Fin 2) ℝ}
    (hμ : 0 < μ) (hK : 0 < K) (hdet : 0 < Fe.det) :
    neoHookeanEnergy μ K Fe = 0 ↔ Matrix.IsSO2 Fe := by
  refine ⟨fun h0 ↦ ?_, fun ⟨horth, hdet1⟩ ↦ by
    simp [neoHookeanEnergy, horth, hdet1, Matrix.trace_one, Fintype.card_fin]⟩
  rw [neoHookeanEnergy, show (Fe.det)⁻¹ * (Feᵀ * Fe).trace - 2 =
      (Fe.det)⁻¹ * ((Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2) from by
    rw [← trace_transpose_mul_self_sub_two_det, mul_sub, mul_left_comm,
      inv_mul_cancel₀ hdet.ne', mul_one]] at h0
  have h1 : 0 ≤ (μ / 2) * ((Fe.det)⁻¹ * ((Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2)) := by
    positivity
  have h2 : 0 ≤ (K / 2) * (Fe.det - 1) ^ 2 := by positivity
  have hdet1 : Fe.det = 1 := by linarith [sq_eq_zero_iff.mp (by nlinarith : (Fe.det - 1) ^ 2 = 0)]
  have hsum0 : (Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2 = 0 := (mul_eq_zero.mp (by
    nlinarith : (Fe.det)⁻¹ * ((Fe 0 0 - Fe 1 1) ^ 2 + (Fe 0 1 + Fe 1 0) ^ 2) = 0)).resolve_left
    (inv_ne_zero hdet.ne')
  have hdiag : Fe 0 0 = Fe 1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (Fe 0 0 - Fe 1 1), sq_nonneg (Fe 0 1 + Fe 1 0)]))
  have hoff : Fe 0 1 = -Fe 1 0 := by linarith [sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (Fe 0 0 - Fe 1 1), sq_nonneg (Fe 0 1 + Fe 1 0)] :
    (Fe 0 1 + Fe 1 0) ^ 2 = 0)]
  have hunit : Fe 0 0 ^ 2 + Fe 0 1 ^ 2 = 1 := by
    have hd := hdet1; rw [Matrix.det_fin_two, ← hdiag, hoff] at hd; nlinarith
  exact ⟨by simpa [star_real_matrix_eq_transpose] using
    (Matrix.mem_specialOrthogonalGroup_fin_two_iff.mpr ⟨hdiag, hoff, hunit⟩).1.1, hdet1⟩

/-- Frame indifference and material isotropy of `neoHookeanEnergy` under $\mathrm{SO}(2)$. -/
theorem neoHookeanEnergy_mul_isSO2 (μ K : ℝ) (Fe : Matrix (Fin 2) (Fin 2) ℝ)
    {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (hQ₁ : Matrix.IsSO2 Q₁) (hQ₂ : Matrix.IsSO2 Q₂) :
    neoHookeanEnergy μ K (Q₁ * Fe * Q₂) = neoHookeanEnergy μ K Fe := by
  have hdet : (Q₁ * Fe * Q₂).det = Fe.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hQ₁.det_eq_one, hQ₂.det_eq_one, one_mul, mul_one]
  have htr : ((Q₁ * Fe * Q₂)ᵀ * (Q₁ * Fe * Q₂)).trace = (Feᵀ * Fe).trace :=
    calc ((Q₁ * Fe * Q₂)ᵀ * (Q₁ * Fe * Q₂)).trace
        = (Q₂ᵀ * (Feᵀ * (Q₁ᵀ * Q₁) * Fe * Q₂)).trace := by
          simp only [Matrix.transpose_mul, mul_assoc]
      _ = ((Feᵀ * Fe * Q₂) * Q₂ᵀ).trace := by
          rw [hQ₁.transpose_mul_self, Matrix.mul_one]; exact Matrix.trace_mul_comm _ _
      _ = (Feᵀ * Fe).trace := by rw [Matrix.mul_assoc, hQ₂.mul_transpose_self, Matrix.mul_one]
  rw [neoHookeanEnergy_def, neoHookeanEnergy_def, hdet, htr]

private lemma hasFDerivAt_det_fin_two (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (frobInnerSL (Matrix.cofactorFinTwo Fe)) Fe := by
  rw [show (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) = fun M ↦ M 0 0 * M 1 1 - M 0 1 * M 1 0
    from funext Matrix.det_fin_two]
  refine (((matrixEntryCLM (0 : Fin 2) 0).hasFDerivAt.fun_mul
      (matrixEntryCLM 1 1).hasFDerivAt).fun_sub
    ((matrixEntryCLM 0 1).hasFDerivAt.fun_mul (matrixEntryCLM 1 0).hasFDerivAt)).congr_fderiv ?_
  ext H; change Fe 0 0 * H 1 1 + Fe 1 1 * H 0 0 - (Fe 0 1 * H 1 0 + Fe 1 0 * H 0 1) =
    Matrix.frobInner (Matrix.cofactorFinTwo Fe) H
  rw [Matrix.frobInner_fin_two]
  simp only [Matrix.cofactorFinTwo_apply_zero_zero, Matrix.cofactorFinTwo_apply_zero_one,
    Matrix.cofactorFinTwo_apply_one_zero, Matrix.cofactorFinTwo_apply_one_one]; ring

private lemma hasFDerivAt_trace_transpose_mul_self_fin_two (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (Mᵀ * M).trace)
      (frobInnerSL ((2 : ℝ) • Fe)) Fe := by
  rw [show (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (Mᵀ * M).trace) =
      fun M ↦ M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 from funext fun M ↦ by
    rw [Matrix.trace_mul_comm, ← Matrix.frobInner_def, Matrix.frobInner_self_fin_two]]
  refine (((((matrixEntryCLM (0 : Fin 2) 0).hasFDerivAt.pow 2).fun_add
      ((matrixEntryCLM 0 1).hasFDerivAt.pow 2)).fun_add
    ((matrixEntryCLM 1 0).hasFDerivAt.pow 2)).fun_add
    ((matrixEntryCLM 1 1).hasFDerivAt.pow 2)).congr_fderiv ?_
  ext H; change (2 • Fe 0 0 ^ (2 - 1)) * H 0 0 + (2 • Fe 0 1 ^ (2 - 1)) * H 0 1 +
      (2 • Fe 1 0 ^ (2 - 1)) * H 1 0 + (2 • Fe 1 1 ^ (2 - 1)) * H 1 1 =
    Matrix.frobInner ((2 : ℝ) • Fe) H
  rw [Matrix.frobInner_smul_left, Matrix.frobInner_fin_two]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- Explicit Fréchet derivative of `neoHookeanEnergy μ K` at any nonsingular $F_e$. -/
theorem hasFDerivAt_neoHookeanEnergy (μ K : ℝ) {Fe : Matrix (Fin 2) (Fin 2) ℝ}
    (hFe : Fe.det ≠ 0) : HasFDerivAt (neoHookeanEnergy μ K) (frobInnerSL ((μ / Fe.det) • Fe +
      (K * (Fe.det - 1) - μ * (Feᵀ * Fe).trace / (2 * Fe.det ^ 2)) •
        Matrix.cofactorFinTwo Fe)) Fe := by
  have hdet := hasFDerivAt_det_fin_two Fe
  have hinv := (hasDerivAt_inv hFe).comp_hasFDerivAt Fe hdet
  refine ((((hinv.fun_mul (hasFDerivAt_trace_transpose_mul_self_fin_two Fe)).sub_const 2).const_mul
    (μ / 2)).fun_add (((hdet.sub_const 1).pow 2).const_mul (K / 2))).congr_fderiv ?_
  ext H; change (μ / 2) * (Fe.det⁻¹ * Matrix.frobInner ((2 : ℝ) • Fe) H +
        (Feᵀ * Fe).trace * (-(Fe.det ^ 2)⁻¹ * Matrix.frobInner (Matrix.cofactorFinTwo Fe) H)) +
      (K / 2) * ((2 • (Fe.det - 1) ^ (2 - 1)) * Matrix.frobInner (Matrix.cofactorFinTwo Fe) H) =
    Matrix.frobInner ((μ / Fe.det) • Fe +
      (K * (Fe.det - 1) - μ * (Feᵀ * Fe).trace / (2 * Fe.det ^ 2)) • Matrix.cofactorFinTwo Fe) H
  rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hFe]; ring

/-- `neoHookeanEnergy μ K` is Fréchet differentiable at every nonsingular $F_e$. -/
theorem differentiableAt_neoHookeanEnergy (μ K : ℝ) {Fe : Matrix (Fin 2) (Fin 2) ℝ}
    (hFe : Fe.det ≠ 0) : DifferentiableAt ℝ (neoHookeanEnergy μ K) Fe :=
  (hasFDerivAt_neoHookeanEnergy μ K hFe).differentiableAt

/-- `neoHookeanEnergy μ K` is $C^1$ on $\{F_e \mid \det F_e \neq 0\}$. -/
theorem contDiffOn_neoHookeanEnergy (μ K : ℝ) :
    ContDiffOn ℝ 1 (neoHookeanEnergy μ K) {Fe : Matrix (Fin 2) (Fin 2) ℝ | Fe.det ≠ 0} := by
  have eij : ∀ i j : Fin 2, ContDiff ℝ 1 (fun Fe : Matrix (Fin 2) (Fin 2) ℝ ↦ Fe i j) :=
    fun i j ↦ (matrixEntryCLM i j).contDiff
  have hdet : ContDiff ℝ 1 (fun Fe : Matrix (Fin 2) (Fin 2) ℝ ↦ Fe.det) := by
    rw [show (fun Fe : Matrix (Fin 2) (Fin 2) ℝ ↦ Fe.det) =
      fun Fe ↦ Fe 0 0 * Fe 1 1 - Fe 0 1 * Fe 1 0 from funext Matrix.det_fin_two]
    exact ((eij 0 0).mul (eij 1 1)).sub ((eij 0 1).mul (eij 1 0))
  have htr : ContDiff ℝ 1 (fun Fe : Matrix (Fin 2) (Fin 2) ℝ ↦ (Feᵀ * Fe).trace) := by
    rw [show (fun Fe : Matrix (Fin 2) (Fin 2) ℝ ↦ (Feᵀ * Fe).trace) =
        fun Fe ↦ Fe 0 0 ^ 2 + Fe 0 1 ^ 2 + Fe 1 0 ^ 2 + Fe 1 1 ^ 2 from funext fun Fe ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.frobInner_def, Matrix.frobInner_self_fin_two]]
    exact ((((eij 0 0).pow 2).add ((eij 0 1).pow 2)).add ((eij 1 0).pow 2)).add ((eij 1 1).pow 2)
  exact (contDiffOn_const.mul
      (((hdet.contDiffOn.inv fun _ h ↦ h).mul htr.contDiffOn).sub contDiffOn_const)).add
    (contDiffOn_const.mul ((hdet.contDiffOn.sub contDiffOn_const).pow 2))

/-- Exact closed-form matrix gradient $\partial W / \partial F_e$ of `neoHookeanEnergy μ K`. -/
theorem matrixGrad_neoHookeanEnergy (μ K : ℝ) {Fe : Matrix (Fin 2) (Fin 2) ℝ} (hFe : Fe.det ≠ 0) :
    matrixGrad (neoHookeanEnergy μ K) Fe = (μ / Fe.det) • Fe +
      (K * (Fe.det - 1) - μ * (Feᵀ * Fe).trace / (2 * Fe.det ^ 2)) • Matrix.cofactorFinTwo Fe :=
  matrixGrad_eq_of_hasFDerivAt (hasFDerivAt_neoHookeanEnergy μ K hFe)

private lemma cofactorFinTwo_mul_transpose (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.cofactorFinTwo Fe * Feᵀ = Fe.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.cofactorFinTwo_eq_transpose_adjugate, ← Matrix.transpose_mul, Matrix.mul_adjugate,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Exact closed-form Cauchy stress of `neoHookeanEnergy μ K` for $\det F_e \neq 0$. -/
theorem cauchyStress_neoHookeanEnergy (μ K : ℝ) {Fe : Matrix (Fin 2) (Fin 2) ℝ} (hFe : Fe.det ≠ 0) :
    cauchyStress (neoHookeanEnergy μ K) Fe = (μ / (2 * Fe.det ^ 2)) •
        ((2 : ℝ) • (Fe * Feᵀ) - (Fe * Feᵀ).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      (K * (Fe.det - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [cauchyStress, matrixGrad_neoHookeanEnergy μ K hFe, add_mul, smul_mul_assoc, smul_mul_assoc,
    cofactorFinTwo_mul_transpose, Matrix.trace_mul_comm Feᵀ Fe]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [hFe]; ring

/-- Symmetry of the neo-Hookean Cauchy stress tensor $\sigma^{\mathsf{T}} = \sigma$. -/
@[simp, grind =] theorem transpose_cauchyStress_neoHookeanEnergy (μ K : ℝ)
    (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    (cauchyStress (neoHookeanEnergy μ K) Fe)ᵀ = cauchyStress (neoHookeanEnergy μ K) Fe := by
  by_cases hFe : Fe.det = 0
  · simp [cauchyStress, hFe]
  · rw [cauchyStress_neoHookeanEnergy μ K hFe]
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul]

/-- For $\mu > 0$, $K > 0$, and $\det F_e > 0$, the neo-Hookean Cauchy stress vanishes iff
$F_e \in \mathrm{SO}(2)$. -/
theorem cauchyStress_neoHookeanEnergy_eq_zero_iff {μ K : ℝ} {Fe : Matrix (Fin 2) (Fin 2) ℝ}
    (hμ : 0 < μ) (hK : 0 < K) (hdet : 0 < Fe.det) :
    cauchyStress (neoHookeanEnergy μ K) Fe = 0 ↔ Matrix.IsSO2 Fe := by
  rw [cauchyStress_neoHookeanEnergy μ K hdet.ne']; set B := Fe * Feᵀ
  refine ⟨fun h0 ↦ ?_, fun hSO2 ↦ by
    simp [B, hSO2.mul_transpose_self, hSO2.det_eq_one, Matrix.trace_one, Fintype.card_fin]⟩
  have htr0 := congrArg Matrix.trace h0
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_zero, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at htr0
  have hdet1 : Fe.det = 1 := by nlinarith
  have hdev : (2 : ℝ) • B - B.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have h0' := h0; rw [hdet1, sub_self, mul_zero, zero_smul, add_zero] at h0'
    exact (smul_eq_zero.mp h0').resolve_left (by positivity)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hdev
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hdev
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hdev
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.zero_apply, smul_eq_mul,
    Matrix.trace_fin_two] at h00 h01 h10
  have hB00_nn : 0 ≤ B 0 0 := by
    change 0 ≤ (Fe * Feᵀ) 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    nlinarith [mul_self_nonneg (Fe 0 0), mul_self_nonneg (Fe 0 1)]
  have hdetB : B.det = 1 := by
    change (Fe * Feᵀ).det = 1; rw [Matrix.det_mul, Matrix.det_transpose, hdet1, mul_one]
  rw [Matrix.det_fin_two, show B 1 1 = B 0 0 by linarith, show B 0 1 = 0 by linarith,
    show B 1 0 = 0 by linarith] at hdetB
  have hB_one : Fe * Feᵀ = 1 := by
    change B = 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [show B 0 0 = 1 by nlinarith, show B 1 1 = B 0 0 by linarith,
        show B 0 1 = 0 by linarith, show B 1 0 = 0 by linarith]
  exact ⟨mul_eq_one_comm.mp hB_one, hdet1⟩

/-- Layerwise planar neo-Hookean strain-energy density on $(\Omega_g, \Omega_g^{\mathsf{c}})$. -/
noncomputable def bilayerNeoHookeanEnergy (Ωg : Set (EuclideanSpace ℝ (Fin 2)))
    (μg Kg μng Kng : ℝ) (X : EuclideanSpace ℝ (Fin 2)) (Fe : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  @ite _ (X ∈ Ωg) (Classical.propDecidable (X ∈ Ωg)) (neoHookeanEnergy μg Kg Fe)
    (neoHookeanEnergy μng Kng Fe)

/-- Evaluation of `bilayerNeoHookeanEnergy` on $\Omega_g$. -/
@[simp, grind =] lemma bilayerNeoHookeanEnergy_of_mem {Ωg : Set (EuclideanSpace ℝ (Fin 2))}
    (μg Kg μng Kng : ℝ) {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ Ωg)
    (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    bilayerNeoHookeanEnergy Ωg μg Kg μng Kng X Fe = neoHookeanEnergy μg Kg Fe := by
  classical simp [bilayerNeoHookeanEnergy, hX]

/-- Evaluation of `bilayerNeoHookeanEnergy` outside $\Omega_g$. -/
@[simp, grind =] lemma bilayerNeoHookeanEnergy_of_notMem {Ωg : Set (EuclideanSpace ℝ (Fin 2))}
    (μg Kg μng Kng : ℝ) {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∉ Ωg)
    (Fe : Matrix (Fin 2) (Fin 2) ℝ) :
    bilayerNeoHookeanEnergy Ωg μg Kg μng Kng X Fe = neoHookeanEnergy μng Kng Fe := by
  classical simp [bilayerNeoHookeanEnergy, hX]

/-- Under uniform isotropic growth $g I_2$, the dilation $\varphi(X) = g X$ has $F_e = I_2$, zero
energy, zero first Piola–Kirchhoff stress, and zero tensor divergence $\nabla_0 \cdot \Pi = 0$. -/
theorem homogeneousDilation_equilibrium_benchmark (μ K : ℝ) {g : ℝ} (hg : 0 < g)
    (X : EuclideanSpace ℝ (Fin 2)) :
    elasticDeformation (Matrix.deformationMatrix (fun Y : EuclideanSpace ℝ (Fin 2) ↦ g • Y) X)
        (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      neoHookeanEnergy μ K (elasticDeformation (Matrix.deformationMatrix
        (fun Y : EuclideanSpace ℝ (Fin 2) ↦ g • Y) X) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 0 ∧
      firstPiolaKirchhoff (neoHookeanEnergy μ K) (elasticDeformation (Matrix.deformationMatrix
        (fun Y : EuclideanSpace ℝ (Fin 2) ↦ g • Y) X) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
      tensorDivergence (fun Y ↦ firstPiolaKirchhoff (neoHookeanEnergy μ K) (elasticDeformation
        (Matrix.deformationMatrix (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g • Z) Y)
        (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))) X = 0 := by
  have hdetG : (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by simp [hg.ne']
  have hFe : ∀ Y : EuclideanSpace ℝ (Fin 2), elasticDeformation (Matrix.deformationMatrix
      (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g • Z) Y) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 :=
    fun Y ↦ by
      rw [deformationMatrix_smul, show (fun Z : EuclideanSpace ℝ (Fin 2) ↦ Z) = id from rfl,
        Matrix.deformationMatrix_id]
      simpa using elasticDeformation_mul_right (1 : Matrix (Fin 2) (Fin 2) ℝ) hdetG
  have hP0 : ∀ Y : EuclideanSpace ℝ (Fin 2), firstPiolaKirchhoff (neoHookeanEnergy μ K)
      (elasticDeformation (Matrix.deformationMatrix (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g • Z) Y)
        (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 :=
    fun Y ↦ by
      rw [hFe Y, firstPiolaKirchhoff, matrixGrad_neoHookeanEnergy μ K (by simp)]
      simp [Matrix.trace_one, Fintype.card_fin]
  refine ⟨hFe X, by simp [hFe X], hP0 X, ?_⟩; simp_rw [hP0]; exact tensorDivergence_const 0 X

end BilayerNeoHookean

end Papers.arxiv_2402_10923
