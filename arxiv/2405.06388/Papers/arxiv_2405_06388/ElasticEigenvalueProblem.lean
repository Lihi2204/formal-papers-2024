module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Tapio Helin,
   Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp, "Recovery
   of transversely-isotropic elastic material parameters in induction motor rotors",
   arXiv:2405.06388 (v1), https://arxiv.org/abs/2405.06388v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2405_06388.ConstitutiveModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotor Elastodynamic PDE, Variational Eigenvalue Problem, and Rigid-Body Modes

Formalizes the three-dimensional three-component linear elasticity eigenvalue model for an
unconstrained induction motor rotor under standard Lean axioms:

1. **Three-component rotor domain and piecewise Hooke law**: spatial partition
   $\Omega = \Omega_{\mathrm{c}} \cup \Omega_{\mathrm{s}} \cup \Omega_{\mathrm{r}} \subseteq
   \mathbb{R}^3$ into pairwise disjoint copper, structural steel, and transversely isotropic
   laminated core components, linearized strain
   $\bm{\varepsilon}(\mathbf{u}) = \tfrac{1}{2}(\nabla \mathbf{u} + \nabla \mathbf{u}^\top)$,
   piecewise Voigt stiffness field, and piecewise Hooke stress tensor.
2. **Elastodynamic PDE and time-harmonic eigenvalue reduction**: homogeneous Newton balance
   $\nabla \cdot \bm{\sigma} = \rho \partial_t^2 \mathbf{u}$ on $\Omega \times (0, T)$, strong
   eigenvalue equation $\Lambda \rho \mathbf{u} + \nabla \cdot \bm{\sigma} = \mathbf{0}$ with
   $\Lambda = \omega^2 \ge 0$, and bidirectional equivalences for both complex time-harmonic modes
   $\mathbf{u}(\mathbf{x}) e^{i \omega t}$ and real standing waves $\cos(\omega t)\mathbf{u}$.
3. **Weak variational formulation and Rayleigh spectral nonnegativity**: symmetric mass and elastic
   bilinear forms on $\Omega$, strong-to-weak integration-by-parts bridge for unconstrained modes,
   unit-mass-amplitude normalization, and Rayleigh quotient identity and nonnegativity.
4. **Six rigid-body zero-eigenvalue modes and 3D Killing–Korn characterization**: six-dimensional
   subspace of infinitesimal rigid motions $\mathbf{a} + \mathbf{W}\mathbf{x}$
   ($\mathbf{W}^\top = -\mathbf{W}$), parameter-independent zero strain/stress/eigenvalue,
   converse 3D zero-strain characterization on connected open sets for $C^2$ fields, and a concrete
   three-component cylindrical rotor instance.

## Main declarations

- `Papers.arxiv_2405_06388.Vec3`, `Papers.arxiv_2405_06388.RotorDomain`,
  `Papers.arxiv_2405_06388.RotorDomain.omega`,
  `Papers.arxiv_2405_06388.IsotropicComponentModuli`,
  `Papers.arxiv_2405_06388.IsotropicComponentModuli.IsWellPosed`,
  `Papers.arxiv_2405_06388.IsotropicComponentModuli.stiffnessVoigt`,
  `Papers.arxiv_2405_06388.strainField`, `Papers.arxiv_2405_06388.rotorVoigtStiffness`,
  `Papers.arxiv_2405_06388.posDef_rotorVoigtStiffness_of_mem_omega`,
  `Papers.arxiv_2405_06388.rotorStressField`.
- `Papers.arxiv_2405_06388.SatisfiesElastodynamics`,
  `Papers.arxiv_2405_06388.SatisfiesStrongEigenvalueProblem`,
  `Papers.arxiv_2405_06388.timeHarmonicDisplacement`,
  `Papers.arxiv_2405_06388.complexTensorDiv`,
  `Papers.arxiv_2405_06388.SatisfiesComplexElastodynamics`,
  `Papers.arxiv_2405_06388.deriv_two_timeHarmonicDisplacement`,
  `Papers.arxiv_2405_06388.satisfiesComplexElastodynamics_timeHarmonic_iff`,
  `Papers.arxiv_2405_06388.satisfiesElastodynamics_cos_smul_iff`.
- `Papers.arxiv_2405_06388.rotorMassBilin`, `Papers.arxiv_2405_06388.rotorElasticBilin`,
  `Papers.arxiv_2405_06388.IsWeakEigenmode`, `Papers.arxiv_2405_06388.HasUnitMassAmplitude`,
  `Papers.arxiv_2405_06388.frobenius_inner_rotorStressField_comm`,
  `Papers.arxiv_2405_06388.rotorElasticBilin_comm`,
  `Papers.arxiv_2405_06388.rotorMassBilin_comm`,
  `Papers.arxiv_2405_06388.frobenius_inner_rotorStressField_self_nonneg`,
  `Papers.arxiv_2405_06388.rotorElasticBilin_self_nonneg`,
  `Papers.arxiv_2405_06388.IsWeakEigenmode.eigenvalue_eq_rayleigh`,
  `Papers.arxiv_2405_06388.IsWeakEigenmode.eigenvalue_nonneg`,
  `Papers.arxiv_2405_06388.IsWeakEigenmode.eigenvalue_eq_elasticBilin_of_hasUnitMassAmplitude`,
  `Papers.arxiv_2405_06388.isWeakEigenmode_of_satisfiesStrongEigenvalueProblem`.
- `Papers.arxiv_2405_06388.skewMatrix3`, `Papers.arxiv_2405_06388.rigidDisplacement`,
  `Papers.arxiv_2405_06388.RigidBodySubspace`, `Papers.arxiv_2405_06388.rigidBodyLinearEquiv`,
  `Papers.arxiv_2405_06388.finrank_rigidBodySubspace`,
  `Papers.arxiv_2405_06388.satisfiesStrongEigenvalueProblem_zero_of_mem_rigidBodySubspace`,
  `Papers.arxiv_2405_06388.isWeakEigenmode_zero_top_of_mem_rigidBodySubspace`,
  `Papers.arxiv_2405_06388.strainField_eq_zero_on_iff_existsUnique_rigidBody`,
  `Papers.arxiv_2405_06388.concreteRotorDomain`, `Papers.arxiv_2405_06388.copperModuli`,
  `Papers.arxiv_2405_06388.steelModuli`,
  `Papers.arxiv_2405_06388.posDef_concreteRotorVoigtStiffness`.

## Source correspondence

- `ElectricEngine.tex` (`arXiv:2405.06388v1`, Section 2.1):
  three-component disjoint rotor decomposition
  $\Omega = \Omega_{\mathrm{c}} \cup \Omega_{\mathrm{s}} \cup \Omega_{\mathrm{r}}$, homogeneous
  Newton elastodynamic balance (Eq. (2.1)), piecewise Hooke constitutive law (Eq. (2.2)),
  linearized kinematic strain tensor (Eq. (2.3)), time-harmonic reduction $\mathbf{u}(\mathbf{x})
  e^{i \omega t}$ to the strong eigenvalue problem (Eq. (2.4)) with $\Lambda = \omega^2$,
  unconstrained three-dimensional rigid-body zero-eigenvalue modes of dimension six, weak
  variational formulation, and unit-amplitude eigenmode normalization.
- `ElectricEngine.tex` (`arXiv:2405.06388v1`, Section 2.3):
  assignment of structural steel, copper, and five-parameter transversely isotropic material
  properties on the three rotor components and parameter-independence of the six zero eigenvalues
  associated with rigid motions.

## Formalization Notes

- `SatisfiesElastodynamics`, `SatisfiesComplexElastodynamics`, and
  `SatisfiesStrongEigenvalueProblem` include explicit spatial and second-order temporal
  differentiability hypotheses on $\Omega$ and $\Omega \times (0, T)$ so that discontinuous
  fields cannot satisfy the PDEs via `fderiv = 0` / `deriv = 0` totalizations.
- Stiffness-based nonnegativity theorems (`posSemidef_rotorVoigtStiffness`,
  `frobenius_inner_rotorStressField_self_nonneg`, `rotorElasticBilin_self_nonneg`,
  `IsWeakEigenmode.eigenvalue_nonneg`, and
  `IsWeakEigenmode.eigenvalue_eq_elasticBilin_of_hasUnitMassAmplitude`) require
  `SatisfiesStrictPaperConstraint p` so that the compliance matrix is invertible and
  `transIsoStiffnessVoigt p` avoids singular `Matrix.inv = 0` totalizations.
-/

public section

namespace Papers.arxiv_2405_06388

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Three-dimensional Euclidean position and displacement vector space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Three-Component Rotor Domain and Piecewise Hooke Constitutive Field -/

section RotorDomainAndHooke

/-- Spatial decomposition of a three-dimensional rotor domain
$\Omega = \Omega_{\mathrm{c}} \cup \Omega_{\mathrm{s}} \cup \Omega_{\mathrm{r}} \subseteq
\mathbb{R}^3$ into pairwise disjoint copper, structural steel, and laminated core components. -/
@[ext]
structure RotorDomain where
  /-- Copper component $\Omega_{\mathrm{c}}$ (end rings and rotor bars). -/
  omegaC : Set Vec3
  /-- Structural steel component $\Omega_{\mathrm{s}}$ (shaft and end plates). -/
  omegaS : Set Vec3
  /-- Transversely isotropic laminated core component $\Omega_{\mathrm{r}}$. -/
  omegaR : Set Vec3
  /-- Copper and steel components are disjoint. -/
  disjoint_cs : Disjoint omegaC omegaS
  /-- Copper and laminated core components are disjoint. -/
  disjoint_cr : Disjoint omegaC omegaR
  /-- Steel and laminated core components are disjoint. -/
  disjoint_sr : Disjoint omegaS omegaR

/-- Total spatial rotor domain
$\Omega = \Omega_{\mathrm{c}} \cup \Omega_{\mathrm{s}} \cup \Omega_{\mathrm{r}}$. -/
def RotorDomain.omega (D : RotorDomain) : Set Vec3 := D.omegaC ∪ D.omegaS ∪ D.omegaR

theorem RotorDomain.omega_def (D : RotorDomain) : D.omega = D.omegaC ∪ D.omegaS ∪ D.omegaR := by rfl

@[simp, grind =]
theorem RotorDomain.mem_omega_iff {D : RotorDomain} {x : Vec3} :
    x ∈ D.omega ↔ (x ∈ D.omegaC ∨ x ∈ D.omegaS) ∨ x ∈ D.omegaR := Iff.rfl

theorem RotorDomain.isOpen_omega {D : RotorDomain} (hC : IsOpen D.omegaC) (hS : IsOpen D.omegaS)
    (hR : IsOpen D.omegaR) : IsOpen D.omega := (hC.union hS).union hR

/-- Isotropic elastic parameters $(E, \nu)$ of a homogeneous rotor component (copper or steel). -/
@[ext]
structure IsotropicComponentModuli where
  /-- Young's modulus $E$. -/
  E : ℝ
  /-- Poisson ratio $\nu$. -/
  ν : ℝ

/-- Thermodynamic positive-definiteness condition $E > 0$ and $-1 < \nu < 1 / 2$. -/
def IsotropicComponentModuli.IsWellPosed (m : IsotropicComponentModuli) : Prop :=
  0 < m.E ∧ -1 < m.ν ∧ m.ν < 1 / 2

theorem IsotropicComponentModuli.isWellPosed_def (m : IsotropicComponentModuli) :
    m.IsWellPosed = (0 < m.E ∧ -1 < m.ν ∧ m.ν < 1 / 2) := by rfl

@[simp, grind =]
theorem IsotropicComponentModuli.isWellPosed_iff {m : IsotropicComponentModuli} :
    m.IsWellPosed ↔ 0 < m.E ∧ -1 < m.ν ∧ m.ν < 1 / 2 := Iff.rfl

/-- Isotropic `6 × 6` Voigt stiffness matrix `(isotropicComplianceVoigt m.E m.ν)⁻¹`. -/
noncomputable def IsotropicComponentModuli.stiffnessVoigt (m : IsotropicComponentModuli) :
    Matrix (Fin 6) (Fin 6) ℝ := (isotropicComplianceVoigt m.E m.ν)⁻¹

theorem IsotropicComponentModuli.stiffnessVoigt_def (m : IsotropicComponentModuli) :
    m.stiffnessVoigt = (isotropicComplianceVoigt m.E m.ν)⁻¹ := by rfl

@[simp]
theorem IsotropicComponentModuli.isSymm_stiffnessVoigt (m : IsotropicComponentModuli) :
    m.stiffnessVoigt.IsSymm := (isSymm_isotropicComplianceVoigt m.E m.ν).inv

/-- Strict positive definiteness of `m.stiffnessVoigt` when `m.IsWellPosed` holds. -/
theorem IsotropicComponentModuli.IsWellPosed.posDef_stiffnessVoigt {m : IsotropicComponentModuli}
    (hm : m.IsWellPosed) : m.stiffnessVoigt.PosDef :=
  (posDef_isotropicComplianceVoigt_iff.mpr hm).inv

theorem IsotropicComponentModuli.IsWellPosed.posSemidef_stiffnessVoigt
    {m : IsotropicComponentModuli} (hm : m.IsWellPosed) : m.stiffnessVoigt.PosSemidef :=
  hm.posDef_stiffnessVoigt.posSemidef

/-- Linearized infinitesimal strain tensor field
$\bm{\varepsilon}(\mathbf{u})(\mathbf{x}) = \tfrac{1}{2}(\nabla \mathbf{u}(\mathbf{x}) +
\nabla \mathbf{u}(\mathbf{x})^\top)$ of a 3D displacement field `u`. -/
noncomputable def strainField (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem strainField_def (u : Vec3 → Vec3) (x : Vec3) :
    strainField u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

@[simp]
theorem isSymm_strainField (u : Vec3 → Vec3) (x : Vec3) : (strainField u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

@[simp, grind =]
theorem strainField_zero (x : Vec3) : strainField (0 : Vec3 → Vec3) x = 0 := by
  have hf : fderiv ℝ (0 : Vec3 → Vec3) x = 0 := by simp
  have hdef : Matrix.deformationMatrix (0 : Vec3 → Vec3) x = 0 := by
    rw [Matrix.deformationMatrix_def, hf]; exact map_zero _
  rw [strainField_def, hdef, Matrix.infinitesimalStrain_zero]

/-- Additivity of `strainField` for displacement fields differentiable at `x`. -/
theorem strainField_add {u v : Vec3 → Vec3} {x : Vec3} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) : strainField (u + v) x = strainField u x + strainField v x := by
  have hdef : Matrix.deformationMatrix (u + v) x =
      Matrix.deformationMatrix u x + Matrix.deformationMatrix v x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
  rw [strainField_def, strainField_def, strainField_def, hdef, Matrix.infinitesimalStrain_add]

/-- Scalar homogeneity of `strainField` for a displacement field differentiable at `x`. -/
theorem strainField_smul {u : Vec3 → Vec3} {x : Vec3} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    strainField (c • u) x = c • strainField u x := by
  have hdef : Matrix.deformationMatrix (c • u) x = c • Matrix.deformationMatrix u x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      (hu.hasFDerivAt.const_smul c).fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rw [strainField_def, strainField_def, hdef]
  ext i j; simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Piecewise `6 × 6` Voigt stiffness matrix field on the three-component rotor domain `D`. -/
noncomputable def rotorVoigtStiffness (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (x : Vec3) : Matrix (Fin 6) (Fin 6) ℝ := by
  classical
  exact if x ∈ D.omegaC then copper.stiffnessVoigt
    else if x ∈ D.omegaS then steel.stiffnessVoigt
    else if x ∈ D.omegaR then transIsoStiffnessVoigt p else 0

/-- Exact evaluation of `rotorVoigtStiffness` on the copper component $\Omega_{\mathrm{c}}$. -/
@[simp, grind =]
theorem rotorVoigtStiffness_of_mem_omegaC {D : RotorDomain}
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {x : Vec3} (hx : x ∈ D.omegaC) :
    rotorVoigtStiffness D copper steel p x = copper.stiffnessVoigt := by
  classical
  unfold rotorVoigtStiffness; simp [hx]

/-- Exact evaluation of `rotorVoigtStiffness` on the steel component $\Omega_{\mathrm{s}}$. -/
@[simp, grind =]
theorem rotorVoigtStiffness_of_mem_omegaS {D : RotorDomain}
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {x : Vec3} (hx : x ∈ D.omegaS) :
    rotorVoigtStiffness D copper steel p x = steel.stiffnessVoigt := by
  classical
  have hnotC : x ∉ D.omegaC := Set.disjoint_right.mp D.disjoint_cs hx
  unfold rotorVoigtStiffness; simp [hnotC, hx]

/-- Exact evaluation of `rotorVoigtStiffness` on the laminated rotor core $\Omega_{\mathrm{r}}$. -/
@[simp, grind =]
theorem rotorVoigtStiffness_of_mem_omegaR {D : RotorDomain}
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {x : Vec3} (hx : x ∈ D.omegaR) :
    rotorVoigtStiffness D copper steel p x = transIsoStiffnessVoigt p := by
  classical
  have hnotC : x ∉ D.omegaC := Set.disjoint_right.mp D.disjoint_cr hx
  have hnotS : x ∉ D.omegaS := Set.disjoint_right.mp D.disjoint_sr hx
  unfold rotorVoigtStiffness; simp [hnotC, hnotS, hx]

/-- Outside the rotor domain $\Omega$, `rotorVoigtStiffness` evaluates to `0`. -/
@[simp, grind =]
theorem rotorVoigtStiffness_of_notMem_omega {D : RotorDomain}
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {x : Vec3} (hx : x ∉ D.omega) :
    rotorVoigtStiffness D copper steel p x = 0 := by
  classical
  rw [RotorDomain.mem_omega_iff] at hx; push Not at hx
  unfold rotorVoigtStiffness; simp [hx.1.1, hx.1.2, hx.2]

@[simp]
theorem isSymm_rotorVoigtStiffness (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (x : Vec3) : (rotorVoigtStiffness D copper steel p x).IsSymm := by
  classical
  by_cases hx : x ∈ D.omega
  · rcases hx with (hxC | hxS) | hxR
    · rw [rotorVoigtStiffness_of_mem_omegaC copper steel p hxC]
      exact copper.isSymm_stiffnessVoigt
    · rw [rotorVoigtStiffness_of_mem_omegaS copper steel p hxS]
      exact steel.isSymm_stiffnessVoigt
    · rw [rotorVoigtStiffness_of_mem_omegaR copper steel p hxR, transIsoStiffnessVoigt_def]
      exact (isSymm_transIsoComplianceVoigt p).inv
  · rw [rotorVoigtStiffness_of_notMem_omega copper steel p hx]; exact isSymm_zero

/-- Strict positive definiteness of `rotorVoigtStiffness` at every point $x \in \Omega$ when
copper and steel are well-posed and `HasPositiveModuli p`, `SatisfiesStrictPaperConstraint p`
hold. -/
theorem posDef_rotorVoigtStiffness_of_mem_omega {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} (hc : copper.IsWellPosed)
    (hs : steel.IsWellPosed) (hp : HasPositiveModuli p) (hcon : SatisfiesStrictPaperConstraint p)
    {x : Vec3} (hx : x ∈ D.omega) : (rotorVoigtStiffness D copper steel p x).PosDef := by
  rcases hx with (hxC | hxS) | hxR
  · rw [rotorVoigtStiffness_of_mem_omegaC copper steel p hxC]; exact hc.posDef_stiffnessVoigt
  · rw [rotorVoigtStiffness_of_mem_omegaS copper steel p hxS]; exact hs.posDef_stiffnessVoigt
  · rw [rotorVoigtStiffness_of_mem_omegaR copper steel p hxR]
    exact posDef_transIsoStiffnessVoigt_of_satisfiesStrictPaperConstraint hp hcon

/-- Positive semidefiniteness of `rotorVoigtStiffness` everywhere on $\mathbb{R}^3$ under
`copper.IsWellPosed`, `steel.IsWellPosed`, `HasPositiveModuli p`, and
`SatisfiesStrictPaperConstraint p`. -/
theorem posSemidef_rotorVoigtStiffness (D : RotorDomain) {copper steel : IsotropicComponentModuli}
    {p : TransIsoParams} (hc : copper.IsWellPosed) (hs : steel.IsWellPosed)
    (hp : HasPositiveModuli p) (hcon : SatisfiesStrictPaperConstraint p) (x : Vec3) :
    (rotorVoigtStiffness D copper steel p x).PosSemidef := by
  classical
  by_cases hx : x ∈ D.omega
  · exact (posDef_rotorVoigtStiffness_of_mem_omega hc hs hp hcon hx).posSemidef
  · rw [rotorVoigtStiffness_of_notMem_omega copper steel p hx]; exact PosSemidef.zero

/-- Piecewise Hooke Cauchy stress tensor field
$\bm{\sigma}(\mathbf{u})(\mathbf{x}) =
\mathbf{C}(\mathbf{x}) \bm{\varepsilon}(\mathbf{u})(\mathbf{x})$. -/
noncomputable def rotorStressField (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  applyVoigtOperator (rotorVoigtStiffness D copper steel p x) (strainField u x)

theorem rotorStressField_def (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u : Vec3 → Vec3) (x : Vec3) :
    rotorStressField D copper steel p u x =
      applyVoigtOperator (rotorVoigtStiffness D copper steel p x) (strainField u x) := by rfl

@[simp]
theorem isSymm_rotorStressField (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u : Vec3 → Vec3) (x : Vec3) :
    (rotorStressField D copper steel p u x).IsSymm :=
  isSymm_applyVoigtOperator (rotorVoigtStiffness D copper steel p x) (strainField u x)

@[simp, grind =]
theorem rotorStressField_zero (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (x : Vec3) : rotorStressField D copper steel p 0 x = 0 := by
  rw [rotorStressField_def D, strainField_zero, applyVoigtOperator_zero]

theorem rotorStressField_add (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) {u v : Vec3 → Vec3} {x : Vec3} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    rotorStressField D copper steel p (u + v) x =
      rotorStressField D copper steel p u x + rotorStressField D copper steel p v x := by
  rw [rotorStressField_def D, strainField_add hu hv, applyVoigtOperator_add,
    ← rotorStressField_def, ← rotorStressField_def]

theorem rotorStressField_smul (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) {u : Vec3 → Vec3} {x : Vec3} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    rotorStressField D copper steel p (c • u) x = c • rotorStressField D copper steel p u x := by
  rw [rotorStressField_def D, strainField_smul c hu, applyVoigtOperator_smul,
    ← rotorStressField_def]

end RotorDomainAndHooke

/-! ### 2. Elastodynamic PDE and Time-Harmonic Eigenvalue Reduction -/

section ElastodynamicsAndTimeHarmonic

private lemma toEuclideanLin_single_fin3 (W : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (W.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i = W i j := by
  change (W.mulVec (EuclideanSpace.single j (1 : ℝ))) i = W i j
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj; simp [EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Strong-form homogeneous elastodynamic equation
$\nabla \cdot \bm{\sigma} = \rho \partial_t^2 \mathbf{u}$ on $\Omega \times (0, T)$, requiring
spatial differentiability of displacement and stress and second-order time differentiability on
$\Omega \times (0, T)$. -/
def SatisfiesElastodynamics (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (T : ℝ) (U : Vec3 → ℝ → Vec3) : Prop :=
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U z t) x) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i j : Fin 3,
    DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y i j) x) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ U x τ) s) t) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
    Elasticity.tensorDiv (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y) x =
      ρ x • deriv (fun s ↦ deriv (fun τ ↦ U x τ) s) t)

theorem satisfiesElastodynamics_def (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (T : ℝ) (U : Vec3 → ℝ → Vec3) :
    SatisfiesElastodynamics D copper steel p ρ T U =
      ((∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U z t) x) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y i j) x) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ U x τ) s) t) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
        Elasticity.tensorDiv (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y) x =
          ρ x • deriv (fun s ↦ deriv (fun τ ↦ U x τ) s) t)) := by rfl

theorem satisfiesElastodynamics_iff {D : RotorDomain} {copper steel : IsotropicComponentModuli}
    {p : TransIsoParams} {ρ : Vec3 → ℝ} {T : ℝ} {U : Vec3 → ℝ → Vec3} :
    SatisfiesElastodynamics D copper steel p ρ T U ↔
      ((∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U z t) x) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y i j) x) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ U x τ) s) t) ∧
      (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T,
        Elasticity.tensorDiv (fun y ↦ rotorStressField D copper steel p (fun z ↦ U z t) y) x =
          ρ x • deriv (fun s ↦ deriv (fun τ ↦ U x τ) s) t)) := Iff.rfl

/-- Strong-form linear elasticity eigenvalue equation
$\Lambda \rho \mathbf{u} + \nabla \cdot \bm{\sigma}(\mathbf{u}) = \mathbf{0}$ on $\Omega$,
requiring spatial differentiability of `u` and the Cauchy stress entries on $\Omega$. -/
def SatisfiesStrongEigenvalueProblem (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (Λ : ℝ) (u : Vec3 → Vec3) : Prop :=
  (∀ x ∈ D.omega, DifferentiableAt ℝ u x) ∧
  (∀ x ∈ D.omega, ∀ i j : Fin 3,
    DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x) ∧
  (∀ x ∈ D.omega,
    (Λ * ρ x) • u x + Elasticity.tensorDiv (rotorStressField D copper steel p u) x = 0)

theorem satisfiesStrongEigenvalueProblem_def (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (ρ : Vec3 → ℝ) (Λ : ℝ)
    (u : Vec3 → Vec3) :
    SatisfiesStrongEigenvalueProblem D copper steel p ρ Λ u =
      ((∀ x ∈ D.omega, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ D.omega, ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x) ∧
      (∀ x ∈ D.omega,
        (Λ * ρ x) • u x + Elasticity.tensorDiv (rotorStressField D copper steel p u) x = 0))
    := by rfl

theorem satisfiesStrongEigenvalueProblem_iff {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ} {Λ : ℝ}
    {u : Vec3 → Vec3} :
    SatisfiesStrongEigenvalueProblem D copper steel p ρ Λ u ↔
      ((∀ x ∈ D.omega, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ D.omega, ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x) ∧
      (∀ x ∈ D.omega,
        (Λ * ρ x) • u x + Elasticity.tensorDiv (rotorStressField D copper steel p u) x = 0)) :=
  Iff.rfl

/-- Complex time-harmonic displacement ansatz
$\tilde{u}_i(\mathbf{x}, t) = u_i(\mathbf{x}) e^{i \omega t}$. -/
noncomputable def timeHarmonicDisplacement (u : Vec3 → Vec3) (ω : ℝ) (x : Vec3) (t : ℝ) :
    Fin 3 → ℂ := fun i ↦ (u x i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

theorem timeHarmonicDisplacement_def (u : Vec3 → Vec3) (ω : ℝ) (x : Vec3) (t : ℝ) :
    timeHarmonicDisplacement u ω x t =
      fun i ↦ (u x i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =]
theorem timeHarmonicDisplacement_apply (u : Vec3 → Vec3) (ω : ℝ) (x : Vec3) (t : ℝ) (i : Fin 3) :
    timeHarmonicDisplacement u ω x t i =
      (u x i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

/-- Complexified linearized spatial strain tensor of a complex 3D displacement field `ũ`. -/
noncomputable def complexStrainField (ũ : Vec3 → Fin 3 → ℂ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ ũ y i) x (EuclideanSpace.single j (1 : ℝ)) +
      fderiv ℝ (fun y ↦ ũ y j) x (EuclideanSpace.single i (1 : ℝ)))

theorem complexStrainField_def (ũ : Vec3 → Fin 3 → ℂ) (x : Vec3) :
    complexStrainField ũ x = Matrix.of fun i j ↦
      (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ ũ y i) x (EuclideanSpace.single j (1 : ℝ)) +
        fderiv ℝ (fun y ↦ ũ y j) x (EuclideanSpace.single i (1 : ℝ))) := by rfl

/-- Complexified `6 × 6` Voigt operator acting on a `3 × 3` complex tensor. -/
def applyComplexVoigtOperator (M : Matrix (Fin 6) (Fin 6) ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let w : Fin 6 → ℂ := (M.map Complex.ofReal) *ᵥ ![E 0 0, E 1 1, E 2 2, E 1 2, E 0 2, E 0 1]
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => w 0 | 0, 1 => w 5 | 0, 2 => w 4
    | 1, 0 => w 5 | 1, 1 => w 1 | 1, 2 => w 3
    | 2, 0 => w 4 | 2, 1 => w 3 | 2, 2 => w 2

/-- Complexified Hooke Cauchy stress field on the three-component rotor domain. -/
noncomputable def complexRotorStressField (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (ũ : Vec3 → Fin 3 → ℂ)
    (x : Vec3) : Matrix (Fin 3) (Fin 3) ℂ :=
  applyComplexVoigtOperator (rotorVoigtStiffness D copper steel p x) (complexStrainField ũ x)

/-- Row-wise spatial divergence of a complex `3 × 3` tensor field on $\mathbb{R}^3$. -/
noncomputable def complexTensorDiv (S : Vec3 → Matrix (Fin 3) (Fin 3) ℂ) (x : Vec3) : Fin 3 → ℂ :=
  fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j (1 : ℝ))

theorem complexTensorDiv_def (S : Vec3 → Matrix (Fin 3) (Fin 3) ℂ) (x : Vec3) :
    complexTensorDiv S x =
      fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j (1 : ℝ)) := by rfl

@[simp, grind =]
theorem complexTensorDiv_apply (S : Vec3 → Matrix (Fin 3) (Fin 3) ℂ) (x : Vec3) (i : Fin 3) :
    complexTensorDiv S x i =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Complexified homogeneous Newton elastodynamic equation
$\nabla \cdot \tilde{\bm{\sigma}} = \rho \partial_t^2 \tilde{\mathbf{u}}$ on
$\Omega \times (0, T)$, requiring spatial differentiability of displacement and complex stress
and second-order time differentiability on $\Omega \times (0, T)$. -/
def SatisfiesComplexElastodynamics (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (T : ℝ) (Ũ : Vec3 → ℝ → Fin 3 → ℂ) : Prop :=
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin 3,
    DifferentiableAt ℝ (fun z ↦ Ũ z t i) x) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i j : Fin 3,
    DifferentiableAt ℝ
      (fun y ↦ complexRotorStressField D copper steel p (fun z ↦ Ũ z t) y i j) x) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin 3,
    DifferentiableAt ℝ (fun τ ↦ Ũ x τ i) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ Ũ x τ i) s) t) ∧
  (∀ x ∈ D.omega, ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin 3,
    complexTensorDiv (fun y ↦ complexRotorStressField D copper steel p (fun z ↦ Ũ z t) y) x i =
      (ρ x : ℂ) * deriv (fun s ↦ deriv (fun τ ↦ Ũ x τ i) s) t)

private lemma hasDerivAt_cexp_i_omega (ω t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have hlin := h1.const_mul (Complex.I * (ω : ℂ))
  rw [Complex.ofReal_one, mul_one] at hlin; exact hlin.cexp

/-- Exact second time derivative
$\partial_t^2 (u_i(\mathbf{x}) e^{i \omega t}) = -\omega^2 u_i(\mathbf{x}) e^{i \omega t}$. -/
theorem deriv_two_timeHarmonicDisplacement (u : Vec3 → Vec3) (ω : ℝ) (x : Vec3) (t : ℝ)
    (i : Fin 3) :
    deriv (fun s ↦ deriv (fun τ ↦ timeHarmonicDisplacement u ω x τ i) s) t =
      -((ω ^ 2 : ℝ) : ℂ) * timeHarmonicDisplacement u ω x t i := by
  have hd1 : ∀ s : ℝ, deriv (fun τ ↦ timeHarmonicDisplacement u ω x τ i) s =
      ((u x i : ℂ) * (Complex.I * (ω : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) := fun s ↦ by
    have h := (hasDerivAt_cexp_i_omega ω s).const_mul (u x i : ℂ)
    simpa [timeHarmonicDisplacement_def, mul_assoc, mul_left_comm, mul_comm] using h.deriv
  simp_rw [hd1]
  have hd2 := (hasDerivAt_cexp_i_omega ω t).const_mul ((u x i : ℂ) * (Complex.I * (ω : ℂ)))
  rw [hd2.deriv, timeHarmonicDisplacement_apply]; push_cast
  calc (u x i : ℂ) * (Complex.I * (ω : ℂ)) *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ)))
      = (Complex.I ^ 2) * (ω : ℂ) ^ 2 *
          ((u x i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by ring
    _ = -((ω : ℂ) ^ 2) * ((u x i : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
          rw [Complex.I_sq]; ring

private lemma fderiv_ofReal_mul_const {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x)
    (c : ℂ) (v : Vec3) : fderiv ℝ (fun y ↦ (f y : ℂ) * c) x v = (fderiv ℝ f x v : ℂ) * c := by
  have hc : HasFDerivAt (fun y ↦ (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hfun : (fun y ↦ (f y : ℂ) * c) = c • fun y ↦ (f y : ℂ) := funext fun y ↦ mul_comm _ c
  rw [hfun, (hc.const_smul c).fderiv]; simp [mul_comm]

private lemma deformationMatrix_apply_eq_fderiv_fin3 {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    Matrix.deformationMatrix u x i j =
      fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hproj : HasFDerivAt (fun y ↦ u y i) ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply]
  change Matrix.deformationMatrix u x i j = (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i
  rw [← Matrix.deformationMatrix_mulVec, toEuclideanLin_single_fin3]

private lemma complexRotorStressField_timeHarmonic (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {u : Vec3 → Vec3}
    (hu : Differentiable ℝ u) (ω : ℝ) (y : Vec3) (t : ℝ) (i j : Fin 3) :
    complexRotorStressField D copper steel p (fun z ↦ timeHarmonicDisplacement u ω z t) y i j =
      (rotorStressField D copper steel p u y i j : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  set e := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hstrain : ∀ a b : Fin 3,
      complexStrainField (fun z ↦ timeHarmonicDisplacement u ω z t) y a b =
        (strainField u y a b : ℂ) * e := fun a b ↦ by
    have ha : DifferentiableAt ℝ (fun z ↦ u z a) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp y (hu y).hasFDerivAt).differentiableAt
    have hb : DifferentiableAt ℝ (fun z ↦ u z b) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp y (hu y).hasFDerivAt).differentiableAt
    rw [complexStrainField_def, Matrix.of_apply]; simp_rw [timeHarmonicDisplacement_apply]
    rw [fderiv_ofReal_mul_const ha e, fderiv_ofReal_mul_const hb e,
      ← deformationMatrix_apply_eq_fderiv_fin3 (hu y) a b,
      ← deformationMatrix_apply_eq_fderiv_fin3 (hu y) b a,
      strainField_def, Matrix.infinitesimalStrain_apply]; push_cast; ring
  unfold complexRotorStressField applyComplexVoigtOperator
  rw [rotorStressField_def, applyVoigtOperator_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Elasticity.voigtToMatrix_def, Elasticity.voigtVec_def, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply, hstrain,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue] <;> push_cast <;> ring

/-- **Complex Time-Harmonic Eigenvalue Reduction**: for a differentiable spatial mode `u` with
differentiable stress entries on $\Omega$, angular frequency $\omega \in \mathbb{R}$, and $T > 0$,
$\mathbf{u}(\mathbf{x}) e^{i \omega t}$ satisfies `SatisfiesComplexElastodynamics` on
$\Omega \times (0, T)$ iff `u` solves `SatisfiesStrongEigenvalueProblem` ($\Lambda = \omega^2$). -/
theorem satisfiesComplexElastodynamics_timeHarmonic_iff
    {D : RotorDomain} {copper steel : IsotropicComponentModuli} {p : TransIsoParams}
    {ρ : Vec3 → ℝ} {T : ℝ} (hT : 0 < T) (ω : ℝ) {u : Vec3 → Vec3} (hu : Differentiable ℝ u)
    (hσ : ∀ x ∈ D.omega, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x) :
    SatisfiesComplexElastodynamics D copper steel p ρ T (timeHarmonicDisplacement u ω) ↔
      SatisfiesStrongEigenvalueProblem D copper steel p ρ (ω ^ 2) u := by
  have hdiv : ∀ x ∈ D.omega, ∀ t : ℝ, ∀ i : Fin 3,
      complexTensorDiv
        (fun y ↦ complexRotorStressField D copper steel p
          (fun z ↦ timeHarmonicDisplacement u ω z t) y) x i =
        (Elasticity.tensorDiv (rotorStressField D copper steel p u) x i : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := fun x hx t i ↦ by
    rw [complexTensorDiv_apply, Elasticity.tensorDiv_apply]
    simp_rw [complexRotorStressField_timeHarmonic D copper steel p hu ω _ t i]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ fderiv_ofReal_mul_const (hσ x hx i j) _ _
  constructor
  · intro hpde
    refine ⟨fun x _ ↦ hu x, hσ, fun x hx ↦ ?_⟩
    have ht : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
    ext i
    have hi := hpde.2.2.2 x hx (T / 2) ht i
    rw [hdiv x hx (T / 2) i, deriv_two_timeHarmonicDisplacement,
      timeHarmonicDisplacement_apply] at hi
    have hexp : Complex.exp (Complex.I * (ω : ℂ) * ((T / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hmul : (((ω ^ 2 * ρ x) * u x i +
        Elasticity.tensorDiv (rotorStressField D copper steel p u) x i : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((T / 2 : ℝ) : ℂ)) = 0 := by
      push_cast at hi ⊢; linear_combination hi
    have hreal : (ω ^ 2 * ρ x) * u x i +
        Elasticity.tensorDiv (rotorStressField D copper steel p u) x i = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hexp)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hreal
  · intro heig
    refine ⟨fun x _ t _ i ↦ ?_, fun x hx t _ i j ↦ ?_, fun x _ t _ i ↦ ?_, fun x hx t _ i ↦ ?_⟩
    · have hui : DifferentiableAt ℝ (fun z ↦ u z i) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hu x).hasFDerivAt).differentiableAt
      exact (Complex.ofRealCLM.differentiableAt.comp x hui).mul (differentiableAt_const _)
    · simp_rw [complexRotorStressField_timeHarmonic D copper steel p hu ω _ t i j]
      exact (Complex.ofRealCLM.differentiableAt.comp x (hσ x hx i j)).mul (differentiableAt_const _)
    · have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ timeHarmonicDisplacement u ω x τ i)
          ((u x i : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * (Complex.I * (ω : ℂ))))
          s := fun s ↦ by
        simp_rw [timeHarmonicDisplacement_apply]
        exact (hasDerivAt_cexp_i_omega ω s).const_mul (u x i : ℂ)
      refine ⟨(hd1 t).differentiableAt, ?_⟩
      have hderiv_eq : (fun s : ℝ ↦ deriv (fun τ ↦ timeHarmonicDisplacement u ω x τ i) s) =
          fun s : ℝ ↦ (u x i : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) *
            (Complex.I * (ω : ℂ))) := funext fun s ↦ (hd1 s).deriv
      rw [hderiv_eq]
      exact (((hasDerivAt_cexp_i_omega ω t).mul_const (Complex.I * (ω : ℂ))).const_mul
        (u x i : ℂ)).differentiableAt
    · rw [hdiv x hx t i, deriv_two_timeHarmonicDisplacement, timeHarmonicDisplacement_apply]
      have hi : (ω ^ 2 * ρ x) * u x i +
          Elasticity.tensorDiv (rotorStressField D copper steel p u) x i = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrFun (congrArg (·.ofLp) (heig.2.2 x hx)) i
      have hdiv_eq : Elasticity.tensorDiv (rotorStressField D copper steel p u) x i =
          -(ω ^ 2 * ρ x * u x i) := by linarith
      rw [hdiv_eq]; push_cast; ring

/-- Second time derivative of the real standing wave $\cos(\omega t) \mathbf{u}(\mathbf{x})$. -/
theorem deriv_two_cos_smul (u : Vec3 → Vec3) (ω : ℝ) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ deriv (fun τ ↦ Real.cos (ω * τ) • u x) s) t =
      (-(ω ^ 2 * Real.cos (ω * t))) • u x := by
  have hd1 : ∀ s : ℝ, deriv (fun τ ↦ Real.cos (ω * τ) • u x) s =
      (-ω * Real.sin (ω * s)) • u x := fun s ↦ by
    have hinner : HasDerivAt (fun τ : ℝ ↦ ω * τ) (ω * 1) s := (hasDerivAt_id s).const_mul ω
    rw [mul_one] at hinner
    have hsmul := ((Real.hasDerivAt_cos (ω * s)).comp s hinner).smul_const (u x)
    have heq : -Real.sin (ω * s) * ω = -ω * Real.sin (ω * s) := by ring
    rw [heq] at hsmul; exact hsmul.deriv
  simp_rw [hd1]
  have hinner : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
  rw [mul_one] at hinner
  have hsmul := (((Real.hasDerivAt_sin (ω * t)).comp t hinner).const_mul (-ω)).smul_const (u x)
  have heq : -ω * (Real.cos (ω * t) * ω) = -(ω ^ 2 * Real.cos (ω * t)) := by ring
  rw [heq] at hsmul; exact hsmul.deriv

private lemma exists_mem_Ioo_cos_mul_ne_zero {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    ∃ t ∈ Set.Ioo 0 T, Real.cos (ω * t) ≠ 0 := by
  by_cases hω : ω = 0
  · exact ⟨T / 2, ⟨by linarith, by linarith⟩, by simp [hω]⟩
  · have hω_abs : 0 < |ω| := abs_pos.mpr hω
    have hpi : 0 < Real.pi := Real.pi_pos
    let t₀ : ℝ := min (T / 2) (Real.pi / (4 * |ω|))
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by positivity)
    have ht₀_lt : t₀ < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have habs : |ω * t₀| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_of_pos ht₀_pos]
      calc |ω| * t₀ ≤ |ω| * (Real.pi / (4 * |ω|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hω_abs.le
        _ = Real.pi / 4 := by field_simp [hω_abs.ne']
    have hmem : ω * t₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
    exact ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, (Real.cos_pos_of_mem_Ioo hmem).ne'⟩

/-- **Real Standing-Wave Eigenvalue Reduction**: for differentiable `u` with differentiable stress
entries on $\Omega$, $\omega \in \mathbb{R}$, and $T > 0$, $\cos(\omega t)\mathbf{u}(\mathbf{x})$
satisfies `SatisfiesElastodynamics` on $\Omega \times (0, T)$ iff `u` solves
`SatisfiesStrongEigenvalueProblem` with $\Lambda = \omega^2$. -/
theorem satisfiesElastodynamics_cos_smul_iff
    {D : RotorDomain} {copper steel : IsotropicComponentModuli} {p : TransIsoParams}
    {ρ : Vec3 → ℝ} {T : ℝ} (hT : 0 < T) (ω : ℝ) {u : Vec3 → Vec3} (hu : Differentiable ℝ u)
    (hσ : ∀ x ∈ D.omega, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x) :
    SatisfiesElastodynamics D copper steel p ρ T (fun x t ↦ Real.cos (ω * t) • u x) ↔
      SatisfiesStrongEigenvalueProblem D copper steel p ρ (ω ^ 2) u := by
  have hdiv : ∀ x ∈ D.omega, ∀ t : ℝ,
      Elasticity.tensorDiv
        (fun y ↦ rotorStressField D copper steel p (fun z ↦ Real.cos (ω * t) • u z) y) x =
        Real.cos (ω * t) • Elasticity.tensorDiv (rotorStressField D copper steel p u) x := by
    intro x hx t
    have hfun : (fun y ↦ rotorStressField D copper steel p (fun z ↦ Real.cos (ω * t) • u z) y) =
        fun y ↦ Real.cos (ω * t) • rotorStressField D copper steel p u y :=
      funext fun y ↦ rotorStressField_smul D copper steel p (Real.cos (ω * t)) (hu y)
    rw [hfun]; ext i
    rw [Elasticity.tensorDiv_apply, PiLp.smul_apply, smul_eq_mul, Elasticity.tensorDiv_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun2 : (fun y ↦ (Real.cos (ω * t) • rotorStressField D copper steel p u y) i j) =
        Real.cos (ω * t) • fun y ↦ rotorStressField D copper steel p u y i j := rfl
    rw [hfun2, ((hσ x hx i j).hasFDerivAt.const_smul (Real.cos (ω * t))).fderiv]; rfl
  constructor
  · intro hpde
    refine ⟨fun x _ ↦ hu x, hσ, fun x hx ↦ ?_⟩
    obtain ⟨t₀, ht₀, hcos⟩ := exists_mem_Ioo_cos_mul_ne_zero hT ω
    have heq := hpde.2.2.2 x hx t₀ ht₀
    rw [hdiv x hx t₀, deriv_two_cos_smul, smul_smul] at heq
    have hcomb : Real.cos (ω * t₀) •
        ((ω ^ 2 * ρ x) • u x + Elasticity.tensorDiv (rotorStressField D copper steel p u) x) =
        0 := by
      ext i; have hi := congrFun (congrArg (·.ofLp) heq) i
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢; linarith
    exact (smul_eq_zero.mp hcomb).resolve_left hcos
  · intro heig
    refine ⟨fun x _ t _ ↦ (hu x).const_smul (Real.cos (ω * t)), fun x hx t _ i j ↦ ?_,
      fun x _ t _ ↦ ?_, fun x hx t _ ↦ ?_⟩
    · have hfun : (fun y ↦ rotorStressField D copper steel p
          (fun z ↦ Real.cos (ω * t) • u z) y i j) =
          fun y ↦ Real.cos (ω * t) * rotorStressField D copper steel p u y i j := funext fun y ↦
        congrFun (congrFun (rotorStressField_smul D copper steel p (Real.cos (ω * t)) (hu y)) i) j
      rw [hfun]; exact (hσ x hx i j).const_mul (Real.cos (ω * t))
    · have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.cos (ω * τ) • u x)
          ((-ω * Real.sin (ω * s)) • u x) s := fun s ↦ by
        have hinner : HasDerivAt (fun τ : ℝ ↦ ω * τ) (ω * 1) s := (hasDerivAt_id s).const_mul ω
        rw [mul_one] at hinner
        have hsmul := ((Real.hasDerivAt_cos (ω * s)).comp s hinner).smul_const (u x)
        rwa [show -Real.sin (ω * s) * ω = -ω * Real.sin (ω * s) by ring] at hsmul
      refine ⟨(hd1 t).differentiableAt, ?_⟩
      have hderiv_eq : (fun s ↦ deriv (fun τ ↦ Real.cos (ω * τ) • u x) s) =
          fun s ↦ (-ω * Real.sin (ω * s)) • u x := funext fun s ↦ (hd1 s).deriv
      rw [hderiv_eq]
      have hinner : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
      rw [mul_one] at hinner
      exact (((Real.hasDerivAt_sin (ω * t)).comp t hinner).const_mul (-ω)).smul_const
        (u x) |>.differentiableAt
    · rw [hdiv x hx t, deriv_two_cos_smul, smul_smul]; ext i
      have hi := congrFun (congrArg (·.ofLp) (heig.2.2 x hx)) i
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      linarith [congrArg (Real.cos (ω * t) * ·) hi]

end ElastodynamicsAndTimeHarmonic

/-! ### 3. Weak Variational Eigenvalue Problem and Rayleigh Spectral Positivity -/

section WeakVariationalFormulation

/-- Mass bilinear form
$M(\mathbf{u}, \mathbf{v}) = \int_\Omega \rho \langle \mathbf{u}, \mathbf{v} \rangle$. -/
noncomputable def rotorMassBilin (D : RotorDomain) (ρ : Vec3 → ℝ) (u v : Vec3 → Vec3) : ℝ :=
  ∫ x in D.omega, ρ x * ⟪u x, v x⟫_ℝ

theorem rotorMassBilin_def (D : RotorDomain) (ρ : Vec3 → ℝ) (u v : Vec3 → Vec3) :
    rotorMassBilin D ρ u v = ∫ x in D.omega, ρ x * ⟪u x, v x⟫_ℝ := by rfl

/-- Elastic stiffness bilinear form
$B(\mathbf{u}, \mathbf{v}) = \int_\Omega \langle \bm{\sigma}(\mathbf{u}),
\bm{\varepsilon}(\mathbf{v}) \rangle_F$. -/
noncomputable def rotorElasticBilin (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u v : Vec3 → Vec3) : ℝ :=
  ∫ x in D.omega, ⟪rotorStressField D copper steel p u x, strainField v x⟫_ℝ

theorem rotorElasticBilin_def (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u v : Vec3 → Vec3) :
    rotorElasticBilin D copper steel p u v =
      ∫ x in D.omega, ⟪rotorStressField D copper steel p u x, strainField v x⟫_ℝ := by rfl

/-- Weak variational eigenmode predicate on subspace $V$: $\mathbf{u} \in V$ and
$B(\mathbf{u}, \mathbf{v}) = \Lambda M(\mathbf{u}, \mathbf{v})$ for all $\mathbf{v} \in V$. -/
def IsWeakEigenmode (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (V : Submodule ℝ (Vec3 → Vec3)) (Λ : ℝ)
    (u : Vec3 → Vec3) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, rotorElasticBilin D copper steel p u v = Λ * rotorMassBilin D ρ u v

theorem isWeakEigenmode_def (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (ρ : Vec3 → ℝ) (V : Submodule ℝ (Vec3 → Vec3)) (Λ : ℝ)
    (u : Vec3 → Vec3) :
    IsWeakEigenmode D copper steel p ρ V Λ u =
      (u ∈ V ∧ ∀ v ∈ V, rotorElasticBilin D copper steel p u v = Λ * rotorMassBilin D ρ u v)
    := by rfl

@[simp, grind =]
theorem isWeakEigenmode_iff {D : RotorDomain} {copper steel : IsotropicComponentModuli}
    {p : TransIsoParams} {ρ : Vec3 → ℝ} {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ}
    {u : Vec3 → Vec3} :
    IsWeakEigenmode D copper steel p ρ V Λ u ↔
      u ∈ V ∧ ∀ v ∈ V, rotorElasticBilin D copper steel p u v = Λ * rotorMassBilin D ρ u v :=
  Iff.rfl

/-- Unit mass-amplitude normalization $M(\mathbf{u}, \mathbf{u}) = 1$. -/
def HasUnitMassAmplitude (D : RotorDomain) (ρ : Vec3 → ℝ) (u : Vec3 → Vec3) : Prop :=
  rotorMassBilin D ρ u u = 1

theorem hasUnitMassAmplitude_def (D : RotorDomain) (ρ : Vec3 → ℝ) (u : Vec3 → Vec3) :
    HasUnitMassAmplitude D ρ u = (rotorMassBilin D ρ u u = 1) := by rfl

@[simp, grind =]
theorem hasUnitMassAmplitude_iff {D : RotorDomain} {ρ : Vec3 → ℝ} {u : Vec3 → Vec3} :
    HasUnitMassAmplitude D ρ u ↔ rotorMassBilin D ρ u u = 1 := Iff.rfl

private lemma inv_orthotropicBlockMatrix_exists_symm {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (d0 d1 d2 : ℝ) :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ) (e0 e1 e2 : ℝ),
      B.IsSymm ∧ (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹ =
        Elasticity.orthotropicBlockMatrix B e0 e1 e2 := by
  by_cases hM : IsUnit (Elasticity.orthotropicBlockMatrix A d0 d1 d2)
  · obtain ⟨hAu, hd0, hd1, hd2⟩ := isUnit_orthotropicBlockMatrix_iff.mp hM
    exact ⟨A⁻¹, d0⁻¹, d1⁻¹, d2⁻¹, hA.inv, orthotropicBlockMatrix_inv hAu hd0 hd1 hd2⟩
  · have hdet : ¬ IsUnit (Elasticity.orthotropicBlockMatrix A d0 d1 d2).det :=
      fun hd ↦ hM ((isUnit_iff_isUnit_det _).mpr hd)
    rw [nonsing_inv_apply_not_isUnit _ hdet]
    refine ⟨0, 0, 0, 0, isSymm_zero, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.orthotropicBlockMatrix_def]

private lemma rotorVoigtStiffness_exists_orthotropicBlockMatrix (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (x : Vec3) :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ) (e0 e1 e2 : ℝ),
      B.IsSymm ∧ rotorVoigtStiffness D copper steel p x =
        Elasticity.orthotropicBlockMatrix B e0 e1 e2 := by
  classical
  unfold rotorVoigtStiffness
  split_ifs
  · rw [IsotropicComponentModuli.stiffnessVoigt_def,
      isotropicComplianceVoigt_eq_orthotropicBlockMatrix]
    exact inv_orthotropicBlockMatrix_exists_symm
      ((isSymm_isotropicComplianceNormalBlock copper.ν).smul (1 / copper.E)) _ _ _
  · rw [IsotropicComponentModuli.stiffnessVoigt_def,
      isotropicComplianceVoigt_eq_orthotropicBlockMatrix]
    exact inv_orthotropicBlockMatrix_exists_symm
      ((isSymm_isotropicComplianceNormalBlock steel.ν).smul (1 / steel.E)) _ _ _
  · rw [transIsoStiffnessVoigt_def, transIsoComplianceVoigt_def]
    exact inv_orthotropicBlockMatrix_exists_symm (isSymm_transIsoNormalBlock p) _ _ _
  · refine ⟨0, 0, 0, 0, isSymm_zero, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.orthotropicBlockMatrix_def]

/-- Pointwise Maxwell–Betti reciprocity of the piecewise rotor stress-strain work pairing. -/
theorem frobenius_inner_rotorStressField_comm (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (u v : Vec3 → Vec3) (x : Vec3) :
    ⟪rotorStressField D copper steel p u x, strainField v x⟫_ℝ =
      ⟪rotorStressField D copper steel p v x, strainField u x⟫_ℝ := by
  obtain ⟨B, e0, e1, e2, hB, hC⟩ :=
    rotorVoigtStiffness_exists_orthotropicBlockMatrix D copper steel p x
  have hsymmM : (Elasticity.orthotropicBlockMatrix B e0 e1 e2).IsSymm :=
    Elasticity.orthotropicBlockMatrix_isSymm_iff.mpr hB
  rw [rotorStressField_def, rotorStressField_def, hC]
  have hcomm := (orthotropicBlockMatrix_isSymm_iff_frobenius.mp hsymmM)
    (strainField u x) (strainField v x) (isSymm_strainField u x) (isSymm_strainField v x)
  rw [hcomm, real_inner_comm]

/-- Symmetry of the rotor elastic bilinear form
$B(\mathbf{u}, \mathbf{v}) = B(\mathbf{v}, \mathbf{u})$. -/
theorem rotorElasticBilin_comm (D : RotorDomain) (copper steel : IsotropicComponentModuli)
    (p : TransIsoParams) (u v : Vec3 → Vec3) :
    rotorElasticBilin D copper steel p u v = rotorElasticBilin D copper steel p v u := by
  rw [rotorElasticBilin_def, rotorElasticBilin_def]; congr 1; ext x
  exact frobenius_inner_rotorStressField_comm D copper steel p u v x

/-- Symmetry of the rotor mass bilinear form
$M(\mathbf{u}, \mathbf{v}) = M(\mathbf{v}, \mathbf{u})$. -/
theorem rotorMassBilin_comm (D : RotorDomain) (ρ : Vec3 → ℝ) (u v : Vec3 → Vec3) :
    rotorMassBilin D ρ u v = rotorMassBilin D ρ v u := by
  rw [rotorMassBilin_def D, rotorMassBilin_def D]; congr 1; ext x; rw [real_inner_comm]

/-- Pointwise nonnegativity of the elastic strain-energy density under `copper.IsWellPosed`,
`steel.IsWellPosed`, `HasPositiveModuli p`, and `SatisfiesStrictPaperConstraint p`. -/
theorem frobenius_inner_rotorStressField_self_nonneg (D : RotorDomain)
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} (hc : copper.IsWellPosed)
    (hs : steel.IsWellPosed) (hp : HasPositiveModuli p) (hcon : SatisfiesStrictPaperConstraint p)
    (u : Vec3 → Vec3) (x : Vec3) :
    0 ≤ ⟪rotorStressField D copper steel p u x, strainField u x⟫_ℝ := by
  obtain ⟨B, e0, e1, e2, _, hC⟩ :=
    rotorVoigtStiffness_exists_orthotropicBlockMatrix D copper steel p x
  have hpsd : (Elasticity.orthotropicBlockMatrix B e0 e1 e2).PosSemidef :=
    hC ▸ posSemidef_rotorVoigtStiffness D hc hs hp hcon x
  rw [rotorStressField_def, hC, real_inner_comm]
  exact (posSemidef_orthotropicBlockMatrix_iff_frobenius.mp hpsd).2
    (strainField u x) (isSymm_strainField u x)

/-- Strict pointwise positivity of the elastic strain-energy density at $x \in \Omega$ whenever
`strainField u x ≠ 0` and `SatisfiesStrictPaperConstraint p` holds. -/
theorem frobenius_inner_rotorStressField_self_pos_of_mem_omega {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} (hc : copper.IsWellPosed)
    (hs : steel.IsWellPosed) (hp : HasPositiveModuli p) (hcon : SatisfiesStrictPaperConstraint p)
    {u : Vec3 → Vec3} {x : Vec3} (hx : x ∈ D.omega) (hε : strainField u x ≠ 0) :
    0 < ⟪rotorStressField D copper steel p u x, strainField u x⟫_ℝ := by
  obtain ⟨B, e0, e1, e2, _, hC⟩ :=
    rotorVoigtStiffness_exists_orthotropicBlockMatrix D copper steel p x
  have hpd : (Elasticity.orthotropicBlockMatrix B e0 e1 e2).PosDef :=
    hC ▸ posDef_rotorVoigtStiffness_of_mem_omega hc hs hp hcon hx
  rw [rotorStressField_def, hC, real_inner_comm]
  exact (posDef_orthotropicBlockMatrix_iff_frobenius.mp hpd).2
    (strainField u x) (isSymm_strainField u x) hε

/-- Integral nonnegativity $B(\mathbf{u}, \mathbf{u}) \ge 0$ of the rotor elastic quadratic form. -/
theorem rotorElasticBilin_self_nonneg (D : RotorDomain)
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} (hc : copper.IsWellPosed)
    (hs : steel.IsWellPosed) (hp : HasPositiveModuli p) (hcon : SatisfiesStrictPaperConstraint p)
    (u : Vec3 → Vec3) : 0 ≤ rotorElasticBilin D copper steel p u u := by
  rw [rotorElasticBilin_def]
  exact integral_nonneg fun x ↦ frobenius_inner_rotorStressField_self_nonneg D hc hs hp hcon u x

/-- Integral nonnegativity $M(\mathbf{u}, \mathbf{u}) \ge 0$ when $\rho \ge 0$ on $\Omega$. -/
theorem rotorMassBilin_self_nonneg {D : RotorDomain} {ρ : Vec3 → ℝ} (hρ : ∀ x ∈ D.omega, 0 ≤ ρ x)
    (hΩ : MeasurableSet D.omega) (u : Vec3 → Vec3) : 0 ≤ rotorMassBilin D ρ u u := by
  rw [rotorMassBilin_def]
  exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hρ x hx) real_inner_self_nonneg

/-- **Rayleigh Quotient Identity**: every weak eigenmode $(\Lambda, \mathbf{u})$ with nonzero mass
norm satisfies $\Lambda = B(\mathbf{u}, \mathbf{u}) / M(\mathbf{u}, \mathbf{u})$. -/
theorem IsWeakEigenmode.eigenvalue_eq_rayleigh {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ}
    {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ} {u : Vec3 → Vec3}
    (heig : IsWeakEigenmode D copper steel p ρ V Λ u) (hmass : rotorMassBilin D ρ u u ≠ 0) :
    Λ = rotorElasticBilin D copper steel p u u / rotorMassBilin D ρ u u :=
  eq_div_of_mul_eq hmass (heig.2 u heig.1).symm

/-- **Spectral Nonnegativity**: every weak eigenmode $(\Lambda, \mathbf{u})$ with
$M(\mathbf{u}, \mathbf{u}) > 0$ satisfies $\Lambda \ge 0$ under `copper.IsWellPosed`,
`steel.IsWellPosed`, `HasPositiveModuli p`, and `SatisfiesStrictPaperConstraint p`. -/
theorem IsWeakEigenmode.eigenvalue_nonneg {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ}
    {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ} {u : Vec3 → Vec3}
    (heig : IsWeakEigenmode D copper steel p ρ V Λ u) (hmass : 0 < rotorMassBilin D ρ u u)
    (hc : copper.IsWellPosed) (hs : steel.IsWellPosed) (hp : HasPositiveModuli p)
    (hcon : SatisfiesStrictPaperConstraint p) : 0 ≤ Λ := by
  rw [heig.eigenvalue_eq_rayleigh hmass.ne']
  exact div_nonneg (rotorElasticBilin_self_nonneg D hc hs hp hcon u) hmass.le

/-- Under unit mass-amplitude normalization $M(\mathbf{u}, \mathbf{u}) = 1$, a weak eigenvalue
equals the elastic energy $\Lambda = B(\mathbf{u}, \mathbf{u}) \ge 0$. -/
theorem IsWeakEigenmode.eigenvalue_eq_elasticBilin_of_hasUnitMassAmplitude {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ}
    {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ} {u : Vec3 → Vec3}
    (heig : IsWeakEigenmode D copper steel p ρ V Λ u) (hunit : HasUnitMassAmplitude D ρ u)
    (hc : copper.IsWellPosed) (hs : steel.IsWellPosed) (hp : HasPositiveModuli p)
    (hcon : SatisfiesStrictPaperConstraint p) :
    Λ = rotorElasticBilin D copper steel p u u ∧ 0 ≤ Λ := by
  have hΛ : Λ = rotorElasticBilin D copper steel p u u := by
    have h := heig.2 u heig.1; rw [hasUnitMassAmplitude_iff.mp hunit, mul_one] at h; exact h.symm
  exact ⟨hΛ, hΛ ▸ rotorElasticBilin_self_nonneg D hc hs hp hcon u⟩

/-- Rescaling any differentiable weak eigenmode with positive mass norm by
$M(\mathbf{u}, \mathbf{u})^{-1/2}$ yields a unit-mass-amplitude weak eigenmode for $\Lambda$. -/
theorem IsWeakEigenmode.normalize_unitMassAmplitude {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ}
    {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ} {u : Vec3 → Vec3}
    (heig : IsWeakEigenmode D copper steel p ρ V Λ u) (hmass : 0 < rotorMassBilin D ρ u u)
    (hu : ∀ x ∈ D.omega, DifferentiableAt ℝ u x) (hΩ : MeasurableSet D.omega) :
    let α := (Real.sqrt (rotorMassBilin D ρ u u))⁻¹
    IsWeakEigenmode D copper steel p ρ V Λ (α • u) ∧ HasUnitMassAmplitude D ρ (α • u) := by
  intro α
  refine ⟨⟨V.smul_mem α heig.1, fun v hv ↦ ?_⟩, ?_⟩
  · have hel : rotorElasticBilin D copper steel p (α • u) v =
        α * rotorElasticBilin D copper steel p u v := by
      rw [rotorElasticBilin_def, rotorElasticBilin_def, ← integral_const_mul]
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      rw [rotorStressField_smul D copper steel p α (hu x hx), frobenius_inner_smul_left,
        RCLike.conj_to_real]
    have hma : rotorMassBilin D ρ (α • u) v = α * rotorMassBilin D ρ u v := by
      rw [rotorMassBilin_def, rotorMassBilin_def, ← integral_const_mul]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      simp only [Pi.smul_apply, real_inner_smul_left]; ring
    rw [hel, hma, heig.2 v hv]; ring
  · rw [hasUnitMassAmplitude_iff, rotorMassBilin_def]
    have hpull : (∫ x in D.omega, ρ x * ⟪(α • u) x, (α • u) x⟫_ℝ) =
        α ^ 2 * rotorMassBilin D ρ u u := by
      rw [rotorMassBilin_def, ← integral_const_mul]
      refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
      simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
    have hsq : α ^ 2 = (rotorMassBilin D ρ u u)⁻¹ := by
      simp only [α, inv_pow, Real.sq_sqrt hmass.le]
    rw [hpull, hsq, inv_mul_cancel₀ hmass.ne']

/-- **Strong-to-Weak Variational Bridge**: any solution `u ∈ V` of the strong eigenvalue problem
whose traction flux `∫_Ω div(σ(u) v) = 0` vanishes on `V` is a weak eigenmode on `V`. -/
theorem isWeakEigenmode_of_satisfiesStrongEigenvalueProblem {D : RotorDomain}
    {copper steel : IsotropicComponentModuli} {p : TransIsoParams} {ρ : Vec3 → ℝ}
    {V : Submodule ℝ (Vec3 → Vec3)} {Λ : ℝ} {u : Vec3 → Vec3}
    (hΩ : MeasurableSet D.omega) (huV : u ∈ V)
    (hstrong : SatisfiesStrongEigenvalueProblem D copper steel p ρ Λ u)
    (hσ : ∀ x ∈ D.omega, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ rotorStressField D copper steel p u y i j) x)
    (hv_diff : ∀ v ∈ V, ∀ x ∈ D.omega, DifferentiableAt ℝ v x)
    (hint_mass : ∀ v ∈ V, IntegrableOn (fun x ↦ ρ x * ⟪u x, v x⟫_ℝ) D.omega volume)
    (hint_elast : ∀ v ∈ V,
      IntegrableOn (fun x ↦ ⟪rotorStressField D copper steel p u x, strainField v x⟫_ℝ)
        D.omega volume)
    (hflux : ∀ v ∈ V,
      (∫ x in D.omega,
        Elasticity.vectorDiv
          (fun y ↦ (rotorStressField D copper steel p u y).toEuclideanLin (v y)) x) = 0) :
    IsWeakEigenmode D copper steel p ρ V Λ u := by
  refine ⟨huV, fun v hv ↦ ?_⟩
  have hdiv_eq : ∀ x ∈ D.omega,
      ⟪Elasticity.tensorDiv (rotorStressField D copper steel p u) x, v x⟫_ℝ =
        -(Λ * (ρ x * ⟪u x, v x⟫_ℝ)) := fun x hx ↦ by
    have hdiv : Elasticity.tensorDiv (rotorStressField D copper steel p u) x =
        -((Λ * ρ x) • u x) := eq_neg_of_add_eq_zero_right (hstrong.2.2 x hx)
    rw [hdiv, inner_neg_left, real_inner_smul_left]; ring
  have hint_div : IntegrableOn
      (fun x ↦ ⟪Elasticity.tensorDiv (rotorStressField D copper steel p u) x, v x⟫_ℝ)
      D.omega volume :=
    ((hint_mass v hv).const_mul Λ).neg.congr
      (ae_restrict_of_forall_mem hΩ fun x hx ↦ (hdiv_eq x hx).symm)
  have hibp := Elasticity.integral_tensorDiv_inner_eq_infinitesimalStrain hΩ hσ (hv_diff v hv)
    (fun y ↦ isSymm_rotorStressField D copper steel p u y) hint_div (hint_elast v hv)
  have hlhs : (∫ x in D.omega,
      ⟪Elasticity.tensorDiv (rotorStressField D copper steel p u) x, v x⟫_ℝ) =
      -(Λ * rotorMassBilin D ρ u v) := by
    rw [setIntegral_congr_fun hΩ hdiv_eq, integral_neg, integral_const_mul, ← rotorMassBilin_def]
  rw [hlhs, hflux v hv, zero_sub] at hibp
  change -(Λ * rotorMassBilin D ρ u v) = -rotorElasticBilin D copper steel p u v at hibp
  linarith

end WeakVariationalFormulation

/-! ### 4. Six Rigid-Body Modes, 3D Killing–Korn Converse, and Concrete Rotor Instance -/

section RigidBodyModes

/-- Three-dimensional axial-vector skew-symmetric matrix
`![![0, -ω₂, ω₁], ![ω₂, 0, -ω₀], ![-ω₁, ω₀, 0]]` representing `x ↦ ω × x`. -/
def skewMatrix3 (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -ω 2, ω 1], ![ω 2, 0, -ω 0], ![-ω 1, ω 0, 0]]

theorem skewMatrix3_def (ω : Fin 3 → ℝ) :
    skewMatrix3 ω = Matrix.of ![![0, -ω 2, ω 1], ![ω 2, 0, -ω 0], ![-ω 1, ω 0, 0]] := by rfl

@[simp]
theorem transpose_skewMatrix3 (ω : Fin 3 → ℝ) : (skewMatrix3 ω)ᵀ = -skewMatrix3 ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3_def]

@[simp, grind =]
theorem skewMatrix3_zero : skewMatrix3 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3_def]

theorem skewMatrix3_add (ω₁ ω₂ : Fin 3 → ℝ) :
    skewMatrix3 (ω₁ + ω₂) = skewMatrix3 ω₁ + skewMatrix3 ω₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3_def] <;> ring

theorem skewMatrix3_smul (c : ℝ) (ω : Fin 3 → ℝ) :
    skewMatrix3 (c • ω) = c • skewMatrix3 ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3_def]

/-- Every `3 × 3` skew-symmetric real matrix `W` with `Wᵀ = -W` equals
`skewMatrix3 ![W 2 1, W 0 2, W 1 0]`. -/
theorem eq_skewMatrix3_of_transpose_eq_neg {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    W = skewMatrix3 ![W 2 1, W 0 2, W 1 0] := by
  have hentry : ∀ i j : Fin 3, W j i = -W i j := fun i j ↦ by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hW i) j
  have hdiag : ∀ i : Fin 3, W i i = 0 := fun i ↦ by linarith [hentry i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [skewMatrix3_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    first | exact hdiag _ | linarith [hentry 1 0, hentry 2 1, hentry 0 2]

/-- Infinitesimal rigid-body displacement field
$\mathbf{x} \mapsto \mathbf{a} + \mathbf{W}\mathbf{x}$ on $\mathbb{R}^3$. -/
noncomputable def rigidDisplacement (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) : Vec3 :=
  a + W.toEuclideanLin x

theorem rigidDisplacement_def (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    rigidDisplacement a W x = a + W.toEuclideanLin x := by rfl

@[simp, grind =]
theorem rigidDisplacement_apply (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    rigidDisplacement a W x = a + W.toEuclideanLin x := by rfl

theorem rigidDisplacement_at_zero (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidDisplacement a W 0 = a := by simp

theorem contDiff_rigidDisplacement (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (rigidDisplacement a W) :=
  contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) W).contDiff

@[simp, grind =]
theorem deformationMatrix_rigidDisplacement (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    Matrix.deformationMatrix (rigidDisplacement a W) x = W := by
  have heq : rigidDisplacement a W = fun y ↦ W.toEuclideanLin y + a :=
    funext fun y ↦ add_comm _ _
  rw [heq]; exact Matrix.deformationMatrix_affine W a x

theorem strainField_rigidDisplacement_of_transpose_eq_neg (a : Vec3)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) (x : Vec3) :
    strainField (rigidDisplacement a W) x = 0 := by
  rw [strainField_def, deformationMatrix_rigidDisplacement,
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hW]

/-- Subspace of three-dimensional infinitesimal rigid-body displacements
$\{\mathbf{x} \mapsto \mathbf{a} + \mathbf{W}\mathbf{x} \mid \mathbf{W}^\top = -\mathbf{W}\}$. -/
noncomputable def RigidBodySubspace : Submodule ℝ (Vec3 → Vec3) where
  carrier := {u | ∃ (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ),
    Wᵀ = -W ∧ u = rigidDisplacement a W}
  zero_mem' := ⟨0, 0, by simp, by ext x i; simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, W₁, hW₁, rfl⟩ ⟨a₂, W₂, hW₂, rfl⟩
    refine ⟨a₁ + a₂, W₁ + W₂, ?_, ?_⟩
    · rw [Matrix.transpose_add, hW₁, hW₂, neg_add]
    · ext x i; simp [map_add]; ring
  smul_mem' := by
    rintro c _ ⟨a, W, hW, rfl⟩
    refine ⟨c • a, c • W, ?_, ?_⟩
    · rw [Matrix.transpose_smul, hW, smul_neg]
    · ext x i; simp [map_smul]

@[simp, grind =]
theorem mem_rigidBodySubspace_iff {u : Vec3 → Vec3} :
    u ∈ RigidBodySubspace ↔
      ∃ (a : Vec3) (W : Matrix (Fin 3) (Fin 3) ℝ), Wᵀ = -W ∧ u = rigidDisplacement a W := Iff.rfl

/-- Explicit six-parameter linear isomorphism `(Fin 6 → ℝ) ≃ₗ[ℝ] RigidBodySubspace` mapping
`![a₀, a₁, a₂, ω₀, ω₁, ω₂]` to `x ↦ a + (skewMatrix3 ω) x`. -/
noncomputable def rigidBodyLinearEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] RigidBodySubspace where
  toFun c :=
    ⟨rigidDisplacement (WithLp.toLp 2 ![c 0, c 1, c 2]) (skewMatrix3 ![c 3, c 4, c 5]),
      WithLp.toLp 2 ![c 0, c 1, c 2], skewMatrix3 ![c 3, c 4, c 5],
      transpose_skewMatrix3 _, rfl⟩
  map_add' c₁ c₂ := by
    ext x i
    change (rigidDisplacement (WithLp.toLp 2 ![(c₁ + c₂) 0, (c₁ + c₂) 1, (c₁ + c₂) 2])
        (skewMatrix3 ![(c₁ + c₂) 3, (c₁ + c₂) 4, (c₁ + c₂) 5]) x) i =
      (rigidDisplacement (WithLp.toLp 2 ![c₁ 0, c₁ 1, c₁ 2]) (skewMatrix3 ![c₁ 3, c₁ 4, c₁ 5]) x +
        rigidDisplacement (WithLp.toLp 2 ![c₂ 0, c₂ 1, c₂ 2])
          (skewMatrix3 ![c₂ 3, c₂ 4, c₂ 5]) x) i
    have ha : WithLp.toLp 2 ![(c₁ + c₂) 0, (c₁ + c₂) 1, (c₁ + c₂) 2] =
        WithLp.toLp 2 ![c₁ 0, c₁ 1, c₁ 2] + WithLp.toLp 2 ![c₂ 0, c₂ 1, c₂ 2] := by
      ext k; fin_cases k <;> rfl
    have hω : (![(c₁ + c₂) 3, (c₁ + c₂) 4, (c₁ + c₂) 5] : Fin 3 → ℝ) =
        ![c₁ 3, c₁ 4, c₁ 5] + ![c₂ 3, c₂ 4, c₂ 5] := by ext k; fin_cases k <;> rfl
    rw [ha, hω, skewMatrix3_add, rigidDisplacement_apply, rigidDisplacement_apply,
      rigidDisplacement_apply, map_add, LinearMap.add_apply]
    simp only [PiLp.add_apply]; ring
  map_smul' r c := by
    ext x i
    change (rigidDisplacement (WithLp.toLp 2 ![(r • c) 0, (r • c) 1, (r • c) 2])
        (skewMatrix3 ![(r • c) 3, (r • c) 4, (r • c) 5]) x) i =
      (r • rigidDisplacement (WithLp.toLp 2 ![c 0, c 1, c 2])
        (skewMatrix3 ![c 3, c 4, c 5]) x) i
    have ha : WithLp.toLp 2 ![(r • c) 0, (r • c) 1, (r • c) 2] =
        r • WithLp.toLp 2 ![c 0, c 1, c 2] := by ext k; fin_cases k <;> rfl
    have hω : (![(r • c) 3, (r • c) 4, (r • c) 5] : Fin 3 → ℝ) = r • ![c 3, c 4, c 5] := by
      ext k; fin_cases k <;> rfl
    rw [ha, hω, skewMatrix3_smul, rigidDisplacement_apply, rigidDisplacement_apply, map_smul,
      LinearMap.smul_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  invFun u :=
    ![u.1 0 0, u.1 0 1, u.1 0 2,
      (u.1 (EuclideanSpace.single 1 (1 : ℝ)) - u.1 0) 2,
      (u.1 (EuclideanSpace.single 2 (1 : ℝ)) - u.1 0) 0,
      (u.1 (EuclideanSpace.single 0 (1 : ℝ)) - u.1 0) 1]
  left_inv c := by ext k; fin_cases k <;> simp [toEuclideanLin_single_fin3, skewMatrix3_def]
  right_inv := by
    rintro ⟨_, a, W, hW, rfl⟩
    apply Subtype.ext
    have h0 : rigidDisplacement a W 0 = a := rigidDisplacement_at_zero a W
    have hd : ∀ j : Fin 3,
        rigidDisplacement a W (EuclideanSpace.single j (1 : ℝ)) - rigidDisplacement a W 0 =
          W.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
      rw [h0, rigidDisplacement_apply, add_sub_cancel_left]
    have ha_eq : WithLp.toLp 2 ![a 0, a 1, a 2] = a := by ext k; fin_cases k <;> rfl
    have hWeq : skewMatrix3 ![W 2 1, W 0 2, W 1 0] = W :=
      (eq_skewMatrix3_of_transpose_eq_neg hW).symm
    change rigidDisplacement (WithLp.toLp 2 ![(rigidDisplacement a W 0) 0,
        (rigidDisplacement a W 0) 1, (rigidDisplacement a W 0) 2])
      (skewMatrix3 ![(rigidDisplacement a W (EuclideanSpace.single 1 (1 : ℝ)) -
          rigidDisplacement a W 0) 2,
        (rigidDisplacement a W (EuclideanSpace.single 2 (1 : ℝ)) - rigidDisplacement a W 0) 0,
        (rigidDisplacement a W (EuclideanSpace.single 0 (1 : ℝ)) - rigidDisplacement a W 0) 1]) =
      rigidDisplacement a W
    rw [hd 1, hd 2, hd 0, h0, toEuclideanLin_single_fin3, toEuclideanLin_single_fin3,
      toEuclideanLin_single_fin3, ha_eq, hWeq]

/-- **Dimension Six of 3D Rigid-Body Modes**: `RigidBodySubspace` has exact dimension `6`. -/
theorem finrank_rigidBodySubspace : Module.finrank ℝ RigidBodySubspace = 6 := by
  rw [← rigidBodyLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Every rigid-body displacement field $u \in \mathrm{RigidBodySubspace}$ is smooth
($C^\infty$). -/
theorem contDiff_of_mem_rigidBodySubspace {u : Vec3 → Vec3} (hu : u ∈ RigidBodySubspace) :
    ContDiff ℝ ⊤ u := by
  rcases hu with ⟨a, W, _, rfl⟩; exact contDiff_rigidDisplacement a W

/-- Every rigid-body displacement field has identically zero linearized strain on $\mathbb{R}^3$. -/
theorem strainField_eq_zero_of_mem_rigidBodySubspace {u : Vec3 → Vec3}
    (hu : u ∈ RigidBodySubspace) (x : Vec3) : strainField u x = 0 := by
  rcases hu with ⟨a, W, hW, rfl⟩; exact strainField_rigidDisplacement_of_transpose_eq_neg a hW x

/-- Every rigid-body displacement field produces identically zero Hooke stress for all `p`. -/
theorem rotorStressField_eq_zero_of_mem_rigidBodySubspace (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {u : Vec3 → Vec3}
    (hu : u ∈ RigidBodySubspace) (x : Vec3) : rotorStressField D copper steel p u x = 0 := by
  rw [rotorStressField_def D, strainField_eq_zero_of_mem_rigidBodySubspace hu,
    applyVoigtOperator_zero]

/-- Every rigid-body displacement field has identically zero stress divergence for all `p`. -/
theorem tensorDiv_rotorStressField_eq_zero_of_mem_rigidBodySubspace (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) {u : Vec3 → Vec3}
    (hu : u ∈ RigidBodySubspace) (x : Vec3) :
    Elasticity.tensorDiv (rotorStressField D copper steel p u) x = 0 := by
  have hzero : rotorStressField D copper steel p u = 0 :=
    funext fun y ↦ rotorStressField_eq_zero_of_mem_rigidBodySubspace D copper steel p hu y
  rw [hzero]; ext i; rw [Elasticity.tensorDiv_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hf : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  simp [hf]

/-- **Parameter-Independent Zero Strong Eigenvalue**: every rigid-body mode solves
`SatisfiesStrongEigenvalueProblem` with $\Lambda = 0$ for **every** `p : TransIsoParams`. -/
theorem satisfiesStrongEigenvalueProblem_zero_of_mem_rigidBodySubspace (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (ρ : Vec3 → ℝ)
    {u : Vec3 → Vec3} (hu : u ∈ RigidBodySubspace) :
    SatisfiesStrongEigenvalueProblem D copper steel p ρ 0 u := by
  refine ⟨fun x _ ↦ (contDiff_of_mem_rigidBodySubspace hu).differentiable (by simp) x,
    fun x _ i j ↦ ?_, fun x _ ↦ ?_⟩
  · have hzero : (fun y ↦ rotorStressField D copper steel p u y i j) = fun _ ↦ 0 :=
      funext fun y ↦ by
        simp [rotorStressField_eq_zero_of_mem_rigidBodySubspace D copper steel p hu y]
    rw [hzero]; exact differentiableAt_const 0
  · rw [zero_mul, zero_smul, zero_add,
      tensorDiv_rotorStressField_eq_zero_of_mem_rigidBodySubspace D copper steel p hu x]

/-- Every rigid-body mode $u \in \mathrm{RigidBodySubspace} \cap V$ is a weak eigenmode on $V$
with $\Lambda = 0$, independently of `p`. -/
theorem isWeakEigenmode_zero_of_mem_rigidBodySubspace_of_mem (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (ρ : Vec3 → ℝ)
    {V : Submodule ℝ (Vec3 → Vec3)} {u : Vec3 → Vec3}
    (hu : u ∈ RigidBodySubspace) (huV : u ∈ V) :
    IsWeakEigenmode D copper steel p ρ V 0 u := by
  refine ⟨huV, fun v _ ↦ ?_⟩
  simp [rotorElasticBilin_def,
    rotorStressField_eq_zero_of_mem_rigidBodySubspace D copper steel p hu]

/-- On the unconstrained space `⊤`, every rigid-body mode $u \in \mathrm{RigidBodySubspace}$ is a
weak eigenmode with $\Lambda = 0$ for every `p : TransIsoParams`. -/
theorem isWeakEigenmode_zero_top_of_mem_rigidBodySubspace (D : RotorDomain)
    (copper steel : IsotropicComponentModuli) (p : TransIsoParams) (ρ : Vec3 → ℝ)
    {u : Vec3 → Vec3} (hu : u ∈ RigidBodySubspace) :
    IsWeakEigenmode D copper steel p ρ ⊤ 0 u :=
  isWeakEigenmode_zero_of_mem_rigidBodySubspace_of_mem D copper steel p ρ hu Submodule.mem_top

private lemma inner_fderiv_add_swap_eq_zero_of_strainField_eq_zero
    {u : Vec3 → Vec3} {y : Vec3} (hε : strainField u y = 0) (v w : Vec3) :
    ⟪w, fderiv ℝ u y v⟫_ℝ + ⟪v, fderiv ℝ u y w⟫_ℝ = 0 := by
  set M := Matrix.deformationMatrix u y
  rw [← Matrix.deformationMatrix_mulVec u y v, ← Matrix.deformationMatrix_mulVec u y w]
  have hsum1 : ⟪w, M.toEuclideanLin v⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, w i * (M i j * v j) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]; change (M.mulVec v) i * w i = _
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
  have hsum2 : ⟪v, M.toEuclideanLin w⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, w i * (M j i * v j) := by
    rw [PiLp.inner_apply]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]; change (M.mulVec w) j * v j = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hij : M i j + M j i = 0 := by
    have h0 : Matrix.infinitesimalStrain M i j = 0 := by
      simpa only [strainField_def, M, Matrix.zero_apply] using congrFun (congrFun hε i) j
    rw [Matrix.infinitesimalStrain_apply] at h0; linarith
  calc w i * (M i j * v j) + w i * (M j i * v j) = w i * (M i j + M j i) * v j := by ring
    _ = 0 := by rw [hij]; ring

/-- **3D Killing–Korn Zero-Strain Characterization on Connected Open Domains**: for any connected
open domain $\Omega \subseteq \mathbb{R}^3$ and any $C^2$ displacement field `u` on $\Omega$,
`strainField u` vanishes on $\Omega$ iff `u` agrees on $\Omega$ with a unique six-parameter
rigid-body motion `rigidBodyLinearEquiv c`. -/
theorem strainField_eq_zero_on_iff_existsUnique_rigidBody
    {Ω : Set Vec3} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 2 u Ω) :
    (∀ x ∈ Ω, strainField u x = 0) ↔
      ∃! c : Fin 6 → ℝ, ∀ x ∈ Ω, u x = (rigidBodyLinearEquiv c : Vec3 → Vec3) x := by
  constructor
  · intro hstrain
    have hu_at : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x := fun x hx ↦ hu.contDiffAt (hΩ_open.mem_nhds hx)
    have hd2_at : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
      ((hu_at x hx).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfderiv2_zero : Ω.EqOn (fderiv ℝ (fderiv ℝ u)) 0 := by
      intro x hx
      have hsymm : IsSymmSndFDerivAt ℝ u x := (hu_at x hx).isSymmSndFDerivAt (by simp)
      have hkill : ∀ z v w : Vec3,
          ⟪w, fderiv ℝ (fderiv ℝ u) x z v⟫_ℝ + ⟪v, fderiv ℝ (fderiv ℝ u) x z w⟫_ℝ = 0 := by
        intro z v w
        have hfv : HasFDerivAt (fun y ↦ ⟪w, fderiv ℝ u y v⟫_ℝ)
            ((innerSL ℝ w).comp ((ContinuousLinearMap.apply ℝ Vec3 v).comp
              (fderiv ℝ (fderiv ℝ u) x))) x :=
          (innerSL ℝ w).hasFDerivAt.comp x
            ((ContinuousLinearMap.apply ℝ Vec3 v).hasFDerivAt.comp x (hd2_at x hx).hasFDerivAt)
        have hfw : HasFDerivAt (fun y ↦ ⟪v, fderiv ℝ u y w⟫_ℝ)
            ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ Vec3 w).comp
              (fderiv ℝ (fderiv ℝ u) x))) x :=
          (innerSL ℝ v).hasFDerivAt.comp x
            ((ContinuousLinearMap.apply ℝ Vec3 w).hasFDerivAt.comp x (hd2_at x hx).hasFDerivAt)
        have hsum := hfv.add hfw
        have hev : (fun y ↦ ⟪w, fderiv ℝ u y v⟫_ℝ + ⟪v, fderiv ℝ u y w⟫_ℝ) =ᶠ[nhds x]
            fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦
            inner_fderiv_add_swap_eq_zero_of_strainField_eq_zero (hstrain y hy) v w
        have hf0 : fderiv ℝ (fun y ↦ ⟪w, fderiv ℝ u y v⟫_ℝ + ⟪v, fderiv ℝ u y w⟫_ℝ) x = 0 := by
          rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]
        have hz := congrArg (fun L ↦ L z) (hsum.fderiv.symm.trans hf0)
        simpa only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, innerSL_apply_apply, zero_apply] using hz
      ext z i
      suffices hzv : ∀ v : Vec3, fderiv ℝ (fderiv ℝ u) x z v = 0 by simp [hzv]
      intro v; apply inner_self_eq_zero (𝕜 := ℝ).mp
      set w := fderiv ℝ (fderiv ℝ u) x z v
      have h1 := hkill z v w; have h2 := hkill v z w; have h3 := hkill w z v
      rw [hsymm.eq v z, hsymm.eq v w] at h2; rw [hsymm.eq w z] at h3; linarith
    obtain ⟨L, hL⟩ := hΩ_open.exists_is_const_of_fderiv_eq_zero hΩ_conn.isPreconnected
      (fun x hx ↦ (hd2_at x hx).differentiableWithinAt) hfderiv2_zero
    obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
    set W := Matrix.deformationMatrix u x₀
    have hW_skew : Wᵀ = -W := by
      ext i j
      have h0 : Matrix.infinitesimalStrain W j i = 0 := by
        simpa only [strainField_def, W, Matrix.zero_apply] using
          congrFun (congrFun (hstrain x₀ hx₀) j) i
      rw [Matrix.infinitesimalStrain_apply] at h0
      simp only [transpose_apply, Matrix.neg_apply]; linarith
    have hWL : Matrix.toEuclideanCLM (𝕜 := ℝ) W = L := by
      ext v i
      have hv : W.toEuclideanLin v = L v := by
        rw [Matrix.deformationMatrix_mulVec u x₀ v, hL x₀ hx₀]
      exact congrFun (congrArg (·.ofLp) hv) i
    let ψ : Vec3 → Vec3 := fun x ↦ u x - W.toEuclideanLin x
    have hψ_deriv : ∀ x ∈ Ω, HasFDerivAt ψ 0 x := fun x hx ↦ by
      have hu1 : HasFDerivAt u L x :=
        hL x hx ▸ ((hu_at x hx).differentiableAt two_ne_zero).hasFDerivAt
      have hw1 : HasFDerivAt (fun y ↦ W.toEuclideanLin y) L x :=
        hWL ▸ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).hasFDerivAt
      simpa only [ψ, sub_self] using hu1.fun_sub hw1
    obtain ⟨a, ha⟩ := hΩ_open.exists_is_const_of_fderiv_eq_zero hΩ_conn.isPreconnected
      (fun x hx ↦ (hψ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hψ_deriv x hx).fderiv)
    let rSub : RigidBodySubspace := ⟨rigidDisplacement a W, a, W, hW_skew, rfl⟩
    let c₀ : Fin 6 → ℝ := rigidBodyLinearEquiv.symm rSub
    have hc₀_val : (rigidBodyLinearEquiv c₀ : Vec3 → Vec3) = rigidDisplacement a W := by
      change (rigidBodyLinearEquiv (rigidBodyLinearEquiv.symm rSub)).1 = rigidDisplacement a W
      rw [rigidBodyLinearEquiv.apply_symm_apply]
    refine ⟨c₀, fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · rw [hc₀_val, rigidDisplacement_apply]; exact eq_add_of_sub_eq (ha x hx)
    · have hdiff_zero : ∀ x ∈ Ω, ((rigidBodyLinearEquiv (c - c₀) : Vec3 → Vec3) x) = 0 := by
        intro x hx
        rw [map_sub, Submodule.coe_sub, Pi.sub_apply, ← hc x hx, hc₀_val, rigidDisplacement_apply,
          eq_add_of_sub_eq (ha x hx), sub_self]
      rcases (rigidBodyLinearEquiv (c - c₀)).2 with ⟨a', W', _, hr'⟩
      have hev : (rigidBodyLinearEquiv (c - c₀) : Vec3 → Vec3) =ᶠ[nhds x₀] (0 : Vec3 → Vec3) :=
        Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx₀) hdiff_zero
      have hf0 : fderiv ℝ (0 : Vec3 → Vec3) x₀ = 0 := by simp
      have hW'_zero : W' = 0 := by
        rw [← deformationMatrix_rigidDisplacement a' W' x₀, ← hr', Matrix.deformationMatrix_def,
          hev.fderiv_eq, hf0]
        exact map_zero _
      have ha'_zero : a' = 0 := by
        have hx0_zero := hdiff_zero x₀ hx₀
        rwa [hr', hW'_zero, rigidDisplacement_apply, map_zero, LinearMap.zero_apply,
          add_zero] at hx0_zero
      have hr_zero : rigidBodyLinearEquiv (c - c₀) = 0 := by
        apply Subtype.ext; rw [hr', ha'_zero, hW'_zero]; ext x i; simp
      exact sub_eq_zero.mp (rigidBodyLinearEquiv.injective (hr_zero.trans (map_zero _).symm))
  · rintro ⟨c, hc, _⟩ x hx
    set r := (rigidBodyLinearEquiv c : Vec3 → Vec3)
    have hev : u =ᶠ[nhds x] r := Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) hc
    have hdef : Matrix.deformationMatrix u x = Matrix.deformationMatrix r x := by
      rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, hev.fderiv_eq]
    rw [strainField_def, hdef, ← strainField_def]
    exact strainField_eq_zero_of_mem_rigidBodySubspace (rigidBodyLinearEquiv c).2 x

end RigidBodyModes

/-! ### 5. Concrete Three-Component Cylindrical Rotor Instance -/

section ConcreteRotorInstance

/-- Cylindrical radial distance $r(\mathbf{x}) = \sqrt{x_0^2 + x_1^2}$ from the $z$-axis. -/
noncomputable def cylRadius (x : Vec3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem cylRadius_def (x : Vec3) : cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

private lemma continuous_cylRadius : Continuous cylRadius := by
  unfold cylRadius
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)).sqrt

/-- Concrete three-component cylindrical rotor geometry in $\mathbb{R}^3$:
shaft $\Omega_{\mathrm{s}} = \{r < 1,\; |z| < 1\}$, laminated core
$\Omega_{\mathrm{r}} = \{1 < r < 2,\; |z| < 1\}$, and copper cage
$\Omega_{\mathrm{c}} = \{2 < r < 3,\; |z| < 1\}$. -/
noncomputable def concreteRotorDomain : RotorDomain where
  omegaC := {x | 2 < cylRadius x ∧ cylRadius x < 3 ∧ |x 2| < 1}
  omegaS := {x | cylRadius x < 1 ∧ |x 2| < 1}
  omegaR := {x | 1 < cylRadius x ∧ cylRadius x < 2 ∧ |x 2| < 1}
  disjoint_cs := Set.disjoint_left.mpr fun _ hxC hxS ↦ by linarith [hxC.1, hxS.1]
  disjoint_cr := Set.disjoint_left.mpr fun _ hxC hxR ↦ by linarith [hxC.1, hxR.2.1]
  disjoint_sr := Set.disjoint_left.mpr fun _ hxS hxR ↦ by linarith [hxS.1, hxR.1]

/-- Isotropic elastic moduli of copper ($E = 1.1 \times 10^{11}\,\mathrm{Pa}$, $\nu = 0.34$). -/
def copperModuli : IsotropicComponentModuli := ⟨1.1e11, 0.34⟩

/-- Isotropic elastic moduli of structural steel ($E = 2 \times 10^{11}\,\mathrm{Pa}$,
$\nu = 0.3$). -/
def steelModuli : IsotropicComponentModuli := ⟨2e11, 0.3⟩

theorem isWellPosed_copperModuli : copperModuli.IsWellPosed := by
  rw [IsotropicComponentModuli.isWellPosed_iff]; simp only [copperModuli]; norm_num

theorem isWellPosed_steelModuli : steelModuli.IsWellPosed := by
  rw [IsotropicComponentModuli.isWellPosed_iff]; simp only [steelModuli]; norm_num

theorem isOpen_concreteRotorDomain_omegaC : IsOpen concreteRotorDomain.omegaC :=
  (isOpen_lt continuous_const continuous_cylRadius).inter
    ((isOpen_lt continuous_cylRadius continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const))

theorem isOpen_concreteRotorDomain_omegaS : IsOpen concreteRotorDomain.omegaS :=
  (isOpen_lt continuous_cylRadius continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const)

theorem isOpen_concreteRotorDomain_omegaR : IsOpen concreteRotorDomain.omegaR :=
  (isOpen_lt continuous_const continuous_cylRadius).inter
    ((isOpen_lt continuous_cylRadius continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const))

theorem isOpen_concreteRotorDomain_omega : IsOpen concreteRotorDomain.omega :=
  concreteRotorDomain.isOpen_omega isOpen_concreteRotorDomain_omegaC
    isOpen_concreteRotorDomain_omegaS isOpen_concreteRotorDomain_omegaR

theorem concreteRotorDomain_omegaS_nonempty : concreteRotorDomain.omegaS.Nonempty :=
  ⟨0, by simp [concreteRotorDomain, cylRadius_def]⟩

theorem concreteRotorDomain_omegaR_nonempty : concreteRotorDomain.omegaR.Nonempty := by
  let x : Vec3 := WithLp.toLp 2 ![(3 / 2 : ℝ), 0, 0]
  have hr : cylRadius x = 3 / 2 := by
    rw [cylRadius_def, show x 0 ^ 2 + x 1 ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num [x],
      Real.sqrt_sq (by norm_num)]
  refine ⟨x, ?_⟩; simp only [Set.mem_ofPred_eq, concreteRotorDomain, hr, x]; norm_num

theorem concreteRotorDomain_omegaC_nonempty : concreteRotorDomain.omegaC.Nonempty := by
  let x : Vec3 := WithLp.toLp 2 ![(5 / 2 : ℝ), 0, 0]
  have hr : cylRadius x = 5 / 2 := by
    rw [cylRadius_def, show x 0 ^ 2 + x 1 ^ 2 = (5 / 2 : ℝ) ^ 2 by norm_num [x],
      Real.sqrt_sq (by norm_num)]
  refine ⟨x, ?_⟩; simp only [Set.mem_ofPred_eq, concreteRotorDomain, hr, x]; norm_num

/-- Strict positive definiteness of `rotorVoigtStiffness` at every point of `concreteRotorDomain`
with `copperModuli`, `steelModuli`, and `groundTruthParams`. -/
theorem posDef_concreteRotorVoigtStiffness {x : Vec3} (hx : x ∈ concreteRotorDomain.omega) :
    (rotorVoigtStiffness concreteRotorDomain copperModuli steelModuli groundTruthParams x).PosDef :=
  posDef_rotorVoigtStiffness_of_mem_omega isWellPosed_copperModuli isWellPosed_steelModuli
    hasPositiveModuli_groundTruthParams satisfiesStrictPaperConstraint_groundTruthParams hx

/-- Nonnegativity of the elastic bilinear form on `concreteRotorDomain` with `copperModuli`,
`steelModuli`, and `groundTruthParams`. -/
theorem concreteRotorElasticBilin_self_nonneg (u : Vec3 → Vec3) :
    0 ≤ rotorElasticBilin concreteRotorDomain copperModuli steelModuli groundTruthParams u u :=
  rotorElasticBilin_self_nonneg concreteRotorDomain isWellPosed_copperModuli
    isWellPosed_steelModuli hasPositiveModuli_groundTruthParams
    satisfiesStrictPaperConstraint_groundTruthParams u

end ConcreteRotorInstance

end Papers.arxiv_2405_06388
