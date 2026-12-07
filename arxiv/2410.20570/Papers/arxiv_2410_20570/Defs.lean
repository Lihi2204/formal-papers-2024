module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v3), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Shared Carriers and Operators for Phase-Field Material Stability

Core kinematic, balance-law, constitutive, wave-evolution, and structured-pseudospectral
definitions for bodies with vector-valued active microstructure and icosahedral quasicrystals
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_20570.motionDisplacement`, `motionDeformationMatrix`, `phaseGradMatrix`,
  `matrixDivergence`: three-dimensional kinematics and spatial tensor divergence.
- `Papers.arxiv_2410_20570.observerPlace`, `pullbackVelocity`, `microSpinMatrix`,
  `pullbackPhaseRate`, `alternatingSkewMatrix`, `gradMicroSpinContract`, `externalPower`,
  `internalPower`: observer transformations, microstructural spin coupling, and Lagrangian power.
- `Papers.arxiv_2410_20570.ElasticPhasonModuli`, `quadraticFreeEnergy`, `piolaStressLinear`,
  `microStressLinear`, `selfActionLinear`, `momentumRHS`, `diffusionRHS`,
  `icosahedralAlPdMnModuli`: constitutive quadratic free energy, linearized stresses, coupled
  Navier–phason PDE operators, and experimental Al-Pd-Mn moduli.
- `Papers.arxiv_2410_20570.dirProj`, `stiffnessNoSelf`, `stiffnessConservative`, `waveMatrix6`,
  `waveK1`, `waveK2`, `waveK3Dissipative`, `waveK3Complete`, `blockMatrix3x3`,
  `quasicrystalBlockMatrix`, `waveMatrix9Dissipative`, `waveMatrix9Complete`,
  `structuredPerturbation`, `IsAdmissibleStructuredPerturbation`, `structuredPseudospectrum`,
  `structuredPseudospectralAbscissa`: plane-wave evolution matrices and structured pseudospectra.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v3`), Sections 2–7:
  - Section 2 (`\label{Se2}`, lines 174–216): basic displacement and phase-field kinematics.
  - Section 3 (lines 218–336, Eqs. `\label{IBF}`): observer transformations and
    external/internal power.
  - Section 4 (`\label{Se4}`, lines 338–463, Eqs. `\label{Momentum}`):
    quadratic free energy, linearized constitutive relations, and coupled PDE operators.
  - Section 5 (lines 465–714, Eqs. `\label{K-no-self}`–`\label{K3-complete}`): $6 \times 6$ and
    $9 \times 9$ wave-amplitude state matrices.
  - Section 6.4 (lines 841–875, Eqs. `\label{A-Block matrix}`): structured block perturbations
    and structured
    $\varepsilon$-pseudospectrum.
  - Section 7 (lines 882–890): experimental Al-Pd-Mn quasicrystal material constants.

## Formalization notes

See `README.md#formalization-notes` for seven statement repairs proved in downstream modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open InnerProductSpace Laplacian Matrix MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Ambient Euclidean and Block-Matrix Carriers -/

/-- Three-dimensional real Euclidean vector space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional complex Euclidean vector space $\mathbb{C}^3$. -/
abbrev Vec3C : Type := EuclideanSpace ℂ (Fin 3)

/-- Real $3 \times 3$ matrices $M_3(\mathbb{R})$. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Complex $3 \times 3$ matrices $M_3(\mathbb{C})$. -/
abbrev Mat3C : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- Six-dimensional block index `(Fin 3) ⊕ (Fin 3)` for $(\mathbf{u}, \mathbf{v})$. -/
abbrev Idx6 : Type := Fin 3 ⊕ Fin 3

/-- Nine-dimensional block index `((Fin 3) ⊕ (Fin 3)) ⊕ (Fin 3)` for
$(\mathbf{u}, \mathbf{v}, \boldsymbol{\nu})$. -/
abbrev Idx9 : Type := Idx6 ⊕ Fin 3

/-- Real $6 \times 6$ block matrices on `Idx6`. -/
abbrev Mat6 : Type := Matrix Idx6 Idx6 ℝ

/-- Complex $6 \times 6$ block matrices on `Idx6`. -/
abbrev Mat6C : Type := Matrix Idx6 Idx6 ℂ

/-- Real $9 \times 9$ block matrices on `Idx9`. -/
abbrev Mat9 : Type := Matrix Idx9 Idx9 ℝ

/-- Complex $9 \times 9$ block matrices on `Idx9`. -/
abbrev Mat9C : Type := Matrix Idx9 Idx9 ℂ

/-! ### Section 2: Basic Fields and Tensor Divergence -/

/-- Displacement field $u(x, t) = \tilde{y}(x, t) - x$ of a space-time motion $\tilde{y}$. -/
def motionDisplacement (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  Continuum.displacement (fun z ↦ y z t) x

theorem motionDisplacement_def (y : Vec3 → ℝ → Vec3) :
    motionDisplacement y = fun x t ↦ Continuum.displacement (fun z ↦ y z t) x := by rfl

@[simp, grind =]
theorem motionDisplacement_apply (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    motionDisplacement y x t = y x t - x := by
  simp [motionDisplacement]

/-- Spatial deformation gradient matrix $F(x, t) = \nabla_x \tilde{y}(x, t) \in M_3(\mathbb{R})$. -/
def motionDeformationMatrix (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Mat3 :=
  Matrix.deformationMatrix (fun z ↦ y z t) x

theorem motionDeformationMatrix_def (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    motionDeformationMatrix y x t = Matrix.deformationMatrix (fun z ↦ y z t) x := by rfl

@[simp, grind =]
theorem motionDeformationMatrix_toEuclideanLin
    (y : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) (v : Vec3) :
    (motionDeformationMatrix y x t).toEuclideanLin v = fderiv ℝ (fun z ↦ y z t) x v := by
  simp [motionDeformationMatrix]

/-- Spatial phase-field gradient matrix $N(x, t) = \nabla_x \tilde{\nu}(x, t) \in
M_3(\mathbb{R})$. -/
def phaseGradMatrix (ν : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Mat3 :=
  Matrix.deformationMatrix (fun z ↦ ν z t) x

theorem phaseGradMatrix_def (ν : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    phaseGradMatrix ν x t = Matrix.deformationMatrix (fun z ↦ ν z t) x := by rfl

@[simp, grind =]
theorem phaseGradMatrix_toEuclideanLin
    (ν : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) (v : Vec3) :
    (phaseGradMatrix ν x t).toEuclideanLin v = fderiv ℝ (fun z ↦ ν z t) x v := by
  simp [phaseGradMatrix]

/-- Row-wise divergence $(\mathrm{Div}\,P)_i(x) = \sum_A \partial_{x_A} P_{i A}(x)$ of a
second-order tensor field $P : \mathbb{R}^3 \to M_3(\mathbb{R})$. -/
def matrixDivergence (P : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦
    MeasureTheory.fderivDivergence (fun z ↦ WithLp.toLp 2 fun A ↦ P z i A) x

theorem matrixDivergence_def (P : Vec3 → Mat3) (x : Vec3) :
    matrixDivergence P x =
      WithLp.toLp 2 fun i ↦
        MeasureTheory.fderivDivergence (fun z ↦ WithLp.toLp 2 fun A ↦ P z i A) x := by rfl

@[simp, grind =]
theorem matrixDivergence_apply (P : Vec3 → Mat3) (x : Vec3) (i : Fin 3) :
    matrixDivergence P x i =
      ∑ A : Fin 3, fderiv ℝ (fun z : Vec3 ↦ P z i A) x (EuclideanSpace.single A 1) := by
  simp [matrixDivergence, MeasureTheory.fderivDivergence_apply]

/-- Euclidean cross product on `Vec3`, lifted from `Fin 3 → ℝ`. -/
def vec3Cross (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem vec3Cross_def (u v : Vec3) :
    vec3Cross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_vec3Cross (u v : Vec3) :
    (vec3Cross u v).ofLp = u.ofLp ⨯₃ v.ofLp := by rfl

/-- Action of a $3 \times 3$ matrix on `Vec3` via matrix-vector multiplication. -/
def mat3Act (M : Mat3) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

theorem mat3Act_def (M : Mat3) (v : Vec3) :
    mat3Act M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_mat3Act (M : Mat3) (v : Vec3) :
    (mat3Act M v).ofLp = M *ᵥ v.ofLp := by rfl

/-! ### Section 3: Observer Transformations and External / Internal Power -/

/-- Isometric observer transformation $y' = a + Q(y - y_0) + y_0$. -/
def observerPlace (a y₀ : Vec3) (Q : Mat3) (y : Vec3) : Vec3 :=
  a + mat3Act Q (y - y₀) + y₀

theorem observerPlace_def (a y₀ : Vec3) (Q : Mat3) (y : Vec3) :
    observerPlace a y₀ Q y = a + mat3Act Q (y - y₀) + y₀ := by rfl

@[simp, grind =]
theorem observerPlace_apply (a y₀ : Vec3) (Q : Mat3) (y : Vec3) :
    observerPlace a y₀ Q y = a + mat3Act Q (y - y₀) + y₀ := by rfl

/-- Pulled-back observer velocity $\dot{y}^\diamond = c + q \times (y - y_0) + \dot{y}$. -/
def pullbackVelocity (c q y₀ y yDot : Vec3) : Vec3 :=
  c + vec3Cross q (y - y₀) + yDot

theorem pullbackVelocity_def (c q y₀ y yDot : Vec3) :
    pullbackVelocity c q y₀ y yDot = c + vec3Cross q (y - y₀) + yDot := by rfl

@[simp, grind =]
theorem pullbackVelocity_apply (c q y₀ y yDot : Vec3) :
    pullbackVelocity c q y₀ y yDot = c + vec3Cross q (y - y₀) + yDot := by rfl

/-- Infinitesimal rotation generator $\mathcal{A}(\nu) = -\nu \times \in M_3(\mathbb{R})$ mapping
an angular velocity $q$ to $q \times \nu = -\nu \times q$. -/
def microSpinMatrix (ν : Vec3) : Mat3 :=
  -TauCeti.crossProductMatrix ℝ ν.ofLp

theorem microSpinMatrix_def (ν : Vec3) :
    microSpinMatrix ν = -TauCeti.crossProductMatrix ℝ ν.ofLp := by rfl

@[simp, grind =]
theorem microSpinMatrix_mulVec (ν q : Vec3) :
    microSpinMatrix ν *ᵥ q.ofLp = q.ofLp ⨯₃ ν.ofLp := by
  simp [microSpinMatrix, neg_mulVec]

/-- Pulled-back phase-field rate $\dot{\nu}^\diamond = \dot{\nu} + \mathcal{A}(\nu) q$. -/
def pullbackPhaseRate (ν νDot q : Vec3) : Vec3 :=
  νDot + mat3Act (microSpinMatrix ν) q

theorem pullbackPhaseRate_def (ν νDot q : Vec3) :
    pullbackPhaseRate ν νDot q = νDot + mat3Act (microSpinMatrix ν) q := by rfl

@[simp, grind =]
theorem pullbackPhaseRate_apply (ν νDot q : Vec3) :
    pullbackPhaseRate ν νDot q = νDot + mat3Act (microSpinMatrix ν) q := by rfl

/-- Alternating tensor isomorphism $\mathsf{e} : \mathbb{R}^3 \to M_3(\mathbb{R})$ with entries
$(\mathsf{e}(w))_{i j} = \sum_k \varepsilon_{i j k} w_k$. -/
def alternatingSkewMatrix (w : Vec3) : Mat3 :=
  (TauCeti.crossProductMatrix ℝ w.ofLp)ᵀ

theorem alternatingSkewMatrix_def (w : Vec3) :
    alternatingSkewMatrix w = (TauCeti.crossProductMatrix ℝ w.ofLp)ᵀ := by rfl

@[simp]
theorem transpose_alternatingSkewMatrix (w : Vec3) :
    (alternatingSkewMatrix w)ᵀ = -alternatingSkewMatrix w := by
  simp [alternatingSkewMatrix, TauCeti.transpose_crossProductMatrix]

/-- Contraction $((\nabla \mathcal{A}^\top) \mathcal{S})_i = \sum_{j,k,A} \varepsilon_{i j k}
N_{j A} \mathcal{S}_{k A} = \sum_A (N e_A \times \mathcal{S} e_A)_i$ for $N = \nabla\nu$. -/
def gradMicroSpinContract (N S : Mat3) : Vec3 :=
  ∑ A : Fin 3,
    vec3Cross (mat3Act N (EuclideanSpace.single A 1)) (mat3Act S (EuclideanSpace.single A 1))

theorem gradMicroSpinContract_def (N S : Mat3) :
    gradMicroSpinContract N S =
      ∑ A : Fin 3,
        vec3Cross (mat3Act N (EuclideanSpace.single A 1))
          (mat3Act S (EuclideanSpace.single A 1)) := by rfl

/-- External power $\mathcal{P}_{\mathfrak{b}}^{\mathrm{ext}}(\dot{y}, \dot{\nu})$ over a
Gauss–Green fit part `D : GaussGreenBundle 3`. -/
def externalPower (D : GaussGreenBundle 3) (bDag βDag tBdy τBdy yDot νDot : Vec3 → Vec3) : ℝ :=
  (∫ x in D.interiorSet, (⟪bDag x, yDot x⟫_ℝ + ⟪βDag x, νDot x⟫_ℝ) ∂D.interiorMeasure) +
    ∫ x in D.boundarySet, (⟪tBdy x, yDot x⟫_ℝ + ⟪τBdy x, νDot x⟫_ℝ) ∂D.boundaryMeasure

theorem externalPower_def (D : GaussGreenBundle 3)
    (bDag βDag tBdy τBdy yDot νDot : Vec3 → Vec3) :
    externalPower D bDag βDag tBdy τBdy yDot νDot =
      (∫ x in D.interiorSet, (⟪bDag x, yDot x⟫_ℝ + ⟪βDag x, νDot x⟫_ℝ) ∂D.interiorMeasure) +
        ∫ x in D.boundarySet,
          (⟪tBdy x, yDot x⟫_ℝ + ⟪τBdy x, νDot x⟫_ℝ) ∂D.boundaryMeasure := by rfl

/-- Frobenius inner product $\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A^\top B)$ on
$M_3(\mathbb{R})$. -/
def mat3Inner (A B : Mat3) : ℝ := (Aᵀ * B).trace

theorem mat3Inner_def (A B : Mat3) : mat3Inner A B = (Aᵀ * B).trace := by rfl

@[simp, grind =]
theorem mat3Inner_apply (A B : Mat3) : mat3Inner A B = (Aᵀ * B).trace := by rfl

/-- Internal power $\int_{\mathfrak{b}} (P \cdot \dot{F} + \mathbf{z} \cdot \dot{\nu} +
\mathcal{S} \cdot \dot{N})\,\mathrm{d}x$ over a fit part `D`. -/
def internalPower (D : GaussGreenBundle 3)
    (P S fDot nDot : Vec3 → Mat3) (z νDot : Vec3 → Vec3) : ℝ :=
  ∫ x in D.interiorSet,
    (mat3Inner (P x) (fDot x) + ⟪z x, νDot x⟫_ℝ + mat3Inner (S x) (nDot x)) ∂D.interiorMeasure

theorem internalPower_def (D : GaussGreenBundle 3)
    (P S fDot nDot : Vec3 → Mat3) (z νDot : Vec3 → Vec3) :
    internalPower D P S fDot nDot z νDot =
      ∫ x in D.interiorSet,
        (mat3Inner (P x) (fDot x) + ⟪z x, νDot x⟫_ℝ + mat3Inner (S x) (nDot x))
          ∂D.interiorMeasure := by rfl

/-! ### Section 4: Constitutive Moduli, Quadratic Free Energy, and Coupled PDE Operators -/

/-- Elastic Lamé and phason microstructural constitutive moduli
$(\lambda, \mu, k_0, k_1, k_2, k_2', k_3, k_3') \in \mathbb{R}^8$ in the small-strain regime. -/
@[ext]
structure ElasticPhasonModuli where
  /-- First Lamé modulus $\lambda$. -/
  lam : ℝ
  /-- Shear Lamé modulus $\mu$. -/
  mu : ℝ
  /-- Conservative phason self-action modulus $k_0$. -/
  k0 : ℝ
  /-- First phason gradient modulus $k_1$. -/
  k1 : ℝ
  /-- Symmetric phason gradient modulus $k_2$. -/
  k2 : ℝ
  /-- Skew-symmetric phason gradient modulus $k_2'$. -/
  k2Prime : ℝ
  /-- Volumetric phonon–phason coupling modulus $k_3$. -/
  k3 : ℝ
  /-- Deviatoric phonon–phason coupling modulus $k_3'$. -/
  k3Prime : ℝ

/-- Derived longitudinal elastic modulus $\xi = \lambda + \mu$. -/
def ElasticPhasonModuli.xi (m : ElasticPhasonModuli) : ℝ := m.lam + m.mu

/-- Derived longitudinal phonon–phason coupling constant $\alpha = k_3 + \frac{1}{2} k_3'$. -/
def ElasticPhasonModuli.alpha (m : ElasticPhasonModuli) : ℝ := m.k3 + (1 / 2 : ℝ) * m.k3Prime

/-- Derived Laplacian phason modulus $\zeta = k_2 + k_2'$. -/
def ElasticPhasonModuli.zeta (m : ElasticPhasonModuli) : ℝ := m.k2 + m.k2Prime

/-- Derived grad-div phason modulus $\gamma = k_1 + k_2 - k_2'$. -/
def ElasticPhasonModuli.gamma (m : ElasticPhasonModuli) : ℝ := m.k1 + m.k2 - m.k2Prime

/-- Derived Laplacian phonon–phason coupling constant $\chi = \frac{1}{2} k_3'$. -/
def ElasticPhasonModuli.chi (m : ElasticPhasonModuli) : ℝ := (1 / 2 : ℝ) * m.k3Prime

@[simp, grind =] theorem ElasticPhasonModuli.xi_def (m : ElasticPhasonModuli) :
    m.xi = m.lam + m.mu := by rfl

@[simp, grind =] theorem ElasticPhasonModuli.alpha_def (m : ElasticPhasonModuli) :
    m.alpha = m.k3 + (1 / 2 : ℝ) * m.k3Prime := by rfl

@[simp, grind =] theorem ElasticPhasonModuli.zeta_def (m : ElasticPhasonModuli) :
    m.zeta = m.k2 + m.k2Prime := by rfl

@[simp, grind =] theorem ElasticPhasonModuli.gamma_def (m : ElasticPhasonModuli) :
    m.gamma = m.k1 + m.k2 - m.k2Prime := by rfl

@[simp, grind =] theorem ElasticPhasonModuli.chi_def (m : ElasticPhasonModuli) :
    m.chi = (1 / 2 : ℝ) * m.k3Prime := by rfl

/-- Experimental icosahedral Al-Pd-Mn quasicrystal moduli from Section 7 ($\lambda = 85$,
$\mu = 65$, $\zeta = 0.044$, $\gamma = 0.0198$ in GPa, parameterized by $\chi$, $\alpha$, and
$k_0$). Notice $k_2 = 0.0319$, $k_2' = 0.0121$, $k_1 = 0$ recover $\zeta = 0.044$ and
$\gamma = 0.0198$ exactly. -/
def icosahedralAlPdMnModuli (chi alpha k0 : ℝ) : ElasticPhasonModuli where
  lam := 85
  mu := 65
  k0 := k0
  k1 := 0
  k2 := 319 / 10000
  k2Prime := 121 / 10000
  k3 := alpha - chi
  k3Prime := 2 * chi

theorem icosahedralAlPdMnModuli_def (chi alpha k0 : ℝ) :
    icosahedralAlPdMnModuli chi alpha k0 =
      ⟨85, 65, k0, 0, 319 / 10000, 121 / 10000, alpha - chi, 2 * chi⟩ := by rfl

@[simp] theorem icosahedralAlPdMnModuli_lam (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).lam = 85 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_mu (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).mu = 65 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k0 (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k0 = k0 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k1 (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k1 = 0 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k2 (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k2 = 319 / 10000 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k2Prime (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k2Prime = 121 / 10000 := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k3 (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k3 = alpha - chi := by rfl

@[simp] theorem icosahedralAlPdMnModuli_k3Prime (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).k3Prime = 2 * chi := by rfl

theorem icosahedralAlPdMnModuli_zeta (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).zeta = 44 / 1000 := by
  norm_num [icosahedralAlPdMnModuli]

theorem icosahedralAlPdMnModuli_gamma (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).gamma = 198 / 10000 := by
  norm_num [icosahedralAlPdMnModuli]

theorem icosahedralAlPdMnModuli_chi (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).chi = chi := by
  simp [icosahedralAlPdMnModuli]

theorem icosahedralAlPdMnModuli_alpha (chi alpha k0 : ℝ) :
    (icosahedralAlPdMnModuli chi alpha k0).alpha = alpha := by
  simp [icosahedralAlPdMnModuli]

/-- Small-strain quadratic free energy density $\psi(\nabla u, \nu, N)$ from Section 4. -/
def quadraticFreeEnergy (m : ElasticPhasonModuli) (gradU : Mat3) (ν : Vec3) (N : Mat3) : ℝ :=
  let symU := Matrix.infinitesimalStrain gradU
  let symN := Matrix.infinitesimalStrain N
  let skwN := Matrix.infinitesimalRotation N
  (1 / 2 : ℝ) * m.lam * (mat3Inner symU 1) ^ 2 +
    m.mu * mat3Inner symU symU +
    (1 / 2 : ℝ) * m.k1 * (mat3Inner N 1) ^ 2 +
    m.k2 * mat3Inner symN symN +
    m.k2Prime * mat3Inner skwN skwN +
    m.k3 * (mat3Inner symU 1) * (mat3Inner N 1) +
    m.k3Prime * mat3Inner symN symU +
    (1 / 2 : ℝ) * m.k0 * ‖ν‖ ^ 2

theorem quadraticFreeEnergy_def (m : ElasticPhasonModuli) (gradU : Mat3) (ν : Vec3) (N : Mat3) :
    quadraticFreeEnergy m gradU ν N =
      (1 / 2 : ℝ) * m.lam * (mat3Inner (Matrix.infinitesimalStrain gradU) 1) ^ 2 +
        m.mu * mat3Inner (Matrix.infinitesimalStrain gradU) (Matrix.infinitesimalStrain gradU) +
        (1 / 2 : ℝ) * m.k1 * (mat3Inner N 1) ^ 2 +
        m.k2 * mat3Inner (Matrix.infinitesimalStrain N) (Matrix.infinitesimalStrain N) +
        m.k2Prime * mat3Inner (Matrix.infinitesimalRotation N) (Matrix.infinitesimalRotation N) +
        m.k3 * (mat3Inner (Matrix.infinitesimalStrain gradU) 1) * (mat3Inner N 1) +
        m.k3Prime * mat3Inner (Matrix.infinitesimalStrain N) (Matrix.infinitesimalStrain gradU) +
        (1 / 2 : ℝ) * m.k0 * ‖ν‖ ^ 2 := by rfl

/-- Linearized Piola / Cauchy stress $P(\nabla u, \nabla\nu)$ in the small-strain regime. -/
def piolaStressLinear (m : ElasticPhasonModuli) (gradU N : Mat3) : Mat3 :=
  (m.lam * (Matrix.infinitesimalStrain gradU).trace + m.k3 * N.trace) • (1 : Mat3) +
    (2 * m.mu) • Matrix.infinitesimalStrain gradU +
    m.k3Prime • Matrix.infinitesimalStrain N

theorem piolaStressLinear_def (m : ElasticPhasonModuli) (gradU N : Mat3) :
    piolaStressLinear m gradU N =
      (m.lam * (Matrix.infinitesimalStrain gradU).trace + m.k3 * N.trace) • (1 : Mat3) +
        (2 * m.mu) • Matrix.infinitesimalStrain gradU +
        m.k3Prime • Matrix.infinitesimalStrain N := by rfl

/-- Linearized microstress $\mathcal{S}(\nabla u, \nabla\nu)$ in the small-strain regime. -/
def microStressLinear (m : ElasticPhasonModuli) (gradU N : Mat3) : Mat3 :=
  (m.k1 * N.trace + m.k3 * (Matrix.infinitesimalStrain gradU).trace) • (1 : Mat3) +
    (2 * m.k2) • Matrix.infinitesimalStrain N +
    (2 * m.k2Prime) • Matrix.infinitesimalRotation N +
    m.k3Prime • Matrix.infinitesimalStrain gradU

theorem microStressLinear_def (m : ElasticPhasonModuli) (gradU N : Mat3) :
    microStressLinear m gradU N =
      (m.k1 * N.trace + m.k3 * (Matrix.infinitesimalStrain gradU).trace) • (1 : Mat3) +
        (2 * m.k2) • Matrix.infinitesimalStrain N +
        (2 * m.k2Prime) • Matrix.infinitesimalRotation N +
        m.k3Prime • Matrix.infinitesimalStrain gradU := by rfl

/-- Linearized microstructural self-action $\mathbf{z} = k_0 \nu + \varsigma \dot{\nu}$. -/
def selfActionLinear (k0 ς : ℝ) (ν νDot : Vec3) : Vec3 :=
  k0 • ν + ς • νDot

theorem selfActionLinear_def (k0 ς : ℝ) (ν νDot : Vec3) :
    selfActionLinear k0 ς ν νDot = k0 • ν + ς • νDot := by rfl

@[simp, grind =]
theorem selfActionLinear_apply (k0 ς : ℝ) (ν νDot : Vec3) :
    selfActionLinear k0 ς ν νDot = k0 • ν + ς • νDot := by rfl

/-- Spatial gradient-of-divergence $\nabla(\mathrm{div}\,w)(x) \in \mathbb{R}^3$. -/
def gradDivVec3 (w : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦
    fderiv ℝ (MeasureTheory.fderivDivergence w) x (EuclideanSpace.single i 1)

theorem gradDivVec3_def (w : Vec3 → Vec3) (x : Vec3) :
    gradDivVec3 w x =
      WithLp.toLp 2 fun i ↦
        fderiv ℝ (MeasureTheory.fderivDivergence w) x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem gradDivVec3_apply (w : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    gradDivVec3 w x i =
      fderiv ℝ (MeasureTheory.fderivDivergence w) x (EuclideanSpace.single i 1) := by rfl

/-- Right-hand side $\mu \Delta u + (\lambda + \mu)\nabla\mathrm{div}\,u + \chi \Delta\nu +
\alpha \nabla\mathrm{div}\,\nu$ of the linearized momentum balance PDE. -/
def momentumRHS (mu xi chi alpha : ℝ) (u ν : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  mu • Δ u x + xi • gradDivVec3 u x + chi • Δ ν x + alpha • gradDivVec3 ν x

theorem momentumRHS_def (mu xi chi alpha : ℝ) (u ν : Vec3 → Vec3) (x : Vec3) :
    momentumRHS mu xi chi alpha u ν x =
      mu • Δ u x + xi • gradDivVec3 u x + chi • Δ ν x + alpha • gradDivVec3 ν x := by rfl

/-- Right-hand side $\chi \Delta u + \alpha \nabla\mathrm{div}\,u + \zeta \Delta\nu +
\gamma \nabla\mathrm{div}\,\nu$ of the linearized microstructural diffusion balance PDE. -/
def diffusionRHS (chi alpha zeta gamma : ℝ) (u ν : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  chi • Δ u x + alpha • gradDivVec3 u x + zeta • Δ ν x + gamma • gradDivVec3 ν x

theorem diffusionRHS_def (chi alpha zeta gamma : ℝ) (u ν : Vec3 → Vec3) (x : Vec3) :
    diffusionRHS chi alpha zeta gamma u ν x =
      chi • Δ u x + alpha • gradDivVec3 u x + zeta • Δ ν x + gamma • gradDivVec3 ν x := by rfl

/-! ### Sections 5 & 6.4: Wave Evolution Operators and Structured Pseudospectra -/

/-- Rank-one direction tensor $\mathbf{n} \otimes \mathbf{n} \in M_3(\mathbb{R})$ with entries
$n_i n_j$. -/
def dirProj (n : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ n i * n j

theorem dirProj_def (n : Vec3) : dirProj n = Matrix.of fun i j ↦ n i * n j := by rfl

@[simp, grind =]
theorem dirProj_apply (n : Vec3) (i j : Fin 3) : dirProj n i j = n i * n j := by rfl

/-- Reduced $3 \times 3$ effective acoustic matrix $\mathbb{K}$ in the absence of phason
self-action ($\mathbf{z} = 0$). -/
def stiffnessNoSelf (lam mu zeta gamma chi alpha rho k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2 / rho)) •
    ((mu - chi ^ 2 / zeta) • (1 : Mat3) +
      (lam + mu - (alpha + chi) ^ 2 / (zeta + gamma) + chi ^ 2 / zeta) • dirProj n)

theorem stiffnessNoSelf_def (lam mu zeta gamma chi alpha rho k : ℝ) (n : Vec3) :
    stiffnessNoSelf lam mu zeta gamma chi alpha rho k n =
      (-(k ^ 2 / rho)) •
        ((mu - chi ^ 2 / zeta) • (1 : Mat3) +
          (lam + mu - (alpha + chi) ^ 2 / (zeta + gamma) + chi ^ 2 / zeta) • dirProj n) := by rfl

/-- Reduced $3 \times 3$ effective acoustic matrix $\mathbb{K}(k_0)$ under purely conservative
phason self-action ($\mathbf{z} = k_0 \nu$). -/
def stiffnessConservative (lam mu zeta gamma chi alpha k0 rho k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2 / rho)) •
    ((mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) • (1 : Mat3) +
      (lam + mu -
        k ^ 2 * ((alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) -
          chi ^ 2 / (k0 + zeta * k ^ 2))) • dirProj n)

theorem stiffnessConservative_def
    (lam mu zeta gamma chi alpha k0 rho k : ℝ) (n : Vec3) :
    stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n =
      (-(k ^ 2 / rho)) •
        ((mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) • (1 : Mat3) +
          (lam + mu -
            k ^ 2 * ((alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) -
              chi ^ 2 / (k0 + zeta * k ^ 2))) • dirProj n) := by rfl

/-- First-order $6 \times 6$ wave state matrix $A = \begin{bmatrix} 0 & I \\ \mathbb{K} & 0
\end{bmatrix}$ on `Idx6 = Fin 3 ⊕ Fin 3`. -/
def waveMatrix6 (K : Mat3) : Mat6 :=
  Matrix.fromBlocks 0 1 K 0

theorem waveMatrix6_def (K : Mat3) : waveMatrix6 K = Matrix.fromBlocks 0 1 K 0 := by rfl

/-- Phonon acoustic block $\mathbb{K}_1 = -k^2 \bigl(\frac{\mu}{\rho} I +
\frac{\lambda + \mu}{\rho} \mathbf{n} \otimes \mathbf{n}\bigr)$. -/
def waveK1 (lam mu rho k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2)) • ((mu / rho) • (1 : Mat3) + ((lam + mu) / rho) • dirProj n)

theorem waveK1_def (lam mu rho k : ℝ) (n : Vec3) :
    waveK1 lam mu rho k n =
      (-(k ^ 2)) • ((mu / rho) • (1 : Mat3) + ((lam + mu) / rho) • dirProj n) := by rfl

/-- Phonon–phason coupling block $\mathbb{K}_2 = -k^2 \bigl(\chi I + \alpha
\mathbf{n} \otimes \mathbf{n}\bigr)$. -/
def waveK2 (chi alpha k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2)) • (chi • (1 : Mat3) + alpha • dirProj n)

theorem waveK2_def (chi alpha k : ℝ) (n : Vec3) :
    waveK2 chi alpha k n = (-(k ^ 2)) • (chi • (1 : Mat3) + alpha • dirProj n) := by rfl

/-- Purely dissipative phason diffusion block $\mathbb{K}_3 = -k^2 \bigl(\frac{\zeta}{\varsigma} I
+ \frac{\gamma}{\varsigma} \mathbf{n} \otimes \mathbf{n}\bigr)$. -/
def waveK3Dissipative (zeta gamma ς k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2)) • ((zeta / ς) • (1 : Mat3) + (gamma / ς) • dirProj n)

theorem waveK3Dissipative_def (zeta gamma ς k : ℝ) (n : Vec3) :
    waveK3Dissipative zeta gamma ς k n =
      (-(k ^ 2)) • ((zeta / ς) • (1 : Mat3) + (gamma / ς) • dirProj n) := by rfl

/-- Complete conservative-plus-dissipative phason block
$\mathbb{K}_3 = -k^2 \bigl(\frac{\zeta + k_0 / k^2}{\varsigma} I +
\frac{\gamma}{\varsigma} \mathbf{n} \otimes \mathbf{n}\bigr)$. -/
def waveK3Complete (zeta gamma k0 ς k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2)) • (((zeta + k0 / k ^ 2) / ς) • (1 : Mat3) + (gamma / ς) • dirProj n)

theorem waveK3Complete_def (zeta gamma k0 ς k : ℝ) (n : Vec3) :
    waveK3Complete zeta gamma k0 ς k n =
      (-(k ^ 2)) • (((zeta + k0 / k ^ 2) / ς) • (1 : Mat3) + (gamma / ς) • dirProj n) := by rfl

/-- Partitioned $3 \times 3$ block constructor on `Idx9 = (Fin 3 ⊕ Fin 3) ⊕ Fin 3`. -/
def blockMatrix3x3 {R : Type*}
    (B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ : Matrix (Fin 3) (Fin 3) R) :
    Matrix Idx9 Idx9 R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)
    (Matrix.fromRows B₁₃ B₂₃)
    (Matrix.fromCols B₃₁ B₃₂)
    B₃₃

theorem blockMatrix3x3_def {R : Type*}
    (B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ : Matrix (Fin 3) (Fin 3) R) :
    blockMatrix3x3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      Matrix.fromBlocks
        (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)
        (Matrix.fromRows B₁₃ B₂₃)
        (Matrix.fromCols B₃₁ B₃₂)
        B₃₃ := by rfl

/-- General $9 \times 9$ coupled wave-diffusion block matrix
$\begin{bmatrix} 0 & I & 0 \\ A_1 & 0 & \rho^{-1} A_2 \\ \varsigma^{-1} A_2 & 0 & A_3
\end{bmatrix}$ on `Idx9`. -/
def quasicrystalBlockMatrix (rho ς : ℝ) (A₁ A₂ A₃ : Mat3) : Mat9 :=
  blockMatrix3x3
    0 1 0
    A₁ 0 ((1 / rho) • A₂)
    ((1 / ς) • A₂) 0 A₃

theorem quasicrystalBlockMatrix_def (rho ς : ℝ) (A₁ A₂ A₃ : Mat3) :
    quasicrystalBlockMatrix rho ς A₁ A₂ A₃ =
      blockMatrix3x3
        0 1 0
        A₁ 0 ((1 / rho) • A₂)
        ((1 / ς) • A₂) 0 A₃ := by rfl

/-- Dissipative $9 \times 9$ evolution matrix $A$ ($\mathbf{z} = \varsigma \dot{\nu}$, Section
5.3). -/
def waveMatrix9Dissipative (lam mu zeta gamma chi alpha rho ς k : ℝ) (n : Vec3) : Mat9 :=
  quasicrystalBlockMatrix rho ς
    (waveK1 lam mu rho k n)
    (waveK2 chi alpha k n)
    (waveK3Dissipative zeta gamma ς k n)

theorem waveMatrix9Dissipative_def (lam mu zeta gamma chi alpha rho ς k : ℝ) (n : Vec3) :
    waveMatrix9Dissipative lam mu zeta gamma chi alpha rho ς k n =
      quasicrystalBlockMatrix rho ς
        (waveK1 lam mu rho k n)
        (waveK2 chi alpha k n)
        (waveK3Dissipative zeta gamma ς k n) := by rfl

/-- Complete $9 \times 9$ evolution matrix $A$ ($\mathbf{z} = k_0 \nu + \varsigma \dot{\nu}$,
Section 5.4). -/
def waveMatrix9Complete (lam mu zeta gamma chi alpha k0 rho ς k : ℝ) (n : Vec3) : Mat9 :=
  quasicrystalBlockMatrix rho ς
    (waveK1 lam mu rho k n)
    (waveK2 chi alpha k n)
    (waveK3Complete zeta gamma k0 ς k n)

theorem waveMatrix9Complete_def (lam mu zeta gamma chi alpha k0 rho ς k : ℝ) (n : Vec3) :
    waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n =
      quasicrystalBlockMatrix rho ς
        (waveK1 lam mu rho k n)
        (waveK2 chi alpha k n)
        (waveK3Complete zeta gamma k0 ς k n) := by rfl

/-- Scaled symmetric structured perturbation matrix
$E = \begin{bmatrix} 0 & 0 & 0 \\ \rho^{-1} E_1 & 0 & \rho^{-1} E_2 \\
\varsigma^{-1} E_2 & 0 & \varsigma^{-1} E_3 \end{bmatrix} \in M_9(\mathbb{R})$ from Section 6.4. -/
def structuredPerturbation (rho ς : ℝ) (E₁ E₂ E₃ : Mat3) : Mat9 :=
  blockMatrix3x3
    0 0 0
    ((1 / rho) • E₁) 0 ((1 / rho) • E₂)
    ((1 / ς) • E₂) 0 ((1 / ς) • E₃)

theorem structuredPerturbation_def (rho ς : ℝ) (E₁ E₂ E₃ : Mat3) :
    structuredPerturbation rho ς E₁ E₂ E₃ =
      blockMatrix3x3
        0 0 0
        ((1 / rho) • E₁) 0 ((1 / rho) • E₂)
        ((1 / ς) • E₂) 0 ((1 / ς) • E₃) := by rfl

/-- Predicate that $E \in M_9(\mathbb{R})$ is an admissible scaled symmetric structured
perturbation of Euclidean operator norm strictly below $\varepsilon$. -/
def IsAdmissibleStructuredPerturbation (rho ς ε : ℝ) (E : Mat9) : Prop :=
  ‖E‖ < ε ∧ ∃ E₁ E₂ E₃ : Mat3,
    E₁.IsSymm ∧ E₂.IsSymm ∧ E₃.IsSymm ∧ E = structuredPerturbation rho ς E₁ E₂ E₃

theorem isAdmissibleStructuredPerturbation_def (rho ς ε : ℝ) (E : Mat9) :
    IsAdmissibleStructuredPerturbation rho ς ε E =
      (‖E‖ < ε ∧ ∃ E₁ E₂ E₃ : Mat3,
        E₁.IsSymm ∧ E₂.IsSymm ∧ E₃.IsSymm ∧ E = structuredPerturbation rho ς E₁ E₂ E₃) := by rfl

@[simp, grind =]
theorem isAdmissibleStructuredPerturbation_iff {rho ς ε : ℝ} {E : Mat9} :
    IsAdmissibleStructuredPerturbation rho ς ε E ↔
      ‖E‖ < ε ∧ ∃ E₁ E₂ E₃ : Mat3,
        E₁.IsSymm ∧ E₂.IsSymm ∧ E₃.IsSymm ∧ E = structuredPerturbation rho ς E₁ E₂ E₃ := by rfl

/-- Structured $\varepsilon$-pseudospectrum
$\sigma_\varepsilon^{\mathrm{Str}}(A) = \bigcup_{E \text{ structured},\, \|E\|_2 < \varepsilon}
\sigma_{\mathbb{C}}(A + E)$ from Section 6.4. -/
def structuredPseudospectrum (rho ς : ℝ) (A : Mat9) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ E : Mat9, IsAdmissibleStructuredPerturbation rho ς ε E ∧
    z ∈ spectrum ℂ (A + E).toComplex}

theorem structuredPseudospectrum_def (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    structuredPseudospectrum rho ς A ε =
      {z : ℂ | ∃ E : Mat9, IsAdmissibleStructuredPerturbation rho ς ε E ∧
        z ∈ spectrum ℂ (A + E).toComplex} := by rfl

@[simp, grind =]
theorem mem_structuredPseudospectrum_iff {rho ς : ℝ} {A : Mat9} {ε : ℝ} {z : ℂ} :
    z ∈ structuredPseudospectrum rho ς A ε ↔
      ∃ E : Mat9, IsAdmissibleStructuredPerturbation rho ς ε E ∧
        z ∈ spectrum ℂ (A + E).toComplex := by rfl

/-- Structured $\varepsilon$-pseudospectral abscissa
$\alpha_\varepsilon^{\mathrm{Str}}(A) =
\sup \{\Re z : z \in \sigma_\varepsilon^{\mathrm{Str}}(A)\}$. -/
def structuredPseudospectralAbscissa (rho ς : ℝ) (A : Mat9) (ε : ℝ) : ℝ :=
  sSup (Complex.re '' structuredPseudospectrum rho ς A ε)

theorem structuredPseudospectralAbscissa_def (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    structuredPseudospectralAbscissa rho ς A ε =
      sSup (Complex.re '' structuredPseudospectrum rho ς A ε) := by rfl

end Papers.arxiv_2410_20570

end
