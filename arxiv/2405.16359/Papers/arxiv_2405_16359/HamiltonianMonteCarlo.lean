module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Probability.Kernel.Composition.ParallelComp

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Kernel.Composition.CompNotation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Dynamics.Flow.Basic

/-!
# Hamiltonian Dynamics and Hamiltonian Monte Carlo

Hamiltonian dynamics on Euclidean phase space and exact invariance of idealized and discretized
Hamiltonian Monte Carlo (HMC) Markov kernels on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`TauCeti.stdSymplecticForm`, `TauCeti.SymplecticForm.hamiltonianFlow`,
`TauCeti.flowOfLipschitz`, `Matrix.J`, `Matrix.symplecticGroup`,
`ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.Kernel`,
`ProbabilityTheory.separableHamiltonian`, `ProbabilityTheory.leapfrogStep`):

* **Symplectic foundations**: `PhaseSpace`, `phaseSpaceBasis`, `phaseSpaceMatrix`,
  `canonicalSymplecticMatrix`, `canonicalSymplecticForm`, `IsSymplecticLinear`, `IsSymplecticMap`,
  `det_eq_one_of_isSymplecticLinear`, `abs_det_eq_one_of_isSymplecticLinear`, and
  `measurePreserving_volume_of_isSymplecticMap`.
* **Canonical Gibbs measure & flows**: `canonicalGibbsDensity`, `canonicalGibbsMeasure`,
  `canonicalGibbsMeasure_eq_prod`, `hamiltonianVectorField_eq_prod_gradient`, `hamiltonianFlow`,
  `hamiltonianFlow_conserves_energy`, `hamiltonianFlow_isSymplectic`,
  `hamiltonianFlow_preserves_volume`, and `hamiltonianFlow_preserves_canonicalMeasure`.
* **Time reversibility & harmonic witness**: `IsLinearInvolution`, `IsReversibleBijection`,
  `IsTimeReversibleODE`, `isTimeReversibleODE_iff`, `momentumFlip`,
  `isLinearInvolution_momentumFlip`, `hamiltonianSystem_reversible_momentumFlip`,
  `separableHamiltonian_reversible_momentumFlip`, `harmonicHamiltonian`, `harmonicFlowMap`,
  `harmonicFlow_eq_hamiltonianFlow`, and `harmonicFlow_symplectic_and_reversible`.
* **Idealized & practical HMC and leapfrog**: `momentumRefreshKernel`,
  `momentumRefreshKernel_invariant`, `exactHMCKernel`, `exactHMCKernel_invariant`,
  `hmcAcceptProb`, `hmcProposalAcceptKernel`, `hmcProposalAcceptKernel_invariant`, `hmcKernel`,
  `hmcKernel_invariant`, `diagonalMassMatrix`, `hmcKineticEnergy_diagonalMassMatrix`,
  `leapfrogStepEquiv`, `leapfrogTrajectoryEquiv`, `leapfrogStep_diagonal_fst`,
  `leapfrogStep_diagonal_snd`, `leapfrogStep_reversible`, `leapfrogTrajectory_reversible`,
  `leapfrogStep_symplectic`, `leapfrogTrajectory_symplectic`, and `hmcKernel_leapfrog_invariant`.
-/

@[expose] public section

open MeasureTheory Set
open ProbabilityTheory (Kernel IsMarkovKernel multivariateGaussian separableHamiltonian
  hmcKineticEnergy leapfrogStep leapfrogTrajectory)
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Gradient

namespace Papers.arxiv_2405_16359

/-! ### Phase Space, Symplectic Matrix, and Symplectic Maps -/

section SymplecticFoundations

/-- Extended phase space $\mathbb{R}^d \times \mathbb{R}^d$ of position–momentum pairs $(q, p)$. -/
abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Standard coordinate basis of `PhaseSpace d` indexed by `Fin d ⊕ Fin d`. -/
noncomputable def phaseSpaceBasis (d : ℕ) : Module.Basis (Fin d ⊕ Fin d) ℝ (PhaseSpace d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Matrix representation of a continuous linear map on `PhaseSpace d` in `phaseSpaceBasis d`. -/
noncomputable def phaseSpaceMatrix (L : PhaseSpace d →L[ℝ] PhaseSpace d) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  LinearMap.toMatrix (phaseSpaceBasis d) (phaseSpaceBasis d) L.toLinearMap

/-- Canonical skew-symmetric symplectic matrix $J = \begin{bmatrix} 0 & -I_d \\ I_d & 0
\end{bmatrix}$ on $\mathbb{R}^{2d}$. -/
def canonicalSymplecticMatrix (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.J (Fin d) ℝ
/-- Block-matrix unfolding of `canonicalSymplecticMatrix`. -/
theorem canonicalSymplecticMatrix_def (d : ℕ) :
    canonicalSymplecticMatrix d = Matrix.fromBlocks 0 (-1) 1 0 := rfl
/-- The canonical symplectic matrix is skew-symmetric: $J^T = -J$. -/
theorem canonicalSymplecticMatrix_transpose (d : ℕ) :
    (canonicalSymplecticMatrix d)ᵀ = -canonicalSymplecticMatrix d := Matrix.J_transpose (Fin d) ℝ
/-- The inverse of `canonicalSymplecticMatrix` is its negative: $J^{-1} = -J$. -/
theorem canonicalSymplecticMatrix_inv (d : ℕ) :
    (canonicalSymplecticMatrix d)⁻¹ = -canonicalSymplecticMatrix d := Matrix.J_inv (Fin d) ℝ
/-- The inverse of `canonicalSymplecticMatrix` is skew-symmetric: $(J^{-1})^T = -J^{-1}$. -/
theorem canonicalSymplecticMatrix_inv_transpose (d : ℕ) :
    ((canonicalSymplecticMatrix d)⁻¹)ᵀ = -(canonicalSymplecticMatrix d)⁻¹ := by
  rw [canonicalSymplecticMatrix_inv, Matrix.transpose_neg, canonicalSymplecticMatrix_transpose]

/-- The quadratic form of `canonicalSymplecticMatrix` vanishes identically: $x^T J x = 0$. -/
theorem dotProduct_canonicalSymplecticMatrix_mulVec_self (d : ℕ) (x : Fin d ⊕ Fin d → ℝ) :
    x ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ x) =
      -(x ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ x)) :=
    calc x ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ x)
        = (x ᵥ* canonicalSymplecticMatrix d) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ ((canonicalSymplecticMatrix d)ᵀ *ᵥ x) := by
          rw [dotProduct_comm, Matrix.mulVec_transpose]
      _ = -(x ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ x)) := by
          simp [canonicalSymplecticMatrix_transpose, Matrix.neg_mulVec]
  linarith

/-- Canonical symplectic form $\omega_0((q_1, p_1), (q_2, p_2)) = \langle q_1, p_2 \rangle -
\langle p_1, q_2 \rangle$ on `PhaseSpace d`, whose Hamiltonian vector field gives Hamilton's
equations $\dot{q} = \nabla_p H$, $\dot{p} = -\nabla_q H$. -/
noncomputable def canonicalSymplecticForm (d : ℕ) : TauCeti.SymplecticForm (PhaseSpace d) :=
  TauCeti.stdSymplecticForm
/-- Coordinate evaluation of `canonicalSymplecticForm`. -/
@[simp] theorem canonicalSymplecticForm_apply (u v : PhaseSpace d) :
    canonicalSymplecticForm d u v = ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫ :=
  TauCeti.stdSymplecticForm_apply u v

/-- Matrix pairing $u^T J v$ equals $-\omega_0(u, v)$ in the standard phase-space basis. -/
theorem dotProduct_canonicalSymplecticMatrix_mulVec (u v : PhaseSpace d) :
    (phaseSpaceBasis d).repr u ⬝ᵥ (canonicalSymplecticMatrix d *ᵥ (phaseSpaceBasis d).repr v) =
      -canonicalSymplecticForm d u v := by
  have hinl : ∀ (x : PhaseSpace d) (i : Fin d), (phaseSpaceBasis d).repr x (Sum.inl i) = x.1 i :=
    fun x i ↦ by simp [phaseSpaceBasis, Module.Basis.prod_repr_inl]
  have hinr : ∀ (x : PhaseSpace d) (i : Fin d), (phaseSpaceBasis d).repr x (Sum.inr i) = x.2 i :=
    fun x i ↦ by simp [phaseSpaceBasis, Module.Basis.prod_repr_inr]
  have hmul : canonicalSymplecticMatrix d *ᵥ (phaseSpaceBasis d).repr v =
      Sum.elim (fun i ↦ -(v.2 i)) (fun i ↦ v.1 i) := by
    ext k; cases k <;> simp [canonicalSymplecticMatrix, Matrix.J, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply, hinl, hinr]
  rw [hmul, dotProduct, Fintype.sum_sum_type]
  simp only [hinl, hinr, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib,
    canonicalSymplecticForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct]
  have h1 : ∑ i : Fin d, v.2 i * u.1 i = ∑ i : Fin d, u.1 i * v.2 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ i : Fin d, v.1 i * u.2 i = ∑ i : Fin d, u.2 i * v.1 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- A continuous linear map $L$ on `PhaseSpace d` is *symplectic* if $M^T J M = J$. -/
def IsSymplecticLinear (L : PhaseSpace d →L[ℝ] PhaseSpace d) : Prop :=
  (phaseSpaceMatrix L)ᵀ * canonicalSymplecticMatrix d * phaseSpaceMatrix L =
    canonicalSymplecticMatrix d
/-- Characterization of `IsSymplecticLinear`. -/
@[simp] theorem isSymplecticLinear_iff {L : PhaseSpace d →L[ℝ] PhaseSpace d} :
    IsSymplecticLinear L ↔
      (phaseSpaceMatrix L)ᵀ * canonicalSymplecticMatrix d * phaseSpaceMatrix L =
        canonicalSymplecticMatrix d := Iff.rfl

/-- A continuous linear map on `PhaseSpace d` is symplectic iff it preserves
`canonicalSymplecticForm d`. -/
theorem isSymplecticLinear_iff_preserves_form (L : PhaseSpace d →L[ℝ] PhaseSpace d) :
    IsSymplecticLinear L ↔
      ∀ u v : PhaseSpace d,
        canonicalSymplecticForm d (L u) (L v) = canonicalSymplecticForm d u v := by
  let M := phaseSpaceMatrix L; let J := canonicalSymplecticMatrix d
  have hmv : ∀ w : PhaseSpace d, M *ᵥ (phaseSpaceBasis d).repr w = (phaseSpaceBasis d).repr (L w) :=
    fun w ↦ by simpa [M, phaseSpaceMatrix] using
      LinearMap.toMatrix_mulVec_repr (phaseSpaceBasis d) (phaseSpaceBasis d) L.toLinearMap w
  have hpair : ∀ u v : PhaseSpace d,
      -canonicalSymplecticForm d (L u) (L v) =
        (phaseSpaceBasis d).repr u ⬝ᵥ ((Mᵀ * J * M) *ᵥ (phaseSpaceBasis d).repr v) := fun u v ↦ by
    rw [← dotProduct_canonicalSymplecticMatrix_mulVec, ← hmv u, ← hmv v]
    change (M *ᵥ ⇑((phaseSpaceBasis d).repr u)) ⬝ᵥ (J *ᵥ (M *ᵥ ⇑((phaseSpaceBasis d).repr v))) = _
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hL u v
    have h1 := hpair u v; rw [hL, dotProduct_canonicalSymplecticMatrix_mulVec] at h1; linarith
  · intro hpres; refine Matrix.ext fun i j ↦ ?_
    let ui := phaseSpaceBasis d i; let vj := phaseSpaceBasis d j
    have h1 := hpair ui vj
    rw [hpres ui vj, ← dotProduct_canonicalSymplecticMatrix_mulVec] at h1
    have hri : ⇑((phaseSpaceBasis d).repr ui) = Pi.single i 1 := by
      ext k; simp [ui, Pi.single_apply, Finsupp.single_apply, eq_comm]
    have hrj : ⇑((phaseSpaceBasis d).repr vj) = Pi.single j 1 := by
      ext k; simp [vj, Pi.single_apply, Finsupp.single_apply, eq_comm]
    simpa [M, J, hri, hrj, Matrix.mulVec_single, dotProduct_single] using h1.symm

/-- Every symplectic linear map has determinant $1$. -/
theorem det_eq_one_of_isSymplecticLinear {L : PhaseSpace d →L[ℝ] PhaseSpace d}
    (hL : IsSymplecticLinear L) : L.det = 1 := by
  have hmem : (phaseSpaceMatrix L)ᵀ ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    rw [SymplecticGroup.mem_iff, Matrix.transpose_transpose]; exact hL
  change LinearMap.det L.toLinearMap = 1
  rw [← LinearMap.det_toMatrix (phaseSpaceBasis d) L.toLinearMap, ← Matrix.det_transpose]
  exact SymplecticGroup.det_eq_one hmem
/-- Every symplectic linear map has unit absolute determinant: $|\det L| = 1$. -/
theorem abs_det_eq_one_of_isSymplecticLinear {L : PhaseSpace d →L[ℝ] PhaseSpace d}
    (hL : IsSymplecticLinear L) : |L.det| = 1 := by
  rw [det_eq_one_of_isSymplecticLinear hL, abs_one]

/-- A $C^1$ map $\psi$ on `PhaseSpace d` is *symplectic* if its Jacobian is symplectic everywhere.
-/
def IsSymplecticMap (ψ : PhaseSpace d → PhaseSpace d) : Prop :=
  ContDiff ℝ 1 ψ ∧ ∀ x : PhaseSpace d, IsSymplecticLinear (fderiv ℝ ψ x)
/-- Characterization of `IsSymplecticMap`. -/
@[simp] theorem isSymplecticMap_iff {ψ : PhaseSpace d → PhaseSpace d} :
    IsSymplecticMap ψ ↔
      ContDiff ℝ 1 ψ ∧ ∀ x : PhaseSpace d, IsSymplecticLinear (fderiv ℝ ψ x) := Iff.rfl
/-- A symplectic map is Borel measurable. -/
theorem IsSymplecticMap.measurable {ψ : PhaseSpace d → PhaseSpace d} (hψ : IsSymplecticMap ψ) :
    Measurable ψ := hψ.1.continuous.measurable

/-- Composition of symplectic maps is symplectic. -/
theorem IsSymplecticMap.comp {ψ₁ ψ₂ : PhaseSpace d → PhaseSpace d}
    (h₁ : IsSymplecticMap ψ₁) (h₂ : IsSymplecticMap ψ₂) : IsSymplecticMap (ψ₁ ∘ ψ₂) := by
  refine ⟨h₁.1.comp h₂.1, fun x ↦ ?_⟩
  rw [fderiv_comp x (h₁.1.differentiable one_ne_zero (ψ₂ x)) (h₂.1.differentiable one_ne_zero x),
    isSymplecticLinear_iff_preserves_form]
  intro u v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (isSymplecticLinear_iff_preserves_form _).mp (h₁.2 (ψ₂ x)),
    (isSymplecticLinear_iff_preserves_form _).mp (h₂.2 x)]

/-- Any bijective symplectic map on `PhaseSpace d` preserves Lebesgue measure (`volume`). -/
theorem measurePreserving_volume_of_isSymplecticMap
    (ψ : PhaseSpace d ≃ PhaseSpace d) (hψ : IsSymplecticMap ψ) :
    MeasurePreserving ψ volume volume := by
  have hmeas := hψ.measurable
  have hvol : (phaseSpaceBasis d).addHaar = (volume : Measure (PhaseSpace d)) := by
    rw [phaseSpaceBasis, Module.Basis.prod_addHaar,
      (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume, Measure.volume_eq_prod]
  refine ⟨hmeas, ?_⟩; ext s hs; rw [Measure.map_apply hmeas hs]
  have hf' : ∀ x ∈ ψ ⁻¹' s, HasFDerivWithinAt ψ (fderiv ℝ ψ x) (ψ ⁻¹' s) x := fun x _ ↦
    (hψ.1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (phaseSpaceBasis d).addHaar (hmeas hs) hf' ψ.injective.injOn (fun _ ↦ 1)
  rw [hvol, ψ.image_preimage s, setLIntegral_one] at hcov
  have hdet : ∀ x ∈ ψ ⁻¹' s, ENNReal.ofReal |(fderiv ℝ ψ x).det| * 1 = 1 := fun x _ ↦ by
    rw [abs_det_eq_one_of_isSymplecticLinear (hψ.2 x), ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun (hmeas hs) hdet, setLIntegral_one] at hcov
  exact hcov.symm

end SymplecticFoundations

/-! ### Canonical Gibbs Measure, Hamilton's Equations, and Symplectic Flows -/

section HamiltonianFlows

variable {d : ℕ}

/-- Canonical Gibbs Lebesgue density $f^H(x) = Z^{-1} \exp(-H(x))$ on `PhaseSpace d`. -/
noncomputable def canonicalGibbsDensity (H : PhaseSpace d → ℝ) (Z : ℝ) (x : PhaseSpace d) : ℝ :=
  Z⁻¹ * Real.exp (-H x)
/-- Canonical Gibbs measure $\mu^H(dx) = Z^{-1} \exp(-H(x))\,dx$ on `PhaseSpace d`. -/
noncomputable def canonicalGibbsMeasure (H : PhaseSpace d → ℝ) (Z : ℝ) : Measure (PhaseSpace d) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (canonicalGibbsDensity H Z x))

private lemma measurable_canonicalGibbsDensity_ennreal {H : PhaseSpace d → ℝ}
    (hH : Measurable H) (Z : ℝ) :
    Measurable (fun x ↦ ENNReal.ofReal (canonicalGibbsDensity H Z x)) :=
  (measurable_const.mul hH.neg.exp).ennreal_ofReal

private lemma measurePreserving_canonicalGibbsMeasure_of_invariant
    {φ : PhaseSpace d → PhaseSpace d} {H : PhaseSpace d → ℝ} (hH : Measurable H)
    (hφ : MeasurePreserving φ volume volume) (hinv : ∀ x, H (φ x) = H x) (Z : ℝ) :
    MeasurePreserving φ (canonicalGibbsMeasure H Z) (canonicalGibbsMeasure H Z) := by
  let f : PhaseSpace d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (canonicalGibbsDensity H Z x)
  have hf := measurable_canonicalGibbsDensity_ennreal hH Z
  refine ⟨hφ.measurable, ?_⟩; ext D hD
  rw [Measure.map_apply hφ.measurable hD, canonicalGibbsMeasure,
    withDensity_apply f (hφ.measurable hD), withDensity_apply f hD,
    ← lintegral_indicator (hφ.measurable hD), ← lintegral_indicator hD]
  have hcomp : ∀ x : PhaseSpace d, (φ ⁻¹' D).indicator f x = D.indicator f (φ x) := fun x ↦ by
    by_cases hx : φ x ∈ D
    · rw [indicator_of_mem (show x ∈ φ ⁻¹' D from hx), indicator_of_mem hx]
      simp [f, canonicalGibbsDensity, hinv x]
    · simp [hx]
  simp_rw [hcomp]; exact hφ.lintegral_comp (hf.indicator hD)

/-- Product factorization of `canonicalGibbsMeasure` for a separable Hamiltonian
$H(q, p) = V(q) + \frac{1}{2} \langle p, M^{-1} p \rangle$ with positive-definite $M$ into a
position factor times $\mathcal{N}(0, M)$. -/
theorem canonicalGibbsMeasure_eq_prod {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V) (Z : ℝ) :
    canonicalGibbsMeasure (separableHamiltonian M V) Z =
      (volume.withDensity fun q : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Z⁻¹ * ((2 * Real.pi) ^ ((d : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)) *
          Real.exp (-V q))).prod (multivariateGaussian 0 M) := by
  set cM : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2)
  set cMinv : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < M.det := hM.det_pos
  have hcM_mul : cMinv * cM = 1 := by
    have h1 : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi]; simp [neg_div]
    have h2 : M.det ^ ((1 : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hdet]; simp [neg_div]
    dsimp [cM, cMinv]
    linear_combination (M.det ^ ((1 : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2)) * h1 + h2
  have hgauss : ∀ p : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianPDFReal 0 M p =
        cM * Real.exp (-hmcKineticEnergy M p) := fun p ↦ by
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M) p,
      ProbabilityTheory.hmcKineticEnergy_def]
    simp only [Fintype.card_fin, sub_zero, cM]; congr 2; ring
  have hq_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Z⁻¹ * cMinv * Real.exp (-V q))) :=
    (measurable_const.mul hV.neg.exp).ennreal_ofReal
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0,
    prod_withDensity hq_meas (TauCeti.Probability.measurable_multivariateGaussianPDF 0 M),
    ← Measure.volume_eq_prod, canonicalGibbsMeasure]
  congr 1; funext x
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M) x.2, hgauss x.2,
    canonicalGibbsDensity, ProbabilityTheory.separableHamiltonian_def]
  rcases le_or_gt 0 Z⁻¹ with hZ | hZ
  · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [neg_add, Real.exp_add]
    linear_combination -(Z⁻¹ * Real.exp (-V x.1) * Real.exp (-hmcKineticEnergy M x.2)) * hcM_mul
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hZ.le (Real.exp_pos _).le),
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hZ.le (by positivity)) (Real.exp_pos _).le), zero_mul]

/-- Explicit Hamilton equations: at any differentiability point $(q, p)$ of $H$, the Hamiltonian
vector field equals $(\nabla_p H(q, p), -\nabla_q H(q, p))$. -/
theorem hamiltonianVectorField_eq_prod_gradient {H : PhaseSpace d → ℝ}
    {q p : EuclideanSpace ℝ (Fin d)} (hH : DifferentiableAt ℝ H (q, p)) :
    (canonicalSymplecticForm d).hamiltonianVectorField H (q, p) =
      (gradient (fun p' ↦ H (q, p')) p, -gradient (fun q' ↦ H (q', p)) q) := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hq : HasFDerivAt (fun q' ↦ H (q', p))
      ((fderiv ℝ H (q, p)).comp (ContinuousLinearMap.inl ℝ _ _)) q :=
    hH.hasFDerivAt.comp q (by simpa [ContinuousLinearMap.inl] using
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const p q))
  have hp : HasFDerivAt (fun p' ↦ H (q, p'))
      ((fderiv ℝ H (q, p)).comp (ContinuousLinearMap.inr ℝ _ _)) p :=
    hH.hasFDerivAt.comp p (by simpa [ContinuousLinearMap.inr] using
      (hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
  have hgq : ⟪gradient (fun q' ↦ H (q', p)) q, v.1⟫ = fderiv ℝ H (q, p) (v.1, 0) := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v.1)
        (hq.differentiableAt.hasGradientAt.hasFDerivAt.unique hq)
  have hgp : ⟪gradient (fun p' ↦ H (q, p')) p, v.2⟫ = fderiv ℝ H (q, p) (0, v.2) := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v.2)
        (hp.differentiableAt.hasGradientAt.hasFDerivAt.unique hp)
  have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  rw [canonicalSymplecticForm_apply, inner_neg_left, sub_neg_eq_add, hgp, hgq, add_comm,
    ← map_add, ← hv]

/-- Autonomous Hamiltonian flow on `PhaseSpace d` for a globally Lipschitz Hamiltonian field. -/
noncomputable def hamiltonianFlow (H : PhaseSpace d → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H)) :
    Flow ℝ (PhaseSpace d) :=
  (canonicalSymplecticForm d).hamiltonianFlow H hX

/-- Bundled bijection for the time-$t$ Hamiltonian flow map, with inverse given by time $-t$. -/
noncomputable def hamiltonianFlowEquiv (H : PhaseSpace d → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H)) (t : ℝ) :
    PhaseSpace d ≃ PhaseSpace d where
  toFun := hamiltonianFlow H hX t
  invFun := hamiltonianFlow H hX (-t)
  left_inv x := Flow.map_neg_apply_map (hamiltonianFlow H hX) t x
  right_inv x := Flow.map_apply_map_neg (hamiltonianFlow H hX) t x

/-- Conservation of the Hamiltonian along its flow: $H(\phi_t(x)) = H(x)$. -/
theorem hamiltonianFlow_conserves_energy {H : PhaseSpace d → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H))
    (t : ℝ) (x : PhaseSpace d) : H (hamiltonianFlow H hX t x) = H x :=
  (canonicalSymplecticForm d).hamiltonianFlow_conserves H hX t x

/-- The derivative of a $C^2$ Hamiltonian flow preserves `canonicalSymplecticForm d`. -/
theorem hamiltonianFlow_preserves_symplecticForm {H : PhaseSpace d → ℝ} {K : ℝ≥0}
    (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H))
    (t : ℝ) (x u v : PhaseSpace d) :
    canonicalSymplecticForm d
      (fderiv ℝ (hamiltonianFlow H hX t) x u) (fderiv ℝ (hamiltonianFlow H hX t) x v) =
      canonicalSymplecticForm d u v :=
  (canonicalSymplecticForm d).apply_fderiv_hamiltonianFlow H hX hH t x u v

/-- Poincaré's theorem: every time-$t$ flow map of a $C^2$ Hamiltonian with globally Lipschitz
Hamiltonian vector field is symplectic. -/
theorem hamiltonianFlow_isSymplectic {H : PhaseSpace d → ℝ} {K : ℝ≥0} (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H)) (t : ℝ) :
    IsSymplecticMap (hamiltonianFlow H hX t) := by
  refine ⟨(canonicalSymplecticForm d).contDiff_hamiltonianFlow_apply H 0 hX
    (by simpa using hH) t, fun x ↦ ?_⟩
  rw [isSymplecticLinear_iff_preserves_form]
  exact hamiltonianFlow_preserves_symplecticForm hH hX t x

/-- Liouville's theorem: every time-$t$ map of a $C^2$ Hamiltonian flow preserves `volume`. -/
theorem hamiltonianFlow_preserves_volume {H : PhaseSpace d → ℝ} {K : ℝ≥0} (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H)) (t : ℝ) :
    MeasurePreserving (hamiltonianFlow H hX t) volume volume :=
  measurePreserving_volume_of_isSymplecticMap (hamiltonianFlowEquiv H hX t)
    (hamiltonianFlow_isSymplectic hH hX t)

/-- Preservation of the canonical Gibbs measure under every time-$t$ map of a $C^2$ Hamiltonian
flow. -/
theorem hamiltonianFlow_preserves_canonicalMeasure {H : PhaseSpace d → ℝ} {K : ℝ≥0}
    (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField H)) (Z t : ℝ) :
    MeasurePreserving (hamiltonianFlow H hX t)
      (canonicalGibbsMeasure H Z) (canonicalGibbsMeasure H Z) :=
  measurePreserving_canonicalGibbsMeasure_of_invariant hH.continuous.measurable
    (hamiltonianFlow_preserves_volume hH hX t) (hamiltonianFlow_conserves_energy hX t) Z

end HamiltonianFlows

/-! ### Time Reversibility and Separable Hamiltonian Systems -/

section TimeReversibility

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear map $S : V \to V$ is a *linear involution* if $S \circ S = \mathrm{id}$. -/
def IsLinearInvolution (S : V →L[ℝ] V) : Prop := S.comp S = ContinuousLinearMap.id ℝ V
/-- Characterization of `IsLinearInvolution`. -/
@[simp] theorem isLinearInvolution_iff {S : V →L[ℝ] V} :
    IsLinearInvolution S ↔ S.comp S = ContinuousLinearMap.id ℝ V := Iff.rfl
/-- Applying a linear involution twice returns the original vector. -/
theorem IsLinearInvolution.apply_apply {S : V →L[ℝ] V} (hS : IsLinearInvolution S) (x : V) :
    S (S x) = x := by simpa using congrArg (fun L : V →L[ℝ] V ↦ L x) hS

/-- A bijection $\varphi : V \simeq V$ is *reversible* with respect to $S$ if
$S \circ \varphi = \varphi^{-1} \circ S$. -/
def IsReversibleBijection (φ : V ≃ V) (S : V →L[ℝ] V) : Prop := ∀ x : V, S (φ x) = φ.symm (S x)
/-- Characterization of `IsReversibleBijection`. -/
@[simp] theorem isReversibleBijection_iff {φ : V ≃ V} {S : V →L[ℝ] V} :
    IsReversibleBijection φ S ↔ ∀ x : V, S (φ x) = φ.symm (S x) := Iff.rfl
/-- A reversible bijection satisfies $\varphi(S(\varphi(x))) = S(x)$. -/
theorem IsReversibleBijection.apply_comp_apply {φ : V ≃ V} {S : V →L[ℝ] V}
    (hφ : IsReversibleBijection φ S) (x : V) : φ (S (φ x)) = S x := by
  rw [hφ x, φ.apply_symm_apply]

/-- A globally Lipschitz ODE $\dot{x} = u(x)$ is *time reversible* with respect to $S$ if its flow
satisfies $S(\phi_t(x)) = \phi_{-t}(S(x))$ for all $t \in \mathbb{R}$ and $x \in V$. -/
def IsTimeReversibleODE [CompleteSpace V] (u : V → V) {K : ℝ≥0} (hu : LipschitzWith K u)
    (S : V →L[ℝ] V) : Prop :=
  ∀ t : ℝ, ∀ x : V, S (TauCeti.flowOfLipschitz u hu t x) =
    TauCeti.flowOfLipschitz u hu (-t) (S x)

/-- Infinitesimal characterization of time reversibility: a globally Lipschitz ODE $\dot{x} = u(x)$
is time reversible with respect to a linear involution $S$ iff $S \circ u = -u \circ S$. -/
theorem isTimeReversibleODE_iff [CompleteSpace V] {u : V → V} {K : ℝ≥0} (hu : LipschitzWith K u)
    {S : V →L[ℝ] V} (hS : IsLinearInvolution S) :
    IsTimeReversibleODE u hu S ↔ ∀ x : V, S (u x) = -u (S x) := by
  have hneg : ∀ (y : V) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ TauCeti.flowOfLipschitz u hu (-r) y)
        (-u (TauCeti.flowOfLipschitz u hu (-s) y)) s := fun y s ↦ by
    simpa [Function.comp_def] using
      HasDerivAt.scomp s (TauCeti.hasDerivAt_flowOfLipschitz hu y (-s)) (hasDerivAt_neg s)
  constructor
  · intro hrev x
    have h1 : HasDerivAt (fun t : ℝ ↦ S (TauCeti.flowOfLipschitz u hu t x)) (S (u x)) 0 := by
      have hd := S.hasFDerivAt.comp_hasDerivAt 0 (TauCeti.hasDerivAt_flowOfLipschitz hu x 0)
      rw [Flow.map_zero_apply] at hd; exact hd
    have h2 : HasDerivAt (fun t : ℝ ↦ TauCeti.flowOfLipschitz u hu (-t) (S x)) (-u (S x)) 0 := by
      have hd := hneg (S x) 0; rw [neg_zero, Flow.map_zero_apply] at hd; exact hd
    exact h1.unique ((funext fun t ↦ hrev t x) ▸ h2)
  · intro hanti t x
    let γ : ℝ → V := fun s ↦ S (TauCeti.flowOfLipschitz u hu (-s) (S x))
    have hγ : ∀ s : ℝ, HasDerivAt γ (u (γ s)) s := fun s ↦ by
      refine (S.hasFDerivAt.comp_hasDerivAt s (hneg (S x) s)).congr_deriv ?_
      change S (-u (TauCeti.flowOfLipschitz u hu (-s) (S x))) = u (γ s)
      rw [map_neg, hanti, neg_neg]
    have hsol := TauCeti.eq_flowOfLipschitz hu hγ t
    have hγ0 : γ 0 = x := by simp [γ, hS.apply_apply]
    rw [hγ0] at hsol; simpa [γ, hS.apply_apply] using (congrArg S hsol).symm

/-- Momentum-flip involution $S(q, p) = (q, -p)$ as a continuous linear map on `PhaseSpace d`. -/
def momentumFlip (d : ℕ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).prod
    (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
/-- Pointwise evaluation of `momentumFlip`. -/
@[simp] theorem momentumFlip_apply {d : ℕ} (x : PhaseSpace d) :
    momentumFlip d x = (x.1, -x.2) := rfl
/-- `momentumFlip` is a linear involution. -/
theorem isLinearInvolution_momentumFlip (d : ℕ) : IsLinearInvolution (momentumFlip d) := by
  ext x <;> simp
/-- `momentumFlip` preserves Lebesgue measure on `PhaseSpace d`. -/
theorem measurePreserving_momentumFlip (d : ℕ) :
    MeasurePreserving (momentumFlip d) volume volume :=
  ProbabilityTheory.measurePreserving_momentumFlip_volume

/-- Reversibility of separable Hamiltonian systems: if $H(q, p) = V(q) + K(p)$ with differentiable
$V, K$, even kinetic energy $K(-p) = K(p)$, and globally Lipschitz Hamiltonian vector field, then
the Hamiltonian ODE is time reversible with respect to `momentumFlip d`. -/
theorem hamiltonianSystem_reversible_momentumFlip {d : ℕ}
    {V K : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V) (hK : Differentiable ℝ K)
    (hK_even : ∀ p, K (-p) = K p) {L : ℝ≥0}
    (hX : LipschitzWith L
      ((canonicalSymplecticForm d).hamiltonianVectorField (fun x : PhaseSpace d ↦ V x.1 + K x.2))) :
    IsTimeReversibleODE
      ((canonicalSymplecticForm d).hamiltonianVectorField (fun x : PhaseSpace d ↦ V x.1 + K x.2))
      hX (momentumFlip d) := by
  rw [isTimeReversibleODE_iff hX (isLinearInvolution_momentumFlip d)]
  intro ⟨q, p⟩
  have hH : Differentiable ℝ (fun x : PhaseSpace d ↦ V x.1 + K x.2) :=
    (hV.comp differentiable_fst).add (hK.comp differentiable_snd)
  have hgrad_neg : gradient K (-p) = -gradient K p := by
    have h1 : HasFDerivAt (fun y ↦ K (-y))
        ((fderiv ℝ K (-p)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) p :=
      (hK (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
    have h2 : HasFDerivAt (fun y ↦ K (-y)) (fderiv ℝ K p) p := by
      have heq : (fun y ↦ K (-y)) = K := funext hK_even
      rw [heq]; exact (hK p).hasFDerivAt
    refine ext_inner_right ℝ fun w ↦ ?_
    have hw := congrArg (fun F : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ F w) (h1.unique h2)
    have hL1 : fderiv ℝ K (-p) (-w) = ⟪gradient K (-p), -w⟫ := by
      rw [(hK (-p)).hasGradientAt.hasFDerivAt.fderiv]; simp
    have hL2 : fderiv ℝ K p w = ⟪gradient K p, w⟫ := by
      rw [(hK p).hasGradientAt.hasFDerivAt.fderiv]; simp
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, hL1, hL2,
      inner_neg_right] at hw
    rw [inner_neg_left]; linarith
  have hXeq : ∀ q' p',
      (canonicalSymplecticForm d).hamiltonianVectorField
        (fun x : PhaseSpace d ↦ V x.1 + K x.2) (q', p') =
        (gradient K p', -gradient V q') := fun q' p' ↦ by
    rw [hamiltonianVectorField_eq_prod_gradient (hH (q', p'))]; congr 1
    · have h1 : HasFDerivAt (fun p'' ↦ V q' + K p'') (fderiv ℝ K p') p' := by
        simpa using (hasFDerivAt_const (V q') p').fun_add (hK p').hasFDerivAt
      rw [gradient, gradient, h1.fderiv]
    · congr 1
      have h2 : HasFDerivAt (fun q'' ↦ V q'' + K p') (fderiv ℝ V q') q' := by
        simpa using (hV q').hasFDerivAt.fun_add (hasFDerivAt_const (K p') q')
      rw [gradient, gradient, h2.fderiv]
  simp only [momentumFlip_apply]; rw [hXeq q p, hXeq q (-p), hgrad_neg]; ext <;> simp

/-- For a symmetric mass matrix $M$, the quadratic kinetic energy $K_M(p) = \frac{1}{2}\langle p,
M^{-1} p\rangle$ is even and yields a momentum-flip-reversible Hamiltonian system. -/
theorem separableHamiltonian_reversible_momentumFlip {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Differentiable ℝ V) {L : ℝ≥0}
    (hX : LipschitzWith L
      ((canonicalSymplecticForm d).hamiltonianVectorField (separableHamiltonian M V))) :
    IsTimeReversibleODE
      ((canonicalSymplecticForm d).hamiltonianVectorField (separableHamiltonian M V))
      hX (momentumFlip d) :=
  hamiltonianSystem_reversible_momentumFlip hV
    (fun p ↦ (ProbabilityTheory.hasFDerivAt_hmcKineticEnergy hM p).differentiableAt)
    (ProbabilityTheory.hmcKineticEnergy_neg M) hX

end TimeReversibility

/-! ### Harmonic Oscillator Witness -/

section HarmonicOscillator

/-- One-dimensional harmonic oscillator Hamiltonian $H(q, p) = \frac{1}{2} q^2 + \frac{1}{2} p^2$
on `PhaseSpace 1`. -/
noncomputable def harmonicHamiltonian (x : PhaseSpace 1) : ℝ :=
  (1 / 2 : ℝ) * ‖x.1‖ ^ 2 + (1 / 2 : ℝ) * ‖x.2‖ ^ 2
/-- Explicit clockwise rotation flow of the harmonic oscillator in the $(q, p)$-plane. -/
noncomputable def harmonicFlowMap (t : ℝ) (x : PhaseSpace 1) : PhaseSpace 1 :=
  (Real.cos t • x.1 + Real.sin t • x.2, -(Real.sin t • x.1) + Real.cos t • x.2)

private lemma contDiff_harmonicHamiltonian : ContDiff ℝ 2 harmonicHamiltonian := by
  have h1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2) := by
    have : (fun q : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2) =
        fun q ↦ (1 / 2 : ℝ) * ⟪q, q⟫ := by ext q; rw [real_inner_self_eq_norm_sq]
    rw [this]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  exact (h1.comp contDiff_fst).add (h1.comp contDiff_snd)

private lemma hamiltonianVectorField_harmonicHamiltonian (x : PhaseSpace 1) :
    (canonicalSymplecticForm 1).hamiltonianVectorField harmonicHamiltonian x = (x.2, -x.1) := by
  rcases x with ⟨q, p⟩
  rw [hamiltonianVectorField_eq_prod_gradient
    (contDiff_harmonicHamiltonian.differentiable (by norm_num) (q, p))]
  have hq : gradient (fun q' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖q'‖ ^ 2 + (1 / 2 : ℝ) * ‖p‖ ^ 2) q = q := by
    simpa [one_smul] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) ((1 / 2 : ℝ) * ‖p‖ ^ 2) q
  have hp : gradient (fun p' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖p'‖ ^ 2) p = p := by
    have hcomm : (fun p' : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖p'‖ ^ 2) =
        fun p' ↦ (1 / 2 : ℝ) * ‖p'‖ ^ 2 + (1 / 2 : ℝ) * ‖q‖ ^ 2 := by ext p'; ring
    rw [hcomm]
    simpa [one_smul] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) ((1 / 2 : ℝ) * ‖q‖ ^ 2) p
  exact Prod.ext hp (congrArg Neg.neg hq)

/-- The Hamiltonian vector field of the harmonic oscillator is $1$-Lipschitz. -/
theorem lipschitzWith_harmonicHamiltonian :
    LipschitzWith 1 ((canonicalSymplecticForm 1).hamiltonianVectorField harmonicHamiltonian) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [hamiltonianVectorField_harmonicHamiltonian, hamiltonianVectorField_harmonicHamiltonian]
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, dist_neg_neg]; exact le_of_eq (max_comm _ _)

/-- The Hamiltonian flow of `harmonicHamiltonian` coincides with `harmonicFlowMap`. -/
theorem harmonicFlow_eq_hamiltonianFlow (t : ℝ) (x : PhaseSpace 1) :
    hamiltonianFlow harmonicHamiltonian lipschitzWith_harmonicHamiltonian t x =
      harmonicFlowMap t x := by
  symm
  have hγ : ∀ s : ℝ, HasDerivAt (fun r ↦ harmonicFlowMap r x)
      ((canonicalSymplecticForm 1).hamiltonianVectorField harmonicHamiltonian
        (harmonicFlowMap s x)) s := fun s ↦ by
    rw [hamiltonianVectorField_harmonicHamiltonian]
    have h1 : HasDerivAt (fun r ↦ Real.cos r • x.1 + Real.sin r • x.2)
        (-(Real.sin s • x.1) + Real.cos s • x.2) s :=
      (((Real.hasDerivAt_cos s).smul_const x.1).fun_add
        ((Real.hasDerivAt_sin s).smul_const x.2)).congr_deriv (by simp [neg_smul])
    have h2 : HasDerivAt (fun r ↦ -(Real.sin r • x.1) + Real.cos r • x.2)
        (-(Real.cos s • x.1 + Real.sin s • x.2)) s :=
      ((((Real.hasDerivAt_sin s).smul_const x.1).fun_neg).fun_add
        ((Real.hasDerivAt_cos s).smul_const x.2)).congr_deriv (by rw [neg_add, neg_smul])
    exact h1.prodMk h2
  have h0 : harmonicFlowMap 0 x = x := by simp [harmonicFlowMap]
  rw [hamiltonianFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq]
  simpa [h0] using TauCeti.eq_flowOfLipschitz lipschitzWith_harmonicHamiltonian hγ t

/-- Non-vacuous witness: the harmonic oscillator flow is symplectic, preserves the canonical Gibbs
measure, and is time reversible with respect to momentum flip. -/
theorem harmonicFlow_symplectic_and_reversible (Z t : ℝ) :
    IsSymplecticMap (harmonicFlowMap t) ∧
      MeasurePreserving (harmonicFlowMap t)
        (canonicalGibbsMeasure harmonicHamiltonian Z)
        (canonicalGibbsMeasure harmonicHamiltonian Z) ∧
      ∀ x : PhaseSpace 1,
        momentumFlip 1 (harmonicFlowMap t x) = harmonicFlowMap (-t) (momentumFlip 1 x) := by
  have heq : harmonicFlowMap t =
      hamiltonianFlow harmonicHamiltonian lipschitzWith_harmonicHamiltonian t :=
    funext fun x ↦ (harmonicFlow_eq_hamiltonianFlow t x).symm
  refine ⟨heq ▸ hamiltonianFlow_isSymplectic contDiff_harmonicHamiltonian
      lipschitzWith_harmonicHamiltonian t,
    heq ▸ hamiltonianFlow_preserves_canonicalMeasure contDiff_harmonicHamiltonian
      lipschitzWith_harmonicHamiltonian Z t, fun x ↦ ?_⟩
  ext <;> simp [harmonicFlowMap, neg_smul, smul_neg, add_comm]

end HarmonicOscillator

/-! ### Idealized Hamiltonian Monte Carlo -/

section IdealizedHMC

variable {d : ℕ}

/-- Momentum refreshment kernel $(q, p) \mapsto \delta_q \otimes \mathcal{N}(0, M)$. -/
noncomputable def momentumRefreshKernel (M : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) :=
  Kernel.id ∥ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (multivariateGaussian 0 M)
/-- Pointwise evaluation of `momentumRefreshKernel` at $(q, p)$. -/
theorem momentumRefreshKernel_apply (M : Matrix (Fin d) (Fin d) ℝ) (x : PhaseSpace d) :
    momentumRefreshKernel M x = (Measure.dirac x.1).prod (multivariateGaussian 0 M) := by
  rw [momentumRefreshKernel, Kernel.parallelComp_apply]; rfl
/-- `momentumRefreshKernel M` is a Markov kernel. -/
instance isMarkovKernel_momentumRefreshKernel (M : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (momentumRefreshKernel M) := by unfold momentumRefreshKernel; infer_instance

/-- Momentum refreshment leaves invariant the canonical Gibbs measure of a separable Hamiltonian
$H(q, p) = V(q) + \frac{1}{2} \langle p, M^{-1} p \rangle$ for positive-definite $M$. -/
theorem momentumRefreshKernel_invariant {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V) (Z : ℝ) :
    (momentumRefreshKernel M).Invariant (canonicalGibbsMeasure (separableHamiltonian M V) Z) := by
  rw [canonicalGibbsMeasure_eq_prod hM hV Z, momentumRefreshKernel]
  let μq : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun q : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Z⁻¹ * ((2 * Real.pi) ^ ((d : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)) *
        Real.exp (-V q))
  have _ : SigmaFinite μq :=
    MeasureTheory.SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  have hinv_id : (Kernel.id :
      Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).Invariant μq := by
    rw [Kernel.Invariant]; exact Measure.bind_dirac
  have hinv_const : (Kernel.const (EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 M)).Invariant (multivariateGaussian 0 M) := by
    rw [Kernel.Invariant]; ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]; simp [Kernel.const_apply, measure_univ]
  exact Kernel.Invariant.parallelComp hinv_id hinv_const

private lemma contDiff_hmcKineticEnergy (M : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ 2 (hmcKineticEnergy M) := by
  have heq : hmcKineticEnergy M = fun p : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪p, (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) p⟫ := by
    ext p; simp [ProbabilityTheory.hmcKineticEnergy_def, Matrix.toEuclideanCLM_apply]
  rw [heq]
  exact contDiff_const.mul (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).contDiff)

/-- Measurability of `separableHamiltonian M V` when $V$ is measurable. -/
theorem measurable_separableHamiltonian (M : Matrix (Fin d) (Fin d) ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V) :
    Measurable (separableHamiltonian M V) :=
  (hV.comp measurable_fst).add
    ((contDiff_hmcKineticEnergy M).continuous.measurable.comp measurable_snd)

/-- One-step transition kernel of idealized HMC: Gaussian momentum refreshment followed by the
exact Hamiltonian flow for duration $\lambda$. -/
noncomputable def exactHMCKernel (M : Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField
      (separableHamiltonian M V))) (lam : ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) :=
  Kernel.deterministic
      (hamiltonianFlow (separableHamiltonian M V) hX lam)
      ((hamiltonianFlow (separableHamiltonian M V) hX).continuous_toFun lam).measurable ∘ₖ
    momentumRefreshKernel M
/-- `exactHMCKernel` is a Markov kernel. -/
instance isMarkovKernel_exactHMCKernel (M : Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField
      (separableHamiltonian M V))) (lam : ℝ) :
    IsMarkovKernel (exactHMCKernel M V hX lam) := by unfold exactHMCKernel; infer_instance

/-- Idealized HMC leaves the canonical Gibbs measure $\mu^H$ invariant. -/
theorem exactHMCKernel_invariant {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm d).hamiltonianVectorField
      (separableHamiltonian M V))) (lam Z : ℝ) :
    (exactHMCKernel M V hX lam).Invariant
      (canonicalGibbsMeasure (separableHamiltonian M V) Z) := by
  unfold exactHMCKernel
  have hH : ContDiff ℝ 2 (separableHamiltonian M V) :=
    (hV.comp contDiff_fst).add ((contDiff_hmcKineticEnergy M).comp contDiff_snd)
  have hflow_inv :
      (Kernel.deterministic
        (hamiltonianFlow (separableHamiltonian M V) hX lam)
        ((hamiltonianFlow (separableHamiltonian M V) hX).continuous_toFun lam).measurable).Invariant
        (canonicalGibbsMeasure (separableHamiltonian M V) Z) := by
    rw [Kernel.Invariant, Measure.deterministic_comp_eq_map]
    exact (hamiltonianFlow_preserves_canonicalMeasure hH hX Z lam).map_eq
  exact hflow_inv.comp (momentumRefreshKernel_invariant hM hV.continuous.measurable Z)

end IdealizedHMC

/-! ### Practical Hamiltonian Monte Carlo and Target Invariance -/

section PracticalHMC

variable {d : ℕ}

/-- Metropolis acceptance probability $a(x) = \min\{1, \exp(H(x) - H(\Psi(x)))\}$. -/
noncomputable def hmcAcceptProb (H : PhaseSpace d → ℝ) (Ψ : PhaseSpace d → PhaseSpace d)
    (x : PhaseSpace d) : ℝ :=
  min 1 (Real.exp (H x - H (Ψ x)))

/-- Proposal and accept/reject kernel $\pi_x = a(x)\,\delta_{\Psi(x)} + (1 - a(x))\,\delta_{S(x)}$
with momentum flip $S$ on rejection. -/
noncomputable def hmcProposalAcceptKernel (H : PhaseSpace d → ℝ)
    (Ψ : PhaseSpace d → PhaseSpace d) (hH : Measurable H) (hΨ : Measurable Ψ) :
    Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun x :=
    ENNReal.ofReal (hmcAcceptProb H Ψ x) • Measure.dirac (Ψ x) +
      ENNReal.ofReal (1 - hmcAcceptProb H Ψ x) • Measure.dirac (momentumFlip d x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦
        (ENNReal.ofReal (hmcAcceptProb H Ψ x) • Measure.dirac (Ψ x) +
          ENNReal.ofReal (1 - hmcAcceptProb H Ψ x) • Measure.dirac (momentumFlip d x)) s) =
        fun x ↦ ENNReal.ofReal (hmcAcceptProb H Ψ x) * s.indicator 1 (Ψ x) +
          ENNReal.ofReal (1 - hmcAcceptProb H Ψ x) * s.indicator 1 (momentumFlip d x) := by
      ext x; simp [Measure.dirac_apply' _ hs, smul_eq_mul]
    rw [heq]
    have ha : Measurable (hmcAcceptProb H Ψ) := measurable_const.min ((hH.sub (hH.comp hΨ)).exp)
    exact (ha.ennreal_ofReal.mul ((measurable_const.indicator hs).comp hΨ)).add
      ((measurable_const.sub ha).ennreal_ofReal.mul
        ((measurable_const.indicator hs).comp (momentumFlip d).continuous.measurable))
/-- Pointwise evaluation of `hmcProposalAcceptKernel`. -/
theorem hmcProposalAcceptKernel_apply (H : PhaseSpace d → ℝ) (Ψ : PhaseSpace d → PhaseSpace d)
    (hH : Measurable H) (hΨ : Measurable Ψ) (x : PhaseSpace d) :
    hmcProposalAcceptKernel H Ψ hH hΨ x =
      ENNReal.ofReal (hmcAcceptProb H Ψ x) • Measure.dirac (Ψ x) +
        ENNReal.ofReal (1 - hmcAcceptProb H Ψ x) • Measure.dirac (momentumFlip d x) := rfl
/-- `hmcProposalAcceptKernel` is a Markov kernel. -/
instance isMarkovKernel_hmcProposalAcceptKernel (H : PhaseSpace d → ℝ)
    (Ψ : PhaseSpace d → PhaseSpace d) (hH : Measurable H) (hΨ : Measurable Ψ) :
    IsMarkovKernel (hmcProposalAcceptKernel H Ψ hH hΨ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have h0 : 0 ≤ hmcAcceptProb H Ψ x := le_min zero_le_one (Real.exp_pos _).le
  have h1 : 0 ≤ 1 - hmcAcceptProb H Ψ x := sub_nonneg.mpr (min_le_left 1 _)
  simp [hmcProposalAcceptKernel_apply, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, ← ENNReal.ofReal_add h0 h1]

private lemma canonicalGibbsDensity_mul_hmcAcceptProb_comp {H : PhaseSpace d → ℝ}
    (Ψ : PhaseSpace d ≃ PhaseSpace d) (hrev : IsReversibleBijection Ψ (momentumFlip d))
    (hH_flip : ∀ x, H (momentumFlip d x) = H x) (Z : ℝ) (y : PhaseSpace d) :
    ENNReal.ofReal (canonicalGibbsDensity H Z (momentumFlip d (Ψ y))) *
        ENNReal.ofReal (hmcAcceptProb H Ψ (momentumFlip d (Ψ y))) =
      ENNReal.ofReal (canonicalGibbsDensity H Z y) * ENNReal.ofReal (hmcAcceptProb H Ψ y) := by
  have ha_rev : hmcAcceptProb H Ψ (momentumFlip d (Ψ y)) = min 1 (Real.exp (H (Ψ y) - H y)) := by
    rw [hmcAcceptProb, hH_flip (Ψ y), hrev.apply_comp_apply y, hH_flip y]
  rcases le_or_gt 0 Z⁻¹ with hZ | hZ
  · have hd1 : 0 ≤ canonicalGibbsDensity H Z (momentumFlip d (Ψ y)) :=
      mul_nonneg hZ (Real.exp_pos _).le
    have hd2 : 0 ≤ canonicalGibbsDensity H Z y := mul_nonneg hZ (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hd1, ← ENNReal.ofReal_mul hd2]; congr 1
    rw [ha_rev, canonicalGibbsDensity, canonicalGibbsDensity, hH_flip (Ψ y),
      hmcAcceptProb, mul_assoc, mul_assoc]; congr 1
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
      mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
    have e1 : -H (Ψ y) + (H (Ψ y) - H y) = -H y := by ring
    have e2 : -H y + (H y - H (Ψ y)) = -H (Ψ y) := by ring
    rw [e1, e2, min_comm]
  · simp only [canonicalGibbsDensity]
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hZ.le (Real.exp_pos _).le),
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hZ.le (Real.exp_pos _).le),
      zero_mul, zero_mul]

/-- The proposal-accept/reject kernel of HMC leaves `canonicalGibbsMeasure H Z` invariant whenever
$\Psi$ is a symplectic bijection reversible with respect to `momentumFlip d` and $H \circ S = H$.
-/
theorem hmcProposalAcceptKernel_invariant {H : PhaseSpace d → ℝ} (hH : Measurable H)
    (Ψ : PhaseSpace d ≃ PhaseSpace d) (hΨ : IsSymplecticMap Ψ)
    (hrev : IsReversibleBijection Ψ (momentumFlip d))
    (hH_flip : ∀ x, H (momentumFlip d x) = H x) (Z : ℝ) :
    (hmcProposalAcceptKernel H Ψ hH hΨ.measurable).Invariant (canonicalGibbsMeasure H Z) := by
  let S := momentumFlip d; let a := hmcAcceptProb H Ψ
  let f : PhaseSpace d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (canonicalGibbsDensity H Z x)
  have hf := measurable_canonicalGibbsDensity_ennreal hH Z
  have ha : Measurable a := measurable_const.min ((hH.sub (hH.comp hΨ.measurable)).exp)
  have hT_mp : MeasurePreserving (S ∘ Ψ) volume volume :=
    (measurePreserving_momentumFlip d).comp (measurePreserving_volume_of_isSymplecticMap Ψ hΨ)
  rw [Kernel.Invariant]; ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), canonicalGibbsMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hf (Kernel.measurable_coe _ hA)]
  simp only [Pi.mul_apply]
  have hterm : ∀ x : PhaseSpace d,
      f x * hmcProposalAcceptKernel H Ψ hH hΨ.measurable x A =
        f x * ENNReal.ofReal (a x) * A.indicator 1 (Ψ x) +
          f x * ENNReal.ofReal (1 - a x) * A.indicator 1 (S x) := fun x ↦ by
    rw [hmcProposalAcceptKernel_apply, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, smul_eq_mul, smul_eq_mul, mul_add,
      mul_assoc, mul_assoc]
  rw [lintegral_congr hterm]
  have hm1 : Measurable (fun x ↦ f x * ENNReal.ofReal (a x) * A.indicator 1 (Ψ x)) :=
    (hf.mul ha.ennreal_ofReal).mul ((measurable_const.indicator hA).comp hΨ.measurable)
  have hm1' : Measurable (fun x ↦ f x * ENNReal.ofReal (a x) * A.indicator 1 (S x)) :=
    (hf.mul ha.ennreal_ofReal).mul ((measurable_const.indicator hA).comp S.continuous.measurable)
  rw [lintegral_add_left hm1]
  have hswap : ∫⁻ x, f x * ENNReal.ofReal (a x) * A.indicator 1 (Ψ x) ∂volume =
      ∫⁻ y, f y * ENNReal.ofReal (a y) * A.indicator 1 (S y) ∂volume := by
    rw [← hT_mp.lintegral_comp hm1]
    refine lintegral_congr fun y ↦ ?_
    simp only [Function.comp_apply]
    rw [hrev.apply_comp_apply y, canonicalGibbsDensity_mul_hmcAcceptProb_comp Ψ hrev hH_flip Z y]
  rw [hswap, ← lintegral_add_left hm1']
  have hrecomb : ∀ y : PhaseSpace d,
      f y * ENNReal.ofReal (a y) * A.indicator 1 (S y) +
          f y * ENNReal.ofReal (1 - a y) * A.indicator 1 (S y) =
        f (S y) * A.indicator 1 (S y) := fun y ↦ by
    have h0 : 0 ≤ a y := le_min zero_le_one (Real.exp_pos _).le
    have h1 : 0 ≤ 1 - a y := sub_nonneg.mpr (min_le_left 1 _)
    have hsum : ENNReal.ofReal (a y) + ENNReal.ofReal (1 - a y) = 1 := by
      rw [← ENNReal.ofReal_add h0 h1]; simp
    have hfS : f (S y) = f y := by simp only [f, S, canonicalGibbsDensity, hH_flip y]
    rw [hfS, ← add_mul, ← mul_add, hsum, mul_one]
  have hmA : Measurable (fun x : PhaseSpace d ↦ f x * A.indicator 1 x) :=
    hf.mul (measurable_const.indicator hA)
  have hfin : ∫⁻ y, f (S y) * A.indicator 1 (S y) ∂volume = ∫⁻ z, f z * A.indicator 1 z ∂volume :=
    (measurePreserving_momentumFlip d).lintegral_comp hmA
  change _ = (volume.withDensity f) A
  rw [lintegral_congr hrecomb, hfin, withDensity_apply f hA, ← lintegral_indicator hA]
  exact lintegral_congr fun z ↦ by by_cases hz : z ∈ A <;> simp [hz]

/-- One-step transition kernel of HMC: Gaussian momentum refreshment followed by a proposal along
$\Psi$ with Metropolis acceptance and momentum flip on rejection. -/
noncomputable def hmcKernel (M : Matrix (Fin d) (Fin d) ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : PhaseSpace d → PhaseSpace d) (hV : Measurable V) (hΨ : Measurable Ψ) :
    Kernel (PhaseSpace d) (PhaseSpace d) :=
  hmcProposalAcceptKernel (separableHamiltonian M V) Ψ
      (measurable_separableHamiltonian M hV) hΨ ∘ₖ
    momentumRefreshKernel M
/-- `hmcKernel` is a Markov kernel. -/
instance isMarkovKernel_hmcKernel (M : Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : PhaseSpace d → PhaseSpace d)
    (hV : Measurable V) (hΨ : Measurable Ψ) :
    IsMarkovKernel (hmcKernel M V Ψ hV hΨ) := by unfold hmcKernel; infer_instance

/-- Main invariance theorem for HMC: for positive-definite $M$, measurable $V$, and a symplectic
bijection $\Psi$ reversible with respect to `momentumFlip d`, `hmcKernel` leaves the canonical
Gibbs measure of $H(q, p) = V(q) + \frac{1}{2}\langle p, M^{-1} p\rangle$ invariant. -/
theorem hmcKernel_invariant {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    (Ψ : PhaseSpace d ≃ PhaseSpace d) (hΨ : IsSymplecticMap Ψ)
    (hrev : IsReversibleBijection Ψ (momentumFlip d)) (Z : ℝ) :
    (hmcKernel M V Ψ hV hΨ.measurable).Invariant
      (canonicalGibbsMeasure (separableHamiltonian M V) Z) := by
  unfold hmcKernel
  exact (hmcProposalAcceptKernel_invariant (measurable_separableHamiltonian M hV) Ψ hΨ hrev
    (fun x ↦ ProbabilityTheory.separableHamiltonian_momentumFlip M V x) Z).comp
    (momentumRefreshKernel_invariant hM hV Z)

end PracticalHMC

/-! ### Störmer–Verlet Leapfrog Integrator -/

section LeapfrogIntegrator

variable {d : ℕ}

/-- Diagonal mass matrix $\mathrm{diag}(m_1, \dots, m_d)$ on $\mathbb{R}^d$. -/
def diagonalMassMatrix (m : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal m
/-- A diagonal mass matrix with strictly positive entries is symmetric positive definite. -/
theorem posDef_diagonalMassMatrix {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) :
    (diagonalMassMatrix m).PosDef := Matrix.posDef_diagonal_iff.mpr hm

private lemma diagonalMassMatrix_inv {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) :
    (diagonalMassMatrix m)⁻¹ = Matrix.diagonal (fun i ↦ (m i)⁻¹) := by
  unfold diagonalMassMatrix; refine Matrix.inv_eq_right_inv ?_; ext i j
  by_cases hij : i = j
  · subst hij; simp [(hm i).ne']
  · simp [hij]

/-- For positive diagonal masses $m_i > 0$, $K(p) = \sum_{i=1}^d \frac{p_i^2}{2 m_i}$. -/
theorem hmcKineticEnergy_diagonalMassMatrix {m : Fin d → ℝ} (hm : ∀ i, 0 < m i)
    (p : EuclideanSpace ℝ (Fin d)) :
    hmcKineticEnergy (diagonalMassMatrix m) p = ∑ i : Fin d, p i ^ 2 / (2 * m i) := by
  rw [ProbabilityTheory.hmcKineticEnergy_def, diagonalMassMatrix_inv hm,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.mulVec_diagonal]; ring

/-- Bundled bijection for a single Störmer–Verlet leapfrog step with inverse step $-\varepsilon$. -/
noncomputable def leapfrogStepEquiv (M : Matrix (Fin d) (Fin d) ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    PhaseSpace d ≃ PhaseSpace d where
  toFun := leapfrogStep M gradV ε
  invFun := leapfrogStep M gradV (-ε)
  left_inv := ProbabilityTheory.leapfrogStep_neg_apply M gradV ε
  right_inv z := by simpa using ProbabilityTheory.leapfrogStep_neg_apply M gradV (-ε) z

/-- Bundled bijection for an $L$-step Störmer–Verlet leapfrog trajectory. -/
noncomputable def leapfrogTrajectoryEquiv (M : Matrix (Fin d) (Fin d) ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (L : ℕ) :
    PhaseSpace d ≃ PhaseSpace d where
  toFun := leapfrogTrajectory M gradV ε L
  invFun := leapfrogTrajectory M gradV (-ε) L
  left_inv := ProbabilityTheory.leapfrogTrajectory_neg_apply M gradV ε L
  right_inv z := by simpa using ProbabilityTheory.leapfrogTrajectory_neg_apply M gradV (-ε) L z

/-- Coordinatewise position update of a diagonal-mass leapfrog step. -/
theorem leapfrogStep_diagonal_fst {m : Fin d → ℝ} (hm : ∀ i, 0 < m i)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (leapfrogStep (diagonalMassMatrix m) gradV ε (q, p)).1 i =
      q i + ε * (p i - (ε / 2) * gradV q i) / m i := by
  rw [ProbabilityTheory.leapfrogStep_mk_fst, diagonalMassMatrix_inv hm]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.sub_apply, smul_eq_mul]; ring
/-- Coordinatewise momentum update of a diagonal-mass leapfrog step. -/
theorem leapfrogStep_diagonal_snd (m : Fin d → ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (leapfrogStep (diagonalMassMatrix m) gradV ε (q, p)).2 i =
      p i - (ε / 2) * gradV q i -
        (ε / 2) * gradV (leapfrogStep (diagonalMassMatrix m) gradV ε (q, p)).1 i := by
  rw [ProbabilityTheory.leapfrogStep_mk_snd]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- A single leapfrog step is reversible with respect to `momentumFlip d`. -/
theorem leapfrogStep_reversible (M : Matrix (Fin d) (Fin d) ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsReversibleBijection (leapfrogStepEquiv M gradV ε) (momentumFlip d) := fun x ↦ by
  have h := congrFun
    (ProbabilityTheory.momentumFlip_comp_leapfrogStep_comp_momentumFlip M gradV ε)
    (ProbabilityTheory.momentumFlip x)
  simp only [Function.comp_apply, ProbabilityTheory.momentumFlip_momentumFlip] at h
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
/-- An $L$-step leapfrog trajectory is reversible with respect to `momentumFlip d`. -/
theorem leapfrogTrajectory_reversible (M : Matrix (Fin d) (Fin d) ℝ)
    (gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (L : ℕ) :
    IsReversibleBijection (leapfrogTrajectoryEquiv M gradV ε L) (momentumFlip d) := fun x ↦ by
  have h := congrFun
    (ProbabilityTheory.momentumFlip_comp_leapfrogTrajectory_comp_momentumFlip M gradV ε L)
    (ProbabilityTheory.momentumFlip x)
  simp only [Function.comp_apply, ProbabilityTheory.momentumFlip_momentumFlip] at h
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private lemma positionDrift_isSymplectic {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (δ : ℝ) :
    IsSymplecticMap (ProbabilityTheory.positionDrift M δ) := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  let L : PhaseSpace d →L[ℝ] PhaseSpace d :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) +
      δ • A.comp (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hfun : ProbabilityTheory.positionDrift M δ = L := by
    ext ⟨q, p⟩ <;> simp [ProbabilityTheory.positionDrift_def, L, A, Matrix.toEuclideanCLM_apply]
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y ↦ by
    have h1 : M⁻¹.IsHermitian := by simpa using hM.inv
    simpa [A, Matrix.toEuclideanCLM_apply] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1) x y
  rw [hfun]; refine ⟨L.contDiff, fun x ↦ ?_⟩
  rw [L.fderiv, isSymplecticLinear_iff_preserves_form]; intro u v
  simp only [canonicalSymplecticForm_apply, L, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsymm u.2 v.2]; ring

private lemma momentumKick_gradient_isSymplectic {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (τ : ℝ) :
    IsSymplecticMap (ProbabilityTheory.momentumKick (gradient V) τ) := by
  have hg : ContDiff ℝ 1 (gradient V) := hV.gradient_right (m := 1) le_rfl
  refine ⟨contDiff_fst.prodMk (contDiff_snd.sub ((hg.comp contDiff_fst).const_smul τ)), fun x ↦ ?_⟩
  have hgx : HasFDerivAt (gradient V) (fderiv ℝ (gradient V) x.1) x.1 :=
    (hg.differentiable one_ne_zero x.1).hasFDerivAt
  have hD : HasFDerivAt (ProbabilityTheory.momentumKick (gradient V) τ)
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ _ _) -
          τ • (fderiv ℝ (gradient V) x.1).comp (ContinuousLinearMap.fst ℝ _ _))) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub ((hgx.comp x hasFDerivAt_fst).const_smul τ))
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ hV.differentiable (by norm_num) y) hgx
  rw [hD.fderiv, isSymplecticLinear_iff_preserves_form]; intro u v
  simp only [canonicalSymplecticForm_apply, ContinuousLinearMap.prod_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  have hs : ⟪fderiv ℝ (gradient V) x.1 u.1, v.1⟫ = ⟪u.1, fderiv ℝ (gradient V) x.1 v.1⟫ :=
    hsymm u.1 v.1
  rw [hs]; ring

/-- A single leapfrog step for a $C^2$ potential $V$ and symmetric mass matrix $M$ is symplectic.
-/
theorem leapfrogStep_symplectic {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ε : ℝ) :
    IsSymplecticMap (leapfrogStep M (gradient V) ε) :=
  (momentumKick_gradient_isSymplectic hV (ε / 2)).comp
    ((positionDrift_isSymplectic hM ε).comp (momentumKick_gradient_isSymplectic hV (ε / 2)))
/-- An $L$-step leapfrog trajectory for a $C^2$ potential $V$ and symmetric mass matrix $M$ is
symplectic. -/
theorem leapfrogTrajectory_symplectic {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ε : ℝ) (L : ℕ) :
    IsSymplecticMap (leapfrogTrajectory M (gradient V) ε L) := by
  induction L with
  | zero =>
    refine ⟨contDiff_id, fun x ↦ ?_⟩
    rw [ProbabilityTheory.leapfrogTrajectory_zero, fderiv_id,
      isSymplecticLinear_iff_preserves_form]; intro _ _; rfl
  | succ L ih =>
    rw [ProbabilityTheory.leapfrogTrajectory_succ]
    exact (leapfrogStep_symplectic hM hV ε).comp ih

/-- A single leapfrog step preserves Lebesgue measure on `PhaseSpace d`. -/
theorem leapfrogStep_measurePreserving (M : Matrix (Fin d) (Fin d) ℝ)
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Measurable gradV)
    (ε : ℝ) : MeasurePreserving (leapfrogStep M gradV ε) volume volume :=
  ProbabilityTheory.measurePreserving_leapfrogStep_volume M hg ε
/-- An $L$-step leapfrog trajectory preserves Lebesgue measure on `PhaseSpace d`. -/
theorem leapfrogTrajectory_measurePreserving (M : Matrix (Fin d) (Fin d) ℝ)
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Measurable gradV)
    (ε : ℝ) (L : ℕ) : MeasurePreserving (leapfrogTrajectory M gradV ε L) volume volume :=
  ProbabilityTheory.measurePreserving_leapfrogTrajectory_volume M hg ε L

/-- End-to-end invariance of HMC with the $L$-step leapfrog integrator: for positive-definite $M$
and $C^2$ potential $V$, `hmcKernel` driven by `leapfrogTrajectory M (gradient V) ε L` leaves
`canonicalGibbsMeasure` invariant. -/
theorem hmcKernel_leapfrog_invariant {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) (ε : ℝ) (L : ℕ) (Z : ℝ) :
    (hmcKernel M V (leapfrogTrajectory M (gradient V) ε L) hV.continuous.measurable
      (leapfrogTrajectory_symplectic hM.isHermitian hV ε L).measurable).Invariant
      (canonicalGibbsMeasure (separableHamiltonian M V) Z) :=
  hmcKernel_invariant hM hV.continuous.measurable (leapfrogTrajectoryEquiv M (gradient V) ε L)
    (leapfrogTrajectory_symplectic hM.isHermitian hV ε L)
    (leapfrogTrajectory_reversible M (gradient V) ε L) Z

end LeapfrogIntegrator

end Papers.arxiv_2405_16359
