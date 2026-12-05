module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.SuspensionDynamics.SpectralOperators
public import Papers.arxiv_2408_15913.RPYMobility
public import Papers.arxiv_2408_15913.StericInteractions
public import Papers.arxiv_2408_15913.TemporalIntegration

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Scales, Multi-Fiber Suspension Dynamics, and Joint Non-Vacuity

This module re-exports `SuspensionDynamics.SpectralOperators` and completes the formalization of
Maxian and Donev (`arXiv:2408.15913v2`) under standard Lean axioms by formalizing the Section 6
physical timescales, dimensionless numbers, and sedimentation observables, assembling the coupled
multi-fiber suspension operators (kinematics, bending stiffness, steric repulsion, transient
cross-linkers, and gravity) with global force conservation, proving coupled deterministic and
Brownian saddle-point solvability, and establishing joint intended-domain non-vacuity on a curved
three-dimensional two-fiber Chebyshev suspension.

## Main declarations

- **Physical timescales, dimensionless numbers, and sedimentation observables** (Section 6,
  Eqs. `(60)`--`(61)`, `\eqref{eq:TauSm}`, `\eqref{eq:EGNum}`): `fundamentalBendingTimescale`,
  `fundamentalBendingTimescale_pos`, `persistenceLength`, `dimlessPersistenceLength`,
  `dimlessPersistenceLength_pos`, `dimlessPersistenceLength_eq_one_iff`, `suspensionMeshSize`,
  `suspensionMeshSize_pos`, `suspensionMeshSize_paper_domains_eq`, `elastoGravitationalNumber`,
  `elasticTimescale`, `elasticTimescale_pos`, `fundamentalBendingTimescale_eq_elasticTimescale`,
  `elasticTimescale_div_elastoGravitationalNumber`, `dimlessTimeStep`, `midpointSeparationVec`,
  `zProjectedSeparation`, `xyProjectedDistance`,
  `norm_sq_eq_xyProjectedDistance_sq_add_zProjectedSeparation_sq`.
- **Coupled multi-fiber suspension assembly & force conservation** (Sections 2.1--2.2, 4--7):
  `multiFiberKinematicMatrix`, `finrank_ker_multiFiberKinematicMatrix`,
  `multiFiberBendingStiffness`, `isSymm_multiFiberBendingStiffness`,
  `posSemidef_multiFiberBendingStiffness`, `discreteBendingEnergy_multiFiber`,
  `sum_multiFiberBendingForce_eq_zero`, `fiberVecToNodes`, `multiFiberStericForce`,
  `sum_multiFiberStericForce_eq_zero`, `multiFiberCrossLinkerForce`,
  `sum_multiFiberCrossLinkerForce_eq_zero`, `multiFiberGravityForce`,
  `sum_multiFiberGravityForce_eq`, `multiFiberTotalExternalForce`,
  `sum_multiFiberTotalForce_eq_gravity`, `exists_multiFiber_deterministicBE_and_dissipation`,
  `exists_multiFiber_midpointBrownian`.
- **Joint intended-domain non-vacuity**: `curvedSuspension_joint_nonvacuity`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Sections 5--7 (`\label{sec:TInt}`, Eqs.
`\eqref{eq:TauSm}` and `\eqref{eq:EGNum}`, lines 584--855).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Polynomial MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Finset

namespace Papers.arxiv_2408_15913

/-! ### 1. Physical Timescales, Dimensionless Numbers, and Sedimentation Observables -/

section PhysicalScales

/-- Fundamental (slowest) bending relaxation timescale (Section 6.1, Eq. `\eqref{eq:TauSm}`,
line 730): $\tau_{\mathrm{fund}} = 0.003 \cdot \frac{4\pi\mu L^4}{\kappa \ln(\hat{\epsilon}^{-1})}$.
-/
def fundamentalBendingTimescale (μ κ L εHat : ℝ) : ℝ :=
  (3 / 1000 : ℝ) * ((4 * Real.pi * μ * L ^ 4) / (κ * Real.log εHat⁻¹))

/-- Definitional unfolding of `fundamentalBendingTimescale`. -/
theorem fundamentalBendingTimescale_def (μ κ L εHat : ℝ) :
    fundamentalBendingTimescale μ κ L εHat =
      (3 / 1000 : ℝ) * ((4 * Real.pi * μ * L ^ 4) / (κ * Real.log εHat⁻¹)) := by rfl

/-- Strict positivity of `fundamentalBendingTimescale` for physical parameters `0 < μ`, `0 < κ`,
`0 < L`, and slender aspect ratio `0 < εHat < 1`. -/
theorem fundamentalBendingTimescale_pos {μ κ L εHat : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hL : 0 < L)
    (hε0 : 0 < εHat) (hε1 : εHat < 1) : 0 < fundamentalBendingTimescale μ κ L εHat := by
  rw [fundamentalBendingTimescale_def]
  have hlog : 0 < Real.log εHat⁻¹ := Real.log_pos (one_lt_inv₀ hε0 |>.mpr hε1)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Filament persistence length $\ell_p = \kappa / (k_B T)$ (Section 6.1, line 745; Section 7.2,
line 847). -/
def persistenceLength (κ kBT : ℝ) : ℝ := κ / kBT

/-- Definitional unfolding of `persistenceLength`. -/
theorem persistenceLength_def (κ kBT : ℝ) : persistenceLength κ kBT = κ / kBT := by rfl

/-- Dimensionless persistence length $\ell_p^* = \ell_p / L$ (Section 6.1, line 745). -/
def dimlessPersistenceLength (κ kBT L : ℝ) : ℝ := persistenceLength κ kBT / L

/-- Definitional unfolding of `dimlessPersistenceLength`. -/
theorem dimlessPersistenceLength_def (κ kBT L : ℝ) :
    dimlessPersistenceLength κ kBT L = persistenceLength κ kBT / L := by rfl

/-- Strict positivity of `dimlessPersistenceLength`. -/
theorem dimlessPersistenceLength_pos {κ kBT L : ℝ} (hκ : 0 < κ) (hkBT : 0 < kBT) (hL : 0 < L) :
    0 < dimlessPersistenceLength κ kBT L := by
  rw [dimlessPersistenceLength_def, persistenceLength_def]; positivity

/-- Characterization of unit dimensionless persistence length $\ell_p^* = 1$ (Section 6.2.3,
line 790: $k_B T = \kappa / L \iff \ell_p^* = 1$). -/
theorem dimlessPersistenceLength_eq_one_iff {κ kBT L : ℝ} (hkBT : 0 < kBT) (hL : 0 < L) :
    dimlessPersistenceLength κ kBT L = 1 ↔ kBT = κ / L := by
  rw [dimlessPersistenceLength_def, persistenceLength_def, div_div, div_eq_one_iff_eq
    (mul_ne_zero hkBT.ne' hL.ne'), eq_div_iff hL.ne']
  constructor <;> intro h <;> linarith

/-- Suspension mesh size $\ell_m = \sqrt{L_d^3 / (F L)}$ (Section 6.1, line 745; Section 7.2,
line 847). -/
def suspensionMeshSize (Ld L : ℝ) (F : ℕ) : ℝ := Real.sqrt (Ld ^ 3 / ((F : ℝ) * L))

/-- Definitional unfolding of `suspensionMeshSize`. -/
theorem suspensionMeshSize_def (Ld L : ℝ) (F : ℕ) :
    suspensionMeshSize Ld L F = Real.sqrt (Ld ^ 3 / ((F : ℝ) * L)) := by rfl

/-- Strict positivity of `suspensionMeshSize` for `0 < Ld`, `0 < L`, and `0 < F`. -/
theorem suspensionMeshSize_pos {Ld L : ℝ} {F : ℕ} (hLd : 0 < Ld) (hL : 0 < L) (hF : 0 < F) :
    0 < suspensionMeshSize Ld L F := by
  rw [suspensionMeshSize_def]
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  exact Real.sqrt_pos.mpr (by positivity)

/-- Exact mesh-size equivalence between the small ($L_d = 2, F = 200$) and large ($L_d = 3,
F = 675$) cross-linked network domains with $L = 1$ (Section 7.2, line 847): both equal $0.2$. -/
theorem suspensionMeshSize_paper_domains_eq :
    suspensionMeshSize 2 1 200 = 1 / 5 ∧ suspensionMeshSize 3 1 675 = 1 / 5 := by
  rw [suspensionMeshSize_def, suspensionMeshSize_def]
  have h1 : (2 : ℝ) ^ 3 / ((200 : ℕ) * 1) = (1 / 5 : ℝ) ^ 2 := by norm_num
  have h2 : (3 : ℝ) ^ 3 / ((675 : ℕ) * 1) = (1 / 5 : ℝ) ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_sq (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- Elasto-gravitational number $\beta = g L^3 / \kappa$ (Section 6.2, Eq. `\eqref{eq:EGNum}`,
line 759). -/
def elastoGravitationalNumber (g L κ : ℝ) : ℝ := g * L ^ 3 / κ

/-- Definitional unfolding of `elastoGravitationalNumber`. -/
theorem elastoGravitationalNumber_def (g L κ : ℝ) :
    elastoGravitationalNumber g L κ = g * L ^ 3 / κ := by rfl

/-- Elastic relaxation timescale $\bar{t} = L^4 \mu / \kappa$ (Section 6.2, Eq.
`\eqref{eq:EGNum}`, line 759). -/
def elasticTimescale (μ L κ : ℝ) : ℝ := L ^ 4 * μ / κ

/-- Definitional unfolding of `elasticTimescale`. -/
theorem elasticTimescale_def (μ L κ : ℝ) : elasticTimescale μ L κ = L ^ 4 * μ / κ := by rfl

/-- Strict positivity of `elasticTimescale`. -/
theorem elasticTimescale_pos {μ L κ : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hκ : 0 < κ) :
    0 < elasticTimescale μ L κ := by
  rw [elasticTimescale_def]; positivity

/-- Exact relation linking the fundamental bending timescale $\tau_{\mathrm{fund}}$ to the
elastic timescale $\bar{t}$: $\tau_{\mathrm{fund}} = \frac{3\pi}{250 \ln(\hat{\epsilon}^{-1})}
\bar{t}$. -/
theorem fundamentalBendingTimescale_eq_elasticTimescale (μ κ L εHat : ℝ) :
    fundamentalBendingTimescale μ κ L εHat =
      ((3 * Real.pi) / (250 * Real.log εHat⁻¹)) * elasticTimescale μ L κ := by
  rw [fundamentalBendingTimescale_def, elasticTimescale_def]
  ring

/-- Ratio of elastic timescale to elasto-gravitational number equals the viscous sedimentation
timescale $\bar{t} / \beta = L \mu / g$ for `L ≠ 0`, `κ ≠ 0`, and `g ≠ 0`. -/
theorem elasticTimescale_div_elastoGravitationalNumber {μ g L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hg : g ≠ 0) :
    elasticTimescale μ L κ / elastoGravitationalNumber g L κ = L * μ / g := by
  rw [elasticTimescale_def, elastoGravitationalNumber_def]
  field_simp [hL, hκ, hg]

/-- Dimensionless time step $\Delta t_f = \Delta t / \tau_{\mathrm{fund}}$ (Section 6.1,
line 745). -/
def dimlessTimeStep (dt τFund : ℝ) : ℝ := dt / τFund

/-- Definitional unfolding of `dimlessTimeStep`. -/
theorem dimlessTimeStep_def (dt τFund : ℝ) : dimlessTimeStep dt τFund = dt / τFund := by rfl

/-- Inter-fiber midpoint separation vector $d = \mathbb{X}^{(2)}(L / 2) - \mathbb{X}^{(1)}(L / 2)$
(Section 6.2.2, Fig. `\ref{fig:TwoFallDet}`, line 780). -/
def midpointSeparationVec (X₁ X₂ : ℝ → Vec3) (L : ℝ) : Vec3 := X₂ (L / 2) - X₁ (L / 2)

/-- Definitional unfolding of `midpointSeparationVec`. -/
theorem midpointSeparationVec_def (X₁ X₂ : ℝ → Vec3) (L : ℝ) :
    midpointSeparationVec X₁ X₂ L = X₂ (L / 2) - X₁ (L / 2) := by rfl

/-- Signed vertical ($z$-axis) inter-fiber separation
$\mathbb{X}^{(1)}_3(s) - \mathbb{X}^{(2)}_3(s)$ (Section 6.2.3, line 799). -/
def zProjectedSeparation (X₁ X₂ : ℝ → Vec3) (s : ℝ) : ℝ :=
  (X₁ s).ofLp 2 - (X₂ s).ofLp 2

/-- Definitional unfolding of `zProjectedSeparation`. -/
theorem zProjectedSeparation_def (X₁ X₂ : ℝ → Vec3) (s : ℝ) :
    zProjectedSeparation X₁ X₂ s = (X₁ s).ofLp 2 - (X₂ s).ofLp 2 := by rfl

/-- Horizontal ($xy$-plane) Euclidean inter-fiber separation
$\|\mathbb{X}^{(1)}_{1:2}(s) - \mathbb{X}^{(2)}_{1:2}(s)\|$ (Section 6.2.3, line 799). -/
def xyProjectedDistance (X₁ X₂ : ℝ → Vec3) (s : ℝ) : ℝ :=
  Real.sqrt (((X₁ s).ofLp 0 - (X₂ s).ofLp 0) ^ 2 + ((X₁ s).ofLp 1 - (X₂ s).ofLp 1) ^ 2)

/-- Definitional unfolding of `xyProjectedDistance`. -/
theorem xyProjectedDistance_def (X₁ X₂ : ℝ → Vec3) (s : ℝ) :
    xyProjectedDistance X₁ X₂ s =
      Real.sqrt (((X₁ s).ofLp 0 - (X₂ s).ofLp 0) ^ 2 + ((X₁ s).ofLp 1 - (X₂ s).ofLp 1) ^ 2) := by
  rfl

/-- Orthogonal decomposition of squared inter-fiber separation into horizontal ($xy$) and
vertical ($z$) components. -/
theorem norm_sq_eq_xyProjectedDistance_sq_add_zProjectedSeparation_sq (X₁ X₂ : ℝ → Vec3) (s : ℝ) :
    ‖X₁ s - X₂ s‖ ^ 2 =
      (xyProjectedDistance X₁ X₂ s) ^ 2 + (zProjectedSeparation X₁ X₂ s) ^ 2 := by
  rw [xyProjectedDistance_def, zProjectedSeparation_def, Real.sq_sqrt (by positivity),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

end PhysicalScales

/-! ### 2. Coupled Multi-Fiber Suspension Assembly and Internal Force Conservation -/

section MultiFiberSuspension

/-- Block-diagonal multi-fiber kinematic matrix $\mathbf{K} = \mathrm{BDiag}(\mathbf{K}^{(1)},
\dots, \mathbf{K}^{(F)})$ (Section 2.1.2, line 286; Section 2.2.3). -/
def multiFiberKinematicMatrix {F N : ℕ}
    (𝒳 : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ)
    (τ : Fin F → Fin N → Fin 3 → ℝ) :
    Matrix (Fin F × NodeIdx (N + 1)) (Fin F × KinematicIdx N) ℝ :=
  multiFiberBlockMatrix fun i ↦ kinematicMatrix (𝒳 i) (τ i)

/-- Definitional unfolding of `multiFiberKinematicMatrix`. -/
theorem multiFiberKinematicMatrix_def {F N : ℕ}
    (𝒳 : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ)
    (τ : Fin F → Fin N → Fin 3 → ℝ) :
    multiFiberKinematicMatrix 𝒳 τ =
      multiFiberBlockMatrix fun i ↦ kinematicMatrix (𝒳 i) (τ i) := by rfl

/-- Exact nullspace dimension $F \cdot N$ of the multi-fiber kinematic matrix when every fiber has
an invertible integration matrix `𝒳 i` and nonzero tangent vectors `τ i p ≠ 0`. -/
theorem finrank_ker_multiFiberKinematicMatrix {F N : ℕ}
    {𝒳 : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ}
    (h𝒳 : ∀ i : Fin F, Function.Injective (𝒳 i).mulVec)
    {τ : Fin F → Fin N → Fin 3 → ℝ} (hτ : ∀ (i : Fin F) (p : Fin N), τ i p ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (multiFiberKinematicMatrix 𝒳 τ).mulVecLin) = F * N := by
  let K : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ := fun i ↦ kinematicMatrix (𝒳 i) (τ i)
  let e : LinearMap.ker (multiFiberKinematicMatrix 𝒳 τ).mulVecLin ≃ₗ[ℝ]
      (i : Fin F) → LinearMap.ker (K i).mulVecLin :=
    { toFun := fun ⟨v, hv⟩ i ↦ ⟨fun q ↦ v (i, q), by
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
        ext p
        have hp := congrFun hv (i, p)
        rwa [multiFiberKinematicMatrix_def, multiFiberBlockMatrix_mulVec, Pi.zero_apply] at hp⟩
      invFun := fun f ↦ ⟨fun (i, q) ↦ (f i).1 q, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        ext ⟨i, p⟩
        rw [multiFiberKinematicMatrix_def, multiFiberBlockMatrix_mulVec, Pi.zero_apply]
        have hi := (f i).2
        rw [LinearMap.mem_ker, mulVecLin_apply] at hi
        exact congrFun hi p⟩
      left_inv := fun ⟨v, _⟩ ↦ by ext ⟨i, q⟩; rfl
      right_inv := fun f ↦ by ext i q; rfl
      map_add' := fun _ _ ↦ by ext i q; rfl
      map_smul' := fun _ _ ↦ by ext i q; rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  have hfib : ∀ i : Fin F, Module.finrank ℝ (LinearMap.ker (K i).mulVecLin) = N := fun i ↦
    finrank_ker_kinematicMatrix (h𝒳 i) (hτ i)
  simp [hfib]

/-- Block-diagonal multi-fiber bending stiffness matrix
$\mathbf{L} = \mathrm{BDiag}(\mathbf{L}^{(1)}, \dots, \mathbf{L}^{(F)})$. -/
def multiFiberBendingStiffness {F Nx : ℕ} (κ : Fin F → ℝ)
    (D Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ) :
    Matrix (Fin F × NodeIdx Nx) (Fin F × NodeIdx Nx) ℝ :=
  multiFiberBlockMatrix fun i ↦ bendingStiffnessMatrix (κ i) (D i) (Wt i)

/-- Definitional unfolding of `multiFiberBendingStiffness`. -/
theorem multiFiberBendingStiffness_def {F Nx : ℕ} (κ : Fin F → ℝ)
    (D Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ) :
    multiFiberBendingStiffness κ D Wt =
      multiFiberBlockMatrix fun i ↦ bendingStiffnessMatrix (κ i) (D i) (Wt i) := by rfl

/-- Symmetry of `multiFiberBendingStiffness` when every fiber weight matrix `Wt i` is symmetric. -/
theorem isSymm_multiFiberBendingStiffness {F Nx : ℕ} (κ : Fin F → ℝ)
    (D : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ)
    {Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ} (hWt : ∀ i, (Wt i).IsSymm) :
    (multiFiberBendingStiffness κ D Wt).IsSymm :=
  isSymm_multiFiberBlockMatrix fun i ↦ isSymm_bendingStiffnessMatrix (κ i) (D i) (hWt i)

/-- Positive semidefiniteness of `multiFiberBendingStiffness` when `0 ≤ κ i` and
`(Wt i).PosSemidef` for every fiber `i`. -/
theorem posSemidef_multiFiberBendingStiffness {F Nx : ℕ} {κ : Fin F → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (D : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ)
    {Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ} (hWt : ∀ i, (Wt i).PosSemidef) :
    (multiFiberBendingStiffness κ D Wt).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_multiFiberBendingStiffness κ D fun i ↦
      isHermitian_iff_isSymm.mp (hWt i).isHermitian), fun v ↦ ?_⟩
  have hsum : star v ⬝ᵥ (multiFiberBendingStiffness κ D Wt *ᵥ v) =
      ∑ i : Fin F, (fun p ↦ v (i, p)) ⬝ᵥ
        (bendingStiffnessMatrix (κ i) (D i) (Wt i) *ᵥ fun p ↦ v (i, p)) := by
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type, multiFiberBendingStiffness_def,
      multiFiberBlockMatrix_mulVec]
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [star_trivial] using
      (posSemidef_bendingStiffnessMatrix (hκ i) (D i) (hWt i)).dotProduct_mulVec_nonneg _

/-- Total multi-fiber discrete bending energy decomposes as the sum of individual fiber bending
energies. -/
theorem discreteBendingEnergy_multiFiber {F Nx : ℕ} (κ : Fin F → ℝ)
    (D Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ) (X : Fin F × NodeIdx Nx → ℝ) :
    discreteBendingEnergy (multiFiberBendingStiffness κ D Wt) X =
      ∑ i : Fin F, discreteBendingEnergy (bendingStiffnessMatrix (κ i) (D i) (Wt i))
        (fun p ↦ X (i, p)) := by
  simp only [discreteBendingEnergy_def, multiFiberBendingStiffness_def, dotProduct,
    Fintype.sum_prod_type, multiFiberBlockMatrix_mulVec, Finset.mul_sum]

/-- Zero net bending force summed over all fibers and Chebyshev nodes in every coordinate `a`. -/
theorem sum_multiFiberBendingForce_eq_zero {F Nx : ℕ} (κ : Fin F → ℝ)
    {nodesX : Fin F → Fin Nx → ℝ} (hinj : ∀ i, Function.Injective (nodesX i))
    {Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ} (hWt : ∀ i, (Wt i).IsSymm)
    (X : Fin F × NodeIdx Nx → ℝ) (a : Fin 3) :
    ∑ i : Fin F, ∑ node : Fin Nx,
      discreteBendingForce
        (multiFiberBendingStiffness κ (fun j ↦ spectralDiffMatrix3D (nodesX j)) Wt) X
        (i, (node, a)) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := sum_discreteBendingForce_eq_zero (hinj i) (κ i) (hWt i) (fun p ↦ X (i, p)) a
  simpa only [discreteBendingForce_apply, multiFiberBendingStiffness_def,
    multiFiberBlockMatrix_mulVec] using hi

/-- Convert a flattened nodal vector `v : NodeIdx Nx → ℝ` to a family of 3D Euclidean vectors
`Fin Nx → Vec3`. -/
def fiberVecToNodes {Nx : ℕ} (v : NodeIdx Nx → ℝ) (node : Fin Nx) : Vec3 :=
  WithLp.toLp 2 fun a : Fin 3 ↦ v (node, a)

/-- Definitional unfolding of `fiberVecToNodes`. -/
theorem fiberVecToNodes_def {Nx : ℕ} (v : NodeIdx Nx → ℝ) (node : Fin Nx) :
    fiberVecToNodes v node = WithLp.toLp 2 fun a : Fin 3 ↦ v (node, a) := by rfl

/-- Coordinate evaluation of `fiberVecToNodes`. -/
@[simp, grind =] theorem fiberVecToNodes_apply {Nx : ℕ} (v : NodeIdx Nx → ℝ) (node : Fin Nx)
    (a : Fin 3) : (fiberVecToNodes v node).ofLp a = v (node, a) := by rfl

/-- Total steric repulsion force vector on a suspension of `F` fibers assembled from pairwise
Chebyshev nodal steric forces `stericNodalForce` (Section 4, Eq. `\eqref{eq:sumForceUp}`). -/
def multiFiberStericForce {F Nu Nx : ℕ} (E0 a δ : ℝ) (E : Matrix (Fin Nu) (Fin Nx) ℝ)
    (w : Fin Nu → ℝ) (X : Fin F × NodeIdx Nx → ℝ) : Fin F × NodeIdx Nx → ℝ :=
  fun (i, (node, coord)) ↦
    (∑ j ∈ Finset.univ.erase i,
      stericNodalForce E0 a δ E w
        (fiberVecToNodes fun p ↦ X (i, p))
        (fiberVecToNodes fun p ↦ X (j, p)) node).ofLp coord

/-- Definitional unfolding of `multiFiberStericForce`. -/
theorem multiFiberStericForce_def {F Nu Nx : ℕ} (E0 a δ : ℝ) (E : Matrix (Fin Nu) (Fin Nx) ℝ)
    (w : Fin Nu → ℝ) (X : Fin F × NodeIdx Nx → ℝ) (i : Fin F) (node : Fin Nx) (coord : Fin 3) :
    multiFiberStericForce E0 a δ E w X (i, (node, coord)) =
      (∑ j ∈ Finset.univ.erase i,
        stericNodalForce E0 a δ E w
          (fiberVecToNodes fun p ↦ X (i, p))
          (fiberVecToNodes fun p ↦ X (j, p)) node).ofLp coord := by rfl

/-- **Global steric force conservation (Newton's third law across the suspension)**: whenever the
resampling matrix rows sum to `1`, the total steric force summed over all fibers and Chebyshev
nodes vanishes identically in every coordinate `coord : Fin 3`. -/
theorem sum_multiFiberStericForce_eq_zero {F Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (hE : ∀ k : Fin Nu, ∑ node : Fin Nx, E k node = 1)
    (X : Fin F × NodeIdx Nx → ℝ) (coord : Fin 3) :
    ∑ i : Fin F, ∑ node : Fin Nx, multiFiberStericForce E0 a δ E w X (i, (node, coord)) = 0 := by
  let g : Fin F → Fin F → ℝ := fun i j ↦
    (∑ node : Fin Nx, stericNodalForce E0 a δ E w
      (fiberVecToNodes fun p ↦ X (i, p)) (fiberVecToNodes fun p ↦ X (j, p)) node).ofLp coord
  have hskew : ∀ i j : Fin F, g i j + g j i = 0 := fun i j ↦ by
    have h0 := sum_stericNodalForce_add_eq_zero E0 a δ E w hE
      (fiberVecToNodes fun p ↦ X (i, p)) (fiberVecToNodes fun p ↦ X (j, p))
    have hc := congrArg (fun v : Vec3 ↦ v.ofLp coord) h0
    simpa only [g, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply] using hc
  have hsum_eq : ∑ i : Fin F, ∑ node : Fin Nx,
        multiFiberStericForce E0 a δ E w X (i, (node, coord)) =
      ∑ i : Fin F, ∑ j ∈ Finset.univ.erase i, g i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [multiFiberStericForce_def, g]
    have hpush : ∀ (s : Finset (Fin F)) (f : Fin F → Fin Nx → Vec3),
        ∑ node : Fin Nx, (∑ j ∈ s, f j node).ofLp coord =
          ∑ j ∈ s, (∑ node : Fin Nx, f j node).ofLp coord := fun s f ↦ by
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
    exact hpush (Finset.univ.erase i) _
  rw [hsum_eq]
  have hdouble : (∑ i : Fin F, ∑ j ∈ Finset.univ.erase i, g i j) +
      (∑ i : Fin F, ∑ j ∈ Finset.univ.erase i, g i j) = 0 := by
    have hfilt : ∀ h : Fin F → Fin F → ℝ,
        ∑ i : Fin F, ∑ j ∈ Finset.univ.erase i, h i j =
          ∑ i : Fin F, ∑ j : Fin F, if i ≠ j then h i j else 0 := fun h ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp [Finset.mem_erase, ne_comm]
    rw [hfilt g]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_left (fun h ↦ False.elim (hij h)),
        ite_eq_left (fun h ↦ False.elim (Ne.symm hij h)), hskew i j]
  linarith

/-- Total cross-linker force vector $\mathbf{F}^{(\mathrm{CL})}$ assembled over a list of active
doubly-bound cross-links `(i₀, p, j₀, q)` connecting uniform site `p` on fiber `i₀` to uniform
site `q` on fiber `j₀` (Section 7.1, Eq. `\eqref{eq:ForceCL}`, lines 828--833). -/
def multiFiberCrossLinkerForce {F Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (X : Fin F × NodeIdx Nx → ℝ) : Fin F × NodeIdx Nx → ℝ :=
  fun (i, (node, coord)) ↦
    (links.map fun link ↦
      (if i = link.1 then
        (crossLinkerForceI Kc lc R_u link.2.1 link.2.2.2
          (fiberVecToNodes fun p ↦ X (link.1, p))
          (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
      else 0) +
      (if i = link.2.2.1 then
        (crossLinkerForceJ Kc lc R_u link.2.1 link.2.2.2
          (fiberVecToNodes fun p ↦ X (link.1, p))
          (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
      else 0)).sum

/-- Definitional unfolding of `multiFiberCrossLinkerForce`. -/
theorem multiFiberCrossLinkerForce_def {F Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (X : Fin F × NodeIdx Nx → ℝ) (i : Fin F) (node : Fin Nx) (coord : Fin 3) :
    multiFiberCrossLinkerForce Kc lc R_u links X (i, (node, coord)) =
      (links.map fun link ↦
        (if i = link.1 then
          (crossLinkerForceI Kc lc R_u link.2.1 link.2.2.2
            (fiberVecToNodes fun p ↦ X (link.1, p))
            (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
        else 0) +
        (if i = link.2.2.1 then
          (crossLinkerForceJ Kc lc R_u link.2.1 link.2.2.2
            (fiberVecToNodes fun p ↦ X (link.1, p))
            (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
        else 0)).sum := by rfl

/-- **Global cross-linker force conservation**: whenever every row of `R_u` sums to `1`, the total
cross-linker force summed over all fibers and Chebyshev nodes vanishes identically. -/
theorem sum_multiFiberCrossLinkerForce_eq_zero {F Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (hR : ∀ k : Fin Ncl, ∑ node : Fin Nx, R_u k node = 1)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (X : Fin F × NodeIdx Nx → ℝ) (coord : Fin 3) :
    ∑ i : Fin F, ∑ node : Fin Nx,
      multiFiberCrossLinkerForce Kc lc R_u links X (i, (node, coord)) = 0 := by
  induction links with
  | nil => simp [multiFiberCrossLinkerForce_def]
  | cons link rest ih =>
    have hsplit : ∀ i node,
        multiFiberCrossLinkerForce Kc lc R_u (link :: rest) X (i, (node, coord)) =
          ((if i = link.1 then
              (crossLinkerForceI Kc lc R_u link.2.1 link.2.2.2
                (fiberVecToNodes fun p ↦ X (link.1, p))
                (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
            else 0) +
           (if i = link.2.2.1 then
              (crossLinkerForceJ Kc lc R_u link.2.1 link.2.2.2
                (fiberVecToNodes fun p ↦ X (link.1, p))
                (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord
            else 0)) +
          multiFiberCrossLinkerForce Kc lc R_u rest X (i, (node, coord)) := fun i node ↦ by
      simp [multiFiberCrossLinkerForce_def]
    simp_rw [hsplit, Finset.sum_add_distrib, ih, add_zero]
    have hsum1 : ∑ i : Fin F, ∑ node : Fin Nx,
        (if i = link.1 then
          (crossLinkerForceI Kc lc R_u link.2.1 link.2.2.2
            (fiberVecToNodes fun p ↦ X (link.1, p))
            (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord else 0) =
        (∑ node : Fin Nx, crossLinkerForceI Kc lc R_u link.2.1 link.2.2.2
          (fiberVecToNodes fun p ↦ X (link.1, p))
          (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord := by
      rw [Finset.sum_eq_single link.1]
      · simp [WithLp.ofLp_sum]
      · intro i _ hi; simp [hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsum2 : ∑ i : Fin F, ∑ node : Fin Nx,
        (if i = link.2.2.1 then
          (crossLinkerForceJ Kc lc R_u link.2.1 link.2.2.2
            (fiberVecToNodes fun p ↦ X (link.1, p))
            (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord else 0) =
        (∑ node : Fin Nx, crossLinkerForceJ Kc lc R_u link.2.1 link.2.2.2
          (fiberVecToNodes fun p ↦ X (link.1, p))
          (fiberVecToNodes fun p ↦ X (link.2.2.1, p)) node).ofLp coord := by
      rw [Finset.sum_eq_single link.2.2.1]
      · simp [WithLp.ofLp_sum]
      · intro i _ hi; simp [hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum1, hsum2]
    have h0 := sum_crossLinkerForce_add_eq_zero Kc lc R_u link.2.1 link.2.2.2
      (hR link.2.1) (hR link.2.2.2)
      (fiberVecToNodes fun p ↦ X (link.1, p)) (fiberVecToNodes fun p ↦ X (link.2.2.1, p))
    have hc := congrArg (fun v : Vec3 ↦ v.ofLp coord) h0
    simpa only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply] using hc

/-- Uniform downward gravitational force vector $\mathbf{F}^{(\mathrm{grav})}_i =
\widetilde{\mathbf{W}}_i \mathbf{f}^{(\mathrm{grav})}$ with force density
$\mathbf{f}^{(\mathrm{grav})}(s) = (0, 0, -g)$ (Section 6.2, line 761). -/
def multiFiberGravityForce {F Nx : ℕ} (g : ℝ)
    (Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ) : Fin F × NodeIdx Nx → ℝ :=
  fun (i, p) ↦ forceFromDensity (Wt i) (fun (_, a) ↦ if a = 2 then -g else 0) p

/-- Definitional unfolding of `multiFiberGravityForce`. -/
theorem multiFiberGravityForce_def {F Nx : ℕ} (g : ℝ)
    (Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ) (i : Fin F) (p : NodeIdx Nx) :
    multiFiberGravityForce g Wt (i, p) =
      forceFromDensity (Wt i) (fun (_, a) ↦ if a = 2 then -g else 0) p := by rfl

/-- Exact total gravitational force on a suspension of $F$ fibers of length $L$ with
$L^2$-consistent weights equals $-F g L \mathbf{e}_3$ (Section 6.2, line 761: $g L$ per fiber). -/
theorem sum_multiFiberGravityForce_eq {F Nx Nq : ℕ} (hNx : 0 < Nx) (g L : ℝ)
    {nodesX : Fin F → Fin Nx → ℝ} (hinj : ∀ i, Function.Injective (nodesX i))
    (nodesQ : Fin F → Fin Nq → ℝ) (wQ : Fin F → Fin Nq → ℝ)
    (hw_sum : ∀ i, ∑ k : Fin Nq, wQ i k = L) (coord : Fin 3) :
    ∑ i : Fin F, ∑ node : Fin Nx,
      multiFiberGravityForce g (fun j ↦ l2Weights3D (nodesX j) (nodesQ j) (wQ j))
        (i, (node, coord)) =
      if coord = 2 then -(F : ℝ) * g * L else 0 := by
  have hfib : ∀ i : Fin F,
      ∑ node : Fin Nx,
        multiFiberGravityForce g (fun j ↦ l2Weights3D (nodesX j) (nodesQ j) (wQ j))
          (i, (node, coord)) =
        if coord = 2 then -g * L else 0 := fun i ↦ by
    simp only [multiFiberGravityForce_def, forceFromDensity_apply, l2Weights3D_mulVec]
    have hdot : ∑ node : Fin Nx,
          (l2Weights1D (nodesX i) (nodesQ i) (wQ i) *ᵥ
            fun _ ↦ if coord = 2 then -g else 0) node =
        (fun _ : Fin Nx ↦ (1 : ℝ)) ⬝ᵥ
          (l2Weights1D (nodesX i) (nodesQ i) (wQ i) *ᵥ
            fun _ ↦ if coord = 2 then -g else 0) := by
      simp [dotProduct]
    rw [hdot, dotProduct_l2Weights1D_mulVec]
    have hconst1 := upsampleMatrix1D_mulVec_const hNx (hinj i) (nodesQ i) 1
    have hconstg := upsampleMatrix1D_mulVec_const hNx (hinj i) (nodesQ i)
      (if coord = 2 then -g else 0)
    change ∑ k : Fin Nq, wQ i k *
        ((upsampleMatrix1D (nodesX i) (nodesQ i) *ᵥ Function.const (Fin Nx) 1) k *
         (upsampleMatrix1D (nodesX i) (nodesQ i) *ᵥ
           Function.const (Fin Nx) (if coord = 2 then -g else 0)) k) =
      if coord = 2 then -g * L else 0
    rw [hconst1, hconstg]
    simp only [Function.const_apply, one_mul, ← Finset.sum_mul, hw_sum i]
    split_ifs <;> ring
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

/-- Coupled total external force $\mathbf{F}^{(\mathrm{ext})} = \mathbf{F}^{(\mathrm{steric})} +
\mathbf{F}^{(\mathrm{CL})} + \mathbf{F}^{(\mathrm{grav})}$ entering the multi-fiber saddle-point
system. -/
def multiFiberTotalExternalForce {F Nu Ncl Nx : ℕ} (E0 a δ Kc lc g : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ)
    (X : Fin F × NodeIdx Nx → ℝ) : Fin F × NodeIdx Nx → ℝ :=
  multiFiberStericForce E0 a δ E w X +
    multiFiberCrossLinkerForce Kc lc R_u links X +
    multiFiberGravityForce g Wt

/-- Definitional unfolding of `multiFiberTotalExternalForce`. -/
theorem multiFiberTotalExternalForce_def {F Nu Ncl Nx : ℕ} (E0 a δ Kc lc g : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (Wt : Fin F → Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ)
    (X : Fin F × NodeIdx Nx → ℝ) :
    multiFiberTotalExternalForce E0 a δ Kc lc g E w R_u links Wt X =
      multiFiberStericForce E0 a δ E w X +
        multiFiberCrossLinkerForce Kc lc R_u links X +
        multiFiberGravityForce g Wt := by rfl

/-- **Total suspension force balance**: all internal forces (bending + steric repulsion +
transient cross-linkers) sum to zero across the suspension, leaving only the net gravitational load
$-F g L \mathbf{e}_3$. -/
theorem sum_multiFiberTotalForce_eq_gravity {F Nu Ncl Nx Nq : ℕ} (hNx : 0 < Nx)
    (κ : Fin F → ℝ) (E0 a δ Kc lc g L : ℝ)
    {nodesX : Fin F → Fin Nx → ℝ} (hinj : ∀ i, Function.Injective (nodesX i))
    (nodesQ : Fin F → Fin Nq → ℝ) (wQ : Fin F → Fin Nq → ℝ)
    (hw_sum : ∀ i, ∑ k : Fin Nq, wQ i k = L)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (hE : ∀ k : Fin Nu, ∑ node : Fin Nx, E k node = 1)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (hR : ∀ k : Fin Ncl, ∑ node : Fin Nx, R_u k node = 1)
    (links : List (Fin F × Fin Ncl × Fin F × Fin Ncl))
    (X : Fin F × NodeIdx Nx → ℝ) (coord : Fin 3) :
    let Wt := fun i ↦ l2Weights3D (nodesX i) (nodesQ i) (wQ i)
    let Lmat := multiFiberBendingStiffness κ (fun i ↦ spectralDiffMatrix3D (nodesX i)) Wt
    ∑ i : Fin F, ∑ node : Fin Nx,
      (discreteBendingForce Lmat X (i, (node, coord)) +
        multiFiberTotalExternalForce E0 a δ Kc lc g E w R_u links Wt X (i, (node, coord))) =
      if coord = 2 then -(F : ℝ) * g * L else 0 := by
  dsimp only
  simp only [multiFiberTotalExternalForce_def, Pi.add_apply, Finset.sum_add_distrib]
  rw [sum_multiFiberBendingForce_eq_zero κ hinj (fun i ↦ isSymm_l2Weights3D _ _ _) X coord,
    sum_multiFiberStericForce_eq_zero E0 a δ E w hE X coord,
    sum_multiFiberCrossLinkerForce_eq_zero Kc lc R_u hR links X coord,
    sum_multiFiberGravityForce_eq hNx g L hinj nodesQ wQ hw_sum coord,
    zero_add, zero_add, zero_add]

/-- **Coupled multi-fiber deterministic backward Euler solvability and energy dissipation**:
for any SPD multi-fiber mobility `Mfor` (such as `multiFiberOversampledMobility` or
`fatCorrectedSafeMobility`), nonnegative bending stiffnesses `0 ≤ κ i`, PSD weights `Wt i`, and
`0 ≤ dt`, the implicit backward Euler saddle-point system admits a solution `(Λ, α)` whose
linearized update unconditionally dissipates total multi-fiber bending energy when external forces
vanish. -/
theorem exists_multiFiber_deterministicBE_and_dissipation {F N : ℕ}
    {Mfor : Matrix (Fin F × NodeIdx (N + 1)) (Fin F × NodeIdx (N + 1)) ℝ}
    (hM : Mfor.PosDef) {κ : Fin F → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (D : Fin F → Matrix (NodeIdx (N + 1)) (NodeIdx (N + 1)) ℝ)
    {Wt : Fin F → Matrix (NodeIdx (N + 1)) (NodeIdx (N + 1)) ℝ} (hWt : ∀ i, (Wt i).PosSemidef)
    (𝒳 : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ)
    (τ : Fin F → Fin N → Fin 3 → ℝ) (Xn : Fin F × NodeIdx (N + 1) → ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    let Lmat := multiFiberBendingStiffness κ D Wt
    let K := multiFiberKinematicMatrix 𝒳 τ
    ∃ (Λ : Fin F × NodeIdx (N + 1) → ℝ) (α : Fin F × KinematicIdx N → ℝ),
      IsImplicitBESolution Mfor Lmat K dt Xn 0 Λ α ∧
      discreteBendingEnergy Lmat (linearizedPositionUpdate Xn dt K α) ≤
        discreteBendingEnergy Lmat Xn := by
  dsimp only
  have hL : (multiFiberBendingStiffness κ D Wt).PosSemidef :=
    posSemidef_multiFiberBendingStiffness hκ D hWt
  obtain ⟨Λ, α, hsol⟩ :=
    exists_isImplicitBESolution hM hL (multiFiberKinematicMatrix 𝒳 τ) hdt Xn 0
  exact ⟨Λ, α, hsol, discreteBendingEnergy_linearizedPositionUpdate_le hM hL hdt hsol⟩

/-- **Coupled multi-fiber Brownian midpoint solvability**: for any SPD midpoint mobility `Mmid`,
nonnegative bending stiffnesses `0 ≤ κ i`, PSD weights `Wt i`, and `0 ≤ dt`, the multi-fiber
Brownian midpoint saddle-point system `\eqref{eq:SPmidp}` admits a solution `(Λ, α)`. -/
theorem exists_multiFiber_midpointBrownian {F N : ℕ}
    {Mmid : Matrix (Fin F × NodeIdx (N + 1)) (Fin F × NodeIdx (N + 1)) ℝ}
    (hM : Mmid.PosDef) {κ : Fin F → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (D : Fin F → Matrix (NodeIdx (N + 1)) (NodeIdx (N + 1)) ℝ)
    {Wt : Fin F → Matrix (NodeIdx (N + 1)) (NodeIdx (N + 1)) ℝ} (hWt : ∀ i, (Wt i).PosSemidef)
    (𝒳 : Fin F → Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ)
    (τmid : Fin F → Fin N → Fin 3 → ℝ)
    (Xn Uext : Fin F × NodeIdx (N + 1) → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∃ (Λ : Fin F × NodeIdx (N + 1) → ℝ) (α : Fin F × KinematicIdx N → ℝ),
      IsMidpointBrownianSolution Mmid (multiFiberBendingStiffness κ D Wt)
        (multiFiberKinematicMatrix 𝒳 τmid) dt Xn Uext Λ α :=
  exists_isMidpointBrownianSolution hM (posSemidef_multiFiberBendingStiffness hκ D hWt)
    (multiFiberKinematicMatrix 𝒳 τmid) hdt Xn Uext

end MultiFiberSuspension

/-! ### 3. Joint Intended-Domain Non-Vacuity on a Curved Two-Fiber 3D Chebyshev Suspension -/

section NonVacuity

private def nc6Nodes : Fin 6 → ℝ := ![0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1]

private def nc6Weights : Fin 6 → ℝ :=
  ![19 / 288, 75 / 288, 50 / 288, 50 / 288, 75 / 288, 19 / 288]

private lemma injective_nc6Nodes : Function.Injective nc6Nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [nc6Nodes] at hij ⊢ <;> norm_num at hij

private lemma nc6Weights_pos (j : Fin 6) : 0 < nc6Weights j := by
  fin_cases j <;> simp [nc6Weights]

private lemma sum_nc6Weights : ∑ j : Fin 6, nc6Weights j = 1 := by
  rw [Fin.sum_univ_six]
  simp only [nc6Weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma nc6_exact (Q : Polynomial ℝ) (hQ : Q.natDegree + 2 ≤ 2 * 3) :
    ∑ j : Fin 6, nc6Weights j * Q.eval (nc6Nodes j) = ∫ s in (0 : ℝ)..1, Q.eval s := by
  have hQ_expand : ∀ s : ℝ, Q.eval s =
      Q.coeff 0 + Q.coeff 1 * s + Q.coeff 2 * s ^ 2 + Q.coeff 3 * s ^ 3 + Q.coeff 4 * s ^ 4 :=
    fun s ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by omega : Q.natDegree ≤ 4))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one]
  simp_rw [hQ_expand]
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ Q.coeff 0) volume 0 1 := intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 1 * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 2 * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hc3 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 3 * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hc4 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 4 * s ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((hc0.add hc1).add hc2).add hc3) hc4,
    intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, integral_pow,
    Fin.sum_univ_six]
  simp only [nc6Nodes, nc6Weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul]
  norm_num; ring

/-- **Joint intended-domain non-vacuity theorem on a curved 3D two-fiber Chebyshev suspension**:
constructs two genuinely curved three-dimensional unit-tangent filaments ($F = 2$, $N = 2$,
$N_x = 3$, $N_u = N_{L^2} = 6$, $L = 1$, $\mu = 1$, $\hat{a} = 1 / 20$, $\hat{a}^* = 1 / 10$,
$\kappa = 1$, $\Delta t = 1 / 10$) on Type-1 Chebyshev tangent grid `chebyshevType1Node 1 2` and
Type-2 Chebyshev-Gauss-Lobatto positional grid `chebyshevType2Node 1 3` (including endpoints $0$
and $L$ as in Fig. 1) with 6-point closed Newton–Cotes quadrature on $[0, 1]$, jointly
satisfying:
1. Invertibility of the Chebyshev spectral integration matrix $\boldsymbol{\mathcal{X}}$;
2. Exact unit-norm non-parallel tangent vectors on both curved fibers;
3. Strict positive-definiteness of the anti-aliased $L^2$ weight matrix $\widetilde{\mathbf{W}}$
   and exact equality between discrete and strictly positive continuum bending energies;
4. Exact nullspace dimension $F \cdot N = 4$ of the multi-fiber kinematic matrix $\mathbf{K}$;
5. Strict positive-definiteness of the coupled multi-fiber oversampled RPY mobility
   $\widetilde{\mathbf{M}}_{\mathrm{os}}$ (with pairwise-distinct 3D upsampled blobs across both
   fibers) and its fat-corrected SPD counterpart `fatCorrectedSafeMobility`;
6. Existence and bending-energy dissipation of the coupled implicit backward Euler step, plus
   existence of the coupled Brownian midpoint saddle-point step;
7. Exact global internal force conservation (bending + steric + cross-linker forces sum to zero
   across the suspension) and positive physical timescales. -/
theorem curvedSuspension_joint_nonvacuity :
    let L : ℝ := 1
    let μ : ℝ := 1
    let aHat : ℝ := 1 / 20
    let aStar : ℝ := 1 / 10
    let κ : ℝ := 1
    let dt : ℝ := 1 / 10
    let nodesτ : Fin 2 → ℝ := chebyshevType1Node L 2
    let nodesX : Fin 3 → ℝ := chebyshevType2Node L 3
    let nodesQ : Fin 6 → ℝ := ![0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1]
    let wQ : Fin 6 → ℝ := ![19 / 288, 75 / 288, 50 / 288, 50 / 288, 75 / 288, 19 / 288]
    let 𝒳 := spectralIntegrationMatrix L nodesτ nodesX
    let D3 := spectralDiffMatrix3D nodesX
    let Wt1 := l2Weights3D nodesX nodesQ wQ
    let E_u := upsampleMatrix1D nodesX nodesQ
    ∃ (τ : Fin 2 → Fin 2 → Fin 3 → ℝ) (xmp : Fin 2 → Fin 3 → ℝ)
      (P : Fin 2 → Fin 3 → Polynomial ℝ),
      -- (1) Invertible spectral integration matrix on Type-1/Type-2 Chebyshev grids
      IsUnit (𝒳.reindex (nodeKinematicEquiv 2) (Equiv.refl _)).det ∧
      -- (2) Non-parallel unit-norm tangent vectors on both curved fibers
      (∀ i p, τ i p ⬝ᵥ τ i p = 1) ∧ (∀ i, τ i 0 ≠ τ i 1) ∧
      -- (3) Exact polynomial curve representation, strict positivity & continuum-discrete energy
      (∀ i a, (P i a).natDegree ≤ 2) ∧
      (∀ i,
        let Xi := 𝒳 *ᵥ Sum.elim (fun p : Fin 2 × Fin 3 ↦ τ i p.1 p.2) (xmp i)
        (∀ j a, Xi (j, a) = (P i a).eval (nodesX j)) ∧
        discreteBendingEnergy (bendingStiffnessMatrix κ D3 Wt1) Xi =
          bendingEnergy κ L (fun s ↦ WithLp.toLp 2 fun a ↦ (P i a).eval s) ∧
        0 < discreteBendingEnergy (bendingStiffnessMatrix κ D3 Wt1) Xi) ∧
      -- (4) Exact multi-fiber kinematic nullspace dimension F * N = 4
      Module.finrank ℝ
        (LinearMap.ker (multiFiberKinematicMatrix (fun _ : Fin 2 ↦ 𝒳) τ).mulVecLin) = 4 ∧
      -- (5) SPD multi-fiber oversampled RPY mobility & fat-corrected SPD mobility
      (let X : Fin 2 × NodeIdx 3 → ℝ := fun (i, p) ↦
          (𝒳 *ᵥ Sum.elim (fun q : Fin 2 × Fin 3 ↦ τ i q.1 q.2) (xmp i)) p
       let x_u : Fin 2 × Fin 6 → Vec3 := fun (i, k) ↦
          WithLp.toLp 2 fun a ↦ (P i a).eval (nodesQ k)
       let Mos := multiFiberOversampledMobility μ aHat x_u
          (fun _ ↦ nodesX) (fun _ ↦ nodesQ) (fun _ ↦ wQ) (fun _ ↦ nodesQ) (fun _ ↦ wQ)
       let MosStar := multiFiberOversampledMobility μ aStar x_u
          (fun _ ↦ nodesX) (fun _ ↦ nodesQ) (fun _ ↦ wQ) (fun _ ↦ nodesQ) (fun _ ↦ wQ)
       let Lmat := multiFiberBendingStiffness (fun _ ↦ κ) (fun _ ↦ D3) (fun _ ↦ Wt1)
       let K := multiFiberKinematicMatrix (fun _ ↦ 𝒳) τ
       Function.Injective x_u ∧
       Mos.PosDef ∧
       (fatCorrectedSafeMobility (1 / 1000) MosStar (fiberBlockDiag MosStar)
         (fiberBlockDiag Mos)).PosDef ∧
       -- (6) Coupled deterministic BE & Brownian midpoint solvability
       (∃ Λ α, IsImplicitBESolution Mos Lmat K dt X 0 Λ α ∧
         discreteBendingEnergy Lmat (linearizedPositionUpdate X dt K α) ≤
           discreteBendingEnergy Lmat X) ∧
       (∃ Λ α, IsMidpointBrownianSolution Mos Lmat K dt X 0 Λ α) ∧
       -- (7) Global internal force conservation & positive physical timescales
       (∀ coord : Fin 3,
         ∑ i : Fin 2, ∑ node : Fin 3,
           (discreteBendingForce Lmat X (i, (node, coord)) +
             multiFiberTotalExternalForce 1000 (1 / 20) (1 / 20) 10 (1 / 20) 0
               E_u wQ E_u [(0, 0, 1, 0)] (fun _ ↦ Wt1) X (i, (node, coord))) = 0) ∧
       0 < fundamentalBendingTimescale μ κ L aHat ∧
       0 < elasticTimescale μ L κ) := by
  dsimp only
  set nodesτ : Fin 2 → ℝ := chebyshevType1Node 1 2
  set nodesX : Fin 3 → ℝ := chebyshevType2Node 1 3
  have hinjτ : Function.Injective nodesτ := injective_chebyshevType1Node zero_lt_one
  have hinjX : Function.Injective nodesX := injective_chebyshevType2Node zero_lt_one (by decide)
  let τ : Fin 2 → Fin 2 → Fin 3 → ℝ := fun i p ↦
    if i = 0 then (if p = 0 then ![1, 0, 0] else ![0, 1, 0])
    else (if p = 0 then ![0, 1, 0] else ![1, 0, 0])
  let xmp : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then ![0, 0, 0] else ![0, 0, 1]
  have hPexists : ∀ i : Fin 2, ∃ P : Fin 3 → Polynomial ℝ,
      (∀ a, (P a).natDegree ≤ 2) ∧
      (∀ a, (P a).derivative = Lagrange.interpolate Finset.univ nodesτ (fun p ↦ τ i p a)) ∧
      (∀ a, (P a).eval (1 / 2) = xmp i a) ∧
      (∀ j a,
        (spectralIntegrationMatrix 1 nodesτ nodesX *ᵥ
          Sum.elim (fun p : Fin 2 × Fin 3 ↦ τ i p.1 p.2) (xmp i)) (j, a) =
        (P a).eval (nodesX j)) := fun i ↦
    exists_poly_of_spectralIntegrationMatrix 1 hinjτ nodesX (τ i) (xmp i)
  choose P hPdeg hPderiv hPmp hXi_eq using hPexists
  let Q : Fin 2 → Fin 3 → Polynomial ℝ := fun i a ↦
    Lagrange.interpolate Finset.univ nodesτ (fun p ↦ τ i p a)
  have hQdeg : ∀ i a, (Q i a).degree < WithBot.some 2 := fun i a ↦ by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (fun p ↦ τ i p a) hinjτ.injOn
  have hunit_τ : ∀ i p, τ i p ⬝ᵥ τ i p = 1 := fun i p ↦ by
    fin_cases i <;> fin_cases p <;> simp [τ, dotProduct, Fin.sum_univ_three]
  have hne_τ : ∀ i, τ i 0 ≠ τ i 1 := fun i h ↦ by
    have h0 := congrFun h 0
    fin_cases i <;> simp [τ] at h0
  have hτ_ne0 : ∀ i p, τ i p ≠ 0 := fun i p h0 ↦ by
    have h1 := hunit_τ i p
    rw [h0, zero_dotProduct] at h1
    norm_num at h1
  have hQsum_xy : ∀ i : Fin 2, Q i 0 + Q i 1 = 1 := fun i ↦ by
    have hdeg1 : (Q i 0 + Q i 1 - 1).degree < #(Finset.univ : Finset (Fin 2)) := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hQdeg i 0) (hQdeg i 1))
      · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)
    have h0 : Q i 0 + Q i 1 - 1 = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinjτ.injOn hdeg1
        fun p _ ↦ by
          simp only [Q, eval_sub, eval_add, eval_one,
            Lagrange.eval_interpolate_at_node _ hinjτ.injOn (Finset.mem_univ p)]
          fin_cases i <;> fin_cases p <;> simp [τ]
    exact sub_eq_zero.mp h0
  have hQz : ∀ i : Fin 2, Q i 2 = 0 := fun i ↦ by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinjτ.injOn
      (by simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using hQdeg i 2)
      fun p _ ↦ ?_
    rw [Lagrange.eval_interpolate_at_node _ hinjτ.injOn (Finset.mem_univ p)]
    fin_cases i <;> fin_cases p <;> simp [τ]
  have hPz : ∀ i s, (P i 2).eval s = if i = 0 then 0 else 1 := fun i s ↦ by
    have hd : (P i 2).derivative = 0 := by rw [hPderiv i 2]; exact hQz i
    have hftc : (∫ _ in (1 / 2 : ℝ)..s, (0 : ℝ)) = (P i 2).eval s - (P i 2).eval (1 / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by simpa only [hd, eval_zero] using (P i 2).hasDerivAt x)
        intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hPmp i 2] at hftc
    fin_cases i <;> simp [xmp] at hftc ⊢ <;> linarith
  have hPxy_sum : ∀ i s, (P i 0).eval s + (P i 1).eval s = s - 1 / 2 := fun i s ↦ by
    have hd : (P i 0 + P i 1).derivative = 1 := by
      rw [Polynomial.derivative_add, hPderiv i 0, hPderiv i 1]
      exact hQsum_xy i
    have hftc : (∫ _ in (1 / 2 : ℝ)..s, (1 : ℝ)) =
        (P i 0 + P i 1).eval s - (P i 0 + P i 1).eval (1 / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by simpa only [hd, eval_one] using (P i 0 + P i 1).hasDerivAt x)
        intervalIntegrable_const
    have hmp0 : (P i 0 + P i 1).eval (1 / 2) = 0 := by
      rw [eval_add, hPmp i 0, hPmp i 1]
      fin_cases i <;> simp [xmp]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hmp0, sub_zero, eval_add] at hftc
    exact hftc.symm
  have hP0_not_const : ∀ i : Fin 2, (P i 0).derivative.derivative ≠ 0 := fun i h0 ↦ by
    rw [hPderiv i 0] at h0
    have hval0 :=
      Lagrange.eval_interpolate_at_node (fun p ↦ τ i p 0) hinjτ.injOn (Finset.mem_univ 0)
    have hval1 :=
      Lagrange.eval_interpolate_at_node (fun p ↦ τ i p 0) hinjτ.injOn (Finset.mem_univ 1)
    have hconst : (Q i 0).eval (nodesτ 1) - (Q i 0).eval (nodesτ 0) = 0 := by
      have hint : (∫ _ in (nodesτ 0)..(nodesτ 1), (0 : ℝ)) =
          (Q i 0).eval (nodesτ 1) - (Q i 0).eval (nodesτ 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ by simpa only [Q, h0, eval_zero] using (Q i 0).hasDerivAt x)
          intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hint
      exact hint.symm
    change (Q i 0).eval (nodesτ 0) = τ i 0 0 at hval0
    change (Q i 0).eval (nodesτ 1) = τ i 1 0 at hval1
    rw [hval0, hval1] at hconst
    fin_cases i <;> simp [τ] at hconst
  have hP0_dd_const : ∀ i : Fin 2, ∃ c : ℝ, c ≠ 0 ∧
      ∀ s : ℝ, (P i 0).derivative.derivative.eval s = c := fun i ↦ by
    have hdeg : (P i 0).derivative.derivative.natDegree = 0 := by
      have h1 := Polynomial.natDegree_derivative_le (P i 0)
      have h2 := Polynomial.natDegree_derivative_le (P i 0).derivative
      have h3 := hPdeg i 0
      omega
    refine ⟨((P i 0).derivative.derivative).coeff 0, ?_, fun s ↦ ?_⟩
    · intro hc0
      apply hP0_not_const i
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc0, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact eval_C
  have hWt1_pd : (l2Weights3D nodesX nc6Nodes nc6Weights).PosDef :=
    posDef_l2Weights3D (by decide) hinjX injective_nc6Nodes nc6Weights_pos
  have hEnergy : ∀ i : Fin 2,
      let Xi := spectralIntegrationMatrix 1 nodesτ nodesX *ᵥ
        Sum.elim (fun p : Fin 2 × Fin 3 ↦ τ i p.1 p.2) (xmp i)
      (∀ j a, Xi (j, a) = (P i a).eval (nodesX j)) ∧
      discreteBendingEnergy
          (bendingStiffnessMatrix 1 (spectralDiffMatrix3D nodesX)
            (l2Weights3D nodesX nc6Nodes nc6Weights)) Xi =
        bendingEnergy 1 1 (fun s ↦ WithLp.toLp 2 fun a ↦ (P i a).eval s) ∧
      0 < discreteBendingEnergy
          (bendingStiffnessMatrix 1 (spectralDiffMatrix3D nodesX)
            (l2Weights3D nodesX nc6Nodes nc6Weights)) Xi := fun i ↦ by
    dsimp only
    have hXfun : spectralIntegrationMatrix 1 nodesτ nodesX *ᵥ
          Sum.elim (fun p : Fin 2 × Fin 3 ↦ τ i p.1 p.2) (xmp i) =
        fun p : NodeIdx 3 ↦ (P i p.2).eval (nodesX p.1) := by
      ext ⟨j, a⟩; exact hXi_eq i j a
    have heq := discreteBendingEnergy_eq_continuum_bendingEnergy (κ := 1) (L := 1) hinjX nc6_exact
      (P i) (fun a ↦ by have := hPdeg i a; omega)
    rw [← hXfun] at heq
    refine ⟨fun j a ↦ hXi_eq i j a, heq, ?_⟩
    rw [heq, bendingEnergy_def]
    obtain ⟨c, hc0, hc_eval⟩ := hP0_dd_const i
    have hlow : ∀ s : ℝ,
        c ^ 2 ≤ ⟪iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s,
          iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s⟫_ℝ := fun s ↦ by
      rw [iteratedDeriv_two_polyVec3 (P i) s, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, hc_eval s]
      nlinarith [sq_nonneg ((P i 1).derivative.derivative.eval s),
        sq_nonneg ((P i 2).derivative.derivative.eval s)]
    have hint_rhs : IntervalIntegrable
        (fun s ↦ ⟪iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s,
          iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s⟫_ℝ) volume 0 1 := by
      have hcont : Continuous
          (fun s ↦ ⟪iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s,
            iteratedDeriv 2 (fun t ↦ WithLp.toLp 2 fun a ↦ (P i a).eval t) s⟫_ℝ) := by
        simp_rw [iteratedDeriv_two_polyVec3 (P i)]
        refine Continuous.inner ?_ ?_ <;>
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
            (continuous_pi fun a ↦ (P i a).derivative.derivative.continuous)
      exact hcont.intervalIntegrable 0 1
    have hle := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_rhs
      (fun s _ ↦ hlow s)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
    linarith
  have hxu_inj : Function.Injective
      (fun p : Fin 2 × Fin 6 ↦ (WithLp.toLp 2 fun a : Fin 3 ↦ (P p.1 a).eval (nc6Nodes p.2) :
        Vec3)) := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have hz := congrArg (fun v : Vec3 ↦ v.ofLp 2) h
    simp only [hPz] at hz
    have hi : i₁ = i₂ := by
      by_contra hne
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hz
    subst hi
    have hx := congrArg (fun v : Vec3 ↦ v.ofLp 0) h
    have hy := congrArg (fun v : Vec3 ↦ v.ofLp 1) h
    have hsum : nc6Nodes k₁ - 1 / 2 = nc6Nodes k₂ - 1 / 2 := by
      rw [← hPxy_sum i₁ (nc6Nodes k₁), ← hPxy_sum i₁ (nc6Nodes k₂)]
      linarith
    have hk : k₁ = k₂ := injective_nc6Nodes (by linarith)
    subst hk; rfl
  have hMos_pd : (multiFiberOversampledMobility 1 (1 / 20)
      (fun p : Fin 2 × Fin 6 ↦ WithLp.toLp 2 fun a : Fin 3 ↦ (P p.1 a).eval (nc6Nodes p.2))
      (fun _ ↦ nodesX) (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)
      (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)).PosDef :=
    posDef_multiFiberOversampledMobility zero_lt_one (by norm_num) (by decide) (by decide)
      hxu_inj (fun _ ↦ hinjX) (fun _ ↦ injective_nc6Nodes) (fun _ ↦ injective_nc6Nodes)
      (fun _ ↦ nc6Weights_pos) (fun _ ↦ nc6Weights_pos)
  have hMosStar_pd : (multiFiberOversampledMobility 1 (1 / 10)
      (fun p : Fin 2 × Fin 6 ↦ WithLp.toLp 2 fun a : Fin 3 ↦ (P p.1 a).eval (nc6Nodes p.2))
      (fun _ ↦ nodesX) (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)
      (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)).PosDef :=
    posDef_multiFiberOversampledMobility zero_lt_one (by norm_num) (by decide) (by decide)
      hxu_inj (fun _ ↦ hinjX) (fun _ ↦ injective_nc6Nodes) (fun _ ↦ injective_nc6Nodes)
      (fun _ ↦ nc6Weights_pos) (fun _ ↦ nc6Weights_pos)
  have hdiff_symm :
      (fiberBlockDiag (multiFiberOversampledMobility 1 (1 / 20)
          (fun p : Fin 2 × Fin 6 ↦ WithLp.toLp 2 fun a : Fin 3 ↦ (P p.1 a).eval (nc6Nodes p.2))
          (fun _ ↦ nodesX) (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)
          (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)) -
       fiberBlockDiag (multiFiberOversampledMobility 1 (1 / 10)
          (fun p : Fin 2 × Fin 6 ↦ WithLp.toLp 2 fun a : Fin 3 ↦ (P p.1 a).eval (nc6Nodes p.2))
          (fun _ ↦ nodesX) (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights)
          (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights))).IsSymm :=
    (isSymm_fiberBlockDiag (isHermitian_iff_isSymm.mp hMos_pd.isHermitian)).sub
      (isSymm_fiberBlockDiag (isHermitian_iff_isSymm.mp hMosStar_pd.isHermitian))
  refine ⟨τ, xmp, P,
    isUnit_det_spectralIntegrationMatrix_chebyshevType12 zero_lt_one (by decide),
    hunit_τ, hne_τ, hPdeg, hEnergy,
    finrank_ker_multiFiberKinematicMatrix
      (fun _ ↦ spectralIntegrationMatrix_mulVec_injective 1 hinjτ hinjX) hτ_ne0,
    hxu_inj, hMos_pd,
    posDef_fatCorrectedSafeMobility (by norm_num) hMosStar_pd hdiff_symm,
    exists_multiFiber_deterministicBE_and_dissipation hMos_pd (fun _ ↦ zero_le_one) _
      (fun _ ↦ hWt1_pd.posSemidef) _ _ _ (by norm_num),
    exists_multiFiber_midpointBrownian hMos_pd (fun _ ↦ zero_le_one) _
      (fun _ ↦ hWt1_pd.posSemidef) _ _ _ 0 (by norm_num),
    fun coord ↦ ?_,
    fundamentalBendingTimescale_pos zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num),
    elasticTimescale_pos zero_lt_one zero_lt_one zero_lt_one⟩
  have hbal := sum_multiFiberTotalForce_eq_gravity (F := 2) (by decide : 0 < 3)
    (fun _ ↦ (1 : ℝ)) 1000 (1 / 20) (1 / 20) 10 (1 / 20) 0 1 (fun _ ↦ hinjX)
    (fun _ ↦ nc6Nodes) (fun _ ↦ nc6Weights) (fun _ ↦ sum_nc6Weights)
    (upsampleMatrix1D nodesX nc6Nodes) nc6Weights
    (fun k ↦ sum_upsampleMatrix1D_row (by decide) hinjX nc6Nodes k)
    (upsampleMatrix1D nodesX nc6Nodes)
    (fun k ↦ sum_upsampleMatrix1D_row (by decide) hinjX nc6Nodes k)
    [(0, 0, 1, 0)]
    (fun (i, p) ↦ (spectralIntegrationMatrix 1 nodesτ nodesX *ᵥ
      Sum.elim (fun q : Fin 2 × Fin 3 ↦ τ i q.1 q.2) (xmp i)) p)
    coord
  simpa only [nc6Nodes, nc6Weights, mul_zero, zero_mul, neg_zero, ite_self] using hbal

end NonVacuity

end Papers.arxiv_2408_15913
