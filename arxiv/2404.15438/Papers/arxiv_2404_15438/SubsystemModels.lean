module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Egger, Idoia Cortes Garcia,
   Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic
   coupling of field and circuit equations", arXiv:2404.15438 (2024-04-23),
   https://arxiv.org/abs/2404.15438. Original paper copyright (c) 2024 Herbert Egger,
   Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15438.Defs
public import Papers.arxiv_2404_15438.EddyCurrentPDE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Independent Magnetic Device, Electric Circuit, and Reduced Subsystem Models

This module formalizes the standalone magneto-quasistatic device model, the linear
magnetic-oriented nodal analysis (MONA) electric circuit model, the reduced resistive-inductive
current-driven (R-L-I) circuit model, and the canonical subsystem embeddings into the coupled
field-circuit differential-algebraic formulation studied in Herbert Egger, Idoia Cortes Garcia,
Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic coupling
of field and circuit equations" (`arXiv:2404.15438v1`).

## Main declarations

* `Papers.arxiv_2404_15438.posSemidef_coe_inv` and
  `Papers.arxiv_2404_15438.posSemidef_mul_transpose_same`: preservation of positive
  semidefiniteness under matrix-unit inversion and congruence $A M A^\top$.
* `Papers.arxiv_2404_15438.feMagneticDevice`,
  `Papers.arxiv_2404_15438.feMagneticDevice_energy_eq_integral`, and
  `Papers.arxiv_2404_15438.feMagneticDevice_isSolutionAt_iff_galerkin3D`: assembly of a
  finite-dimensional `MagneticDevice` from three-dimensional finite-element Galerkin matrices,
  identifying its discrete stored energy and state equation with spatial integrals and the weak
  formulation.
* `Papers.arxiv_2404_15438.magneticDevice_hasDerivAt_energy`,
  `Papers.arxiv_2404_15438.magneticDevice_deriv_energy_eq`, and
  `Papers.arxiv_2404_15438.feMagneticDevice_hasDerivAt_energy`: continuous-time power balance
  for the magneto-quasistatic device model.
* `Papers.arxiv_2404_15438.mona_kinematics_constitutive_implies_isSolutionAt`,
  `Papers.arxiv_2404_15438.mona_constitutive_hasDerivAt`,
  `Papers.arxiv_2404_15438.linearCircuit_hasDerivAt_energy`, and
  `Papers.arxiv_2404_15438.linearCircuit_deriv_energy_eq`: first-principles MONA derivation and
  continuous-time power balance for the linear electric circuit model.
* `Papers.arxiv_2404_15438.isSolutionAt_iff_isRLISolutionAt_of_isEmpty`,
  `Papers.arxiv_2404_15438.magneticDeviceOfRLI`,
  `Papers.arxiv_2404_15438.isRLISolutionAt_iff_magneticDeviceOfRLI`,
  `Papers.arxiv_2404_15438.rli_hasDerivAt_energy`, and
  `Papers.arxiv_2404_15438.rli_untransposed_counterexample`: reduction of capacitor-free and
  voltage-source-free circuits to the R-L-I equation, structural identification with
  `MagneticDevice`, resulting power balance, and a directed-graph counterexample to the
  un-transposed expression $A_L L^{-1} A_L \psi$.
* `Papers.arxiv_2404_15438.couplingOfMagneticDevice` and
  `Papers.arxiv_2404_15438.couplingOfLinearCircuit`: canonical embeddings realizing standalone
  magnetic devices and standalone linear circuits as special cases of `FieldCircuitCoupling`, with
  exact preservation of stored energies, solution predicates, differentiable trajectories, and
  power-balance right-hand sides.
* `Papers.arxiv_2404_15438.benchmarkCircuit`, `Papers.arxiv_2404_15438.benchmarkDevice`,
  `Papers.arxiv_2404_15438.benchmarkCoupling`, and
  `Papers.arxiv_2404_15438.exists_nontrivial_coupled_solution`: concrete non-degenerate coupled
  circuit-field witness on a three-node directed graph coupled to a two-degree-of-freedom magnetic
  device with smooth non-stationary trajectories.

## Source correspondence

* Section 1 (`\label{shashkov:sec:intro}`, line 132) and Section 3 (`\label{shashkov:sec:coupling}`,
  Remark 2, lines 328–330): `Papers.arxiv_2404_15438.couplingOfMagneticDevice`,
  `Papers.arxiv_2404_15438.couplingOfMagneticDevice_energy`,
  `Papers.arxiv_2404_15438.isSolutionAt_couplingOfMagneticDevice_iff`,
  `Papers.arxiv_2404_15438.isSolutionAt_couplingOfMagneticDevice`,
  `Papers.arxiv_2404_15438.couplingOfMagneticDevice_powerBalance_rhs`,
  `Papers.arxiv_2404_15438.couplingOfLinearCircuit`,
  `Papers.arxiv_2404_15438.couplingOfLinearCircuit_energy`,
  `Papers.arxiv_2404_15438.isSolutionAt_couplingOfLinearCircuit_iff`, and
  `Papers.arxiv_2404_15438.couplingOfLinearCircuit_powerBalance_rhs`.
* Section 2, Equations `\label{shashkov:eq:2}` and
  `\label{shashkov:eq:3}`: `Papers.arxiv_2404_15438.feMagneticDevice`,
  `Papers.arxiv_2404_15438.feMagneticDevice_isSolutionAt_iff_galerkin3D`,
  `Papers.arxiv_2404_15438.magneticDevice_hasDerivAt_energy`,
  `Papers.arxiv_2404_15438.magneticDevice_deriv_energy_eq`, and
  `Papers.arxiv_2404_15438.feMagneticDevice_hasDerivAt_energy`.
* Section 2, Equations
  `\label{shashkov:eq:4}`–`\label{shashkov:eq:8}`:
  `Papers.arxiv_2404_15438.mona_kinematics_constitutive_implies_isSolutionAt`,
  `Papers.arxiv_2404_15438.mona_constitutive_hasDerivAt`,
  `Papers.arxiv_2404_15438.linearCircuit_energy_nonneg`,
  `Papers.arxiv_2404_15438.linearCircuit_hasDerivAt_energy`, and
  `Papers.arxiv_2404_15438.linearCircuit_deriv_energy_eq`.
* Section 2, Remark 1, Equation `\label{shashkov:eq:9}`:
  `Papers.arxiv_2404_15438.isSolutionAt_iff_isRLISolutionAt_of_isEmpty`,
  `Papers.arxiv_2404_15438.magneticDeviceOfRLI`,
  `Papers.arxiv_2404_15438.isRLISolutionAt_iff_magneticDeviceOfRLI`, and
  `Papers.arxiv_2404_15438.rli_hasDerivAt_energy`.
* Section 3, Equations
  `\label{shashkov:eq:10}`–`\label{shashkov:eq:14}` and `\label{shashkov:thm:1}` (joint
  intended-domain consistency): `Papers.arxiv_2404_15438.benchmarkCoupling_isSolutionAt` and
  `Papers.arxiv_2404_15438.exists_nontrivial_coupled_solution`.

## Formalization Notes

* In Section 2, Remark 1, Equation `\label{shashkov:eq:9}` (`arXiv:2404.15438`, line 237), the
  inductive stiffness operator is printed as $A_L L^{-1} A_L \psi$ without a transpose on the
  right incidence matrix. When $n_{\mathrm{node}} \neq n_L$, the product $A_L L^{-1} A_L$ is not
  dimensionally defined; even when $n_{\mathrm{node}} = n_L$,
  `Papers.arxiv_2404_15438.rli_untransposed_counterexample` constructs a three-node, two-inductor
  directed graph with $L = I_2$ and $G = I_2$ for which $A_L L^{-1} A_L$ fails to be symmetric and
  an exact smooth solution of $(A_R G A_R^\top) \psi' + (A_L L^{-1} A_L) \psi = 0$ violates the
  circuit power balance. Replacing this term by $(A_L L^{-1} A_L^\top) \psi$ restores both
  symmetry and the exact power balance (`Papers.arxiv_2404_15438.rli_hasDerivAt_energy`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15438

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Matrix symmetry, positive semidefiniteness, and inner-product helpers -/

section MatrixHelpers

/-- Adjoint identity $(A x) \cdot y = (A^\top y) \cdot x$ for the Euclidean dot product. -/
private lemma mulVec_dotProduct_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- A real congruent product $A M A^\top$ is symmetric whenever $M$ is symmetric. -/
private lemma isSymm_mul_transpose_same {m n : Type*} [Fintype m] (A : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.IsSymm) :
    (A * M * Aᵀ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- A real congruent product $A M A^\top$ is positive semidefinite whenever $M$ is positive
semidefinite. -/
theorem posSemidef_mul_transpose_same {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.PosSemidef) :
    (A * M * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same A

/-- The inverse of a positive semidefinite real matrix unit is positive semidefinite. -/
theorem posSemidef_coe_inv {n : Type*} [Fintype n] [DecidableEq n] {M : (Matrix n n ℝ)ˣ}
    (hM : (M : Matrix n n ℝ).PosSemidef) :
    (↑M⁻¹ : Matrix n n ℝ).PosSemidef := by
  have hsymm : (M : Matrix n n ℝ).IsSymm := isHermitian_iff_isSymm.mp hM.1
  have hinv_symm : (↑M⁻¹ : Matrix n n ℝ).IsSymm := isSymm_coe_inv hsymm
  have hcong := hM.conjTranspose_mul_mul_same (↑M⁻¹ : Matrix n n ℝ)
  rwa [conjTranspose_eq_transpose_of_trivial, hinv_symm.eq, Units.inv_mul, Matrix.one_mul] at hcong

/-- Over an empty index type, the quadratic form of any matrix vanishes identically. -/
private lemma quadForm_eq_zero_of_isEmpty {n : Type*} [Fintype n] [IsEmpty n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm M x = 0 := by
  simp [quadForm_def, Subsingleton.elim x 0]

/-- Coordinatewise derivative of the affine curve $s \mapsto (s - t) \bullet v$ at $s = t$ equals
$v$. -/
private lemma hasDerivAt_sub_smul_self {n : Type*} (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - t) • v) v t := by
  rw [hasDerivAt_pi]
  intro i
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using hsub.mul_const (v i)

end MatrixHelpers

/-! ### Finite-element Galerkin assembly of a magneto-quasistatic device -/

section FEMagneticDevice

/-- Assembles a finite-dimensional `MagneticDevice` from three-dimensional finite-element Galerkin
conductivity, curl-curl, and stranded-winding matrices on $\mathbb{R}^3$. -/
noncomputable def feMagneticDevice {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    MagneticDevice nA nM where
  Mσ := feMassMatrix μ σ φ
  Kν := feCurl3DMatrix μ ν φ
  X := feWindingMatrix μ φ χ

/-- Unfolding identity for `feMagneticDevice`. -/
theorem feMagneticDevice_def {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    feMagneticDevice μ σ ν φ χ =
      { Mσ := feMassMatrix μ σ φ
        Kν := feCurl3DMatrix μ ν φ
        X := feWindingMatrix μ φ χ } :=
  rfl

@[simp, grind =]
theorem feMagneticDevice_Mσ {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    (feMagneticDevice μ σ ν φ χ).Mσ = feMassMatrix μ σ φ :=
  rfl

@[simp, grind =]
theorem feMagneticDevice_Kν {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    (feMagneticDevice μ σ ν φ χ).Kν = feCurl3DMatrix μ ν φ :=
  rfl

@[simp, grind =]
theorem feMagneticDevice_X {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    (feMagneticDevice μ σ ν φ χ).X = feWindingMatrix μ φ χ :=
  rfl

/-- The conductivity mass matrix of `feMagneticDevice` is symmetric. -/
theorem isSymm_feMagneticDevice_Mσ {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    (feMagneticDevice μ σ ν φ χ).Mσ.IsSymm :=
  isSymm_feMassMatrix μ σ φ

/-- The reluctivity curl-curl stiffness matrix of `feMagneticDevice` is symmetric. -/
theorem isSymm_feMagneticDevice_Kν {nA nM : Type*} (μ : Measure Space3D)
    (σ ν : Space3D → ℝ) (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D) :
    (feMagneticDevice μ σ ν φ χ).Kν.IsSymm :=
  isSymm_feCurl3DMatrix μ ν φ

/-- Under nonnegative conductivity $\sigma \ge 0$ and pairwise integrability of the weighted basis
inner products, the mass matrix of `feMagneticDevice` is positive semidefinite. -/
theorem posSemidef_feMagneticDevice_Mσ {nA nM : Type*} {μ : Measure Space3D}
    {σ : Space3D → ℝ} (ν : Space3D → ℝ) {φ : nA → Space3D → Space3D}
    (χ : nM → Space3D → Space3D) (hσ : ∀ x, 0 ≤ σ x)
    (hint : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ) :
    (feMagneticDevice μ σ ν φ χ).Mσ.PosSemidef :=
  posSemidef_feMassMatrix hσ hint

/-- Under nonnegative reluctivity $\nu \ge 0$ and pairwise integrability of the weighted 3D curl
inner products, the stiffness matrix of `feMagneticDevice` is positive semidefinite. -/
theorem posSemidef_feMagneticDevice_Kν {nA nM : Type*} {μ : Measure Space3D}
    (σ : Space3D → ℝ) {ν : Space3D → ℝ} {φ : nA → Space3D → Space3D}
    (χ : nM → Space3D → Space3D) (hν : ∀ x, 0 ≤ ν x)
    (hint : ∀ j k, Integrable (fun x ↦ ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ) μ) :
    (feMagneticDevice μ σ ν φ χ).Kν.PosSemidef :=
  posSemidef_feCurl3DMatrix hν hint

/-- Under pairwise integrability of the weighted curl-basis inner products, the discrete magnetic
energy stored in `feMagneticDevice` equals the spatial magnetic field energy integral
$\frac{1}{2} \int \nu(x)\,\bigl\|\sum_j a_j\,\mathrm{curl}\,\boldsymbol{\varphi}_j(x)\bigr\|^2
\,d\mu(x)$. -/
theorem feMagneticDevice_energy_eq_integral {nA nM : Type*} [Fintype nA]
    {μ : Measure Space3D} (σ : Space3D → ℝ) {ν : Space3D → ℝ}
    {φ : nA → Space3D → Space3D} (χ : nM → Space3D → Space3D)
    (hintν : ∀ j k, Integrable (fun x ↦ ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ) μ)
    (a : nA → ℝ) :
    (feMagneticDevice μ σ ν φ χ).energy a =
      (1 / 2 : ℝ) * ∫ x, ν x * ‖∑ j, a j • curl3D (φ j) x‖ ^ 2 ∂μ := by
  rw [MagneticDevice.energy_def, feMagneticDevice_Kν, quadForm_def, feCurl3DMatrix_def,
    dotProduct_feCurlMatrix_mulVec hintν a]

/-- Equivalence between `MagneticDevice.IsSolutionAt` on `feMagneticDevice` and the
three-dimensional spatial Galerkin weak formulation of the eddy-current equation. -/
theorem feMagneticDevice_isSolutionAt_iff_galerkin3D {nA nM : Type*} [Fintype nA] [Fintype nM]
    {μ : Measure Space3D} {σ ν : Space3D → ℝ} {φ : nA → Space3D → Space3D}
    {χ : nM → Space3D → Space3D}
    (hintσ : ∀ j k, Integrable (fun x ↦ σ x * ⟪φ j x, φ k x⟫_ℝ) μ)
    (hintν : ∀ j k, Integrable (fun x ↦ ν x * ⟪curl3D (φ j) x, curl3D (φ k) x⟫_ℝ) μ)
    (hintχ : ∀ j m, Integrable (fun x ↦ ⟪φ j x, χ m x⟫_ℝ) μ)
    (a a' : nA → ℝ) (iM : nM → ℝ) :
    (feMagneticDevice μ σ ν φ χ).IsSolutionAt a a' iM ↔
      ∀ j : nA,
        ∫ x, (σ x * ⟪∑ k, a' k • φ k x, φ j x⟫_ℝ +
          ν x * ⟪∑ k, a k • curl3D (φ k) x, curl3D (φ j) x⟫_ℝ) ∂μ =
        ∫ x, ⟪strandedCurrent3D χ iM x, φ j x⟫_ℝ ∂μ := by
  rw [MagneticDevice.isSolutionAt_iff, feMagneticDevice_Mσ, feMagneticDevice_Kν,
    feMagneticDevice_X, ← feGalerkin3D_iff_matrixEq hintσ hintν hintχ a a' iM]

end FEMagneticDevice

/-! ### Magneto-quasistatic device power balance -/

section MagneticDevicePowerBalance

/-- Instantaneous continuous-time power balance for a finite-dimensional magneto-quasistatic device
with symmetric reluctance stiffness matrix $K_\nu$: along any trajectory $a$ with derivative $a'$
at $t$ satisfying $M_\sigma a' + K_\nu a(t) = X i_M$, the magnetic stored energy $H(a)$ has time
derivative $-a'^\top M_\sigma a' + i_M \cdot v_M$. -/
theorem magneticDevice_hasDerivAt_energy {nA nM : Type*} [Fintype nA] [Fintype nM]
    (dev : MagneticDevice nA nM) (hKν : dev.Kν.IsSymm)
    {a : ℝ → nA → ℝ} {a' : nA → ℝ} {t : ℝ} {iM : nM → ℝ}
    (ha : HasDerivAt a a' t) (hsol : dev.IsSolutionAt (a t) a' iM) :
    HasDerivAt (fun s ↦ dev.energy (a s))
      (-(quadForm dev.Mσ a') + iM ⬝ᵥ dev.terminalVoltage a') t := by
  have hderiv : HasDerivAt (fun s ↦ dev.energy (a s)) ((dev.Kν *ᵥ a t) ⬝ᵥ a') t := by
    simpa only [MagneticDevice.energy_def] using hasDerivAt_half_quadForm hKν ha
  rw [MagneticDevice.isSolutionAt_iff] at hsol
  have hK : dev.Kν *ᵥ a t = dev.X *ᵥ iM - dev.Mσ *ᵥ a' := eq_sub_of_add_eq' hsol
  have hdot :
      (dev.Kν *ᵥ a t) ⬝ᵥ a' = -(quadForm dev.Mσ a') + iM ⬝ᵥ dev.terminalVoltage a' := by
    rw [hK, sub_dotProduct, dotProduct_comm (dev.Mσ *ᵥ a') a', ← quadForm_def,
      mulVec_dotProduct_eq_transpose, ← MagneticDevice.terminalVoltage_def, dotProduct_comm]
    ring
  rwa [hdot] at hderiv

/-- Scalar `deriv` form of the magneto-quasistatic device power balance. -/
theorem magneticDevice_deriv_energy_eq {nA nM : Type*} [Fintype nA] [Fintype nM]
    (dev : MagneticDevice nA nM) (hKν : dev.Kν.IsSymm)
    {a : ℝ → nA → ℝ} {a' : nA → ℝ} {t : ℝ} {iM : nM → ℝ}
    (ha : HasDerivAt a a' t) (hsol : dev.IsSolutionAt (a t) a' iM) :
    deriv (fun s ↦ dev.energy (a s)) t =
      -(quadForm dev.Mσ a') + iM ⬝ᵥ dev.terminalVoltage a' :=
  (magneticDevice_hasDerivAt_energy dev hKν ha hsol).deriv

/-- With zero driving current $i_M = 0$ and positive semidefinite conductivity matrix $M_\sigma$,
the magnetic stored energy of a magneto-quasistatic device is nonincreasing at $t$. -/
theorem magneticDevice_deriv_energy_nonpos_of_zero_current {nA nM : Type*}
    [Fintype nA] [Fintype nM] (dev : MagneticDevice nA nM)
    (hKν : dev.Kν.IsSymm) (hMσ : dev.Mσ.PosSemidef)
    {a : ℝ → nA → ℝ} {a' : nA → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hsol : dev.IsSolutionAt (a t) a' 0) :
    deriv (fun s ↦ dev.energy (a s)) t ≤ 0 := by
  rw [magneticDevice_deriv_energy_eq dev hKν ha hsol, zero_dotProduct, add_zero]
  exact neg_nonpos.mpr (quadForm_nonneg_of_posSemidef hMσ a')

/-- Power balance for a Galerkin finite-element magneto-quasistatic device `feMagneticDevice`,
requiring no separate symmetry assumption on $K_\nu$. -/
theorem feMagneticDevice_hasDerivAt_energy {nA nM : Type*} [Fintype nA] [Fintype nM]
    (μ : Measure Space3D) (σ ν : Space3D → ℝ)
    (φ : nA → Space3D → Space3D) (χ : nM → Space3D → Space3D)
    {a : ℝ → nA → ℝ} {a' : nA → ℝ} {t : ℝ} {iM : nM → ℝ}
    (ha : HasDerivAt a a' t)
    (hsol : (feMagneticDevice μ σ ν φ χ).IsSolutionAt (a t) a' iM) :
    HasDerivAt (fun s ↦ (feMagneticDevice μ σ ν φ χ).energy (a s))
      (-(quadForm (feMassMatrix μ σ φ) a') +
        iM ⬝ᵥ (feMagneticDevice μ σ ν φ χ).terminalVoltage a') t :=
  magneticDevice_hasDerivAt_energy (feMagneticDevice μ σ ν φ χ)
    (isSymm_feMagneticDevice_Kν μ σ ν φ χ) ha hsol

end MagneticDevicePowerBalance

/-! ### Linear MONA electric circuit power balance -/

section LinearCircuitPowerBalance

/-- Derivation of the MONA differential-algebraic circuit system from first-principles magnetic
node potentials $\psi$, branch fluxes $\phi_* = A_*^\top \psi$, branch voltages
$v_* = \partial_t \phi_* = A_*^\top \psi'$, branch currents $i_* = \partial_t q_*$, linear
constitutive laws $i_R = G v_R$, $q_C = C v_C$, $i_L = L^{-1} \phi_L$, voltage-source condition
$v_V = v_{\mathrm{src}}$, and Kirchhoff's current law
$A_R i_R + A_C i_C + A_V i_V + A_L i_L + A_I i_{\mathrm{src}} = 0$. -/
theorem mona_kinematics_constitutive_implies_isSolutionAt {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    {ψ ψ' : nNode → ℝ} {φL : nL → ℝ} {vR : nR → ℝ} {vC : nC → ℝ} {vV : nV → ℝ}
    {iR : nR → ℝ} {qC iC : nC → ℝ} {iL : nL → ℝ} {iV : nV → ℝ}
    {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hφL : φL = cir.ALᵀ *ᵥ ψ)
    (hvR : vR = cir.ARᵀ *ᵥ ψ')
    (hvC : vC = cir.ACᵀ *ᵥ ψ')
    (hvV : vV = cir.AVᵀ *ᵥ ψ')
    (hiR : iR = cir.G *ᵥ vR)
    (hqC : qC = (cir.C : Matrix nC nC ℝ) *ᵥ vC)
    (hiL : iL = (↑cir.L⁻¹ : Matrix nL nL ℝ) *ᵥ φL)
    (hsrcV : vV = vSrc)
    (hkcl : cir.AR *ᵥ iR + cir.AC *ᵥ iC + cir.AV *ᵥ iV + cir.AL *ᵥ iL + cir.AI *ᵥ iSrc = 0) :
    cir.IsSolutionAt ψ ψ' qC iC iV iSrc vSrc := by
  rw [LinearCircuit.isSolutionAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hAR : cir.AR *ᵥ iR = (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' := by
      rw [hiR, hvR, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hAL : cir.AL *ᵥ iL = (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ := by
      rw [hiL, hφL, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [← hAR, ← hAL]
    exact eq_neg_of_add_eq_zero_left hkcl
  · have hCinv : (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC = cir.ACᵀ *ᵥ ψ' := by
      rw [hqC, hvC, mulVec_mulVec, Units.inv_mul, one_mulVec]
    rw [hCinv, neg_add_cancel]
  · rw [← hvV, hsrcV]

/-- Differential compatibility of the linear capacitive and inductive MONA constitutive laws:
when $q_C(s) = C v_C(s)$ and $\phi_L(s) = A_L^\top \psi(s)$, $i_L(s) = L^{-1} \phi_L(s)$ along
differentiable curves at $t$, the capacitor current satisfies $i_C = \partial_t q_C = C v_C'$ and
the inductor current rate satisfies $\partial_t i_L = L^{-1} (A_L^\top \psi') = L^{-1} v_L$. -/
theorem mona_constitutive_hasDerivAt {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {vC : ℝ → nC → ℝ} {vC' : nC → ℝ} {t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hvC : HasDerivAt vC vC' t) :
    HasDerivAt (fun s ↦ (cir.C : Matrix nC nC ℝ) *ᵥ vC s)
        ((cir.C : Matrix nC nC ℝ) *ᵥ vC') t ∧
      HasDerivAt (fun s ↦ (↑cir.L⁻¹ : Matrix nL nL ℝ) *ᵥ (cir.ALᵀ *ᵥ ψ s))
        ((↑cir.L⁻¹ : Matrix nL nL ℝ) *ᵥ (cir.ALᵀ *ᵥ ψ')) t := by
  refine ⟨?_, ?_⟩
  · rw [hasDerivAt_pi] at hvC ⊢
    intro i
    simpa only [mulVec_apply_eq_sum] using
      HasDerivAt.fun_sum fun j _ ↦ (hvC j).const_mul ((cir.C : Matrix nC nC ℝ) i j)
  · have hφL : HasDerivAt (fun s ↦ cir.ALᵀ *ᵥ ψ s) (cir.ALᵀ *ᵥ ψ') t := by
      rw [hasDerivAt_pi] at hψ ⊢
      intro i
      simpa only [mulVec_apply_eq_sum] using
        HasDerivAt.fun_sum fun j _ ↦ (hψ j).const_mul (cir.ALᵀ i j)
    rw [hasDerivAt_pi] at hφL ⊢
    intro i
    simpa only [mulVec_apply_eq_sum] using
      HasDerivAt.fun_sum fun j _ ↦ (hφL j).const_mul ((↑cir.L⁻¹ : Matrix nL nL ℝ) i j)

/-- Stored energy in a linear MONA circuit is nonnegative whenever the inductance and capacitance
matrices are positive semidefinite. -/
theorem linearCircuit_energy_nonneg {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (hL : (cir.L : Matrix nL nL ℝ).PosSemidef) (hC : (cir.C : Matrix nC nC ℝ).PosSemidef)
    (ψ : nNode → ℝ) (qC : nC → ℝ) :
    0 ≤ cir.energy ψ qC := by
  rw [LinearCircuit.energy_def]
  have h1 := quadForm_nonneg_of_posSemidef (posSemidef_coe_inv hL) (cir.ALᵀ *ᵥ ψ)
  have h2 := quadForm_nonneg_of_posSemidef (posSemidef_coe_inv hC) qC
  linarith

/-- Instantaneous continuous-time power balance for a linear MONA electric circuit with symmetric
inductance and capacitance matrices: along any differentiable potential and capacitor-charge
trajectories satisfying the circuit DAE at $t$, the inductive-capacitive stored energy has time
derivative $-(A_R^\top \psi')^\top G (A_R^\top \psi') - i_{\mathrm{src}} \cdot v_I -
q_V' \cdot v_{\mathrm{src}}$. -/
theorem linearCircuit_hasDerivAt_energy {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (hL : (cir.L : Matrix nL nL ℝ).IsSymm) (hC : (cir.C : Matrix nC nC ℝ).IsSymm)
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {qC : ℝ → nC → ℝ} {qC' : nC → ℝ}
    {qV' : nV → ℝ} {t : ℝ} {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hqC : HasDerivAt qC qC' t)
    (hsol : cir.IsSolutionAt (ψ t) ψ' (qC t) qC' qV' iSrc vSrc) :
    HasDerivAt (fun s ↦ cir.energy (ψ s) (qC s))
      (-(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ' - qV' ⬝ᵥ vSrc) t := by
  have hderivL := hasDerivAt_half_quadForm_transpose_mulVec cir.AL (isSymm_coe_inv hL) hψ
  have hderivC := hasDerivAt_half_quadForm (isSymm_coe_inv hC) hqC
  have hderiv :
      HasDerivAt (fun s ↦ cir.energy (ψ s) (qC s))
        ((((cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ t) ⬝ᵥ ψ') +
          (((↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC t) ⬝ᵥ qC')) t := by
    simpa only [LinearCircuit.energy_def] using hderivL.fun_add hderivC
  rw [LinearCircuit.isSolutionAt_iff] at hsol
  rcases hsol with ⟨hkcl, hcap, hvolt⟩
  have hL_term :
      (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ t =
        -(cir.AI *ᵥ iSrc) -
          ((cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' + cir.AC *ᵥ qC' + cir.AV *ᵥ qV') :=
    eq_sub_of_add_eq' hkcl
  have hC_term : (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC t = cir.ACᵀ *ᵥ ψ' := by
    simpa only [neg_neg] using eq_neg_of_add_eq_zero_right hcap
  have hV_term : cir.AVᵀ *ᵥ ψ' = vSrc := neg_inj.mp hvolt
  have hsum :
      (((cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ t) ⬝ᵥ ψ') +
        (((↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC t) ⬝ᵥ qC') =
      -(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ' - qV' ⬝ᵥ vSrc := by
    rw [hL_term, hC_term, sub_dotProduct, neg_dotProduct, add_dotProduct, add_dotProduct,
      mulVec_transpose_dotProduct_eq_quadForm, mulVec_dotProduct_eq_transpose cir.AC,
      mulVec_dotProduct_eq_transpose cir.AV, mulVec_dotProduct_eq_transpose cir.AI,
      hV_term, ← LinearCircuit.terminalVoltageI_def,
      dotProduct_comm (cir.terminalVoltageI ψ') iSrc, dotProduct_comm vSrc qV']
    ring
  rwa [hsum] at hderiv

/-- Scalar `deriv` form of the linear MONA electric circuit power balance. -/
theorem linearCircuit_deriv_energy_eq {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (hL : (cir.L : Matrix nL nL ℝ).IsSymm) (hC : (cir.C : Matrix nC nC ℝ).IsSymm)
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {qC : ℝ → nC → ℝ} {qC' : nC → ℝ}
    {qV' : nV → ℝ} {t : ℝ} {iSrc : nI → ℝ} {vSrc : nV → ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hqC : HasDerivAt qC qC' t)
    (hsol : cir.IsSolutionAt (ψ t) ψ' (qC t) qC' qV' iSrc vSrc) :
    deriv (fun s ↦ cir.energy (ψ s) (qC s)) t =
      -(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ' - qV' ⬝ᵥ vSrc :=
  (linearCircuit_hasDerivAt_energy cir hL hC hψ hqC hsol).deriv

/-- In an unforced linear circuit ($i_{\mathrm{src}} = 0$, $v_{\mathrm{src}} = 0$) with positive
semidefinite conductance matrix $G$, the stored energy is nonincreasing at $t$. -/
theorem linearCircuit_deriv_energy_nonpos_of_zero_sources {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (hL : (cir.L : Matrix nL nL ℝ).IsSymm) (hC : (cir.C : Matrix nC nC ℝ).IsSymm)
    (hG : cir.G.PosSemidef)
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {qC : ℝ → nC → ℝ} {qC' : nC → ℝ}
    {qV' : nV → ℝ} {t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hqC : HasDerivAt qC qC' t)
    (hsol : cir.IsSolutionAt (ψ t) ψ' (qC t) qC' qV' 0 0) :
    deriv (fun s ↦ cir.energy (ψ s) (qC s)) t ≤ 0 := by
  rw [linearCircuit_deriv_energy_eq cir hL hC hψ hqC hsol, zero_dotProduct, dotProduct_zero,
    sub_zero, sub_zero]
  exact neg_nonpos.mpr (quadForm_nonneg_of_posSemidef hG (cir.ARᵀ *ᵥ ψ'))

end LinearCircuitPowerBalance

/-! ### Reduced R-L-I circuit model and structural identification with `MagneticDevice` -/

section ReducedRLI

/-- When capacitive and voltage-source branch index types are empty, the full MONA circuit DAE
reduces equivalently to `LinearCircuit.IsRLISolutionAt`. -/
theorem isSolutionAt_iff_isRLISolutionAt_of_isEmpty {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    [IsEmpty nC] [IsEmpty nV]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (qC qC' : nC → ℝ) (qV' : nV → ℝ)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    cir.IsSolutionAt ψ ψ' qC qC' qV' iSrc vSrc ↔ cir.IsRLISolutionAt ψ ψ' iSrc := by
  rw [LinearCircuit.isSolutionAt_iff, LinearCircuit.isRLISolutionAt_iff]
  have hqC' : cir.AC *ᵥ qC' = 0 := by simp [Subsingleton.elim qC' 0]
  have hqV' : cir.AV *ᵥ qV' = 0 := by simp [Subsingleton.elim qV' 0]
  have hcap : -(cir.ACᵀ *ᵥ ψ') + (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC = 0 :=
    Subsingleton.elim _ _
  have hvolt : -(cir.AVᵀ *ᵥ ψ') = -vSrc := Subsingleton.elim _ _
  rw [hqC', hqV', add_zero, add_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcap, hvolt⟩⟩

/-- Interprets the resistive-inductive-current-source sector of a `LinearCircuit` as a
`MagneticDevice` on `nNode` with terminals `nI`, setting $M_\sigma = A_R G A_R^\top$,
$K_\nu = A_L L^{-1} A_L^\top$, and $X = -A_I$. -/
noncomputable def magneticDeviceOfRLI {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    MagneticDevice nNode nI where
  Mσ := cir.AR * cir.G * cir.ARᵀ
  Kν := cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ
  X := -cir.AI

/-- Unfolding identity for `magneticDeviceOfRLI`. -/
theorem magneticDeviceOfRLI_def {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    magneticDeviceOfRLI cir =
      { Mσ := cir.AR * cir.G * cir.ARᵀ
        Kν := cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ
        X := -cir.AI } :=
  rfl

@[simp, grind =]
theorem magneticDeviceOfRLI_Mσ {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    (magneticDeviceOfRLI cir).Mσ = cir.AR * cir.G * cir.ARᵀ :=
  rfl

@[simp, grind =]
theorem magneticDeviceOfRLI_Kν {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    (magneticDeviceOfRLI cir).Kν = cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ :=
  rfl

@[simp, grind =]
theorem magneticDeviceOfRLI_X {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    (magneticDeviceOfRLI cir).X = -cir.AI :=
  rfl

/-- Symmetry of the effective mass matrix $A_R G A_R^\top$ of `magneticDeviceOfRLI` when $G$ is
symmetric. -/
theorem isSymm_magneticDeviceOfRLI_Mσ {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (hG : cir.G.IsSymm) :
    (magneticDeviceOfRLI cir).Mσ.IsSymm :=
  isSymm_mul_transpose_same cir.AR hG

/-- Symmetry of the effective stiffness matrix $A_L L^{-1} A_L^\top$ of `magneticDeviceOfRLI` when
$L$ is symmetric. -/
theorem isSymm_magneticDeviceOfRLI_Kν {nNode nR nC nL nV nI : Type*}
    [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (hL : (cir.L : Matrix nL nL ℝ).IsSymm) :
    (magneticDeviceOfRLI cir).Kν.IsSymm :=
  isSymm_mul_transpose_same cir.AL (isSymm_coe_inv hL)

/-- Positive semidefiniteness of $(magneticDeviceOfRLI cir).Mσ` when $G$ is positive
semidefinite. -/
theorem posSemidef_magneticDeviceOfRLI_Mσ {nNode nR nC nL nV nI : Type*}
    [Finite nNode] [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (hG : cir.G.PosSemidef) :
    (magneticDeviceOfRLI cir).Mσ.PosSemidef :=
  posSemidef_mul_transpose_same cir.AR hG

/-- Positive semidefiniteness of `(magneticDeviceOfRLI cir).Kν` when $L$ is positive
semidefinite. -/
theorem posSemidef_magneticDeviceOfRLI_Kν {nNode nR nC nL nV nI : Type*}
    [Finite nNode] [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (hL : (cir.L : Matrix nL nL ℝ).PosSemidef) :
    (magneticDeviceOfRLI cir).Kν.PosSemidef :=
  posSemidef_mul_transpose_same cir.AL (posSemidef_coe_inv hL)

@[simp, grind =]
theorem terminalVoltage_magneticDeviceOfRLI {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ' : nNode → ℝ) :
    (magneticDeviceOfRLI cir).terminalVoltage ψ' = -cir.terminalVoltageI ψ' := by
  rw [MagneticDevice.terminalVoltage_def, LinearCircuit.terminalVoltageI_def,
    magneticDeviceOfRLI_X, transpose_neg, neg_mulVec]

/-- Magnetic energy of `magneticDeviceOfRLI` equals the inductive stored energy
$\frac{1}{2} (A_L^\top \psi)^\top L^{-1} (A_L^\top \psi)$ of the circuit. -/
theorem energy_magneticDeviceOfRLI {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ : nNode → ℝ) :
    (magneticDeviceOfRLI cir).energy ψ =
      (1 / 2 : ℝ) * quadForm (↑cir.L⁻¹ : Matrix nL nL ℝ) (cir.ALᵀ *ᵥ ψ) := by
  rw [MagneticDevice.energy_def, magneticDeviceOfRLI_Kν, quadForm_def,
    dotProduct_mulVec_transpose_eq_quadForm]

/-- When `nC` is empty, the stored energy of `magneticDeviceOfRLI` coincides with the full circuit
energy `cir.energy ψ qC`. -/
theorem energy_magneticDeviceOfRLI_eq_of_isEmpty {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    [IsEmpty nC] (cir : LinearCircuit nNode nR nC nL nV nI) (ψ : nNode → ℝ) (qC : nC → ℝ) :
    (magneticDeviceOfRLI cir).energy ψ = cir.energy ψ qC := by
  rw [energy_magneticDeviceOfRLI, LinearCircuit.energy_def,
    quadForm_eq_zero_of_isEmpty _ qC, mul_zero, add_zero]

/-- Exact structural equivalence between `LinearCircuit.IsRLISolutionAt` and
`MagneticDevice.IsSolutionAt` on `magneticDeviceOfRLI`. -/
theorem isRLISolutionAt_iff_magneticDeviceOfRLI {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ ψ' : nNode → ℝ) (iSrc : nI → ℝ) :
    cir.IsRLISolutionAt ψ ψ' iSrc ↔ (magneticDeviceOfRLI cir).IsSolutionAt ψ ψ' iSrc := by
  rw [cir.isRLISolutionAt_iff, MagneticDevice.isSolutionAt_iff, magneticDeviceOfRLI_Mσ,
    magneticDeviceOfRLI_Kν, magneticDeviceOfRLI_X, neg_mulVec]

/-- Power balance for the reduced R-L-I circuit equation, derived directly from the magnetic-device
power balance via `magneticDeviceOfRLI`. -/
theorem rli_hasDerivAt_energy {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI) (hL : (cir.L : Matrix nL nL ℝ).IsSymm)
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {t : ℝ} {iSrc : nI → ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hsol : cir.IsRLISolutionAt (ψ t) ψ' iSrc) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * quadForm (↑cir.L⁻¹ : Matrix nL nL ℝ) (cir.ALᵀ *ᵥ ψ s))
      (-(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ') t := by
  have hdev := magneticDevice_hasDerivAt_energy (magneticDeviceOfRLI cir)
    (isSymm_magneticDeviceOfRLI_Kν cir hL) hψ
    ((isRLISolutionAt_iff_magneticDeviceOfRLI cir (ψ t) ψ' iSrc).mp hsol)
  have hfn :
      (fun s ↦ (magneticDeviceOfRLI cir).energy (ψ s)) =
        fun s ↦ (1 / 2 : ℝ) * quadForm (↑cir.L⁻¹ : Matrix nL nL ℝ) (cir.ALᵀ *ᵥ ψ s) :=
    funext fun s ↦ energy_magneticDeviceOfRLI cir (ψ s)
  have hrhs :
      -(quadForm (magneticDeviceOfRLI cir).Mσ ψ') +
          iSrc ⬝ᵥ (magneticDeviceOfRLI cir).terminalVoltage ψ' =
        -(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ' := by
    rw [magneticDeviceOfRLI_Mσ, quadForm_def, dotProduct_mulVec_transpose_eq_quadForm,
      terminalVoltage_magneticDeviceOfRLI, dotProduct_neg]
    ring
  rwa [hfn, hrhs] at hdev

/-- Equivalence between the two non-reference vertices of `Fin 3 \ {0}` and `Fin 2`. -/
def nonRefFin3EquivFin2 :
    {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))} ≃ Fin 2 where
  toFun v := if v.1 = 1 then 0 else 1
  invFun i := if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    fin_cases v
    · exact absurd (Finset.mem_singleton_self 0) hv
    · simp
    · simp
  right_inv i := by
    fin_cases i <;> simp

@[simp, grind =]
theorem nonRefFin3EquivFin2_symm_zero :
    nonRefFin3EquivFin2.symm 0 = ⟨1, by decide⟩ :=
  rfl

@[simp, grind =]
theorem nonRefFin3EquivFin2_symm_one :
    nonRefFin3EquivFin2.symm 1 = ⟨2, by decide⟩ :=
  rfl

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ ?_
  simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
    linarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0)]
  · linarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]

/-- Directed-graph counterexample demonstrating that in a three-node, two-resistor, two-inductor
circuit with $G = I_2$ and $L = I_2$ (transported along `Fin 3 \ {0} ≃ Fin 2`), the un-transposed
operator $A_L L^{-1} A_L$ is not symmetric and admits a smooth trajectory satisfying
$(A_R G A_R^\top) \psi'(s) + (A_L L^{-1} A_L) \psi(s) = 0$ for all $s \in \mathbb{R}$ whose stored
energy derivative at $s = 0$ disagrees with $-(A_R^\top \psi'(0))^\top G (A_R^\top \psi'(0))$. -/
theorem rli_untransposed_counterexample :
    ∃ (srcR dstR srcL dstL : Fin 2 → Fin 3)
      (cir : LinearCircuit (Fin 2) (Fin 2) Empty (Fin 2) Empty Empty)
      (ψ ψ' : ℝ → Fin 2 → ℝ),
      cir.AR = (reducedIncidenceMatrix ({0} : Finset (Fin 3)) srcR dstR).submatrix
          nonRefFin3EquivFin2.symm id ∧
        cir.AL = (reducedIncidenceMatrix ({0} : Finset (Fin 3)) srcL dstL).submatrix
          nonRefFin3EquivFin2.symm id ∧
        cir.G.PosDef ∧
        (cir.L : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        ¬ (cir.AL * (↑cir.L⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * cir.AL).IsSymm ∧
        (∀ s : ℝ, HasDerivAt ψ (ψ' s) s) ∧
        (∀ s : ℝ,
          (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' s +
            (cir.AL * (↑cir.L⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * cir.AL) *ᵥ ψ s = 0) ∧
        deriv (fun s ↦ cir.energy (ψ s) 0) 0 ≠ -(quadForm cir.G (cir.ARᵀ *ᵥ ψ' 0)) := by
  let srcR : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 1 else 2
  let dstR : Fin 2 → Fin 3 := fun _ ↦ 0
  let srcL : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 1 else 2
  let dstL : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  let AR : Matrix (Fin 2) (Fin 2) ℝ :=
    (reducedIncidenceMatrix ({0} : Finset (Fin 3)) srcR dstR).submatrix
      nonRefFin3EquivFin2.symm id
  let AL : Matrix (Fin 2) (Fin 2) ℝ :=
    (reducedIncidenceMatrix ({0} : Finset (Fin 3)) srcL dstL).submatrix
      nonRefFin3EquivFin2.symm id
  let cir : LinearCircuit (Fin 2) (Fin 2) Empty (Fin 2) Empty Empty :=
    { AR := AR
      AC := 0
      AL := AL
      AV := 0
      AI := 0
      G := 1
      C := 1
      L := 1 }
  let ψ : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then Real.exp (-s) else 0
  let ψ' : ℝ → Fin 2 → ℝ := fun s i ↦ if i = 0 then -Real.exp (-s) else 0
  have hL1 : cir.L = 1 := rfl
  have hinv : (↑cir.L⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [hL1, _root_.inv_one, Units.val_one]
  have hG : cir.G = 1 := rfl
  refine ⟨srcR, dstR, srcL, dstL, cir, ψ, ψ', rfl, rfl, posDef_one_fin2, posDef_one_fin2,
    ?_, ?_, ?_, ?_⟩
  · intro hsymm
    have hprod : cir.AL * (↑cir.L⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * cir.AL = AL * AL := by
      rw [hinv, Matrix.mul_one]
    rw [hprod] at hsymm
    have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    rw [transpose_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h01
    simp only [AL, submatrix_apply, id_eq, nonRefFin3EquivFin2_symm_zero,
      nonRefFin3EquivFin2_symm_one, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply,
      srcL, dstL] at h01
    norm_num at h01
  · intro s
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simp only [ψ, ψ']
      simpa using ((hasDerivAt_id s).neg).exp
    · simp only [ψ, ψ']
      exact hasDerivAt_const s 0
  · intro s
    rw [hG, hinv, Matrix.mul_one, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec]
    ext i
    fin_cases i <;>
    · simp only [cir, AR, AL, ψ, ψ', Pi.add_apply, Pi.zero_apply, mulVec, dotProduct,
        Fin.sum_univ_two, transpose_apply, submatrix_apply, id_eq,
        nonRefFin3EquivFin2_symm_zero, nonRefFin3EquivFin2_symm_one,
        reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, srcR, dstR, srcL, dstL]
      norm_num
  · have henergy :
        (fun s : ℝ ↦ cir.energy (ψ s) 0) = fun s ↦ Real.exp (-s) * Real.exp (-s) := by
      ext s
      rw [LinearCircuit.energy_def, quadForm_eq_zero_of_isEmpty _ 0, mul_zero, add_zero, hinv,
        quadForm_one]
      simp only [cir, AL, ψ, dotProduct, mulVec, Fin.sum_univ_two, transpose_apply,
        submatrix_apply, id_eq, nonRefFin3EquivFin2_symm_zero, nonRefFin3EquivFin2_symm_one,
        reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, srcL, dstL]
      norm_num
      ring
    have hderiv0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Real.exp (-s)) (-2) 0 := by
      have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
      have hmul := hexp0.fun_mul hexp0
      convert hmul using 1
      norm_num
    rw [henergy, hderiv0.deriv]
    have hrhs : -(quadForm cir.G (cir.ARᵀ *ᵥ ψ' 0)) = -1 := by
      rw [hG, quadForm_one]
      simp only [cir, AR, ψ', Real.exp_zero, neg_zero, dotProduct, mulVec, Fin.sum_univ_two,
        transpose_apply, submatrix_apply, id_eq, nonRefFin3EquivFin2_symm_zero,
        nonRefFin3EquivFin2_symm_one, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply,
        srcR, dstR]
      norm_num
    rw [hrhs]
    norm_num

end ReducedRLI

/-! ### Canonical subsystem embeddings into `FieldCircuitCoupling` -/

section SubsystemEmbeddings

/-- Embeds a standalone `MagneticDevice` into `FieldCircuitCoupling` by connecting each magnetic
terminal branch ($A_M = I$) across a dedicated current-source branch ($A_I = -I$) on an otherwise
branch-free circuit. -/
noncomputable def couplingOfMagneticDevice {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    FieldCircuitCoupling nM Empty Empty Empty Empty nM nM nA where
  cir :=
    { AR := 0
      AC := 0
      AL := 0
      AV := 0
      AI := -(1 : Matrix nM nM ℝ)
      G := 0
      C := 1
      L := 1 }
  dev := dev
  AM := 1

/-- Unfolding identity for `couplingOfMagneticDevice`. -/
theorem couplingOfMagneticDevice_def {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    couplingOfMagneticDevice dev =
      { cir :=
          { AR := 0
            AC := 0
            AL := 0
            AV := 0
            AI := -(1 : Matrix nM nM ℝ)
            G := 0
            C := 1
            L := 1 }
        dev := dev
        AM := 1 } :=
  rfl

@[simp, grind =]
theorem couplingOfMagneticDevice_dev {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    (couplingOfMagneticDevice dev).dev = dev :=
  rfl

@[simp, grind =]
theorem couplingOfMagneticDevice_AM {nA nM : Type*} [DecidableEq nM]
    (dev : MagneticDevice nA nM) :
    (couplingOfMagneticDevice dev).AM = 1 :=
  rfl

@[simp, grind =]
theorem couplingOfMagneticDevice_energy {nA nM : Type*} [Fintype nA] [Fintype nM]
    [DecidableEq nM] (dev : MagneticDevice nA nM)
    (y : CoupledState nM Empty Empty nM nA) :
    (couplingOfMagneticDevice dev).energy y = dev.energy y.a := by
  rw [FieldCircuitCoupling.energy_eq_add_subsystem_energy, couplingOfMagneticDevice_dev,
    LinearCircuit.energy_def, quadForm_eq_zero_of_isEmpty, quadForm_eq_zero_of_isEmpty]
  ring

@[simp, grind =]
theorem couplingOfMagneticDevice_terminalVoltageI {nA nM : Type*} [Fintype nM]
    [DecidableEq nM] (dev : MagneticDevice nA nM) (ψ' : nM → ℝ) :
    (couplingOfMagneticDevice dev).cir.terminalVoltageI ψ' = -ψ' := by
  rw [LinearCircuit.terminalVoltageI_def, couplingOfMagneticDevice_def, transpose_neg,
    transpose_one, neg_mulVec, one_mulVec]

/-- Characterization of `FieldCircuitCoupling.IsSolutionAt` on `couplingOfMagneticDevice`:
the coupled DAE holds if and only if $q_M' = i_M$, $\psi'$ equals the induced terminal voltage
$X^\top a'$, and $(a, a', i_M)$ satisfies `dev.IsSolutionAt`. -/
theorem isSolutionAt_couplingOfMagneticDevice_iff {nA nM : Type*} [Fintype nA] [Fintype nM]
    [DecidableEq nM] (dev : MagneticDevice nA nM)
    (y y' : CoupledState nM Empty Empty nM nA) (iM : nM → ℝ) (vSrc : Empty → ℝ) :
    (couplingOfMagneticDevice dev).IsSolutionAt y y' iM vSrc ↔
      y'.qM = iM ∧ y'.ψ = dev.terminalVoltage y'.a ∧ dev.IsSolutionAt y.a y'.a iM := by
  rw [FieldCircuitCoupling.isSolutionAt_iff, dev.isSolutionAt_iff,
    MagneticDevice.terminalVoltage_def]
  have hcap : -((couplingOfMagneticDevice dev).cir.ACᵀ *ᵥ y'.ψ) +
      (↑(couplingOfMagneticDevice dev).cir.C⁻¹ : Matrix Empty Empty ℝ) *ᵥ y.qC = 0 :=
    Subsingleton.elim _ _
  have hvolt : -((couplingOfMagneticDevice dev).cir.AVᵀ *ᵥ y'.ψ) = -vSrc :=
    Subsingleton.elim _ _
  have hkcl :
      ((couplingOfMagneticDevice dev).cir.AR * (couplingOfMagneticDevice dev).cir.G *
          (couplingOfMagneticDevice dev).cir.ARᵀ) *ᵥ y'.ψ +
        (couplingOfMagneticDevice dev).cir.AC *ᵥ y'.qC +
        (couplingOfMagneticDevice dev).cir.AV *ᵥ y'.qV +
        (couplingOfMagneticDevice dev).AM *ᵥ y'.qM +
        ((couplingOfMagneticDevice dev).cir.AL *
          (↑(couplingOfMagneticDevice dev).cir.L⁻¹ : Matrix Empty Empty ℝ) *
          (couplingOfMagneticDevice dev).cir.ALᵀ) *ᵥ y.ψ =
        -((couplingOfMagneticDevice dev).cir.AI *ᵥ iM) ↔ y'.qM = iM := by
    simp [couplingOfMagneticDevice_def, neg_mulVec]
  have hterm :
      -((couplingOfMagneticDevice dev).AMᵀ *ᵥ y'.ψ) +
          (couplingOfMagneticDevice dev).dev.Xᵀ *ᵥ y'.a = 0 ↔
        y'.ψ = dev.Xᵀ *ᵥ y'.a := by
    simp only [couplingOfMagneticDevice_AM, couplingOfMagneticDevice_dev, transpose_one,
      one_mulVec]
    exact ⟨fun h ↦ (neg_eq_iff_eq_neg.mp (eq_neg_of_add_eq_zero_left h)).trans (neg_neg _),
      fun h ↦ by rw [h, neg_add_cancel]⟩
  rw [hkcl, hterm]
  simp only [hcap, hvolt, couplingOfMagneticDevice_dev, true_and, sub_eq_zero]
  exact ⟨fun ⟨hq, hψ, ha⟩ ↦ ⟨hq, hψ, by rwa [hq] at ha⟩,
    fun ⟨hq, hψ, ha⟩ ↦ ⟨hq, hψ, by rwa [hq]⟩⟩

/-- Direct reduction of `MagneticDevice.IsSolutionAt` from `couplingOfMagneticDevice` at
$\psi' = v_M$ and $q_M' = i_M$. -/
theorem isSolutionAt_couplingOfMagneticDevice {nA nM : Type*} [Fintype nA] [Fintype nM]
    [DecidableEq nM] (dev : MagneticDevice nA nM)
    (ψ qM : nM → ℝ) (a a' : nA → ℝ) (iM : nM → ℝ) :
    (couplingOfMagneticDevice dev).IsSolutionAt
      ⟨ψ, 0, 0, qM, a⟩ ⟨dev.terminalVoltage a', 0, 0, iM, a'⟩ iM 0 ↔
      dev.IsSolutionAt a a' iM := by
  rw [isSolutionAt_couplingOfMagneticDevice_iff]
  simp

/-- Lifts a differentiable magnetic potential trajectory $a$ at $t$ to a composite trajectory for
`couplingOfMagneticDevice` with matching derivatives $\psi' = v_M$ and $q_M' = i_M$. -/
theorem hasCoupledDerivAt_couplingOfMagneticDevice {nA nM : Type*} [Fintype nA]
    (dev : MagneticDevice nA nM) {a : ℝ → nA → ℝ} {a' : nA → ℝ} {t : ℝ} (iM : nM → ℝ)
    (ha : HasDerivAt a a' t) :
    HasCoupledDerivAt
      (fun s ↦ (⟨(s - t) • dev.terminalVoltage a', 0, 0, (s - t) • iM, a s⟩ :
        CoupledState nM Empty Empty nM nA))
      ⟨dev.terminalVoltage a', 0, 0, iM, a'⟩ t := by
  rw [hasCoupledDerivAt_iff]
  exact ⟨hasDerivAt_sub_smul_self (dev.terminalVoltage a') t, hasDerivAt_const t 0,
    hasDerivAt_const t 0, hasDerivAt_sub_smul_self iM t, ha⟩

/-- For `fc = couplingOfMagneticDevice dev` evaluated at $\psi' = v_M$ and $i_{\mathrm{src}} = i_M$,
the coupled power-balance right-hand side reduces algebraically to the standalone magnetic-device
power-balance right-hand side $-a'^\top M_\sigma a' + i_M \cdot v_M$. -/
theorem couplingOfMagneticDevice_powerBalance_rhs {nA nM : Type*} [Fintype nA] [Fintype nM]
    [DecidableEq nM] (dev : MagneticDevice nA nM)
    (a' : nA → ℝ) (iM : nM → ℝ) (qV' vSrc : Empty → ℝ) :
    -(quadForm (couplingOfMagneticDevice dev).cir.G
        ((couplingOfMagneticDevice dev).cir.ARᵀ *ᵥ dev.terminalVoltage a')) -
      quadForm (couplingOfMagneticDevice dev).dev.Mσ a' -
      iM ⬝ᵥ (couplingOfMagneticDevice dev).cir.terminalVoltageI (dev.terminalVoltage a') -
      qV' ⬝ᵥ vSrc =
      -(quadForm dev.Mσ a') + iM ⬝ᵥ dev.terminalVoltage a' := by
  rw [quadForm_eq_zero_of_isEmpty, couplingOfMagneticDevice_dev,
    couplingOfMagneticDevice_terminalVoltageI, Subsingleton.elim qV' 0, zero_dotProduct,
    dotProduct_neg]
  ring

/-- Embeds a standalone `LinearCircuit` into `FieldCircuitCoupling` with empty magnetic terminal
and field index sets. -/
noncomputable def couplingOfLinearCircuit {nNode nR nC nL nV nI : Type*}
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    FieldCircuitCoupling nNode nR nC nL nV nI Empty Empty where
  cir := cir
  dev := { Mσ := 0, Kν := 0, X := 0 }
  AM := 0

/-- Unfolding identity for `couplingOfLinearCircuit`. -/
theorem couplingOfLinearCircuit_def {nNode nR nC nL nV nI : Type*}
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    couplingOfLinearCircuit cir =
      { cir := cir
        dev := { Mσ := 0, Kν := 0, X := 0 }
        AM := 0 } :=
  rfl

@[simp, grind =]
theorem couplingOfLinearCircuit_cir {nNode nR nC nL nV nI : Type*}
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    (couplingOfLinearCircuit cir).cir = cir :=
  rfl

@[simp, grind =]
theorem couplingOfLinearCircuit_AM {nNode nR nC nL nV nI : Type*}
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    (couplingOfLinearCircuit cir).AM = 0 :=
  rfl

@[simp, grind =]
theorem couplingOfLinearCircuit_energy {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (y : CoupledState nNode nC nV Empty Empty) :
    (couplingOfLinearCircuit cir).energy y = cir.energy y.ψ y.qC := by
  rw [FieldCircuitCoupling.energy_eq_add_subsystem_energy, couplingOfLinearCircuit_cir,
    MagneticDevice.energy_def, quadForm_eq_zero_of_isEmpty, mul_zero, add_zero]

/-- Exact equivalence between `FieldCircuitCoupling.IsSolutionAt` on `couplingOfLinearCircuit` and
`LinearCircuit.IsSolutionAt`. -/
theorem isSolutionAt_couplingOfLinearCircuit_iff {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (y y' : CoupledState nNode nC nV Empty Empty) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    (couplingOfLinearCircuit cir).IsSolutionAt y y' iSrc vSrc ↔
      cir.IsSolutionAt y.ψ y'.ψ y.qC y'.qC y'.qV iSrc vSrc := by
  rw [FieldCircuitCoupling.isSolutionAt_iff, LinearCircuit.isSolutionAt_iff,
    couplingOfLinearCircuit_cir]
  have hAM : (couplingOfLinearCircuit cir).AM *ᵥ y'.qM = 0 := by
    simp [couplingOfLinearCircuit_AM]
  have hterm :
      -((couplingOfLinearCircuit cir).AMᵀ *ᵥ y'.ψ) +
        (couplingOfLinearCircuit cir).dev.Xᵀ *ᵥ y'.a = 0 :=
    Subsingleton.elim _ _
  have hdev :
      (couplingOfLinearCircuit cir).dev.Mσ *ᵥ y'.a +
        (couplingOfLinearCircuit cir).dev.Kν *ᵥ y.a -
        (couplingOfLinearCircuit cir).dev.X *ᵥ y'.qM = 0 :=
    Subsingleton.elim _ _
  rw [hAM, add_zero]
  exact ⟨fun ⟨h1, h2, h3, _, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, hterm, hdev⟩⟩

/-- Lifts differentiable circuit trajectories $\psi$ and $q_C$ at $t$ (with instantaneous
voltage-source current $q_V'$) to a composite trajectory for `couplingOfLinearCircuit`. -/
theorem hasCoupledDerivAt_couplingOfLinearCircuit {nNode nC nV : Type*}
    {ψ : ℝ → nNode → ℝ} {ψ' : nNode → ℝ} {qC : ℝ → nC → ℝ} {qC' : nC → ℝ}
    (qV' : nV → ℝ) {t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hqC : HasDerivAt qC qC' t) :
    HasCoupledDerivAt
      (fun s ↦ (⟨ψ s, qC s, (s - t) • qV', 0, 0⟩ : CoupledState nNode nC nV Empty Empty))
      ⟨ψ', qC', qV', 0, 0⟩ t := by
  rw [hasCoupledDerivAt_iff]
  exact ⟨hψ, hqC, hasDerivAt_sub_smul_self qV' t, hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-- For `fc = couplingOfLinearCircuit cir`, the coupled power-balance right-hand side reduces
algebraically to the standalone circuit power-balance right-hand side. -/
theorem couplingOfLinearCircuit_powerBalance_rhs {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ' : nNode → ℝ) (qV' : nV → ℝ) (a' : Empty → ℝ) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    -(quadForm (couplingOfLinearCircuit cir).cir.G
        ((couplingOfLinearCircuit cir).cir.ARᵀ *ᵥ ψ')) -
      quadForm (couplingOfLinearCircuit cir).dev.Mσ a' -
      iSrc ⬝ᵥ (couplingOfLinearCircuit cir).cir.terminalVoltageI ψ' -
      qV' ⬝ᵥ vSrc =
      -(quadForm cir.G (cir.ARᵀ *ᵥ ψ')) - iSrc ⬝ᵥ cir.terminalVoltageI ψ' - qV' ⬝ᵥ vSrc := by
  rw [couplingOfLinearCircuit_cir,
    quadForm_eq_zero_of_isEmpty (couplingOfLinearCircuit cir).dev.Mσ a', sub_zero]

end SubsystemEmbeddings

/-! ### Concrete non-degenerate coupled circuit-field witness -/

section ConcreteBenchmark

/-- Builds an invertible $1 \times 1$ real matrix unit from a nonzero scalar $c \neq 0$. -/
noncomputable def scalarMatrixUnit {c : ℝ} (hc : c ≠ 0) :
    (Matrix (Fin 1) (Fin 1) ℝ)ˣ where
  val := Matrix.of fun _ _ ↦ c
  inv := Matrix.of fun _ _ ↦ c⁻¹
  val_inv := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [mul_inv_cancel₀ hc]
  inv_val := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [inv_mul_cancel₀ hc]

@[simp, grind =]
theorem scalarMatrixUnit_val_apply {c : ℝ} (hc : c ≠ 0) (i j : Fin 1) :
    (scalarMatrixUnit hc : Matrix (Fin 1) (Fin 1) ℝ) i j = c :=
  rfl

@[simp, grind =]
theorem scalarMatrixUnit_inv_apply {c : ℝ} (hc : c ≠ 0) (i j : Fin 1) :
    (↑(scalarMatrixUnit hc)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) i j = c⁻¹ :=
  rfl

/-- Concrete three-node (`Fin 3`, ground `{0}`) linear MONA circuit built via
`LinearCircuit.ofGraph` with active resistor ($G = 2$), capacitor ($C = 3$), inductor ($L = 4$),
voltage source, and current source branches. -/
noncomputable def benchmarkCircuit :
    LinearCircuit {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
      (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  LinearCircuit.ofGraph ({0} : Finset (Fin 3))
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ 2) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 2) (fun _ ↦ 0)
    (Matrix.of fun _ _ ↦ (2 : ℝ))
    (scalarMatrixUnit (by norm_num : (3 : ℝ) ≠ 0))
    (scalarMatrixUnit (by norm_num : (4 : ℝ) ≠ 0))

/-- Concrete two-degree-of-freedom magneto-quasistatic device with non-diagonal positive definite
mass matrix $M_\sigma = \begin{pmatrix} 1 & 1 \\ 1 & 3 \end{pmatrix}$, stiffness matrix
$K_\nu = \begin{pmatrix} 3 & -1 \\ -1 & 3 \end{pmatrix}$, and winding matrix
$X = \begin{pmatrix} 1 \\ 5 \end{pmatrix}$. -/
noncomputable def benchmarkDevice : MagneticDevice (Fin 2) (Fin 1) where
  Mσ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 3 else 1
  Kν := Matrix.of fun i j ↦ if i = j then 3 else -1
  X := Matrix.of fun i _ ↦ if i = 0 then 1 else 5

/-- Concrete coupled field-circuit benchmark interconnecting `benchmarkCircuit` and
`benchmarkDevice` across node `2` and reference node `0` via `reducedIncidenceMatrix`. -/
noncomputable def benchmarkCoupling :
    FieldCircuitCoupling {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
      (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 2) where
  cir := benchmarkCircuit
  dev := benchmarkDevice
  AM := reducedIncidenceMatrix ({0} : Finset (Fin 3)) (fun _ ↦ 2) (fun _ ↦ 0)

/-- Smooth time-dependent composite state trajectory for `benchmarkCoupling`. -/
noncomputable def benchmarkTrajectory (s : ℝ) :
    CoupledState {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
      (Fin 1) (Fin 1) (Fin 1) (Fin 2) where
  ψ v := if v.1 = 1 then 3 * s ^ 2 else 11 * s
  qC _ := 18 * s - 33
  qV _ := -18 * s - 6 * s ^ 2
  qM _ := 2 * s + (1 / 2 : ℝ) * s ^ 2
  a i := if i = 0 then s else 1 + 2 * s

/-- Analytical time derivative of `benchmarkTrajectory` at time $s$. -/
noncomputable def benchmarkTrajectoryDeriv (s : ℝ) :
    CoupledState {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
      (Fin 1) (Fin 1) (Fin 1) (Fin 2) where
  ψ v := if v.1 = 1 then 6 * s else 11
  qC _ := 18
  qV _ := -18 - 12 * s
  qM _ := 2 + s
  a i := if i = 0 then 1 else 2

/-- `benchmarkTrajectory` has componentwise derivative `benchmarkTrajectoryDeriv t` at every
$t \in \mathbb{R}$. -/
theorem benchmarkCoupling_hasCoupledDerivAt (t : ℝ) :
    HasCoupledDerivAt benchmarkTrajectory (benchmarkTrajectoryDeriv t) t := by
  rw [hasCoupledDerivAt_iff]
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have hmul := hid.fun_mul hid
    convert hmul using 1
    · ext s; ring
    · ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro v
    by_cases hv : v.1 = 1
    · simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv, hv, ↓reduceIte]
      have h3 := hsq.const_mul 3
      convert h3 using 1
      ring
    · simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv, hv, ↓reduceIte]
      simpa using hid.const_mul 11
  · rw [hasDerivAt_pi]
    intro _
    simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv]
    have h18 := (hid.const_mul 18).sub_const 33
    simpa using h18
  · rw [hasDerivAt_pi]
    intro _
    simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv]
    have hqV := (hid.const_mul (-18)).fun_sub (hsq.const_mul 6)
    convert hqV using 1
    ring
  · rw [hasDerivAt_pi]
    intro _
    simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv]
    have hqM := (hid.const_mul 2).fun_add (hsq.const_mul (1 / 2 : ℝ))
    convert hqM using 1
    ring
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv]
      exact hid
    · simp only [benchmarkTrajectory, benchmarkTrajectoryDeriv]
      have ha1 := (hasDerivAt_const t (1 : ℝ)).fun_add (hid.const_mul 2)
      simpa using ha1

private lemma sum_nonRef_fin3 (f : {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))} → ℝ) :
    (∑ v : {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}, f v) =
      f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [← nonRefFin3EquivFin2.symm.sum_comp, Fin.sum_univ_two]
  rfl

/-- `benchmarkTrajectory` satisfies the full coupled circuit-field DAE `IsSolutionAt` at every time
$t \in \mathbb{R}$ with driving current $i_{\mathrm{src}}(t) = 16 - \frac{15}{4} t$ and driving
voltage $v_{\mathrm{src}}(t) = 6 t$. -/
theorem benchmarkCoupling_isSolutionAt (t : ℝ) :
    benchmarkCoupling.IsSolutionAt
      (benchmarkTrajectory t) (benchmarkTrajectoryDeriv t)
      (fun _ ↦ 16 - (15 / 4 : ℝ) * t) (fun _ ↦ 6 * t) := by
  rw [FieldCircuitCoupling.isSolutionAt_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    ext v
    rcases v with ⟨v, hv⟩
    fin_cases v
    · exact absurd (Finset.mem_singleton_self 0) hv
    · simp only [benchmarkCoupling, benchmarkCircuit, benchmarkTrajectory,
        benchmarkTrajectoryDeriv, LinearCircuit.ofGraph_AR, LinearCircuit.ofGraph_AC,
        LinearCircuit.ofGraph_AL, LinearCircuit.ofGraph_AV, LinearCircuit.ofGraph_AI,
        LinearCircuit.ofGraph_G, LinearCircuit.ofGraph_L, scalarMatrixUnit_inv_apply,
        Pi.add_apply, Pi.neg_apply, mulVec, dotProduct, transpose_apply,
        sum_nonRef_fin3, Fin.sum_univ_one, reducedIncidenceMatrix_apply,
        branchIncidenceMatrix_apply, of_apply]
      norm_num
      ring
    · simp only [benchmarkCoupling, benchmarkCircuit, benchmarkTrajectory,
        benchmarkTrajectoryDeriv, LinearCircuit.ofGraph_AR, LinearCircuit.ofGraph_AC,
        LinearCircuit.ofGraph_AL, LinearCircuit.ofGraph_AV, LinearCircuit.ofGraph_AI,
        LinearCircuit.ofGraph_G, LinearCircuit.ofGraph_L, scalarMatrixUnit_inv_apply,
        Pi.add_apply, Pi.neg_apply, mulVec, dotProduct, transpose_apply,
        sum_nonRef_fin3, Fin.sum_univ_one, reducedIncidenceMatrix_apply,
        branchIncidenceMatrix_apply, of_apply]
      norm_num
      ring
  · ext i
    fin_cases i
    simp only [benchmarkCoupling, benchmarkCircuit, benchmarkTrajectory, benchmarkTrajectoryDeriv,
      LinearCircuit.ofGraph_AC, LinearCircuit.ofGraph_C, scalarMatrixUnit_inv_apply,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply,
      sum_nonRef_fin3, Fin.sum_univ_one, reducedIncidenceMatrix_apply,
      branchIncidenceMatrix_apply]
    norm_num
    ring
  · ext i
    fin_cases i
    simp only [benchmarkCoupling, benchmarkCircuit, benchmarkTrajectoryDeriv,
      LinearCircuit.ofGraph_AV, Pi.neg_apply, mulVec, dotProduct, transpose_apply,
      sum_nonRef_fin3, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply]
    norm_num
  · ext i
    fin_cases i
    simp only [benchmarkCoupling, benchmarkDevice, benchmarkTrajectoryDeriv, Pi.add_apply,
      Pi.neg_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply, sum_nonRef_fin3,
      Fin.sum_univ_two, reducedIncidenceMatrix_apply, branchIncidenceMatrix_apply, of_apply]
    norm_num
  · ext i
    fin_cases i <;>
    · simp only [benchmarkCoupling, benchmarkDevice, benchmarkTrajectory,
        benchmarkTrajectoryDeriv, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, of_apply]
      norm_num
      ring

/-- Joint intended-domain non-vacuity witness: `benchmarkCoupling` and `benchmarkTrajectory`
simultaneously satisfy all symmetry, positive-definiteness, differentiability, and coupled DAE
hypotheses on a three-node directed circuit graph coupled to a two-degree-of-freedom magnetic
device, with strictly positive stored energy, resistive losses, and eddy-current losses at
$t = 1$. -/
theorem exists_nontrivial_coupled_solution :
    ∃ (fc : FieldCircuitCoupling {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
        (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 2))
      (y y' : ℝ → CoupledState {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}
        (Fin 1) (Fin 1) (Fin 1) (Fin 2))
      (iSrc : ℝ → Fin 1 → ℝ) (vSrc : ℝ → Fin 1 → ℝ),
      (fc.cir.L : Matrix (Fin 1) (Fin 1) ℝ).IsSymm ∧
        (fc.cir.C : Matrix (Fin 1) (Fin 1) ℝ).IsSymm ∧
        fc.dev.Kν.IsSymm ∧
        fc.cir.G.PosSemidef ∧
        (fc.cir.L : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        (fc.cir.C : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        fc.dev.Mσ.PosSemidef ∧
        fc.dev.Kν.PosSemidef ∧
        (∀ t : ℝ, HasCoupledDerivAt y (y' t) t) ∧
        (∀ t : ℝ, fc.IsSolutionAt (y t) (y' t) (iSrc t) (vSrc t)) ∧
        0 < fc.energy (y 1) ∧
        0 < quadForm fc.cir.G (fc.cir.ARᵀ *ᵥ (y' 1).ψ) ∧
        0 < quadForm fc.dev.Mσ (y' 1).a := by
  refine ⟨benchmarkCoupling, benchmarkTrajectory, benchmarkTrajectoryDeriv,
    fun t _ ↦ 16 - (15 / 4 : ℝ) * t, fun t _ ↦ 6 * t,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    benchmarkCoupling_hasCoupledDerivAt, benchmarkCoupling_isSolutionAt, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · ext i j; fin_cases i; fin_cases j; rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkCoupling, benchmarkDevice]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · simp only [benchmarkCoupling, benchmarkCircuit, LinearCircuit.ofGraph_G, star_trivial,
        dotProduct, mulVec, Fin.sum_univ_one, of_apply]
      nlinarith [sq_nonneg (x 0)]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · simp only [benchmarkCoupling, benchmarkCircuit, LinearCircuit.ofGraph_L,
        scalarMatrixUnit_val_apply, star_trivial, dotProduct, mulVec, Fin.sum_univ_one]
      nlinarith [sq_nonneg (x 0)]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · simp only [benchmarkCoupling, benchmarkCircuit, LinearCircuit.ofGraph_C,
        scalarMatrixUnit_val_apply, star_trivial, dotProduct, mulVec, Fin.sum_univ_one]
      nlinarith [sq_nonneg (x 0)]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkCoupling, benchmarkDevice]
    · simp only [benchmarkCoupling, benchmarkDevice, star_trivial, dotProduct, mulVec,
        Fin.sum_univ_two, of_apply]
      norm_num
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkCoupling, benchmarkDevice]
    · simp only [benchmarkCoupling, benchmarkDevice, star_trivial, dotProduct, mulVec,
        Fin.sum_univ_two, of_apply]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [FieldCircuitCoupling.energy_def, quadForm_def, quadForm_def, quadForm_def]
    simp only [benchmarkCoupling, benchmarkCircuit, benchmarkDevice, benchmarkTrajectory,
      LinearCircuit.ofGraph_AL, LinearCircuit.ofGraph_L, LinearCircuit.ofGraph_C,
      scalarMatrixUnit_inv_apply, dotProduct, mulVec, transpose_apply, sum_nonRef_fin3,
      Fin.sum_univ_one, Fin.sum_univ_two, reducedIncidenceMatrix_apply,
      branchIncidenceMatrix_apply, of_apply]
    norm_num
  · rw [quadForm_def]
    simp only [benchmarkCoupling, benchmarkCircuit, benchmarkTrajectoryDeriv,
      LinearCircuit.ofGraph_G, LinearCircuit.ofGraph_AR, dotProduct, mulVec, transpose_apply,
      sum_nonRef_fin3, Fin.sum_univ_one, reducedIncidenceMatrix_apply,
      branchIncidenceMatrix_apply, of_apply]
    norm_num
  · rw [quadForm_def]
    simp only [benchmarkCoupling, benchmarkDevice, benchmarkTrajectoryDeriv, dotProduct, mulVec,
      Fin.sum_univ_two, of_apply]
    norm_num

end ConcreteBenchmark

end Papers.arxiv_2404_15438
