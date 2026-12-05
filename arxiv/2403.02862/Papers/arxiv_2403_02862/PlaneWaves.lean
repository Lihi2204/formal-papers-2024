module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v1),
   https://arxiv.org/abs/2403.02862v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.GodunovStabilization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilization Families, Analytical Plane Waves, and Directional Impedance Matching

Sections 1, 4.3, and 6 of Ha Pham, Florian Faucher, and Hélène Barucq (`arXiv:2403.02862v1`),
formalized under standard Lean axioms and connected directly to `godunovMatIso`,
`godunovMatAniso`, `tauUGodunovScaled`, and `tauUGodunovUnit` from `GodunovStabilization`.

## Main declarations

- Identity and Kelvin–Christoffel stabilization families:
  `tauIdConst`, `tauIdOrder`, `tauIdMesh`, `tauIdOrderMesh`, `tauUIdRealPos`, `tauUIdRealNeg`,
  `tauUIdImagPos`, `tauUIdImagNeg`, `tauUIdImpedance`, `tauUIdUnit`, `tauUKCScaled`,
  `tauUKCSlowness`, `tauUKCUnit`.
- Boundary dissipation and unified acoustic-impedance comparison (`06-numerics_merged.tex:333-350,
  1235-1244`): `im_quad_tauUIdReal_eq_zero`, `neg_im_quad_tauUIdImagNeg_pos`,
  `stabilization_impedance_on_eigenvector`, `tauUKCSlowness_iso_mulVec_parallel`,
  `no_tauUIdReal_matches_planeWave_traction`.
- General anisotropic and 3D isotropic plane waves and superposition traction matching:
  `spatialPhase`, `planeWave`, `contDiff_planeWave`, `symGrad_planeWave`, `pwStress`, `pwResidual`,
  `pwStress_add`, `stressField_and_matDiv_planeWave`, `planeWave_eigenpair_identities`,
  `elastodynamicResidual_planeWave_of_eigenpair`, `isoPlaneWaveP`, `isoPlaneWaveS`,
  `elastodynamicResidual_isoPlaneWaveP`, `elastodynamicResidual_isoPlaneWaveS`,
  `tauUGodunovUnit_matches_combined_isoPlaneWaves`, `no_scalar_stabilization_matches_isoPlaneWaves`,
  `tauUGodunovUnit_matches_anisoPlaneWaves`.

## Source correspondence

- `sections/01-introduction_18jan.tex` (lines 71–85): `tauIdConst`, `tauIdOrder`, `tauIdMesh`,
  `tauIdOrderMesh`.
- `sections/06-numerics_merged.tex`: `\label{eq:numerics:stabilization-u:3Dpw}`, and Subsections
  6.1 and 6.3
  (`06-numerics_merged.tex:333-350, 543-555, 1235-1244`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity
open scoped InnerProductSpace

/-! ### 1. Stabilization Families, Boundary Dissipation, and Impedance Comparison -/

/-- Constant scalar identity stabilization $\tau \mathbb{Id}$. -/
def tauIdConst (τ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := τ • 1
theorem tauIdConst_def (τ : ℂ) : tauIdConst τ = τ • 1 := by rfl

/-- Polynomial-order scaled identity stabilization $p \tau \mathbb{Id}$. -/
def tauIdOrder (p : ℕ) (τ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := tauIdConst ((p : ℂ) * τ)
theorem tauIdOrder_def (p : ℕ) (τ : ℂ) :
    tauIdOrder p τ = tauIdConst ((p : ℂ) * τ) := by rfl

/-- Inverse mesh-size scaled identity stabilization $h^{-1} \tau \mathbb{Id}$. -/
noncomputable def tauIdMesh (h : ℝ) (τ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := tauIdConst (τ / h)
theorem tauIdMesh_def (h : ℝ) (τ : ℂ) : tauIdMesh h τ = tauIdConst (τ / h) := by rfl

/-- Combined polynomial-order / mesh-size identity stabilization $(p / h)\tau \mathbb{Id}$. -/
noncomputable def tauIdOrderMesh (p : ℕ) (h : ℝ) (τ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tauIdConst (((p : ℂ) / h) * τ)
theorem tauIdOrderMesh_def (p : ℕ) (h : ℝ) (τ : ℂ) :
    tauIdOrderMesh p h τ = tauIdConst (((p : ℂ) / h) * τ) := by rfl

/-- Positive real frequency-scaled identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathbb{R}+}(\tau) = +\omega\tau \mathbb{Id}$. -/
def tauUIdRealPos (ω τ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((ω : ℂ) * (τ : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
theorem tauUIdRealPos_def (ω τ : ℝ) :
    tauUIdRealPos ω τ = ((ω : ℂ) * (τ : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Negative real frequency-scaled identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathbb{R}-}(\tau) = -\omega\tau \mathbb{Id}$. -/
def tauUIdRealNeg (ω τ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-((ω : ℂ) * (τ : ℂ))) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
theorem tauUIdRealNeg_def (ω τ : ℝ) :
    tauUIdRealNeg ω τ = (-((ω : ℂ) * (τ : ℂ))) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Positive imaginary frequency-scaled identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathbb{I}+}(\tau) = +\mathrm{i}\omega\tau \mathbb{Id}$. -/
noncomputable def tauUIdImagPos (ω τ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * (ω : ℂ) * (τ : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
theorem tauUIdImagPos_def (ω τ : ℝ) :
    tauUIdImagPos ω τ = (Complex.I * (ω : ℂ) * (τ : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Negative imaginary frequency-scaled identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathbb{I}-}(\tau) = -\mathrm{i}\omega\tau \mathbb{Id}$. -/
noncomputable def tauUIdImagNeg (ω τ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-(Complex.I * (ω : ℂ) * (τ : ℂ))) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
theorem tauUIdImagNeg_def (ω τ : ℝ) :
    tauUIdImagNeg ω τ =
      (-(Complex.I * (ω : ℂ) * (τ : ℂ))) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Acoustic-impedance scaled identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathrm{I}_s} = -\mathrm{i}\omega\rho c \, \mathbb{Id}$. -/
noncomputable def tauUIdImpedance (ω ρ c : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tauUIdImagNeg ω (ρ * c)
theorem tauUIdImpedance_def (ω ρ c : ℝ) :
    tauUIdImpedance ω ρ c = tauUIdImagNeg ω (ρ * c) := by rfl

/-- Unscaled ($\tau = 1$) imaginary identity stabilization
$\boldsymbol{\tau}_{\mathbf{u}\mathrm{I}} = -\mathrm{i}\omega \mathbb{Id}$. -/
noncomputable def tauUIdUnit (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  tauUIdImagNeg ω 1
theorem tauUIdUnit_def (ω : ℝ) : tauUIdUnit ω = tauUIdImagNeg ω 1 := by rfl

/-- Scaled Kelvin–Christoffel stabilization
$\boldsymbol{\tau}_{\mathbf{u}\boldsymbol{\Gamma}}(\tau) = -\mathrm{i}\omega\tau
\boldsymbol{\Gamma}$. -/
noncomputable def tauUKCScaled (ω τ : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (-(Complex.I * (ω : ℂ) * (τ : ℂ))) • Γ.map Complex.ofReal
theorem tauUKCScaled_def (ω τ : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    tauUKCScaled ω τ Γ = (-(Complex.I * (ω : ℂ) * (τ : ℂ))) • Γ.map Complex.ofReal := by rfl

/-- Slowness-scaled Kelvin–Christoffel stabilization
$\boldsymbol{\tau}_{\mathbf{u}\boldsymbol{\Gamma}_p} = -(\mathrm{i}\omega / c)
\boldsymbol{\Gamma}$. -/
noncomputable def tauUKCSlowness (ω c : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  tauUKCScaled ω (1 / c) Γ
theorem tauUKCSlowness_def (ω c : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    tauUKCSlowness ω c Γ = tauUKCScaled ω (1 / c) Γ := by rfl

/-- Unscaled ($\tau = 1$) Kelvin–Christoffel stabilization
$\boldsymbol{\tau}_{\mathbf{u}\boldsymbol{\Gamma}_1} = -\mathrm{i}\omega \boldsymbol{\Gamma}$. -/
noncomputable def tauUKCUnit (ω : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  tauUKCScaled ω 1 Γ
theorem tauUKCUnit_def (ω : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    tauUKCUnit ω Γ = tauUKCScaled ω 1 Γ := by rfl

private theorem map_ofReal_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) {v : Fin 3 → ℝ} {μ : ℝ}
    (h : M *ᵥ v = μ • v) :
    M.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = (μ : ℂ) • (fun i ↦ (v i : ℂ)) := by
  ext i; have hi := congr_fun h i
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact_mod_cast hi

/-- Purely real scalar identity stabilizations $\pm \omega\tau \mathbb{Id}$ contribute zero
boundary energy dissipation $\mathrm{Im}(\bar{\mathbf{z}} \cdot \boldsymbol{\tau}\mathbf{z}) = 0$
for all $\mathbf{z} \in \mathbb{C}^3$. -/
theorem im_quad_tauUIdReal_eq_zero (ω τ : ℝ) (z : Fin 3 → ℂ) :
    (star z ⬝ᵥ (tauUIdRealPos ω τ *ᵥ z)).im = 0 ∧
      (star z ⬝ᵥ (tauUIdRealNeg ω τ *ᵥ z)).im = 0 := by
  refine ⟨?_, ?_⟩
  · rw [tauUIdRealPos_def, smul_mulVec, one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]; ring
  · rw [tauUIdRealNeg_def, smul_mulVec, one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]; ring

/-- Negative imaginary scalar identity stabilization $-\mathrm{i}\omega\tau \mathbb{Id}$ has
strictly positive boundary dissipation $-\mathrm{Im}(\bar{\mathbf{z}} \cdot
\boldsymbol{\tau}_{\mathbf{u}\mathbb{I}-}(\tau)\mathbf{z}) > 0$ for $\omega, \tau > 0$ and
$\mathbf{z} \neq 0$. -/
theorem neg_im_quad_tauUIdImagNeg_pos {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ)
    {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    0 < -(star z ⬝ᵥ (tauUIdImagNeg ω τ *ᵥ z)).im := by
  have him : -(star z ⬝ᵥ (tauUIdImagNeg ω τ *ᵥ z)).im =
      ω * τ * ∑ i : Fin 3, ((z i).re ^ 2 + (z i).im ^ 2) := by
    rw [tauUIdImagNeg_def, smul_mulVec, one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [him]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hpos_i₀ : 0 < (z i₀).re ^ 2 + (z i₀).im ^ 2 := by
    by_cases hre : (z i₀).re = 0
    · have him_ne : (z i₀).im ≠ 0 := fun him0 ↦ hi₀ (Complex.ext hre him0)
      positivity
    · positivity
  have hsum : 0 < ∑ i : Fin 3, ((z i).re ^ 2 + (z i).im ^ 2) :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  exact mul_pos (mul_pos hω hτ) hsum

/-- Unified acoustic-impedance principle (`06-numerics_merged.tex:1235-1244`): on any
Kelvin–Christoffel eigenvector $\boldsymbol{\Gamma}(\boldsymbol{\nu})\mathbf{w} =
\rho c_k^2 \mathbf{w}$ ($c_k \neq 0$), slowness-scaled Kelvin–Christoffel stabilization
$\boldsymbol{\tau}_{\mathbf{u}\boldsymbol{\Gamma}}(1/c_k)$, impedance-scaled identity
stabilization $\boldsymbol{\tau}_{\mathbf{u}\mathbb{I}-}(\rho c_k)$, and unscaled anisotropic
Godunov stabilization $\boldsymbol{\tau}_{\mathbf{u}\mathrm{G}_1}$ all act identically with
complex impedance $-\mathrm{i}\omega\rho c_k$. -/
theorem stabilization_impedance_on_eigenvector {ρ cp cs1 cs2 ω : ℝ} (hρ : ρ ≠ 0)
    (C : FourthOrderTensor (Fin 3)) (ν : Fin 3 → ℝ)
    (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (ρ⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    (k : Fin 3) (hck : (![cp, cs1, cs2] : Fin 3 → ℝ) k ≠ 0) {w : Fin 3 → ℝ}
    (hw : kelvinChristoffel C ν *ᵥ w = (ρ * (![cp, cs1, cs2] k) ^ 2) • w) :
    let ck := (![cp, cs1, cs2] : Fin 3 → ℝ) k
    let wC : Fin 3 → ℂ := fun i ↦ (w i : ℂ)
    tauUKCSlowness ω ck (kelvinChristoffel C ν) *ᵥ wC =
        (-(Complex.I * (ω : ℂ) * (ρ : ℂ) * (ck : ℂ))) • wC ∧
      tauUIdImpedance ω ρ ck *ᵥ wC =
        (-(Complex.I * (ω : ℂ) * (ρ : ℂ) * (ck : ℂ))) • wC ∧
      tauUGodunovUnit ω (godunovMatAniso ρ C ν cp cs1 cs2) *ᵥ wC =
        (-(Complex.I * (ω : ℂ) * (ρ : ℂ) * (ck : ℂ))) • wC := by
  dsimp only
  set ck := (![cp, cs1, cs2] : Fin 3 → ℝ) k
  set wC : Fin 3 → ℂ := fun i ↦ (w i : ℂ)
  have hckC : (ck : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck
  refine ⟨?_, ?_, ?_⟩
  · rw [tauUKCSlowness_def, tauUKCScaled_def, smul_mulVec, map_ofReal_mulVec _ hw]
    ext i; dsimp only [wC]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hckC]
  · rw [tauUIdImpedance_def, tauUIdImagNeg_def, smul_mulVec, one_mulVec]
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  · have hgod := godunovMatAniso_mulVec_eigenvector hρ C ν hp1 hD k hw
    rw [tauUGodunovUnit_def, tauUGodunovScaled_def, smul_mulVec, map_ofReal_mulVec _ hgod]
    ext i; dsimp only [wC]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_one]
    ring

/-- Along a unit normal $\boldsymbol{\nu}$, slowness-scaled isotropic Kelvin–Christoffel
stabilization acts with exact $\mathrm{P}$-wave impedance $-\mathrm{i}\omega\rho c_{\mathrm{P}}$. -/
theorem tauUKCSlowness_iso_mulVec_parallel {lam mu ρ cp ω : ℝ} {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1)
    (hcp_eq : lam + 2 * mu = ρ * cp ^ 2) (hcp : cp ≠ 0) :
    tauUKCSlowness ω cp (kelvinChristoffel (isoStiffnessTensor lam mu) ν) *ᵥ
        (fun i ↦ (ν i : ℂ)) =
      tauUIdImpedance ω ρ cp *ᵥ (fun i ↦ (ν i : ℂ)) := by
  rw [tauUKCSlowness_def, tauUKCScaled_def, smul_mulVec,
    map_ofReal_mulVec _ (kelvinChristoffel_iso_mulVec_parallel lam mu hν),
    tauUIdImpedance_def, tauUIdImagNeg_def, smul_mulVec, one_mulVec]
  have hcpC : (cp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcp
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, hcp_eq, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hcpC]

/-! ### 2. General Anisotropic Plane Waves, PDE Residual, and Real-Scalar Mismatch -/

/-- Spatial phase $\mathbf{d} \cdot \mathbf{x} = \sum_{k=1}^3 d_k x_k$ on `Space3`. -/
def spatialPhase (d : Fin 3 → ℝ) (x : Space3) : ℝ := ∑ k : Fin 3, d k * x k
theorem spatialPhase_def (d : Fin 3 → ℝ) (x : Space3) :
    spatialPhase d x = ∑ k : Fin 3, d k * x k := by rfl

/-- Complex plane-wave displacement field
$\mathbf{u}(\mathbf{x}) = A_0 \, \mathbf{p} \,
\exp(\mathrm{i}\frac{\omega}{c}(\mathbf{d} \cdot \mathbf{x}))$. -/
noncomputable def planeWave (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3) :
    Fin 3 → ℂ :=
  fun i ↦ A₀ * p i * Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ))

theorem planeWave_def (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3) :
    planeWave A₀ p d ω c x =
      fun i ↦ A₀ * p i * Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ)) := by
  rfl

@[simp, grind =]
theorem planeWave_apply (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3)
    (i : Fin 3) :
    planeWave A₀ p d ω c x i =
      A₀ * p i * Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ)) := by rfl

private theorem planeWave_eq_smul (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ)
    (x : Space3) :
    planeWave A₀ p d ω c x =
      (A₀ * Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ))) • p := by
  ext i; simp [planeWave_apply, mul_right_comm]

private noncomputable def phaseCLM (κ : ℂ) (d : Fin 3 → ℝ) : Space3 →L[ℝ] ℂ :=
  (∑ k : Fin 3, d k • (EuclideanSpace.proj k : Space3 →L[ℝ] ℝ)).smulRight κ

private theorem phaseCLM_apply (κ : ℂ) (d : Fin 3 → ℝ) (x : Space3) :
    phaseCLM κ d x = κ * (spatialPhase d x : ℂ) := by
  simp only [phaseCLM, ContinuousLinearMap.smulRight_apply, sum_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Complex.real_smul,
    spatialPhase_def, mul_comm κ]

private theorem fderiv_const_mul_cexp_phase (a κ : ℂ) (d : Fin 3 → ℝ) (x : Space3) (j : Fin 3) :
    fderiv ℝ (fun y : Space3 ↦ a * Complex.exp (κ * (spatialPhase d y : ℂ))) x
        (EuclideanSpace.single j 1) =
      a * Complex.exp (κ * (spatialPhase d x : ℂ)) * (κ * (d j : ℂ)) := by
  have hsingle : phaseCLM κ d (EuclideanSpace.single j 1) = κ * (d j : ℂ) := by
    rw [phaseCLM_apply, spatialPhase_def]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [show (fun y : Space3 ↦ a * Complex.exp (κ * (spatialPhase d y : ℂ))) =
        a • fun y : Space3 ↦ Complex.exp (phaseCLM κ d y) by
      funext y; simp only [Pi.smul_apply, smul_eq_mul, phaseCLM_apply],
    (((phaseCLM κ d).hasFDerivAt (x := x)).cexp.const_smul a).fderiv,
    smul_apply, smul_apply, phaseCLM_apply, hsingle, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Smoothness ($C^\infty$) and Fréchet differentiability of `planeWave` on `Space3`. -/
theorem contDiff_planeWave (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) :
    ContDiff ℝ ⊤ (planeWave A₀ p d ω c) ∧ Differentiable ℝ (planeWave A₀ p d ω c) := by
  let κ : ℂ := Complex.I * ((ω / c : ℝ) : ℂ)
  have hcd : ContDiff ℝ ⊤ (planeWave A₀ p d ω c) := contDiff_pi.mpr fun i ↦ by
    rw [show (fun x : Space3 ↦ planeWave A₀ p d ω c x i) =
          fun x : Space3 ↦ (A₀ * p i) * Complex.exp (phaseCLM κ d x) by
        funext x; rw [planeWave_apply, phaseCLM_apply]]
    exact contDiff_const.mul (Complex.contDiff_exp.comp (phaseCLM κ d).contDiff)
  exact ⟨hcd, hcd.differentiable (by simp)⟩

/-- Exact spatial gradient and symmetric strain of `planeWave` on `Space3`. -/
theorem symGrad_planeWave (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3)
    (i j : Fin 3) :
    vecGrad (planeWave A₀ p d ω c) x i j =
        planeWave A₀ p d ω c x i * (Complex.I * ((ω / c : ℝ) : ℂ) * (d j : ℂ)) ∧
      symGrad (planeWave A₀ p d ω c) x i j =
        (2 : ℂ)⁻¹ * (p i * (d j : ℂ) + p j * (d i : ℂ)) *
          (Complex.I * ((ω / c : ℝ) : ℂ) * A₀ *
            Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ))) := by
  have hvg : ∀ a b : Fin 3, vecGrad (planeWave A₀ p d ω c) x a b =
      planeWave A₀ p d ω c x a * (Complex.I * ((ω / c : ℝ) : ℂ) * (d b : ℂ)) := fun a b ↦ by
    rw [vecGrad_apply]; exact fderiv_const_mul_cexp_phase (A₀ * p a) _ d x b
  refine ⟨hvg i j, ?_⟩
  rw [symGrad_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply, hvg i j, hvg j i,
    planeWave_apply, planeWave_apply, smul_eq_mul]
  ring

/-- Complex Hooke stress $\boldsymbol{\sigma}(\mathbf{x}) =
\mathbf{C}\nabla^{\mathfrak{s}}\mathbf{u}(\mathbf{x})$. -/
noncomputable def pwStress (C : FourthOrderTensor (Fin 3)) (u : Space3 → (Fin 3 → ℂ))
    (x : Space3) : Matrix (Fin 3) (Fin 3) ℂ :=
  applyMatrixComplex C (symGrad u x)

theorem pwStress_def (C : FourthOrderTensor (Fin 3)) (u : Space3 → (Fin 3 → ℂ)) (x : Space3) :
    pwStress C u x = applyMatrixComplex C (symGrad u x) := by rfl

/-- Elastodynamic PDE residual $-\omega^2\rho\mathbf{u}(\mathbf{x}) -
\nabla\cdot\boldsymbol{\sigma}(\mathbf{x})$. -/
noncomputable def pwResidual (C : FourthOrderTensor (Fin 3)) (ρ ω : ℝ) (u : Space3 → (Fin 3 → ℂ))
    (x : Space3) : Fin 3 → ℂ :=
  -((ω ^ 2 * ρ : ℝ) : ℂ) • u x - matDiv (pwStress C u) x

theorem pwResidual_def (C : FourthOrderTensor (Fin 3)) (ρ ω : ℝ) (u : Space3 → (Fin 3 → ℂ))
    (x : Space3) :
    pwResidual C ρ ω u x = -((ω ^ 2 * ρ : ℝ) : ℂ) • u x - matDiv (pwStress C u) x := by rfl

/-- Additivity of `pwStress` on Fréchet-differentiable displacement fields. -/
theorem pwStress_add (C : FourthOrderTensor (Fin 3)) {u₁ u₂ : Space3 → (Fin 3 → ℂ)}
    (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂) (x : Space3) :
    pwStress C (u₁ + u₂) x = pwStress C u₁ x + pwStress C u₂ x := by
  have hvg : vecGrad (u₁ + u₂) x = vecGrad u₁ x + vecGrad u₂ x := Matrix.ext fun i j ↦ by
    rw [vecGrad_apply, Matrix.add_apply, vecGrad_apply, vecGrad_apply]
    change fderiv ℝ ((fun y ↦ u₁ y i) + (fun y ↦ u₂ y i)) x (EuclideanSpace.single j 1) = _
    rw [fderiv_add ((differentiable_pi.mp hu₁ i) x) ((differentiable_pi.mp hu₂ i) x), add_apply]
  have hsg : symGrad (u₁ + u₂) x = symGrad u₁ x + symGrad u₂ x := by
    rw [symGrad_def, symGrad_def, symGrad_def, hvg, transpose_add]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  ext i j
  simp only [pwStress_def, hsg, applyMatrixComplex_apply, Matrix.add_apply, Fin.sum_univ_three]
  ring

private theorem stressField_planeWave_entry {C : FourthOrderTensor (Fin 3)} (hC : IsHookeTensor C)
    (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3) (i j : Fin 3) :
    pwStress C (planeWave A₀ p d ω c) x i j =
      (A₀ * (Complex.I * ((ω / c : ℝ) : ℂ)) *
          ∑ k, ∑ l, (C i j k l : ℂ) * p k * (d l : ℂ)) *
        Complex.exp (Complex.I * ((ω / c : ℝ) : ℂ) * (spatialPhase d x : ℂ)) := by
  have hsym := isElasticSymm_iff.mp (isElasticSymm_real_iff.mpr hC)
  rw [pwStress_def, applyMatrixComplex_apply]
  simp_rw [(symGrad_planeWave A₀ p d ω c x _ _).2]
  simp only [Fin.sum_univ_three, (hsym i j 1 0).2.1, (hsym i j 2 0).2.1, (hsym i j 2 1).2.1]
  field_simp [(by norm_num : (2 : ℂ) ≠ 0)]; ring

/-- General Kelvin–Christoffel traction identity and PDE divergence formula for any Hooke tensor
$\mathbf{C}$ and smooth plane wave. -/
theorem stressField_and_matDiv_planeWave {C : FourthOrderTensor (Fin 3)} (hC : IsHookeTensor C)
    (A₀ : ℂ) (p : Fin 3 → ℂ) (d : Fin 3 → ℝ) (ω c : ℝ) (x : Space3) :
    pwStress C (planeWave A₀ p d ω c) x *ᵥ (fun j ↦ (d j : ℂ)) =
        (Complex.I * ((ω / c : ℝ) : ℂ)) •
          ((kelvinChristoffel C d).map Complex.ofReal *ᵥ planeWave A₀ p d ω c x) ∧
      matDiv (pwStress C (planeWave A₀ p d ω c)) x =
        -(((ω / c) ^ 2 : ℝ) : ℂ) •
          ((kelvinChristoffel C d).map Complex.ofReal *ᵥ planeWave A₀ p d ω c x) := by
  have hsym := isElasticSymm_iff.mp (isElasticSymm_real_iff.mpr hC)
  set κ : ℂ := Complex.I * ((ω / c : ℝ) : ℂ)
  set E : ℂ := Complex.exp (κ * (spatialPhase d x : ℂ))
  set S : Fin 3 → Fin 3 → ℂ := fun i j ↦ ∑ k, ∑ l, (C i j k l : ℂ) * p k * (d l : ℂ)
  have hsum_kc : ∀ i : Fin 3, (∑ j : Fin 3, S i j * (d j : ℂ)) =
      ∑ k : Fin 3, Complex.ofReal (kelvinChristoffel C d i k) * p k := fun i ↦ by
    calc (∑ j : Fin 3, S i j * (d j : ℂ))
        = ∑ j, ∑ k, ∑ l, ((d j : ℂ) * (C j i k l : ℂ) * (d l : ℂ)) * p k :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [(hsym i j k l).1]; ring
      _ = ∑ k, (∑ j, ∑ l, (d j : ℂ) * (C j i k l : ℂ) * (d l : ℂ)) * p k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_mul]
      _ = ∑ k, Complex.ofReal (kelvinChristoffel C d i k) * p k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [kelvinChristoffel_apply]; push_cast; rfl
  refine ⟨?_, ?_⟩
  · ext i
    simp only [mulVec, dotProduct, stressField_planeWave_entry hC A₀ p d ω c x,
      Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
    simp_rw [planeWave_apply]
    change ∑ j, (A₀ * κ * S i j) * E * (d j : ℂ) = _
    rw [show (∑ j, (A₀ * κ * S i j) * E * (d j : ℂ)) = A₀ * κ * E * ∑ j, S i j * (d j : ℂ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hsum_kc i, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [E, κ]; ring
  · ext i; rw [matDiv_apply]
    simp_rw [show ∀ j : Fin 3, (fun y : Space3 ↦ pwStress C (planeWave A₀ p d ω c) y i j) =
          fun y ↦ (A₀ * κ * S i j) * Complex.exp (κ * (spatialPhase d y : ℂ)) from
        fun j ↦ funext fun y ↦ stressField_planeWave_entry hC A₀ p d ω c y i j,
      fderiv_const_mul_cexp_phase _ κ d x]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply]
    simp_rw [planeWave_apply]
    have hκ2 : κ * κ = -(((ω / c) ^ 2 : ℝ) : ℂ) := by
      dsimp [κ]
      rw [show Complex.I * ((ω / c : ℝ) : ℂ) * (Complex.I * ((ω / c : ℝ) : ℂ)) =
        Complex.I ^ 2 * ((ω / c : ℝ) : ℂ) ^ 2 by ring, Complex.I_sq, ← Complex.ofReal_pow]
      ring
    change ∑ j, (A₀ * κ * S i j) * E * (κ * (d j : ℂ)) = _
    rw [show (∑ j, (A₀ * κ * S i j) * E * (κ * (d j : ℂ))) =
          (κ * κ) * A₀ * E * ∑ j, S i j * (d j : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hκ2, hsum_kc i, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [E, κ]; ring

/-- PDE residual and directional traction of `planeWave` along any real Kelvin–Christoffel
eigenvector $\boldsymbol{\Gamma}(\mathbf{d})\mathbf{p} = \Lambda \mathbf{p}$. -/
theorem planeWave_eigenpair_identities {C : FourthOrderTensor (Fin 3)} (hC : IsHookeTensor C)
    {d p : Fin 3 → ℝ} {Λ : ℝ} (heig : kelvinChristoffel C d *ᵥ p = Λ • p) (ρ ω c : ℝ)
    (A₀ : ℂ) (x : Space3) :
    pwResidual C ρ ω (planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c) x =
        (((ω / c) ^ 2 * Λ - ω ^ 2 * ρ : ℝ) : ℂ) • planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c x ∧
      pwStress C (planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c) x *ᵥ (fun j ↦ (d j : ℂ)) =
        (Complex.I * ((ω / c * Λ : ℝ) : ℂ)) • planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c x := by
  have hkc_pw : (kelvinChristoffel C d).map Complex.ofReal *ᵥ
      planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c x =
      (Λ : ℂ) • planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c x := by
    rw [planeWave_eq_smul, mulVec_smul, map_ofReal_mulVec _ heig, smul_comm]
  obtain ⟨htrac, hdiv⟩ := stressField_and_matDiv_planeWave hC A₀ (fun i ↦ (p i : ℂ)) d ω c x
  refine ⟨by rw [pwResidual_def, hdiv, hkc_pw]; ext i
             simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
               Complex.ofReal_mul]; ring,
          by rw [htrac, hkc_pw]; ext i
             simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring⟩

/-- Master anisotropic plane-wave PDE and traction theorem: whenever
$\boldsymbol{\Gamma}(\mathbf{d}) \mathbf{p} = \rho c^2 \mathbf{p}$ ($c \neq 0$), `planeWave` solves
the homogeneous 3D elastodynamic PDE and satisfies $\boldsymbol{\sigma}(\mathbf{x})\mathbf{d} =
\mathrm{i}\omega\rho c \, \mathbf{u}(\mathbf{x})$. -/
theorem elastodynamicResidual_planeWave_of_eigenpair {C : FourthOrderTensor (Fin 3)}
    (hC : IsHookeTensor C) {d p : Fin 3 → ℝ} {ρ c : ℝ} (hc : c ≠ 0)
    (heig : kelvinChristoffel C d *ᵥ p = (ρ * c ^ 2) • p) (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    pwResidual C ρ ω (planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c) x = 0 ∧
      pwStress C (planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c) x *ᵥ (fun j ↦ (d j : ℂ)) =
        (Complex.I * (ω : ℂ) * (ρ : ℂ) * (c : ℂ)) • planeWave A₀ (fun i ↦ (p i : ℂ)) d ω c x := by
  obtain ⟨hres, htrac⟩ := planeWave_eigenpair_identities hC heig ρ ω c A₀ x
  have h1 : (ω / c) ^ 2 * (ρ * c ^ 2) - ω ^ 2 * ρ = 0 := by field_simp [hc]; ring
  have h2 : ω / c * (ρ * c ^ 2) = ω * ρ * c := by field_simp [hc]
  refine ⟨by rw [hres, h1, Complex.ofReal_zero, zero_smul], ?_⟩
  rw [htrac, h2]; ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- No purely real scalar identity stabilization $\pm \omega\tau \mathbb{Id}$ can match the
outgoing plane-wave traction $-\mathrm{i}\omega\rho c \, \mathbf{u}(0)$ when $\omega, \rho, c \neq
0$, $A_0 \neq 0$, and $\mathbf{p} \neq 0$ (`06-numerics_merged.tex:333-339`). -/
theorem no_tauUIdReal_matches_planeWave_traction {ω ρ c : ℝ} (hω : ω ≠ 0) (hρ : ρ ≠ 0)
    (hc : c ≠ 0) {A₀ : ℂ} (hA₀ : A₀ ≠ 0) {p : Fin 3 → ℂ} (hp : p ≠ 0) (d : Fin 3 → ℝ) (τ : ℝ) :
    tauUIdRealPos ω τ *ᵥ planeWave A₀ p d ω c 0 ≠
        -((Complex.I * (ω : ℂ) * (ρ : ℂ) * (c : ℂ)) • planeWave A₀ p d ω c 0) ∧
      tauUIdRealNeg ω τ *ᵥ planeWave A₀ p d ω c 0 ≠
        -((Complex.I * (ω : ℂ) * (ρ : ℂ) * (c : ℂ)) • planeWave A₀ p d ω c 0) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  have hph0 : spatialPhase d 0 = 0 := by simp [spatialPhase_def]
  have hu0 : planeWave A₀ p d ω c 0 i ≠ 0 := by
    rw [planeWave_apply, hph0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact mul_ne_zero hA₀ hi
  have hne : ω * ρ * c ≠ 0 := mul_ne_zero (mul_ne_zero hω hρ) hc
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have h1 := congr_fun hpos i
    rw [tauUIdRealPos_def, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    have hsub : ((ω : ℂ) * (τ : ℂ) + Complex.I * (ω : ℂ) * (ρ : ℂ) * (c : ℂ)) *
        planeWave A₀ p d ω c 0 i = 0 := by linear_combination h1
    have him := congrArg Complex.im ((mul_eq_zero.mp hsub).resolve_right hu0)
    exact hne (by simpa [mul_assoc] using him)
  · have h1 := congr_fun hneg i
    rw [tauUIdRealNeg_def, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    have hsub : (-((ω : ℂ) * (τ : ℂ)) + Complex.I * (ω : ℂ) * (ρ : ℂ) * (c : ℂ)) *
        planeWave A₀ p d ω c 0 i = 0 := by linear_combination h1
    have him := congrArg Complex.im ((mul_eq_zero.mp hsub).resolve_right hu0)
    exact hne (by simpa [mul_assoc] using him)

/-! ### 3. Isotropic and Anisotropic Superposition Traction Matching -/

/-- Isotropic longitudinal ($\mathrm{P}$) plane-wave displacement field. -/
noncomputable def isoPlaneWaveP (A₀ : ℂ) (d : Fin 3 → ℝ) (ω cp : ℝ) : Space3 → (Fin 3 → ℂ) :=
  planeWave A₀ (fun i ↦ (d i : ℂ)) d ω cp
theorem isoPlaneWaveP_def (A₀ : ℂ) (d : Fin 3 → ℝ) (ω cp : ℝ) :
    isoPlaneWaveP A₀ d ω cp = planeWave A₀ (fun i ↦ (d i : ℂ)) d ω cp := by rfl

/-- Isotropic transverse ($\mathrm{S}$) plane-wave displacement field. -/
noncomputable def isoPlaneWaveS (A₀ : ℂ) (dPerp d : Fin 3 → ℝ) (ω cs : ℝ) :
    Space3 → (Fin 3 → ℂ) :=
  planeWave A₀ (fun i ↦ (dPerp i : ℂ)) d ω cs
theorem isoPlaneWaveS_def (A₀ : ℂ) (dPerp d : Fin 3 → ℝ) (ω cs : ℝ) :
    isoPlaneWaveS A₀ dPerp d ω cs = planeWave A₀ (fun i ↦ (dPerp i : ℂ)) d ω cs := by rfl

/-- Smoothness, exact PDE satisfaction, and $\mathrm{P}$-impedance traction for `isoPlaneWaveP`. -/
theorem elastodynamicResidual_isoPlaneWaveP {lam mu ρ cp : ℝ} {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1)
    (hcp_eq : lam + 2 * mu = ρ * cp ^ 2) (hcp : cp ≠ 0) (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    ContDiff ℝ ⊤ (isoPlaneWaveP A₀ d ω cp) ∧
      pwResidual (isoStiffnessTensor lam mu) ρ ω (isoPlaneWaveP A₀ d ω cp) x = 0 ∧
      pwStress (isoStiffnessTensor lam mu) (isoPlaneWaveP A₀ d ω cp) x *ᵥ (fun j ↦ (d j : ℂ)) =
        (Complex.I * (ω : ℂ) * (ρ : ℂ) * (cp : ℂ)) • isoPlaneWaveP A₀ d ω cp x :=
  ⟨(contDiff_planeWave _ _ _ _ _).1,
    elastodynamicResidual_planeWave_of_eigenpair (isHookeTensor_isoStiffnessTensor lam mu) hcp
      (by rw [kelvinChristoffel_iso_mulVec_parallel lam mu hd, hcp_eq]) A₀ ω x⟩

/-- Smoothness, exact PDE satisfaction, and $\mathrm{S}$-impedance traction for `isoPlaneWaveS`. -/
theorem elastodynamicResidual_isoPlaneWaveS {lam mu ρ cs : ℝ} {d dPerp : Fin 3 → ℝ}
    (hd : d ⬝ᵥ d = 1) (hdPerp : dPerp ⬝ᵥ dPerp = 1) (horth : d ⬝ᵥ dPerp = 0)
    (hcs_eq : mu = ρ * cs ^ 2) (hcs : cs ≠ 0) (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    ContDiff ℝ ⊤ (isoPlaneWaveS A₀ dPerp d ω cs) ∧ dPerp ≠ 0 ∧
      pwResidual (isoStiffnessTensor lam mu) ρ ω (isoPlaneWaveS A₀ dPerp d ω cs) x = 0 ∧
      pwStress (isoStiffnessTensor lam mu) (isoPlaneWaveS A₀ dPerp d ω cs) x *ᵥ
          (fun j ↦ (d j : ℂ)) =
        (Complex.I * (ω : ℂ) * (ρ : ℂ) * (cs : ℂ)) • isoPlaneWaveS A₀ dPerp d ω cs x :=
  ⟨(contDiff_planeWave _ _ _ _ _).1, fun h0 ↦ by simp [h0] at hdPerp,
    elastodynamicResidual_planeWave_of_eigenpair (isHookeTensor_isoStiffnessTensor lam mu) hcs
      (by rw [kelvinChristoffel_iso_mulVec_perp lam mu hd horth, hcs_eq]) A₀ ω x⟩

/-- On the combined isotropic wave $\mathbf{u}_{\mathrm{pw}}^{\mathrm{P}} +
\mathbf{u}_{\mathrm{pw}}^{\mathrm{S}}$, unscaled Godunov stabilization
`tauUGodunovUnit ω (godunovMatIso ρ cp cs d)` reproduces $-\boldsymbol{\sigma}(\mathbf{x})
\mathbf{d}$ identically across `Space3`. -/
theorem tauUGodunovUnit_matches_combined_isoPlaneWaves {lam mu ρ cp cs : ℝ}
    {d dPerp : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) (hdPerp : dPerp ⬝ᵥ dPerp = 1)
    (horth : d ⬝ᵥ dPerp = 0) (hcp_eq : lam + 2 * mu = ρ * cp ^ 2) (hcs_eq : mu = ρ * cs ^ 2)
    (hcp : cp ≠ 0) (hcs : cs ≠ 0) (A₀ B₀ : ℂ) (ω : ℝ) (x : Space3) :
    tauUGodunovUnit ω (godunovMatIso ρ cp cs d) *ᵥ
        (isoPlaneWaveP A₀ d ω cp x + isoPlaneWaveS B₀ dPerp d ω cs x) =
      -(pwStress (isoStiffnessTensor lam mu)
          (isoPlaneWaveP A₀ d ω cp + isoPlaneWaveS B₀ dPerp d ω cs) x *ᵥ
        (fun j ↦ (d j : ℂ))) := by
  have himpP := godunovMatIso_mulVec_parallel ρ cp cs hd
  have himpS := godunovMatIso_mulVec_perp ρ cp cs horth
  obtain ⟨hcdP, _, htrP⟩ := elastodynamicResidual_isoPlaneWaveP hd hcp_eq hcp A₀ ω x
  obtain ⟨hcdS, _, _, htrS⟩ := elastodynamicResidual_isoPlaneWaveS hd hdPerp horth hcs_eq hcs B₀ ω x
  rw [pwStress_add _ (hcdP.differentiable (by simp)) (hcdS.differentiable (by simp)) x, add_mulVec,
    htrP, htrS, tauUGodunovUnit_def, tauUGodunovScaled_def, smul_mulVec, mulVec_add,
    isoPlaneWaveP_def, isoPlaneWaveS_def, planeWave_eq_smul, planeWave_eq_smul, mulVec_smul,
    mulVec_smul, map_ofReal_mulVec _ himpP, map_ofReal_mulVec _ himpS]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_one]
  ring

private theorem ofReal_dotProduct_linComb (v w₁ w₂ : Fin 3 → ℝ) (c₁ c₂ : ℂ) :
    (fun i ↦ (v i : ℂ)) ⬝ᵥ (fun i ↦ c₁ * (w₁ i : ℂ) + c₂ * (w₂ i : ℂ)) =
      c₁ * ((v ⬝ᵥ w₁ : ℝ) : ℂ) + c₂ * ((v ⬝ᵥ w₂ : ℝ) : ℂ) := by
  simp only [dotProduct, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]; ring

/-- No scalar identity stabilization $-\mathrm{i}\omega \tau_{\mathrm{scalar}} \mathbb{Id}$ can
match the exact traction $-\boldsymbol{\sigma}(\mathbf{x})\mathbf{d}$ of the combined
$\mathrm{P} + \mathrm{S}$ plane wave when $c_{\mathrm{P}} \neq c_{\mathrm{S}}$, $\rho \neq 0$,
$\omega \neq 0$, and $A_0 \neq 0$. -/
theorem no_scalar_stabilization_matches_isoPlaneWaves {lam mu ρ cp cs ω : ℝ} {A₀ : ℂ}
    {d dPerp : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) (hdPerp : dPerp ⬝ᵥ dPerp = 1)
    (horth : d ⬝ᵥ dPerp = 0) (hcp_eq : lam + 2 * mu = ρ * cp ^ 2) (hcs_eq : mu = ρ * cs ^ 2)
    (hcp : cp ≠ 0) (hcs : cs ≠ 0) (hc_ne : cp ≠ cs) (hρ : ρ ≠ 0) (hω : ω ≠ 0) (hA₀ : A₀ ≠ 0) :
    ¬ ∃ τScalar : ℂ, ∀ x : Space3,
      (-((Complex.I * (ω : ℂ) * τScalar) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) *ᵥ
          (isoPlaneWaveP A₀ d ω cp x + isoPlaneWaveS A₀ dPerp d ω cs x) =
        -(pwStress (isoStiffnessTensor lam mu)
            (isoPlaneWaveP A₀ d ω cp + isoPlaneWaveS A₀ dPerp d ω cs) x *ᵥ
          (fun j ↦ (d j : ℂ))) := by
  rintro ⟨τScalar, hmatch⟩; have h0 := hmatch 0
  obtain ⟨hcdP, _, htrP⟩ := elastodynamicResidual_isoPlaneWaveP hd hcp_eq hcp A₀ ω 0
  obtain ⟨hcdS, _, _, htrS⟩ := elastodynamicResidual_isoPlaneWaveS hd hdPerp horth hcs_eq hcs A₀ ω 0
  rw [pwStress_add _ (hcdP.differentiable (by simp)) (hcdS.differentiable (by simp)) 0, add_mulVec,
    htrP, htrS, neg_mulVec, smul_mulVec, one_mulVec, neg_inj] at h0
  have hph0 : spatialPhase d 0 = 0 := by simp [spatialPhase_def]
  replace h0 : (fun i ↦ (Complex.I * (ω : ℂ) * τScalar * A₀) * (d i : ℂ) +
        (Complex.I * (ω : ℂ) * τScalar * A₀) * (dPerp i : ℂ)) =
      fun i ↦ (Complex.I * (ω : ℂ) * (ρ : ℂ) * (cp : ℂ) * A₀) * (d i : ℂ) +
        (Complex.I * (ω : ℂ) * (ρ : ℂ) * (cs : ℂ) * A₀) * (dPerp i : ℂ) := funext fun i ↦ by
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, isoPlaneWaveP_def, isoPlaneWaveS_def, planeWave_apply,
      hph0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, smul_eq_mul] at hi
    linear_combination hi
  have heqP := congrArg ((fun i ↦ (d i : ℂ)) ⬝ᵥ ·) h0
  have heqS := congrArg ((fun i ↦ (dPerp i : ℂ)) ⬝ᵥ ·) h0
  rw [ofReal_dotProduct_linComb, ofReal_dotProduct_linComb, hd, horth] at heqP
  rw [ofReal_dotProduct_linComb, ofReal_dotProduct_linComb, dotProduct_comm dPerp d, horth,
    hdPerp] at heqS
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add]
    at heqP heqS
  have hdiff : (Complex.I * (ω : ℂ) * (ρ : ℂ) * A₀) * ((cp : ℂ) - (cs : ℂ)) = 0 := by
    linear_combination heqS - heqP
  have hfac : Complex.I * (ω : ℂ) * (ρ : ℂ) * A₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)) (Complex.ofReal_ne_zero.mpr hρ)) hA₀
  exact hc_ne (Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfac)))

/-- Anisotropic three-mode plane-wave superposition traction matching
(`06-numerics_merged.tex:543-555`): for any Hooke tensor $\mathbf{C}$, direction $\mathbf{d}$,
density $\rho \neq 0$, nonzero speeds $c_k$, and polarization eigenvectors
$\boldsymbol{\Gamma}(\mathbf{d})\mathbf{p}_k = \rho c_k^2 \mathbf{p}_k$, unscaled ($\tau = 1$)
anisotropic Godunov stabilization `tauUGodunovUnit ω (godunovMatAniso ρ C d (c 0) (c 1) (c 2))`
reproduces the exact negative traction $-\boldsymbol{\sigma}(\mathbf{x})\mathbf{d}$ of any
complex-amplitude superposition $\sum_{k=1}^3 \mathbf{u}_k(\mathbf{x})$ across `Space3`. -/
theorem tauUGodunovUnit_matches_anisoPlaneWaves {C : FourthOrderTensor (Fin 3)}
    (hC : IsHookeTensor C) {d : Fin 3 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {c : Fin 3 → ℝ} (hc : ∀ k : Fin 3, c k ≠ 0)
    (hp1 : waveElemSymm1 (c 0) (c 1) (c 2) ≠ 0)
    (hD : IsUnit (ρ⁻¹ • kelvinChristoffel C d + waveElemSymm2 (c 0) (c 1) (c 2) • 1))
    {p : Fin 3 → Fin 3 → ℝ}
    (hp : ∀ k : Fin 3, kelvinChristoffel C d *ᵥ p k = (ρ * (c k) ^ 2) • p k)
    (A : Fin 3 → ℂ) (ω : ℝ) (x : Space3) :
    tauUGodunovUnit ω (godunovMatAniso ρ C d (c 0) (c 1) (c 2)) *ᵥ
        ((∑ k : Fin 3, planeWave (A k) (fun i ↦ (p k i : ℂ)) d ω (c k)) x) =
      -(pwStress C (∑ k : Fin 3, planeWave (A k) (fun i ↦ (p k i : ℂ)) d ω (c k)) x *ᵥ
        (fun j ↦ (d j : ℂ))) := by
  let u : Fin 3 → Space3 → (Fin 3 → ℂ) := fun k ↦ planeWave (A k) (fun i ↦ (p k i : ℂ)) d ω (c k)
  have hdiff : ∀ k : Fin 3, Differentiable ℝ (u k) :=
    fun k ↦ (contDiff_planeWave (A k) _ d ω (c k)).2
  have hc_vec : ∀ k : Fin 3, (![c 0, c 1, c 2] : Fin 3 → ℝ) k = c k := fun k ↦ by
    fin_cases k <;> rfl
  have hmode : ∀ k : Fin 3,
      tauUGodunovUnit ω (godunovMatAniso ρ C d (c 0) (c 1) (c 2)) *ᵥ u k x =
        -(pwStress C (u k) x *ᵥ (fun j ↦ (d j : ℂ))) := fun k ↦ by
    have hck : (![c 0, c 1, c 2] : Fin 3 → ℝ) k ≠ 0 := by rw [hc_vec k]; exact hc k
    have hwk : kelvinChristoffel C d *ᵥ p k = (ρ * (![c 0, c 1, c 2] k) ^ 2) • p k := by
      rw [hc_vec k]; exact hp k
    have hg := (stabilization_impedance_on_eigenvector (ω := ω) hρ C d hp1 hD k hck hwk).2.2
    rw [hc_vec k] at hg
    have htr := (elastodynamicResidual_planeWave_of_eigenpair hC (hc k) (hp k) (A k) ω x).2
    dsimp only [u]
    rw [htr, planeWave_eq_smul, mulVec_smul, hg, smul_comm]
    ext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  change tauUGodunovUnit ω (godunovMatAniso ρ C d (c 0) (c 1) (c 2)) *ᵥ ((∑ k : Fin 3, u k) x) =
    -(pwStress C (∑ k : Fin 3, u k) x *ᵥ (fun j ↦ (d j : ℂ)))
  rw [Fin.sum_univ_three, Pi.add_apply, Pi.add_apply, mulVec_add, mulVec_add,
    pwStress_add C ((hdiff 0).add (hdiff 1)) (hdiff 2) x, pwStress_add C (hdiff 0) (hdiff 1) x,
    add_mulVec, add_mulVec, hmode 0, hmode 1, hmode 2]
  abel

end Papers.arxiv_2403_02862
