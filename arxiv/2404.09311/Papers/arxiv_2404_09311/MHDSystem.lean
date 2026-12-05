module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Ideal Magnetohydrodynamics System, Wave Speeds, Projections, and Benchmark Profiles

Formalization of the continuous ideal magnetohydrodynamics (MHD) system, eigenstructure,
divergence-cleaning and slip projections, error indicators, and benchmark initial-data profiles
from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14), proved under standard Lean axioms:

1. **Ideal MHD system** (Section 1): conserved state `(ρ, m, E, B)` bridged to
   `CompressibleEuler.velocityOfCons` and `CompressibleEuler.eulerPressureOfCons`, symmetric
   Maxwell stress `maxwellStress`, flux `fluxDir`, divergence `divFlux`, time derivative
   `timeDeriv`, and classical PDE predicate `SolvesIdealMHD`.
2. **Characteristic wave speeds** (Section 2.2): `acousticSpeedSq`,
   `alfvenSpeed`, `fastSpeed`, `slowSpeed`, eight MHD eigenvalues `eigenvalue`, discriminant
   nonnegativity under `‖e‖ = 1`, ordering `0 ≤ c_s ≤ |b| ≤ c_f`, and maximal wave speed identity
   `max_k |λ_k| = max |λ_1| |λ_8| = |⟪u, e⟫| + c_f`.
3. **Projections and indicators** (Sections 2.3, 3.3, 4.3, 4.6): weak and strong
   Brackbill–Barnes divergence cleaning `B = B' - ∇Ψ_p`, slip projection `m - ⟪m, n⟫ n`, spatial
   divergence `fieldDiv`, planar curl `planarCurlZ`, weak divergence projection
   `IsWeakDivProjection`, genuine `L²(Ω)` relative divergence error norm
   `δ = ‖div B_h‖_{L²(Ω)} / ‖(∇ × B_h)_z‖_{L²(Ω)}`, and field-based Schlieren intensity.
4. **Benchmark configurations** (Sections 4.1–4.6): smooth vortex, Brio–Wu shock tube,
   Orszag–Tang vortex, Kelvin–Helmholtz instability, MHD blast wave, and supersonic cylinder flow,
   with verified divergence-free magnetic fields (`∇ · B = 0`).

## Main declarations

* `State`, `toEulerCons`, `velocity`, `pressure`, `maxwellStress`, `fluxDir`, `divFlux`,
  `timeDeriv`, `SolvesIdealMHD`.
* `acousticSpeedSq`, `alfvenSpeed`, `magnetosonicDiscriminant`, `fastSpeed`, `slowSpeed`,
  `eigenvalue`, `maxWaveSpeed`, `magnetosonicDiscriminant_nonneg`,
  `slowSpeed_le_abs_alfvenSpeed_le_fastSpeed`, `sup_abs_eigenvalue_eq_maxWaveSpeed`.
* `divCleanField`, `weakDiv_divCleanField_eq_zero`, `div_divCleanField_eq_zero`, `slipProj`,
  `inner_slipProj_unit_normal`, `norm_slipProj_le`, `fieldDiv`, `planarCurlZ`,
  `IsWeakDivProjection`, `relativeDivErrorNorm`, `relativeDivErrorNorm_eq_zero_of_fieldDiv_eq_zero`,
  `schlierenIndicator`, `schlierenIndicator_mem_Ioc`, `schlierenIndicator_eq_exp_neg_of_isMaxOn`.
* `smoothVortexProfile`, `div_smoothVortexB_eq_zero`, `brioWuLeft`, `brioWuRight`,
  `orszagTangInit`, `div_orszagTangInitB_eq_zero`, `kelvinHelmholtzInit`,
  `div_kelvinHelmholtzInitB_eq_zero`, `mhdBlastInit`, `div_mhdBlastInitB_eq_zero`,
  `cylinderFlowInit`.

## Source correspondence

* `mhd2.tex` (`arXiv:2404.09311v1`): Section 1,
  Section 2.2, Section 2.3,
  Section 3.1.1, Section 3.3,
  Section 4.1 (`smoothVortexProfile`), Section 4.2 (`brioWuLeft`, `brioWuRight`),
  Section 4.3 (`orszagTangInit`), Section 4.4 (`kelvinHelmholtzInit`),
  Section 4.5 (`mhdBlastInit`), and Section 4.6 (`cylinderFlowInit`, `schlierenIndicator`).

## Formalization Notes

None (in Section 2.2 line 194 of `mhd2.tex`, `a := γ p / ρ` is written where `a^2 = γ p / ρ`
appears in the discriminant on line 183; we formalize `a² = γ p / ρ` directly as `γ * p / ρ`).
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Ideal MHD Conserved Variables, Equation of State, Maxwell Stress, and Flux -/

section IdealMHD

/-- Conserved variable vector `U = (ρ, m, E, B)` for the `d`-dimensional ideal MHD system. -/
@[ext]
structure State (d : ℕ) where
  /-- Mass density `ρ`. -/
  ρ : ℝ
  /-- Momentum vector `m ∈ ℝ^d`. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Total energy density `E`. -/
  E : ℝ
  /-- Magnetic field `B ∈ ℝ^d`. -/
  B : EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Projection of an MHD conserved state `(ρ, m, E, B)` to the hydrodynamic Euler state
`(ρ, m, E - ‖B‖² / 2)` carrying the non-magnetic energy. -/
def toEulerCons (U : State d) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (U.ρ, U.m, U.E - (1 / 2 : ℝ) * ‖U.B‖ ^ 2)
theorem toEulerCons_def (U : State d) :
    toEulerCons U = (U.ρ, U.m, U.E - (1 / 2 : ℝ) * ‖U.B‖ ^ 2) := by rfl

/-- Fluid velocity `u = m / ρ` of an ideal MHD conserved state. -/
def velocity (U : State d) : EuclideanSpace ℝ (Fin d) :=
  CompressibleEuler.velocityOfCons (toEulerCons U)
theorem velocity_def (U : State d) : velocity U = (U.ρ)⁻¹ • U.m := by rfl
@[simp, grind =] theorem velocity_apply (U : State d) (i : Fin d) : velocity U i = U.m i / U.ρ := by
  rw [velocity_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Thermodynamic pressure `p = (γ - 1) (E - ½ ρ ‖u‖² - ½ ‖B‖²)` computed via
`CompressibleEuler.eulerPressureOfCons`. -/
def pressure (γ : ℝ) (U : State d) : ℝ :=
  CompressibleEuler.eulerPressureOfCons γ (toEulerCons U)
theorem pressure_def (γ : ℝ) (U : State d) :
    pressure γ U = (γ - 1) * ((U.E - (1 / 2 : ℝ) * ‖U.B‖ ^ 2) - ‖U.m‖ ^ 2 / (2 * U.ρ)) := by
  rw [pressure, CompressibleEuler.eulerPressureOfCons_def, toEulerCons_def]

/-- Whenever `U.ρ ≠ 0`, `pressure γ U` matches the velocity form
`(γ - 1) (E - ½ ρ ‖u‖² - ½ ‖B‖²)`. -/
theorem pressure_eq_velocity_form {γ : ℝ} {U : State d} (hρ : U.ρ ≠ 0) :
    pressure γ U = (γ - 1) * (U.E - (1 / 2 : ℝ) * U.ρ * ‖velocity U‖ ^ 2 -
      (1 / 2 : ℝ) * ‖U.B‖ ^ 2) := by
  rw [pressure, CompressibleEuler.eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    CompressibleEuler.internalEnergyOfCons_def,
    CompressibleEuler.kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ]
  change (γ - 1) * ((U.E - 1 / 2 * ‖U.B‖ ^ 2) - 1 / 2 * U.ρ * ‖velocity U‖ ^ 2) = _
  ring

/-- Symmetric Maxwell stress tensor `β(B) = -½ (B · B) I + B ⊗ B` as a `d × d` matrix. -/
def maxwellStress (B : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ -(1 / 2 : ℝ) * ‖B‖ ^ 2 * (if i = j then 1 else 0) + B i * B j
theorem maxwellStress_def (B : EuclideanSpace ℝ (Fin d)) :
    maxwellStress B =
      Matrix.of fun i j ↦ -(1 / 2 : ℝ) * ‖B‖ ^ 2 * (if i = j then 1 else 0) + B i * B j := by rfl
@[simp, grind =] theorem maxwellStress_apply (B : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    maxwellStress B i j = -(1 / 2 : ℝ) * ‖B‖ ^ 2 * (if i = j then 1 else 0) + B i * B j := by rfl

/-- The Maxwell stress tensor is symmetric: `β(B)ᵀ = β(B)`. -/
theorem isSymm_maxwellStress (B : EuclideanSpace ℝ (Fin d)) : (maxwellStress B).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, maxwellStress_apply, eq_comm]; ring

/-- Directional ideal MHD flux `F_a(U)` in spatial coordinate direction `k : Fin d`: mass flux
`m_k`, momentum flux `m ⊗ u + p I - β`, energy flux `u_k (E + p) - (u · β)_k`, and induction flux
`B ⊗ u - u ⊗ B`. -/
def fluxDir (γ : ℝ) (U : State d) (k : Fin d) : State d where
  ρ := U.m k
  m := WithLp.toLp 2 fun i : Fin d ↦
    U.m i * velocity U k + (if i = k then pressure γ U else 0) - maxwellStress U.B i k
  E := velocity U k * (U.E + pressure γ U) -
    ∑ i : Fin d, velocity U i * maxwellStress U.B i k
  B := WithLp.toLp 2 fun i : Fin d ↦ U.B i * velocity U k - velocity U i * U.B k
@[simp, grind =] theorem fluxDir_ρ (γ : ℝ) (U : State d) (k : Fin d) :
    (fluxDir γ U k).ρ = U.m k := by rfl
@[simp, grind =] theorem fluxDir_m_apply (γ : ℝ) (U : State d) (k i : Fin d) :
    (fluxDir γ U k).m i =
      U.m i * velocity U k + (if i = k then pressure γ U else 0) - maxwellStress U.B i k := by rfl
@[simp, grind =] theorem fluxDir_E (γ : ℝ) (U : State d) (k : Fin d) :
    (fluxDir γ U k).E = velocity U k * (U.E + pressure γ U) -
      ∑ i : Fin d, velocity U i * maxwellStress U.B i k := by rfl
@[simp, grind =] theorem fluxDir_B_apply (γ : ℝ) (U : State d) (k i : Fin d) :
    (fluxDir γ U k).B i = U.B i * velocity U k - velocity U i * U.B k := by rfl

/-- When the magnetic field `B` vanishes, the induction flux component vanishes identically. -/
theorem fluxDir_B_zero (γ : ℝ) (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) (k : Fin d) :
    (fluxDir γ ⟨ρ, m, E, 0⟩ k).B = 0 := by ext i; simp

/-- Divergence of the ideal MHD flux at `(t, x)` computed from coordinate Fréchet derivatives. -/
def divFlux (γ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : State d where
  ρ := ∑ k : Fin d, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).ρ) x (EuclideanSpace.single k 1)
  m := WithLp.toLp 2 fun i : Fin d ↦
    ∑ k : Fin d, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).m i) x (EuclideanSpace.single k 1)
  E := ∑ k : Fin d, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).E) x (EuclideanSpace.single k 1)
  B := WithLp.toLp 2 fun i : Fin d ↦
    ∑ k : Fin d, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).B i) x (EuclideanSpace.single k 1)
theorem divFlux_ρ (γ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (divFlux γ U t x).ρ =
      ∑ k, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).ρ) x (EuclideanSpace.single k 1) := by rfl
theorem divFlux_m_apply (γ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (divFlux γ U t x).m i =
      ∑ k, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).m i) x (EuclideanSpace.single k 1) := by rfl
theorem divFlux_E (γ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (divFlux γ U t x).E =
      ∑ k, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).E) x (EuclideanSpace.single k 1) := by rfl
theorem divFlux_B_apply (γ : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (divFlux γ U t x).B i =
      ∑ k, fderiv ℝ (fun y ↦ (fluxDir γ (U t y) k).B i) x (EuclideanSpace.single k 1) := by rfl

/-- Time derivative of a conserved MHD field `U(t, x)`. -/
def timeDeriv (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : State d where
  ρ := deriv (fun s ↦ (U s x).ρ) t
  m := WithLp.toLp 2 fun i : Fin d ↦ deriv (fun s ↦ (U s x).m i) t
  E := deriv (fun s ↦ (U s x).E) t
  B := WithLp.toLp 2 fun i : Fin d ↦ deriv (fun s ↦ (U s x).B i) t
@[simp, grind =] theorem timeDeriv_ρ (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (timeDeriv U t x).ρ = deriv (fun s ↦ (U s x).ρ) t := by rfl
@[simp, grind =] theorem timeDeriv_m_apply (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (timeDeriv U t x).m i = deriv (fun s ↦ (U s x).m i) t := by rfl
@[simp, grind =] theorem timeDeriv_E (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (timeDeriv U t x).E = deriv (fun s ↦ (U s x).E) t := by rfl
@[simp, grind =] theorem timeDeriv_B_apply (U : ℝ → EuclideanSpace ℝ (Fin d) → State d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (timeDeriv U t x).B i = deriv (fun s ↦ (U s x).B i) t := by rfl

/-- Classical solution predicate for the ideal MHD conservation system `∂_t U + ∇ · F_a(U) = 0` on
`Ω × [0, tHat]`. -/
def SolvesIdealMHD (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (tHat : ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin d) → State d) : Prop :=
  ∀ t ∈ Set.Icc 0 tHat, ∀ x ∈ Ω,
    (timeDeriv U t x).ρ + (divFlux γ U t x).ρ = 0 ∧
      (∀ i, (timeDeriv U t x).m i + (divFlux γ U t x).m i = 0) ∧
      (timeDeriv U t x).E + (divFlux γ U t x).E = 0 ∧
      (∀ i, (timeDeriv U t x).B i + (divFlux γ U t x).B i = 0)
theorem solvesIdealMHD_iff (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (tHat : ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin d) → State d) :
    SolvesIdealMHD γ Ω tHat U ↔
      ∀ t ∈ Set.Icc 0 tHat, ∀ x ∈ Ω,
        (timeDeriv U t x).ρ + (divFlux γ U t x).ρ = 0 ∧
          (∀ i, (timeDeriv U t x).m i + (divFlux γ U t x).m i = 0) ∧
          (timeDeriv U t x).E + (divFlux γ U t x).E = 0 ∧
          (∀ i, (timeDeriv U t x).B i + (divFlux γ U t x).B i = 0) := by rfl

end IdealMHD

/-! ### 2. Characteristic Wave Speeds and Maximal Eigenvalue -/

section Eigenvalues

variable {d : ℕ}

/-- Squared acoustic speed `a² = γ p / ρ`. -/
def acousticSpeedSq (γ p ρ : ℝ) : ℝ := γ * p / ρ
theorem acousticSpeedSq_def (γ p ρ : ℝ) : acousticSpeedSq γ p ρ = γ * p / ρ := by rfl

/-- Directional Alfvén speed `b = ⟪B, e⟫ / √ρ`. -/
def alfvenSpeed (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ := ⟪B, e⟫ / Real.sqrt ρ
theorem alfvenSpeed_def (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    alfvenSpeed B e ρ = ⟪B, e⟫ / Real.sqrt ρ := by rfl

/-- Magnetosonic discriminant `(a² + ‖B‖² / ρ)² - 4 a² b²`. -/
def magnetosonicDiscriminant (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  (aSq + ‖B‖ ^ 2 / ρ) ^ 2 - 4 * aSq * (alfvenSpeed B e ρ) ^ 2
theorem magnetosonicDiscriminant_def (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    magnetosonicDiscriminant aSq B e ρ =
      (aSq + ‖B‖ ^ 2 / ρ) ^ 2 - 4 * aSq * (alfvenSpeed B e ρ) ^ 2 := by rfl

/-- For any unit direction `‖e‖ = 1`, `ρ > 0`, and `a² ≥ 0`, the magnetosonic discriminant is
nonnegative. -/
theorem magnetosonicDiscriminant_nonneg {aSq : ℝ} {B e : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (ha : 0 ≤ aSq) (hρ : 0 < ρ) (he : ‖e‖ = 1) :
    0 ≤ magnetosonicDiscriminant aSq B e ρ := by
  rw [magnetosonicDiscriminant_def, alfvenSpeed_def, div_pow, Real.sq_sqrt hρ.le]
  have hcs : ⟪B, e⟫ ^ 2 ≤ ‖B‖ ^ 2 := by
    have h1 : |⟪B, e⟫| ≤ ‖B‖ := by simpa [he] using abs_real_inner_le_norm B e
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmul : 4 * aSq * (⟪B, e⟫ ^ 2 / ρ) ≤ 4 * aSq * (‖B‖ ^ 2 / ρ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs hρ.le) (by positivity)
  linarith [sq_nonneg (aSq - ‖B‖ ^ 2 / ρ),
    show (aSq + ‖B‖ ^ 2 / ρ) ^ 2 - 4 * aSq * (‖B‖ ^ 2 / ρ) = (aSq - ‖B‖ ^ 2 / ρ) ^ 2 by ring]

/-- Fast magnetosonic wave speed `c_f`. -/
def fastSpeed (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (aSq + ‖B‖ ^ 2 / ρ + Real.sqrt (magnetosonicDiscriminant aSq B e ρ)))
theorem fastSpeed_def (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    fastSpeed aSq B e ρ =
      Real.sqrt ((1 / 2 : ℝ) * (aSq + ‖B‖ ^ 2 / ρ +
        Real.sqrt (magnetosonicDiscriminant aSq B e ρ))) := by rfl

/-- Slow magnetosonic wave speed `c_s`. -/
def slowSpeed (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (aSq + ‖B‖ ^ 2 / ρ - Real.sqrt (magnetosonicDiscriminant aSq B e ρ)))
theorem slowSpeed_def (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    slowSpeed aSq B e ρ =
      Real.sqrt ((1 / 2 : ℝ) * (aSq + ‖B‖ ^ 2 / ρ -
        Real.sqrt (magnetosonicDiscriminant aSq B e ρ))) := by rfl

theorem fastSpeed_nonneg (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    0 ≤ fastSpeed aSq B e ρ := Real.sqrt_nonneg _
theorem slowSpeed_nonneg (aSq : ℝ) (B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    0 ≤ slowSpeed aSq B e ρ := Real.sqrt_nonneg _

/-- Fundamental magnetosonic speed ordering `0 ≤ c_s ≤ |b| ≤ c_f` when `a² ≥ 0`, `ρ > 0`, and
`‖e‖ = 1`. -/
theorem slowSpeed_le_abs_alfvenSpeed_le_fastSpeed {aSq : ℝ} {B e : EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ} (ha : 0 ≤ aSq) (hρ : 0 < ρ) (he : ‖e‖ = 1) :
    slowSpeed aSq B e ρ ≤ |alfvenSpeed B e ρ| ∧ |alfvenSpeed B e ρ| ≤ fastSpeed aSq B e ρ := by
  let b := alfvenSpeed B e ρ
  let M := aSq + ‖B‖ ^ 2 / ρ
  let D := magnetosonicDiscriminant aSq B e ρ
  have hD_nonneg : 0 ≤ D := magnetosonicDiscriminant_nonneg ha hρ he
  have hM_nonneg : 0 ≤ M := by positivity
  have hb2_le : b ^ 2 ≤ ‖B‖ ^ 2 / ρ := by
    rw [show b = alfvenSpeed B e ρ from rfl, alfvenSpeed_def, div_pow, Real.sq_sqrt hρ.le]
    have hcs : |⟪B, e⟫| ≤ ‖B‖ := by simpa [he] using abs_real_inner_le_norm B e
    exact div_le_div_of_nonneg_right (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2)
      hρ.le
  have hprod : (M - 2 * b ^ 2) ^ 2 ≤ D := by
    have hdiff : D - (M - 2 * b ^ 2) ^ 2 = 4 * b ^ 2 * (‖B‖ ^ 2 / ρ - b ^ 2) := by
      simp only [D, M, magnetosonicDiscriminant_def]; ring
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg b))
      (sub_nonneg.mpr hb2_le)]
  have habs_le : |M - 2 * b ^ 2| ≤ Real.sqrt D :=
    (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [sq_abs, Real.sq_sqrt hD_nonneg]; exact hprod)
  have h1 : M - Real.sqrt D ≤ 2 * b ^ 2 := by linarith [(abs_le.mp habs_le).2]
  have h2 : 2 * b ^ 2 ≤ M + Real.sqrt D := by linarith [(abs_le.mp habs_le).1]
  have hD_le_Msq : D ≤ M ^ 2 := by
    have : M ^ 2 - D = 4 * aSq * b ^ 2 := by simp only [D, M, magnetosonicDiscriminant_def]; ring
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha) (sq_nonneg b)]
  have hsqrtD_le_M : Real.sqrt D ≤ M :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hM_nonneg).mp (by rw [Real.sq_sqrt hD_nonneg]; exact hD_le_Msq)
  have hs_sq : slowSpeed aSq B e ρ ^ 2 ≤ |b| ^ 2 := by
    rw [slowSpeed_def, Real.sq_sqrt (by linarith), sq_abs]; linarith
  have hf_sq : |b| ^ 2 ≤ fastSpeed aSq B e ρ ^ 2 := by
    rw [fastSpeed_def, Real.sq_sqrt (by positivity), sq_abs]; linarith
  exact ⟨(sq_le_sq₀ (slowSpeed_nonneg _ _ _ _) (abs_nonneg _)).mp hs_sq,
    (sq_le_sq₀ (abs_nonneg _) (fastSpeed_nonneg _ _ _ _)).mp hf_sq⟩

/-- The eight elementary eigenvalues `λ₁, ..., λ₈` of the ideal MHD system in direction `e`,
ordered as `λ₁ = u·e - c_f`, `λ₂ = u·e - b`, `λ₃ = u·e - c_s`, `λ₄ = u·e`, `λ₅ = u·e`,
`λ₆ = u·e + c_s`, `λ₇ = u·e + b`, `λ₈ = u·e + c_f`. -/
def eigenvalue (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Fin 8 → ℝ
  | 0 => ⟪u, e⟫ - fastSpeed aSq B e ρ
  | 1 => ⟪u, e⟫ - alfvenSpeed B e ρ
  | 2 => ⟪u, e⟫ - slowSpeed aSq B e ρ
  | 3 => ⟪u, e⟫
  | 4 => ⟪u, e⟫
  | 5 => ⟪u, e⟫ + slowSpeed aSq B e ρ
  | 6 => ⟪u, e⟫ + alfvenSpeed B e ρ
  | 7 => ⟪u, e⟫ + fastSpeed aSq B e ρ

@[simp, grind =] theorem eigenvalue_zero (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 0 = ⟪u, e⟫ - fastSpeed aSq B e ρ := by rfl
@[simp, grind =] theorem eigenvalue_one (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 1 = ⟪u, e⟫ - alfvenSpeed B e ρ := by rfl
@[simp, grind =] theorem eigenvalue_two (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 2 = ⟪u, e⟫ - slowSpeed aSq B e ρ := by rfl
@[simp, grind =] theorem eigenvalue_three (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 3 = ⟪u, e⟫ := by rfl
@[simp, grind =] theorem eigenvalue_four (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 4 = ⟪u, e⟫ := by rfl
@[simp, grind =] theorem eigenvalue_five (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 5 = ⟪u, e⟫ + slowSpeed aSq B e ρ := by rfl
@[simp, grind =] theorem eigenvalue_six (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 6 = ⟪u, e⟫ + alfvenSpeed B e ρ := by rfl
@[simp, grind =] theorem eigenvalue_seven (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    eigenvalue aSq u B e ρ 7 = ⟪u, e⟫ + fastSpeed aSq B e ρ := by rfl

/-- Maximum fast magnetosonic wave speed magnitude `max (|u·e - c_f|, |u·e + c_f|)` in direction
`e`. -/
def maxWaveSpeed (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  max |eigenvalue aSq u B e ρ 0| |eigenvalue aSq u B e ρ 7|
theorem maxWaveSpeed_def (aSq : ℝ) (u B e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    maxWaveSpeed aSq u B e ρ =
      max |⟪u, e⟫ - fastSpeed aSq B e ρ| |⟪u, e⟫ + fastSpeed aSq B e ρ| := by rfl

private theorem max_abs_sub_add_eq {x c : ℝ} (hc : 0 ≤ c) :
    max |x - c| |x + c| = |x| + c := by
  rcases le_total x 0 with hx | hx
  · have hleft : |x - c| = -x + c := by rw [abs_of_nonpos (by linarith)]; ring
    rw [abs_of_nonpos hx, hleft]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hright : |x + c| = x + c := abs_of_nonneg (by linarith)
    rw [abs_of_nonneg hx, hright]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Exact maximal wave speed identity: for `a² ≥ 0`, `ρ > 0`, and unit direction `‖e‖ = 1`, the
largest magnitude among all eight MHD eigenvalues equals `maxWaveSpeed` and equals
`|⟪u, e⟫| + c_f`. -/
theorem sup_abs_eigenvalue_eq_maxWaveSpeed {aSq : ℝ} {u B e : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (ha : 0 ≤ aSq) (hρ : 0 < ρ) (he : ‖e‖ = 1) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 8 ↦ |eigenvalue aSq u B e ρ k|) =
      maxWaveSpeed aSq u B e ρ ∧
      maxWaveSpeed aSq u B e ρ = |⟪u, e⟫| + fastSpeed aSq B e ρ := by
  obtain ⟨hs_le, hb_le⟩ := slowSpeed_le_abs_alfvenSpeed_le_fastSpeed ha hρ he
  have hcf : 0 ≤ fastSpeed aSq B e ρ := fastSpeed_nonneg _ _ _ _
  have hcs : 0 ≤ slowSpeed aSq B e ρ := slowSpeed_nonneg _ _ _ _
  have hmax : maxWaveSpeed aSq u B e ρ = |⟪u, e⟫| + fastSpeed aSq B e ρ := by
    rw [maxWaveSpeed_def]; exact max_abs_sub_add_eq hcf
  have hle : ∀ k : Fin 8, |eigenvalue aSq u B e ρ k| ≤ maxWaveSpeed aSq u B e ρ := fun k ↦ by
    rw [hmax]
    fin_cases k <;> dsimp only [eigenvalue] <;>
      linarith [abs_sub ⟪u, e⟫ (fastSpeed aSq B e ρ), abs_sub ⟪u, e⟫ (alfvenSpeed B e ρ),
        abs_sub ⟪u, e⟫ (slowSpeed aSq B e ρ), abs_add_le ⟪u, e⟫ (slowSpeed aSq B e ρ),
        abs_add_le ⟪u, e⟫ (alfvenSpeed B e ρ), abs_add_le ⟪u, e⟫ (fastSpeed aSq B e ρ),
        abs_of_nonneg hcf, abs_of_nonneg hcs]
  have hge : maxWaveSpeed aSq u B e ρ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 8 ↦ |eigenvalue aSq u B e ρ k|) :=
    max_le (Finset.le_sup' (fun k : Fin 8 ↦ |eigenvalue aSq u B e ρ k|) (Finset.mem_univ 0))
      (Finset.le_sup' (fun k : Fin 8 ↦ |eigenvalue aSq u B e ρ k|) (Finset.mem_univ 7))
  exact ⟨le_antisymm ((Finset.sup'_le_iff _ _).mpr fun k _ ↦ hle k) hge, hmax⟩

end Eigenvalues

/-! ### 3. Divergence Cleaning, Slip Boundary Projection, and Error/Schlieren Indicators -/

section Projections

variable {d : ℕ}

private theorem differentiableAt_coord (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap).differentiableAt

/-- Brackbill–Barnes divergence-cleaning magnetic field correction `B = B' - ∇Ψ_p`. -/
def divCleanField (B' gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := B' x - gradPsi x
theorem divCleanField_def (B' gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    divCleanField B' gradPsi = fun x ↦ B' x - gradPsi x := by rfl
@[simp, grind =] theorem divCleanField_apply
    (B' gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : divCleanField B' gradPsi x = B' x - gradPsi x := by rfl

/-- If `gradPsi` solves the weak Poisson projection `∫_Ω ⟪gradPsi, ∇v⟫ = ∫_Ω ⟪B', ∇v⟫` for a test
gradient `gradV`, then the cleaned field `B = B' - gradPsi` is weakly orthogonal to `gradV`
(`∫_Ω ⟪B, ∇v⟫ = 0`). -/
theorem weakDiv_divCleanField_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {B' gradPsi gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB' : IntegrableOn (fun x ↦ ⟪B' x, gradV x⟫) Ω μ)
    (hPsi : IntegrableOn (fun x ↦ ⟪gradPsi x, gradV x⟫) Ω μ)
    (hproj : ∫ x in Ω, ⟪gradPsi x, gradV x⟫ ∂μ = ∫ x in Ω, ⟪B' x, gradV x⟫ ∂μ) :
    ∫ x in Ω, ⟪divCleanField B' gradPsi x, gradV x⟫ ∂μ = 0 := by
  have heq : (fun x ↦ ⟪divCleanField B' gradPsi x, gradV x⟫) =
      fun x ↦ ⟪B' x, gradV x⟫ - ⟪gradPsi x, gradV x⟫ := by
    ext x; rw [divCleanField_apply, inner_sub_left]
  rw [heq, integral_sub hB' hPsi, hproj, sub_self]

/-- Strong-form Brackbill–Barnes divergence-cleaning identity: if `B'` and `gradient Psi` are
differentiable at `x` and `Psi` satisfies the Poisson equation `∇ · (∇Ψ) = ∇ · B'` at `x`, then
the corrected magnetic field `divCleanField B' (gradient Psi)` has zero divergence at `x`. -/
theorem div_divCleanField_eq_zero {B' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Psi : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hB' : DifferentiableAt ℝ B' x) (hPsi : DifferentiableAt ℝ (gradient Psi) x)
    (hpoisson :
      ∑ k : Fin d, fderiv ℝ (fun y ↦ gradient Psi y k) x (EuclideanSpace.single k 1) =
        ∑ k : Fin d, fderiv ℝ (fun y ↦ B' y k) x (EuclideanSpace.single k 1)) :
    ∑ k : Fin d,
      fderiv ℝ (fun y ↦ divCleanField B' (gradient Psi) y k) x (EuclideanSpace.single k 1) = 0 := by
  have hterm : ∀ k : Fin d,
      fderiv ℝ (fun y ↦ divCleanField B' (gradient Psi) y k) x (EuclideanSpace.single k 1) =
        fderiv ℝ (fun y ↦ B' y k) x (EuclideanSpace.single k 1) -
          fderiv ℝ (fun y ↦ gradient Psi y k) x (EuclideanSpace.single k 1) := fun k ↦ by
    have heq : (fun y ↦ divCleanField B' (gradient Psi) y k) =
        (fun y ↦ B' y k) - (fun y ↦ gradient Psi y k) := by ext y; simp
    have hdB : DifferentiableAt ℝ (fun y ↦ B' y k) x := (differentiableAt_coord k (B' x)).comp x hB'
    have hdP : DifferentiableAt ℝ (fun y ↦ gradient Psi y k) x :=
      (differentiableAt_coord k (gradient Psi x)).comp x hPsi
    rw [heq, fderiv_sub hdB hdP, sub_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, hpoisson, sub_self]

/-- Slip (impermeability) boundary momentum projection `m ↦ m - ⟪m, n⟫ n`. -/
def slipProj (n m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := m - ⟪m, n⟫ • n
theorem slipProj_def (n m : EuclideanSpace ℝ (Fin d)) : slipProj n m = m - ⟪m, n⟫ • n := by rfl
@[simp, grind =] theorem slipProj_apply (n m : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    slipProj n m i = m i - ⟪m, n⟫ * n i := by simp [slipProj_def]

/-- For any unit normal `‖n‖ = 1`, the projected momentum `slipProj n m` is orthogonal to `n`. -/
@[simp, grind =]
theorem inner_slipProj_unit_normal {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (m : EuclideanSpace ℝ (Fin d)) : ⟪slipProj n m, n⟫ = 0 := by
  rw [slipProj_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
    conj_trivial, mul_one, sub_self]

/-- For any unit normal `‖n‖ = 1`, the slip projection satisfies Pythagoras' identity
`‖slipProj n m‖² + ⟪m, n⟫² = ‖m‖²` and is norm-nonexpanding: `‖slipProj n m‖ ≤ ‖m‖`. -/
theorem norm_slipProj_le {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (m : EuclideanSpace ℝ (Fin d)) : ‖slipProj n m‖ ≤ ‖m‖ := by
  have hsq : ‖slipProj n m‖ ^ 2 + ⟪m, n⟫ ^ 2 = ‖m‖ ^ 2 := by
    rw [slipProj_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq n, hn, one_pow, real_inner_comm n m]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ⟪m, n⟫])

/-- Pointwise spatial divergence `∇ · B = ∑_k ∂_k B_k` of a vector field `B : ℝ^d → ℝ^d`. -/
def fieldDiv (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, fderiv ℝ (fun y ↦ B y k) x (EuclideanSpace.single k 1)
theorem fieldDiv_def (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    fieldDiv B = fun x ↦ ∑ k : Fin d, fderiv ℝ (fun y ↦ B y k) x (EuclideanSpace.single k 1) := by
  rfl
@[simp, grind =] theorem fieldDiv_apply (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fieldDiv B x = ∑ k : Fin d, fderiv ℝ (fun y ↦ B y k) x (EuclideanSpace.single k 1) := by rfl

/-- Out-of-plane vertical curl `(∇ × B)_z = ∂_x B_y - ∂_y B_x` of a planar magnetic field. -/
def planarCurlZ (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ B y 1) x (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun y ↦ B y 0) x (EuclideanSpace.single 1 1)
theorem planarCurlZ_def (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarCurlZ B = fun x ↦ fderiv ℝ (fun y ↦ B y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ B y 0) x (EuclideanSpace.single 1 1) := by rfl
@[simp, grind =] theorem planarCurlZ_apply (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurlZ B x = fderiv ℝ (fun y ↦ B y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ B y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- Weak `L²(Ω)` divergence projection predicate `(divBh, φ) = ∫_Ω (∇ · Bh) φ dx` for all `φ ∈ Xh`.
-/
def IsWeakDivProjection (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Xh : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (Bh : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (divBh : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  divBh ∈ Xh ∧ ∀ φ ∈ Xh, ∫ x in Ω, divBh x * φ x ∂volume = ∫ x in Ω, fieldDiv Bh x * φ x ∂volume
@[simp, grind =] theorem isWeakDivProjection_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Xh : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (Bh : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (divBh : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakDivProjection Ω Xh Bh divBh ↔ divBh ∈ Xh ∧
      ∀ φ ∈ Xh, ∫ x in Ω, divBh x * φ x ∂volume = ∫ x in Ω, fieldDiv Bh x * φ x ∂volume := Iff.rfl

/-- Relative magnetic divergence error norm
`δ = √(∫_Ω (div B_h)² dx) / √(∫_Ω ((∇ × B_h)_z)² dx)` on a planar domain `Ω ⊆ ℝ²`. -/
def relativeDivErrorNorm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (divBh : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Bh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (∫ x in Ω, (divBh x) ^ 2 ∂volume) /
    Real.sqrt (∫ x in Ω, (planarCurlZ Bh x) ^ 2 ∂volume)
theorem relativeDivErrorNorm_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (divBh : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Bh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    relativeDivErrorNorm Ω divBh Bh = Real.sqrt (∫ x in Ω, (divBh x) ^ 2 ∂volume) /
      Real.sqrt (∫ x in Ω, (planarCurlZ Bh x) ^ 2 ∂volume) := by rfl

/-- Nonnegativity of `relativeDivErrorNorm Ω divBh Bh`. -/
theorem relativeDivErrorNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (divBh : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Bh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ relativeDivErrorNorm Ω divBh Bh := by
  rw [relativeDivErrorNorm_def]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact vanishing characterization of `relativeDivErrorNorm` when `∫_Ω ((∇ × B_h)_z)² dx > 0`. -/
theorem relativeDivErrorNorm_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {divBh : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Bh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hcurl : 0 < ∫ x in Ω, (planarCurlZ Bh x) ^ 2 ∂volume) :
    relativeDivErrorNorm Ω divBh Bh = 0 ↔ ∫ x in Ω, (divBh x) ^ 2 ∂volume = 0 := by
  have hd_nn : 0 ≤ ∫ x in Ω, (divBh x) ^ 2 ∂volume := integral_nonneg fun _ ↦ sq_nonneg _
  rw [relativeDivErrorNorm_def, div_eq_zero_iff]
  exact ⟨fun h ↦ (Real.sqrt_eq_zero hd_nn).mp (h.resolve_right (Real.sqrt_pos.mpr hcurl).ne'),
    fun h ↦ Or.inl (by rw [h, Real.sqrt_zero])⟩

/-- If `divBh ∈ Xh` is a weak `L²(Ω)` divergence projection of a divergence-free field `Bh` on `Ω`,
then `∫_Ω (divBh x)² dx = 0` and `relativeDivErrorNorm Ω divBh Bh = 0`. -/
theorem relativeDivErrorNorm_eq_zero_of_fieldDiv_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Xh : Set (EuclideanSpace ℝ (Fin 2) → ℝ)}
    {Bh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {divBh : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : MeasurableSet Ω)
    (hproj : IsWeakDivProjection Ω Xh Bh divBh) (hdiv : ∀ x ∈ Ω, fieldDiv Bh x = 0) :
    ∫ x in Ω, (divBh x) ^ 2 ∂volume = 0 ∧ relativeDivErrorNorm Ω divBh Bh = 0 := by
  have hsq : ∫ x in Ω, (divBh x) ^ 2 ∂volume = 0 := by
    have heq : (fun x ↦ (divBh x) ^ 2) = fun x ↦ divBh x * divBh x := by ext x; exact sq (divBh x)
    rw [heq, hproj.2 divBh hproj.1, setIntegral_congr_fun hΩ fun x hx ↦
      show fieldDiv Bh x * divBh x = (0 : ℝ) by rw [hdiv x hx, zero_mul], integral_zero]
  exact ⟨hsq, by rw [relativeDivErrorNorm_def, hsq, Real.sqrt_zero, zero_div]⟩

/-- Field-based Schlieren density-gradient gray-scale intensity
`σ(x) = exp(-ζ ‖∇ρ_h(x)‖ / sup_{y ∈ Ω} ‖∇ρ_h(y)‖)` on a spatial domain `Ω ⊆ ℝ^d`. -/
def schlierenIndicator (Ω : Set (EuclideanSpace ℝ (Fin d))) (ζ : ℝ)
    (gradRho : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-ζ * ‖gradRho x‖ / sSup ((fun y ↦ ‖gradRho y‖) '' Ω))
theorem schlierenIndicator_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ζ : ℝ)
    (gradRho : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    schlierenIndicator Ω ζ gradRho =
      fun x ↦ Real.exp (-ζ * ‖gradRho x‖ / sSup ((fun y ↦ ‖gradRho y‖) '' Ω)) := by rfl
@[simp, grind =] theorem schlierenIndicator_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (ζ : ℝ)
    (gradRho : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    schlierenIndicator Ω ζ gradRho x =
      Real.exp (-ζ * ‖gradRho x‖ / sSup ((fun y ↦ ‖gradRho y‖) '' Ω)) := by rfl

/-- On any compact domain `Ω` where `gradRho` is continuous and not identically zero, for `ζ ≥ 0`,
the maximum gradient norm is strictly positive and `schlierenIndicator Ω ζ gradRho x ∈ (0, 1]`. -/
theorem schlierenIndicator_mem_Ioc {Ω : Set (EuclideanSpace ℝ (Fin d))} {ζ : ℝ}
    {gradRho : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsCompact Ω) (hcont : ContinuousOn gradRho Ω)
    (hgrad : ∃ y ∈ Ω, gradRho y ≠ 0) (hζ : 0 ≤ ζ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < sSup ((fun y ↦ ‖gradRho y‖) '' Ω) ∧ schlierenIndicator Ω ζ gradRho x ∈ Set.Ioc 0 1 := by
  obtain ⟨y₀, hy₀, hne⟩ := hgrad
  have hbdd : BddAbove ((fun y ↦ ‖gradRho y‖) '' Ω) := hΩ.bddAbove_image hcont.norm
  have hpos : 0 < sSup ((fun y ↦ ‖gradRho y‖) '' Ω) :=
    (norm_pos_iff.mpr hne).trans_le (le_csSup hbdd (Set.mem_image_of_mem _ hy₀))
  refine ⟨hpos, Real.exp_pos _, ?_⟩
  rw [schlierenIndicator_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ) (norm_nonneg _)) hpos.le

/-- At any point `x₀ ∈ Ω` attaining the maximum gradient norm on a compact domain `Ω` with
nonvanishing gradient, `schlierenIndicator Ω ζ gradRho x₀ = exp(-ζ)`. -/
theorem schlierenIndicator_eq_exp_neg_of_isMaxOn {Ω : Set (EuclideanSpace ℝ (Fin d))} (ζ : ℝ)
    {gradRho : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Ω) (hne : gradRho x₀ ≠ 0) (hmax : ∀ y ∈ Ω, ‖gradRho y‖ ≤ ‖gradRho x₀‖) :
    schlierenIndicator Ω ζ gradRho x₀ = Real.exp (-ζ) := by
  have hsup : sSup ((fun y ↦ ‖gradRho y‖) '' Ω) = ‖gradRho x₀‖ :=
    le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem _ hx₀⟩ fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hmax y hy)
      (le_csSup ⟨‖gradRho x₀‖, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hmax y hy⟩ (Set.mem_image_of_mem _ hx₀))
  have hpos : 0 < ‖gradRho x₀‖ := norm_pos_iff.mpr hne
  rw [schlierenIndicator_apply, hsup, mul_div_cancel_right₀ (-ζ) hpos.ne']

end Projections

/-! ### 4. Benchmark Initial Data and Divergence-Free Profiles -/

section Benchmarks

private theorem fderiv_single_eq_of_hasDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {k : Fin d} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single k 1)) v 0) :
    fderiv ℝ f x (EuclideanSpace.single k 1) = v := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : ℝ) hline).unique hd

/-- Smooth isentropic MHD vortex perturbation profile at `(t, x)` with vortex strength `μ` and
background state `(ρ₀, u₀, p₀, B₀) = (1, (1, 1), 0, (0.1, 0.1))`. -/
def smoothVortexProfile (μ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  let r1 := x 0 - t
  let r2 := x 1 - t
  let rSq := r1 ^ 2 + r2 ^ 2
  let eFac := Real.exp ((1 - rSq) / 2)
  let rotVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r2, r1]
  (1, WithLp.toLp 2 ![(1 : ℝ), 1] + (μ / (Real.pi * Real.sqrt 2) * eFac) • rotVec,
    -(μ ^ 2 * (1 + rSq) * Real.exp (1 - rSq)) / (8 * Real.pi ^ 2),
    WithLp.toLp 2 ![(0.1 : ℝ), 0.1] + (μ * eFac / (2 * Real.pi)) • rotVec)

theorem smoothVortexProfile_def (μ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothVortexProfile μ t x =
      let r1 := x 0 - t
      let r2 := x 1 - t
      let rSq := r1 ^ 2 + r2 ^ 2
      let eFac := Real.exp ((1 - rSq) / 2)
      let rotVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r2, r1]
      (1, WithLp.toLp 2 ![(1 : ℝ), 1] + (μ / (Real.pi * Real.sqrt 2) * eFac) • rotVec,
        -(μ ^ 2 * (1 + rSq) * Real.exp (1 - rSq)) / (8 * Real.pi ^ 2),
        WithLp.toLp 2 ![(0.1 : ℝ), 0.1] + (μ * eFac / (2 * Real.pi)) • rotVec) := by rfl

/-- Exact divergence-free property `∂_x B_x + ∂_y B_y = 0` of the smooth MHD vortex magnetic field
for all vortex strengths `μ`, times `t`, and points `x`. -/
theorem div_smoothVortexB_eq_zero (μ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (smoothVortexProfile μ t y).2.2.2 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ (smoothVortexProfile μ t y).2.2.2 1) x (EuclideanSpace.single 1 1) = 0 := by
  let r1 := x 0 - t; let r2 := x 1 - t
  have hc0 := differentiableAt_coord 0 x; have hc1 := differentiableAt_coord 1 x
  have hd0 : DifferentiableAt ℝ (fun y ↦ (smoothVortexProfile μ t y).2.2.2 0) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (smoothVortexProfile μ t y).2.2.2 0) =
        fun y ↦ (0.1 : ℝ) + μ * Real.exp ((1 - ((y 0 - t) ^ 2 + (y 1 - t) ^ 2)) / 2) /
          (2 * Real.pi) * (-(y 1 - t)) := by ext y; simp [smoothVortexProfile]
    rw [heq]; simp_rw [div_eq_mul_inv]; fun_prop
  have hd1 : DifferentiableAt ℝ (fun y ↦ (smoothVortexProfile μ t y).2.2.2 1) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (smoothVortexProfile μ t y).2.2.2 1) =
        fun y ↦ (0.1 : ℝ) + μ * Real.exp ((1 - ((y 0 - t) ^ 2 + (y 1 - t) ^ 2)) / 2) /
          (2 * Real.pi) * (y 0 - t) := by ext y; simp [smoothVortexProfile]
    rw [heq]; simp_rw [div_eq_mul_inv]; fun_prop
  have h0 : HasDerivAt
      (fun s : ℝ ↦ (smoothVortexProfile μ t (x + s • EuclideanSpace.single 0 1)).2.2.2 0)
      (μ * (Real.exp ((1 - ((r1 + 0) ^ 2 + r2 ^ 2)) / 2) * (-(2 * (r1 + 0) * 1) / 2)) /
        (2 * Real.pi) * (-r2)) 0 := by
    have heq : (fun s : ℝ ↦ (smoothVortexProfile μ t (x + s • EuclideanSpace.single 0 1)).2.2.2 0) =
        fun s ↦ (0.1 : ℝ) +
          μ * Real.exp ((1 - ((r1 + s) ^ 2 + r2 ^ 2)) / 2) / (2 * Real.pi) * (-r2) := by
      ext s; simp [smoothVortexProfile, r1, r2, add_sub_right_comm]
    have hs : HasDerivAt (fun s : ℝ ↦ (r1 + s) ^ 2 + r2 ^ 2) (2 * (r1 + 0) * 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add r1).pow 2).add_const (r2 ^ 2)
    rw [heq]
    exact (((((hs.const_sub 1).div_const 2).exp.const_mul μ).div_const
      (2 * Real.pi)).mul_const (-r2)).const_add 0.1
  have h1 : HasDerivAt
      (fun s : ℝ ↦ (smoothVortexProfile μ t (x + s • EuclideanSpace.single 1 1)).2.2.2 1)
      (μ * (Real.exp ((1 - (r1 ^ 2 + (r2 + 0) ^ 2)) / 2) * (-(2 * (r2 + 0) * 1) / 2)) /
        (2 * Real.pi) * r1) 0 := by
    have heq : (fun s : ℝ ↦ (smoothVortexProfile μ t (x + s • EuclideanSpace.single 1 1)).2.2.2 1) =
        fun s ↦ (0.1 : ℝ) +
          μ * Real.exp ((1 - (r1 ^ 2 + (r2 + s) ^ 2)) / 2) / (2 * Real.pi) * r1 := by
      ext s; simp [smoothVortexProfile, r1, r2, add_sub_right_comm]
    have hs : HasDerivAt (fun s : ℝ ↦ r1 ^ 2 + (r2 + s) ^ 2) (2 * (r2 + 0) * 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add r2).pow 2).const_add (r1 ^ 2)
    rw [heq]
    exact (((((hs.const_sub 1).div_const 2).exp.const_mul μ).div_const
      (2 * Real.pi)).mul_const r1).const_add 0.1
  rw [fderiv_single_eq_of_hasDerivAt hd0 h0, fderiv_single_eq_of_hasDerivAt hd1 h1]
  simp only [add_zero]; ring

/-- Brio–Wu one-dimensional MHD shock-tube left primitive state `(ρ, u, p, B_x, B_y)`. -/
def brioWuLeft : ℝ × ℝ × ℝ × ℝ × ℝ := (1, 0, 1, 0.75, 1)
theorem brioWuLeft_def : brioWuLeft = (1, 0, 1, 0.75, 1) := by rfl

/-- Brio–Wu one-dimensional MHD shock-tube right primitive state `(ρ, u, p, B_x, B_y)`. -/
def brioWuRight : ℝ × ℝ × ℝ × ℝ × ℝ := (0.125, 0, 0.1, 0.75, -1)
theorem brioWuRight_def : brioWuRight = (0.125, 0, 0.1, 0.75, -1) := by rfl

/-- Orszag–Tang two-dimensional MHD vortex initial primitive profile `(ρ₀, u₀, p₀, B₀)` on
`[0, 1]²`. -/
def orszagTangInit (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((25 : ℝ) / (36 * Real.pi),
    WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 1), Real.sin (2 * Real.pi * x 0)],
    (5 : ℝ) / (12 * Real.pi),
    WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 1) / Real.sqrt (4 * Real.pi),
      Real.sin (4 * Real.pi * x 0) / Real.sqrt (4 * Real.pi)])
theorem orszagTangInit_def (x : EuclideanSpace ℝ (Fin 2)) :
    orszagTangInit x =
      ((25 : ℝ) / (36 * Real.pi),
        WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 1), Real.sin (2 * Real.pi * x 0)],
        (5 : ℝ) / (12 * Real.pi),
        WithLp.toLp 2 ![-Real.sin (2 * Real.pi * x 1) / Real.sqrt (4 * Real.pi),
          Real.sin (4 * Real.pi * x 0) / Real.sqrt (4 * Real.pi)]) := by rfl

/-- Exact divergence-free property `∂_x B_{0,x} + ∂_y B_{0,y} = 0` of the Orszag–Tang initial
magnetic field. -/
theorem div_orszagTangInitB_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (orszagTangInit y).2.2.2 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ (orszagTangInit y).2.2.2 1) x (EuclideanSpace.single 1 1) = 0 := by
  have hc0 := differentiableAt_coord 0 x; have hc1 := differentiableAt_coord 1 x
  have h0 : HasDerivAt (fun s : ℝ ↦ (orszagTangInit (x + s • EuclideanSpace.single 0 1)).2.2.2 0)
      0 0 := by
    have heq : (fun s : ℝ ↦ (orszagTangInit (x + s • EuclideanSpace.single 0 1)).2.2.2 0) =
        fun _ ↦ -Real.sin (2 * Real.pi * x 1) / Real.sqrt (4 * Real.pi) := by
      ext s; simp [orszagTangInit]
    rw [heq]; exact hasDerivAt_const 0 _
  have h1 : HasDerivAt (fun s : ℝ ↦ (orszagTangInit (x + s • EuclideanSpace.single 1 1)).2.2.2 1)
      0 0 := by
    have heq : (fun s : ℝ ↦ (orszagTangInit (x + s • EuclideanSpace.single 1 1)).2.2.2 1) =
        fun _ ↦ Real.sin (4 * Real.pi * x 0) / Real.sqrt (4 * Real.pi) := by
      ext s; simp [orszagTangInit]
    rw [heq]; exact hasDerivAt_const 0 _
  have hd0 : DifferentiableAt ℝ (fun y ↦ (orszagTangInit y).2.2.2 0) x := by
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -Real.sin (2 * Real.pi * y 1) / Real.sqrt (4 * Real.pi)) x
    simp_rw [div_eq_mul_inv]; fun_prop
  have hd1 : DifferentiableAt ℝ (fun y ↦ (orszagTangInit y).2.2.2 1) x := by
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (4 * Real.pi * y 0) / Real.sqrt (4 * Real.pi)) x
    simp_rw [div_eq_mul_inv]; fun_prop
  rw [fderiv_single_eq_of_hasDerivAt hd0 h0, fderiv_single_eq_of_hasDerivAt hd1 h1, add_zero]

/-- Kelvin–Helmholtz shear-layer initial primitive profile `(ρ₀, u₀, p₀, B₀)` on `[-0.5, 0.5]²`
with horizontal magnetic component `bx`. -/
def kelvinHelmholtzInit (bx : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  if |x 1| ≤ 0.25 then (2, WithLp.toLp 2 ![(0.5 : ℝ), 0], 2.5, WithLp.toLp 2 ![bx, 0])
  else (1, WithLp.toLp 2 ![(-0.5 : ℝ), 0], 2.5, WithLp.toLp 2 ![bx, 0])
theorem kelvinHelmholtzInit_def (bx : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kelvinHelmholtzInit bx x =
      if |x 1| ≤ 0.25 then (2, WithLp.toLp 2 ![(0.5 : ℝ), 0], 2.5, WithLp.toLp 2 ![bx, 0])
      else (1, WithLp.toLp 2 ![(-0.5 : ℝ), 0], 2.5, WithLp.toLp 2 ![bx, 0]) := by rfl

/-- The Kelvin–Helmholtz initial magnetic field `(b_x, 0)` is constant and divergence-free. -/
theorem div_kelvinHelmholtzInitB_eq_zero (bx : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (kelvinHelmholtzInit bx y).2.2.2 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ (kelvinHelmholtzInit bx y).2.2.2 1) x (EuclideanSpace.single 1 1) = 0 := by
  have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (kelvinHelmholtzInit bx y).2.2.2 0) =
      fun _ ↦ bx := by ext y; rw [kelvinHelmholtzInit]; split_ifs <;> simp
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (kelvinHelmholtzInit bx y).2.2.2 1) =
      fun _ ↦ (0 : ℝ) := by ext y; rw [kelvinHelmholtzInit]; split_ifs <;> simp
  rw [h0, h1]; simp

/-- Two-dimensional MHD blast wave initial primitive profile `(ρ₀, u₀, p₀, B₀)` with central
overpressure disk of radius `R`. -/
def mhdBlastInit (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  (1, 0, if ‖x‖ < R then (1000 : ℝ) else 0.1, WithLp.toLp 2 ![100 / Real.sqrt (4 * Real.pi), 0])
theorem mhdBlastInit_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mhdBlastInit R x =
      (1, 0, if ‖x‖ < R then (1000 : ℝ) else 0.1,
        WithLp.toLp 2 ![100 / Real.sqrt (4 * Real.pi), 0]) := by rfl

/-- The MHD blast wave initial magnetic field is constant and divergence-free. -/
theorem div_mhdBlastInitB_eq_zero (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (mhdBlastInit R y).2.2.2 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ (mhdBlastInit R y).2.2.2 1) x (EuclideanSpace.single 1 1) = 0 := by
  have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (mhdBlastInit R y).2.2.2 0) =
      fun _ ↦ 100 / Real.sqrt (4 * Real.pi) := by ext y; simp [mhdBlastInit]
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (mhdBlastInit R y).2.2.2 1) =
      fun _ ↦ (0 : ℝ) := by ext y; simp [mhdBlastInit]
  rw [h0, h1]; simp

/-- Supersonic plasma flow past a circular cylinder inflow primitive state `(ρ₀, u₀, p₀, B₀)` with
vertical magnetic field `byVal`. -/
def cylinderFlowInit (byVal : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  (1.4, WithLp.toLp 2 ![(1.4 : ℝ), 0], 1, WithLp.toLp 2 ![0, byVal])
theorem cylinderFlowInit_def (byVal : ℝ) :
    cylinderFlowInit byVal =
      (1.4, WithLp.toLp 2 ![(1.4 : ℝ), 0], 1, WithLp.toLp 2 ![0, byVal]) := by rfl

end Benchmarks

end

end Papers.arxiv_2404_09311
