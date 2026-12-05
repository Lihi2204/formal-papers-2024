module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres,
   "Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem",
   arXiv:2402.18081, https://arxiv.org/abs/2402.18081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, symmetries, normal-form equations, and theorems formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hill Restricted 4-Body Problem (HR4BP): Hamiltonian, Symmetries, and Triangular Equilibria

Lean 4 formalization of the dynamical model in Section 2.1 (`\label{sec:HR4BP}`, lines 172–210),
discrete Fourier rotation in Section 3.2 (lines 363–372), and single-impulsive lunar departure
cost in Section 4.3 (line 656) of Peterson, Brown, Jorba, and Scheeres,
*Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem*
(`arXiv:2402.18081`, `main.tex`).

## Main declarations

- **Hill variational orbit and HR4BP Hamiltonian**:
  `Papers.arxiv_2402_18081.hillVariationalXi`,
  `Papers.arxiv_2402_18081.hillVariationalEta`,
  `Papers.arxiv_2402_18081.hr4bpEarthPos`, `Papers.arxiv_2402_18081.hr4bpMoonPos`,
  `Papers.arxiv_2402_18081.IsHR4BPCollisionFree`,
  `Papers.arxiv_2402_18081.hr4bpPotential`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian`.
- **Legendre transform and Hamiltonian–Newtonian equivalence**:
  `Papers.arxiv_2402_18081.hr4bpMomentumEquiv`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian_eq_kinetic_sub_potential`,
  `Papers.arxiv_2402_18081.hr4bp_hamilton_iff_newtonian`.
- **Periodicity and discrete symmetries $S_y, S_z$**:
  `Papers.arxiv_2402_18081.hr4bpPotential_add_pi`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian_add_pi`,
  `Papers.arxiv_2402_18081.hr4bpReflectionY`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian_hr4bpReflectionY`,
  `Papers.arxiv_2402_18081.hr4bpReflectionZ`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian_hr4bpReflectionZ`,
  `Papers.arxiv_2402_18081.hr4bp_planar_invariant`.
- **CR3BP limit and triangular equilibria $L_{4,5}$**:
  `Papers.arxiv_2402_18081.cr3bpStandardHamiltonian`,
  `Papers.arxiv_2402_18081.hr4bpHamiltonian_cr3bp_tendsto`,
  `Papers.arxiv_2402_18081.hr4bpTriangularPointPos`,
  `Papers.arxiv_2402_18081.hr4bpTriangularPointState`,
  `Papers.arxiv_2402_18081.hamiltonianVectorField_cr3bp_triangularPoint`.
- **Discrete Fourier rotation and impulsive $\Delta V$**:
  `Papers.arxiv_2402_18081.discreteFourierRotation`,
  `Papers.arxiv_2402_18081.discreteFourierRotation_add`,
  `Papers.arxiv_2402_18081.impulsiveDeltaV`,
  `Papers.arxiv_2402_18081.impulsiveDeltaV_eq_sub_of_collinear`.

## Source correspondence

- Section 2.1 (`\label{sec:HR4BP}`, lines 172–210): Hill variational orbit
  Fourier series, HR4BP Hamiltonian and effective potential, conjugate momenta, equivalence of
  Hamiltonian and Newtonian equations of motion, $\pi$-periodicity ($\omega_S = 2$), symmetries
  $S_y$ and $S_z$, CR3BP limit $m \to 0$, and triangular points $L_{4,5}$.
- Section 3.2 (lines 363–372): discrete Fourier rotation operator $R_{-\rho}$ on a $(2N+1)$-node
  angle grid.
- Section 4.3 (line 656): single-impulsive lunar departure maneuver $\Delta V$.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Function TauCeti Topology
open scoped Gradient InnerProductSpace Real

namespace Papers.arxiv_2402_18081

/-! ### 1. Normalized Hill Variational Orbit Fourier Series -/

section HillVariationalOrbit

/-- Normalized horizontal Hill variational coordinate
$\bar{\xi}(\tau) = \sum_{n=1}^{\infty} (c_n + c_{-n}) \cos(2n\tau)$ where $c_k = a_k / a_0$. -/
noncomputable def hillVariationalXi (c : ℤ → ℝ) (τ : ℝ) : ℝ :=
  ∑' n : ℕ, (c (n + 1 : ℕ) + c (-(n + 1 : ℕ))) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * τ)

/-- Defining equality for `hillVariationalXi`. -/
theorem hillVariationalXi_def (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalXi c τ =
      ∑' n : ℕ, (c (n + 1 : ℕ) + c (-(n + 1 : ℕ))) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * τ) :=
  rfl

/-- Normalized vertical-in-plane Hill variational coordinate
$\bar{\eta}(\tau) = \sum_{n=1}^{\infty} (c_n - c_{-n}) \sin(2n\tau)$ where $c_k = a_k / a_0$. -/
noncomputable def hillVariationalEta (c : ℤ → ℝ) (τ : ℝ) : ℝ :=
  ∑' n : ℕ, (c (n + 1 : ℕ) - c (-(n + 1 : ℕ))) * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * τ)

/-- Defining equality for `hillVariationalEta`. -/
theorem hillVariationalEta_def (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalEta c τ =
      ∑' n : ℕ, (c (n + 1 : ℕ) - c (-(n + 1 : ℕ))) * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * τ) :=
  rfl

/-- $\pi$-periodicity of `hillVariationalXi` in $\tau$. -/
@[simp, grind =]
theorem hillVariationalXi_add_pi (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalXi c (τ + Real.pi) = hillVariationalXi c τ := by
  simp only [hillVariationalXi_def]
  congr 1; ext n
  have harg : 2 * ((n + 1 : ℕ) : ℝ) * (τ + Real.pi) =
      2 * ((n + 1 : ℕ) : ℝ) * τ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- $\pi$-periodicity of `hillVariationalEta` in $\tau$. -/
@[simp, grind =]
theorem hillVariationalEta_add_pi (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalEta c (τ + Real.pi) = hillVariationalEta c τ := by
  simp only [hillVariationalEta_def]
  congr 1; ext n
  have harg : 2 * ((n + 1 : ℕ) : ℝ) * (τ + Real.pi) =
      2 * ((n + 1 : ℕ) : ℝ) * τ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- Even parity $\bar{\xi}(-\tau) = \bar{\xi}(\tau)$ of the Hill variational $x$-series. -/
@[simp, grind =]
theorem hillVariationalXi_neg (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalXi c (-τ) = hillVariationalXi c τ := by
  simp only [hillVariationalXi_def, mul_neg, Real.cos_neg]

/-- Odd parity $\bar{\eta}(-\tau) = -\bar{\eta}(\tau)$ of the Hill variational $y$-series. -/
@[simp, grind =]
theorem hillVariationalEta_neg (c : ℤ → ℝ) (τ : ℝ) :
    hillVariationalEta c (-τ) = -hillVariationalEta c τ := by
  simp only [hillVariationalEta_def, mul_neg, Real.sin_neg, mul_neg, tsum_neg]

/-- At zero Fourier coefficients ($m \to 0$), `hillVariationalXi` vanishes identically. -/
@[simp, grind =]
theorem hillVariationalXi_zero (τ : ℝ) : hillVariationalXi 0 τ = 0 := by
  simp [hillVariationalXi_def]

/-- At zero Fourier coefficients ($m \to 0$), `hillVariationalEta` vanishes identically. -/
@[simp, grind =]
theorem hillVariationalEta_zero (τ : ℝ) : hillVariationalEta 0 τ = 0 := by
  simp [hillVariationalEta_def]

end HillVariationalOrbit

/-! ### 2. HR4BP Potential, Hamiltonian, and Conjugate Momenta -/

section HR4BPHamiltonian

/-- Position $(-\mu(1 + \bar{\xi}(\tau)), -\mu \bar{\eta}(\tau), 0)$ of the Earth in the HR4BP
rotating frame. -/
noncomputable def hr4bpEarthPos (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-μ * (1 + xi τ), -μ * eta τ, 0]

/-- Defining equality for `hr4bpEarthPos`. -/
theorem hr4bpEarthPos_def (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpEarthPos μ xi eta τ = !₂[-μ * (1 + xi τ), -μ * eta τ, 0] := rfl

@[simp, grind =]
theorem hr4bpEarthPos_zero (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpEarthPos μ xi eta τ 0 = -μ * (1 + xi τ) := rfl

@[simp, grind =]
theorem hr4bpEarthPos_one (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpEarthPos μ xi eta τ 1 = -μ * eta τ := rfl

@[simp, grind =]
theorem hr4bpEarthPos_two (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpEarthPos μ xi eta τ 2 = 0 := rfl

/-- Position $((1 - \mu)(1 + \bar{\xi}(\tau)), (1 - \mu)\bar{\eta}(\tau), 0)$ of the Moon in the
HR4BP rotating frame. -/
noncomputable def hr4bpMoonPos (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - μ) * (1 + xi τ), (1 - μ) * eta τ, 0]

/-- Defining equality for `hr4bpMoonPos`. -/
theorem hr4bpMoonPos_def (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpMoonPos μ xi eta τ = !₂[(1 - μ) * (1 + xi τ), (1 - μ) * eta τ, 0] := rfl

@[simp, grind =]
theorem hr4bpMoonPos_zero (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpMoonPos μ xi eta τ 0 = (1 - μ) * (1 + xi τ) := rfl

@[simp, grind =]
theorem hr4bpMoonPos_one (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpMoonPos μ xi eta τ 1 = (1 - μ) * eta τ := rfl

@[simp, grind =]
theorem hr4bpMoonPos_two (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpMoonPos μ xi eta τ 2 = 0 := rfl

/-- The Earth–Moon center of mass sits at the origin:
$(1 - \mu)\mathbf{r}_{1-\mu}(\tau) + \mu\mathbf{r}_{\mu}(\tau) = \mathbf{0}$. -/
theorem hr4bp_primary_barycenter (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    (1 - μ) • hr4bpEarthPos μ xi eta τ + μ • hr4bpMoonPos μ xi eta τ = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Relative Moon–Earth vector $\mathbf{r}_\mu(\tau) - \mathbf{r}_{1-\mu}(\tau) =
(1 + \bar{\xi}(\tau), \bar{\eta}(\tau), 0)$ following Hill's variational orbit. -/
theorem hr4bpMoonPos_sub_hr4bpEarthPos (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) :
    hr4bpMoonPos μ xi eta τ - hr4bpEarthPos μ xi eta τ = !₂[1 + xi τ, eta τ, 0] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Collision-free configuration predicate for the HR4BP: avoiding Earth and Moon at epoch $\tau$.
-/
def IsHR4BPCollisionFree (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  r ≠ hr4bpEarthPos μ xi eta τ ∧ r ≠ hr4bpMoonPos μ xi eta τ

/-- Defining equality for `IsHR4BPCollisionFree`. -/
theorem isHR4BPCollisionFree_def (μ : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    IsHR4BPCollisionFree μ xi eta τ r =
      (r ≠ hr4bpEarthPos μ xi eta τ ∧ r ≠ hr4bpMoonPos μ xi eta τ) := rfl

@[simp, grind =]
theorem isHR4BPCollisionFree_iff {μ : ℝ} {xi eta : ℝ → ℝ} {τ : ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} :
    IsHR4BPCollisionFree μ xi eta τ r ↔
      r ≠ hr4bpEarthPos μ xi eta τ ∧ r ≠ hr4bpMoonPos μ xi eta τ := Iff.rfl

/-- Effective time-periodic potential $V(x, y, z, \tau; \mu, m)$ of the HR4BP (`\label{sec:HR4BP}`,
lines 182–185), parameterized by the Hill scale factor `scale = m^2 / a_0(m)^3`. -/
noncomputable def hr4bpPotential (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
    (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 +
    (3 / 4 : ℝ) * m ^ 2 * ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) -
      2 * r 0 * r 1 * Real.sin (2 * τ)) +
    scale * ((1 - μ) / ‖r - hr4bpEarthPos μ xi eta τ‖ + μ / ‖r - hr4bpMoonPos μ xi eta τ‖)

/-- Defining equality for `hr4bpPotential`. -/
theorem hr4bpPotential_def (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ m scale xi eta τ r =
      (1 / 2 : ℝ) * (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (r 0 ^ 2 + r 1 ^ 2) -
        (1 / 2 : ℝ) * m ^ 2 * r 2 ^ 2 +
        (3 / 4 : ℝ) * m ^ 2 * ((r 0 ^ 2 - r 1 ^ 2) * Real.cos (2 * τ) -
          2 * r 0 * r 1 * Real.sin (2 * τ)) +
        scale * ((1 - μ) / ‖r - hr4bpEarthPos μ xi eta τ‖ +
          μ / ‖r - hr4bpMoonPos μ xi eta τ‖) := rfl

/-- Full time-dependent Hamiltonian $H(x, y, z, p_x, p_y, p_z, \tau; \mu, m)$ of the HR4BP
(`\label{eqn:H_HR4BP}`, line 179). -/
noncomputable def hr4bpHamiltonian (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
    (1 / 2 : ℝ) * (1 + m) ^ 2 * (qp.1 0 ^ 2 + qp.1 1 ^ 2) +
    (1 + m) * (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
    hr4bpPotential μ m scale xi eta τ qp.1

/-- Defining equality for `hr4bpHamiltonian`. -/
theorem hr4bpHamiltonian_def (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpHamiltonian μ m scale xi eta τ qp =
      (1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
        (1 / 2 : ℝ) * (1 + m) ^ 2 * (qp.1 0 ^ 2 + qp.1 1 ^ 2) +
        (1 + m) * (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
        hr4bpPotential μ m scale xi eta τ qp.1 := rfl

/-- Legendre transformation between configuration-velocity `(r, v)` and canonical phase space
`(r, p)` with $p_x = \dot{x} - (1+m)y$, $p_y = \dot{y} + (1+m)x$, $p_z = \dot{z}$ (line 177). -/
noncomputable def hr4bpMomentumEquiv (m : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun rv := (rv.1, !₂[rv.2 0 - (1 + m) * rv.1 1, rv.2 1 + (1 + m) * rv.1 0, rv.2 2])
  map_add' _ _ := by ext i : 2 <;> · fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i : 2 <;> · fin_cases i <;> simp <;> ring
  invFun qp := (qp.1, !₂[qp.2 0 + (1 + m) * qp.1 1, qp.2 1 - (1 + m) * qp.1 0, qp.2 2])
  left_inv _ := by ext i : 2 <;> · fin_cases i <;> simp
  right_inv _ := by ext i : 2 <;> · fin_cases i <;> simp

/-- Defining equality for `hr4bpMomentumEquiv`. -/
theorem hr4bpMomentumEquiv_def (m : ℝ)
    (rv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpMomentumEquiv m rv =
      (rv.1, !₂[rv.2 0 - (1 + m) * rv.1 1, rv.2 1 + (1 + m) * rv.1 0, rv.2 2]) := rfl

@[simp, grind =]
theorem hr4bpMomentumEquiv_fst (m : ℝ)
    (rv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (hr4bpMomentumEquiv m rv).1 = rv.1 := rfl

@[simp, grind =]
theorem hr4bpMomentumEquiv_symm_apply (m : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (hr4bpMomentumEquiv m).symm qp =
      (qp.1, !₂[qp.2 0 + (1 + m) * qp.1 1, qp.2 1 - (1 + m) * qp.1 0, qp.2 2]) := rfl

/-- Jacobi-energy identity: under $p_x = \dot{x} - (1+m)y$, $p_y = \dot{y} + (1+m)x$,
$p_z = \dot{z}$, `hr4bpHamiltonian` equals
$\frac{1}{2} \|\dot{\mathbf{r}}\|^2 - V(\mathbf{r}, \tau)$. -/
theorem hr4bpHamiltonian_eq_kinetic_sub_potential (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    hr4bpHamiltonian μ m scale xi eta τ (hr4bpMomentumEquiv m (r, v)) =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - hr4bpPotential μ m scale xi eta τ r := by
  rw [hr4bpHamiltonian_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [hr4bpMomentumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  ring

/-- **Equivalence of the Hamiltonian and Newtonian HR4BP equations of motion** (Eqs. 1–2,
lines 179–201): a curve `r` with velocity `v = ṙ` and canonical momentum
`p = (hr4bpMomentumEquiv m (r, v)).2` is an integral curve of
`stdSymplecticForm.hamiltonianVectorField (hr4bpHamiltonian μ m scale xi eta τ)` if and only if
$\ddot{x} - 2(1+m)\dot{y} = V_x$, $\ddot{y} + 2(1+m)\dot{x} = V_y$, and $\ddot{z} = V_z$. -/
theorem hr4bp_hamilton_iff_newtonian {μ m scale : ℝ} {xi eta : ℝ → ℝ}
    {r v a : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hr : HasDerivAt r (v τ) τ) (hv : HasDerivAt v (a τ) τ)
    (hV : DifferentiableAt ℝ (hr4bpPotential μ m scale xi eta τ) (r τ)) :
    HasDerivAt (fun t ↦ hr4bpMomentumEquiv m (r t, v t))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
          (hr4bpHamiltonian μ m scale xi eta τ) (hr4bpMomentumEquiv m (r τ, v τ))) τ ↔
      a τ 0 - 2 * (1 + m) * v τ 1 = ∇ (hr4bpPotential μ m scale xi eta τ) (r τ) 0 ∧
      a τ 1 + 2 * (1 + m) * v τ 0 = ∇ (hr4bpPotential μ m scale xi eta τ) (r τ) 1 ∧
      a τ 2 = ∇ (hr4bpPotential μ m scale xi eta τ) (r τ) 2 := by
  let V := hr4bpPotential μ m scale xi eta τ
  let H := hr4bpHamiltonian μ m scale xi eta τ
  let qp : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ hr4bpMomentumEquiv m (r t, v t)
  have hH_fd : HasFDerivAt H
      (((((1 + m) ^ 2 * r τ 0 - (1 + m) * (qp τ).2 1 - ∇ V (r τ) 0) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          ((1 + m) ^ 2 * r τ 1 + (1 + m) * (qp τ).2 0 - ∇ V (r τ) 1) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          (-∇ V (r τ) 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ _)) +
       ((((qp τ).2 0 + (1 + m) * r τ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          ((qp τ).2 1 - (1 + m) * r τ 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          (qp τ).2 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ _ _))) (qp τ) := by
    have hq0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)) (qp τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp (qp τ) hasFDerivAt_fst
    have hq1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)) (qp τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (qp τ) hasFDerivAt_fst
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) (qp τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp (qp τ) hasFDerivAt_snd
    have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) (qp τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (qp τ) hasFDerivAt_snd
    have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) (qp τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (qp τ) hasFDerivAt_snd
    have hg : HasFDerivAt V (innerSL ℝ (∇ V (r τ))) (qp τ).1 := by
      refine hV.hasFDerivAt.congr_fderiv ?_
      ext w
      simp [gradient, V]
    have hV_comp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ V z.1)
        ((innerSL ℝ (∇ V (r τ))).comp (ContinuousLinearMap.fst ℝ _ _)) (qp τ) :=
      hg.comp (qp τ)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)))
    have hquad := (((((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2)).const_mul (1 / 2 : ℝ)).add
      (((hq0.pow 2).add (hq1.pow 2)).const_mul ((1 / 2 : ℝ) * (1 + m) ^ 2))).add
      (((hq1.mul hp0).sub (hq0.mul hp1)).const_mul (1 + m))
    refine (hquad.sub hV_comp).congr_fderiv ?_
    ext w
    · have hf : fderiv ℝ V (r τ) = innerSL ℝ (∇ V (r τ)) := hg.fderiv
      simp only [Fin.isValue, one_div, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        smul_add, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.smul_comp, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_snd', PiLp.proj_apply, PiLp.zero_apply, smul_eq_mul,
        mul_zero, add_zero, ContinuousLinearMap.coe_fst', zero_add, coe_innerSL_apply,
        inner_gradient_left, neg_smul, ContinuousLinearMap.neg_comp, neg_apply,
        qp, hr4bpMomentumEquiv_fst]
      rw [hf, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    · simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, qp, hr4bpMomentumEquiv_fst]
      ring
  have hX : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      H (qp τ) =
      (!₂[(qp τ).2 0 + (1 + m) * r τ 1, (qp τ).2 1 - (1 + m) * r τ 0, (qp τ).2 2],
       !₂[-((1 + m) ^ 2 * r τ 0 - (1 + m) * (qp τ).2 1 - ∇ V (r τ) 0),
          -((1 + m) ^ 2 * r τ 1 + (1 + m) * (qp τ).2 0 - ∇ V (r τ) 1),
          ∇ V (r τ) 2]) := by
    rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hH_fd.fderiv]
    intro w
    rw [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hr0 : HasDerivAt (fun t ↦ r t 0) (v τ 0) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hr
  have hr1 : HasDerivAt (fun t ↦ r t 1) (v τ 1) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hr
  have hv0 : HasDerivAt (fun t ↦ v t 0) (a τ 0) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hv
  have hv1 : HasDerivAt (fun t ↦ v t 1) (a τ 1) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hv
  have hv2 : HasDerivAt (fun t ↦ v t 2) (a τ 2) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hv
  have hp_deriv : HasDerivAt (fun t ↦ (qp t).2)
      !₂[a τ 0 - (1 + m) * v τ 1, a τ 1 + (1 + m) * v τ 0, a τ 2] τ := by
    have h0' : HasDerivAt (fun t ↦ (qp t).2 0) (a τ 0 - (1 + m) * v τ 1) τ := by
      convert hv0.sub (hr1.const_mul (1 + m)) using 1
      ext t; simp [qp, hr4bpMomentumEquiv]
    have h1' : HasDerivAt (fun t ↦ (qp t).2 1) (a τ 1 + (1 + m) * v τ 0) τ := by
      convert hv1.add (hr0.const_mul (1 + m)) using 1
      ext t; simp [qp, hr4bpMomentumEquiv]
    have h2' : HasDerivAt (fun t ↦ (qp t).2 2) (a τ 2) τ := by
      convert hv2 using 1
      ext t; simp [qp, hr4bpMomentumEquiv]
    have hsum := (h0'.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
      ((h1'.smul_const (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))).add
       (h2'.smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))))
    convert hsum using 1
    · ext t i; fin_cases i <;> simp
    · apply PiLp.ext; intro i; fin_cases i <;> simp
  constructor
  · intro hqp
    have hp_eq := (hasFDerivAt_snd.comp_hasDerivAt τ hqp).unique hp_deriv
    rw [hX, ContinuousLinearMap.coe_snd'] at hp_eq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hp_eq
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hp_eq
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hp_eq
    simp only [qp, hr4bpMomentumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hn0, hn1, hn2⟩
    have hr_part : HasDerivAt (fun t ↦ (qp t).1)
        !₂[(qp τ).2 0 + (1 + m) * r τ 1, (qp τ).2 1 - (1 + m) * r τ 0, (qp τ).2 2] τ := by
      have hv_eq : !₂[(qp τ).2 0 + (1 + m) * r τ 1, (qp τ).2 1 - (1 + m) * r τ 0,
          (qp τ).2 2] = v τ := by
        ext i; fin_cases i <;> simp [qp, hr4bpMomentumEquiv]
      simpa [qp, hv_eq] using hr
    have hp_part : HasDerivAt (fun t ↦ (qp t).2)
        !₂[-((1 + m) ^ 2 * r τ 0 - (1 + m) * (qp τ).2 1 - ∇ V (r τ) 0),
           -((1 + m) ^ 2 * r τ 1 + (1 + m) * (qp τ).2 0 - ∇ V (r τ) 1),
           ∇ V (r τ) 2] τ := by
      have ha_eq :
          !₂[-((1 + m) ^ 2 * r τ 0 - (1 + m) * (qp τ).2 1 - ∇ V (r τ) 0),
             -((1 + m) ^ 2 * r τ 1 + (1 + m) * (qp τ).2 0 - ∇ V (r τ) 1),
             ∇ V (r τ) 2] =
          !₂[a τ 0 - (1 + m) * v τ 1, a τ 1 + (1 + m) * v τ 0, a τ 2] := by
        ext i; fin_cases i <;> simp [qp, hr4bpMomentumEquiv] <;> linarith
      rwa [ha_eq]
    have hprod : HasDerivAt (fun t ↦ qp t)
        (!₂[(qp τ).2 0 + (1 + m) * r τ 1, (qp τ).2 1 - (1 + m) * r τ 0, (qp τ).2 2],
         !₂[-((1 + m) ^ 2 * r τ 0 - (1 + m) * (qp τ).2 1 - ∇ V (r τ) 0),
            -((1 + m) ^ 2 * r τ 1 + (1 + m) * (qp τ).2 0 - ∇ V (r τ) 1),
            ∇ V (r τ) 2]) τ := by
      convert (hr_part.hasFDerivAt.prodMk hp_part.hasFDerivAt).hasDerivAt using 1
      ext i : 2
      · fin_cases i <;> simp
      · fin_cases i <;> simp
    rw [← hX] at hprod
    exact hprod

end HR4BPHamiltonian

/-! ### 3. $\pi$-Periodicity and Discrete Symmetries $S_y, S_z$ -/

section HR4BPSymmetries

/-- If the Hill variational orbit functions $\bar{\xi}, \bar{\eta}$ are $\pi$-periodic, then
`hr4bpPotential` is $\pi$-periodic in $\tau$ ($\omega_S = 2$, $T = 2\pi / \omega_S = \pi$). -/
theorem hr4bpPotential_add_pi (μ m scale : ℝ) {xi eta : ℝ → ℝ}
    (hxi : ∀ τ, xi (τ + Real.pi) = xi τ) (heta : ∀ τ, eta (τ + Real.pi) = eta τ)
    (τ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpPotential μ m scale xi eta (τ + Real.pi) r = hr4bpPotential μ m scale xi eta τ r := by
  have h2 : 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi := by ring
  have hE : hr4bpEarthPos μ xi eta (τ + Real.pi) = hr4bpEarthPos μ xi eta τ := by
    ext i; fin_cases i <;> simp [hr4bpEarthPos, hxi τ, heta τ]
  have hM : hr4bpMoonPos μ xi eta (τ + Real.pi) = hr4bpMoonPos μ xi eta τ := by
    ext i; fin_cases i <;> simp [hr4bpMoonPos, hxi τ, heta τ]
  simp only [hr4bpPotential_def, h2, Real.cos_add_two_pi, Real.sin_add_two_pi, hE, hM]

/-- If $\bar{\xi}, \bar{\eta}$ are $\pi$-periodic, then `hr4bpHamiltonian` is $\pi$-periodic in
$\tau$. -/
theorem hr4bpHamiltonian_add_pi (μ m scale : ℝ) {xi eta : ℝ → ℝ}
    (hxi : ∀ τ, xi (τ + Real.pi) = xi τ) (heta : ∀ τ, eta (τ + Real.pi) = eta τ)
    (τ : ℝ) (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpHamiltonian μ m scale xi eta (τ + Real.pi) qp =
      hr4bpHamiltonian μ m scale xi eta τ qp := by
  simp only [hr4bpHamiltonian_def, hr4bpPotential_add_pi μ m scale hxi heta τ qp.1]

/-- Canonical reflection $S_y^{\mathrm{ham}} : (x, y, z, p_x, p_y, p_z) \mapsto
(x, -y, z, -p_x, p_y, -p_z)$ corresponding to $S_y$ in Eq. 3 (line 206). -/
noncomputable def hr4bpReflectionY :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun qp := (!₂[qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, qp.2 1, -qp.2 2])
  map_add' _ _ := by ext i : 2 <;> · fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i : 2 <;> · fin_cases i <;> simp
  invFun qp := (!₂[qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, qp.2 1, -qp.2 2])
  left_inv _ := by ext i : 2 <;> · fin_cases i <;> simp
  right_inv _ := by ext i : 2 <;> · fin_cases i <;> simp

/-- Defining equality for `hr4bpReflectionY`. -/
theorem hr4bpReflectionY_def (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpReflectionY qp = (!₂[qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, qp.2 1, -qp.2 2]) := rfl

@[simp, grind =]
theorem hr4bpReflectionY_symm : hr4bpReflectionY.symm = hr4bpReflectionY := rfl

@[simp, grind =]
theorem hr4bpReflectionY_involutive (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpReflectionY (hr4bpReflectionY qp) = qp := hr4bpReflectionY.left_inv qp

/-- $S_y^{\mathrm{ham}}$ is anti-symplectic ($\omega(S_y u, S_y w) = -\omega(u, w)$), reflecting
the accompanying time reversal $\tau \mapsto -\tau$. -/
@[grind =]
theorem stdSymplecticForm_hr4bpReflectionY
    (u w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.stdSymplecticForm (hr4bpReflectionY u) (hr4bpReflectionY w) =
      -TauCeti.stdSymplecticForm u w := by
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [hr4bpReflectionY]; ring

/-- Invariance of `hr4bpHamiltonian` under $(q, p, \tau) \mapsto (S_y^{\mathrm{ham}}(q, p), -\tau)$
whenever $\bar{\xi}(-\tau) = \bar{\xi}(\tau)$ and $\bar{\eta}(-\tau) = -\bar{\eta}(\tau)$. -/
theorem hr4bpHamiltonian_hr4bpReflectionY (μ m scale : ℝ) {xi eta : ℝ → ℝ}
    (hxi : ∀ τ, xi (-τ) = xi τ) (heta : ∀ τ, eta (-τ) = -eta τ) (τ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpHamiltonian μ m scale xi eta (-τ) (hr4bpReflectionY qp) =
      hr4bpHamiltonian μ m scale xi eta τ qp := by
  have hE : ‖(hr4bpReflectionY qp).1 - hr4bpEarthPos μ xi eta (-τ)‖ =
      ‖qp.1 - hr4bpEarthPos μ xi eta τ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [hr4bpReflectionY, hr4bpEarthPos, hxi τ, heta τ]; ring
  have hM : ‖(hr4bpReflectionY qp).1 - hr4bpMoonPos μ xi eta (-τ)‖ =
      ‖qp.1 - hr4bpMoonPos μ xi eta τ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [hr4bpReflectionY, hr4bpMoonPos, hxi τ, heta τ]; ring
  have h2 : 2 * (-τ) = -(2 * τ) := by ring
  simp only [hr4bpHamiltonian_def, hr4bpPotential_def, hE, hM, h2, Real.cos_neg, Real.sin_neg]
  simp only [hr4bpReflectionY, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Canonical reflection $S_z^{\mathrm{ham}} : (x, y, z, p_x, p_y, p_z) \mapsto
(x, y, -z, p_x, p_y, -p_z)$ across the Earth–Moon orbital plane (Eq. 4, line 207). -/
noncomputable def hr4bpReflectionZ :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun qp := (!₂[qp.1 0, qp.1 1, -qp.1 2], !₂[qp.2 0, qp.2 1, -qp.2 2])
  map_add' _ _ := by ext i : 2 <;> fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i : 2 <;> · fin_cases i <;> simp
  invFun qp := (!₂[qp.1 0, qp.1 1, -qp.1 2], !₂[qp.2 0, qp.2 1, -qp.2 2])
  left_inv _ := by ext i : 2 <;> · fin_cases i <;> simp
  right_inv _ := by ext i : 2 <;> · fin_cases i <;> simp

/-- Defining equality for `hr4bpReflectionZ`. -/
theorem hr4bpReflectionZ_def (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpReflectionZ qp = (!₂[qp.1 0, qp.1 1, -qp.1 2], !₂[qp.2 0, qp.2 1, -qp.2 2]) := rfl

@[simp, grind =]
theorem hr4bpReflectionZ_symm : hr4bpReflectionZ.symm = hr4bpReflectionZ := rfl

@[simp, grind =]
theorem hr4bpReflectionZ_involutive (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpReflectionZ (hr4bpReflectionZ qp) = qp := hr4bpReflectionZ.left_inv qp

/-- $S_z^{\mathrm{ham}}$ is a linear symplectomorphism preserving `TauCeti.stdSymplecticForm`. -/
@[grind =]
theorem stdSymplecticForm_hr4bpReflectionZ
    (u w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    TauCeti.stdSymplecticForm (hr4bpReflectionZ u) (hr4bpReflectionZ w) =
      TauCeti.stdSymplecticForm u w := by
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [hr4bpReflectionZ]

/-- Invariance of `hr4bpHamiltonian` under the vertical reflection $S_z^{\mathrm{ham}}$. -/
@[simp, grind =]
theorem hr4bpHamiltonian_hr4bpReflectionZ (μ m scale : ℝ) (xi eta : ℝ → ℝ) (τ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpHamiltonian μ m scale xi eta τ (hr4bpReflectionZ qp) =
      hr4bpHamiltonian μ m scale xi eta τ qp := by
  have hE : ‖(hr4bpReflectionZ qp).1 - hr4bpEarthPos μ xi eta τ‖ =
      ‖qp.1 - hr4bpEarthPos μ xi eta τ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [hr4bpReflectionZ, hr4bpEarthPos]
  have hM : ‖(hr4bpReflectionZ qp).1 - hr4bpMoonPos μ xi eta τ‖ =
      ‖qp.1 - hr4bpMoonPos μ xi eta τ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [hr4bpReflectionZ, hr4bpMoonPos]
  simp only [hr4bpHamiltonian_def, hr4bpPotential_def, hE, hM]
  simp only [hr4bpReflectionZ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Invariance of the planar subspace $\{z = 0, p_z = 0\}$ under the HR4BP Hamiltonian vector
field (reflecting $S_z$ symmetry). -/
theorem hr4bp_planar_invariant {μ m scale : ℝ} {xi eta : ℝ → ℝ} {τ : ℝ}
    {qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : qp.1 2 = 0) (hpz : qp.2 2 = 0)
    (hH : DifferentiableAt ℝ (hr4bpHamiltonian μ m scale xi eta τ) qp) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      (hr4bpHamiltonian μ m scale xi eta τ) qp
    X.1 2 = 0 ∧ X.2 2 = 0 := by
  intro X
  have hfix : hr4bpReflectionZ qp = qp := by
    ext i : 2
    · fin_cases i <;> simp [hr4bpReflectionZ, hz]
    · fin_cases i <;> simp [hr4bpReflectionZ, hpz]
  have hH_symm : (hr4bpHamiltonian μ m scale xi eta τ) ∘ hr4bpReflectionZ =
      hr4bpHamiltonian μ m scale xi eta τ := by
    ext z; exact hr4bpHamiltonian_hr4bpReflectionZ μ m scale xi eta τ z
  have hH_at : DifferentiableAt ℝ (hr4bpHamiltonian μ m scale xi eta τ) (hr4bpReflectionZ qp) := by
    rwa [hfix]
  have hchain : fderiv ℝ (hr4bpHamiltonian μ m scale xi eta τ) qp =
      (fderiv ℝ (hr4bpHamiltonian μ m scale xi eta τ) qp).comp
        hr4bpReflectionZ.toContinuousLinearMap := by
    have hc := (hH_at.hasFDerivAt.comp qp hr4bpReflectionZ.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hfix] at hc
    exact (congrArg (fderiv ℝ · qp) hH_symm).symm.trans hc
  have hX_symm : hr4bpReflectionZ X = X := by
    rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro w
    have hw := TauCeti.SymplecticForm.apply_hamiltonianVectorField
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3)))
      (hr4bpHamiltonian μ m scale xi eta τ) qp (hr4bpReflectionZ w)
    have hsymp : TauCeti.stdSymplecticForm (hr4bpReflectionZ X) w =
        TauCeti.stdSymplecticForm X (hr4bpReflectionZ w) := by
      rw [← stdSymplecticForm_hr4bpReflectionZ X (hr4bpReflectionZ w), hr4bpReflectionZ_involutive]
    rw [hsymp, hw]
    have hc := congrFun (congrArg DFunLike.coe hchain) (hr4bpReflectionZ w)
    simpa [ContinuousLinearMap.comp_apply, hr4bpReflectionZ_involutive] using hc
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ u.1 2) hX_symm
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ u.2 2) hX_symm
  simp only [hr4bpReflectionZ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  exact ⟨by linarith, by linarith⟩

end HR4BPSymmetries

/-! ### 4. CR3BP Limit ($m \to 0$) and Triangular Equilibrium Points $L_{4,5}$ -/

section CR3BPLimitAndTriangularPoints

/-- Standard CR3BP Hamiltonian in the Earth–Moon rotating frame with Earth at $(-\mu, 0, 0)$ and
Moon at $(1 - \mu, 0, 0)$, matching the $m = 0$ limit of `hr4bpHamiltonian` (where the
centrifugal term $-\frac{1}{2}(x^2 + y^2)$ is already produced by
$\frac{1}{2}(p_x^2 + p_y^2) + (y p_x - x p_y)$). -/
noncomputable def cr3bpStandardHamiltonian (μ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
    (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
    ((1 - μ) / ‖qp.1 - !₂[-μ, 0, 0]‖ + μ / ‖qp.1 - !₂[1 - μ, 0, 0]‖)

/-- Defining equality for `cr3bpStandardHamiltonian`. -/
theorem cr3bpStandardHamiltonian_def (μ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpStandardHamiltonian μ qp =
      (1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
        (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
        ((1 - μ) / ‖qp.1 - !₂[-μ, 0, 0]‖ + μ / ‖qp.1 - !₂[1 - μ, 0, 0]‖) := rfl

/-- **CR3BP limit of the HR4BP Hamiltonian** (line 196): as $m \to 0$, $m^2 / a_0(m)^3 \to 1$,
and $\bar{\xi}(\tau; m), \bar{\eta}(\tau; m) \to 0$, `hr4bpHamiltonian` converges pointwise away
from collisions to `cr3bpStandardHamiltonian`. -/
theorem hr4bpHamiltonian_cr3bp_tendsto {ι : Type*} {l : Filter ι} (μ τ : ℝ)
    {m scale : ι → ℝ} {xi eta : ι → ℝ → ℝ}
    (hm : Filter.Tendsto m l (nhds 0))
    (hscale : Filter.Tendsto scale l (nhds 1))
    (hxi : Filter.Tendsto (fun i ↦ xi i τ) l (nhds 0))
    (heta : Filter.Tendsto (fun i ↦ eta i τ) l (nhds 0))
    {qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hE0 : qp.1 ≠ !₂[-μ, 0, 0]) (hM0 : qp.1 ≠ !₂[1 - μ, 0, 0]) :
    Filter.Tendsto (fun i ↦ hr4bpHamiltonian μ (m i) (scale i) (xi i) (eta i) τ qp)
      l (nhds (cr3bpStandardHamiltonian μ qp)) := by
  have hE_pos : Filter.Tendsto (fun i ↦ hr4bpEarthPos μ (xi i) (eta i) τ)
      l (nhds !₂[-μ, 0, 0]) := by
    have hpi : Filter.Tendsto (fun i (j : Fin 3) ↦ hr4bpEarthPos μ (xi i) (eta i) τ j)
        l (nhds fun j : Fin 3 ↦ (!₂[-μ, 0, 0] : EuclideanSpace ℝ (Fin 3)) j) := by
      rw [tendsto_pi_nhds]
      intro j; fin_cases j
      · simpa [hr4bpEarthPos] using ((tendsto_const_nhds (x := (1 : ℝ))).add hxi).const_mul (-μ)
      · simpa [hr4bpEarthPos] using heta.const_mul (-μ)
      · simpa [hr4bpEarthPos] using tendsto_const_nhds
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi
  have hM_pos : Filter.Tendsto (fun i ↦ hr4bpMoonPos μ (xi i) (eta i) τ)
      l (nhds !₂[1 - μ, 0, 0]) := by
    have hpi : Filter.Tendsto (fun i (j : Fin 3) ↦ hr4bpMoonPos μ (xi i) (eta i) τ j)
        l (nhds fun j : Fin 3 ↦ (!₂[1 - μ, 0, 0] : EuclideanSpace ℝ (Fin 3)) j) := by
      rw [tendsto_pi_nhds]
      intro j; fin_cases j
      · simpa [hr4bpMoonPos] using ((tendsto_const_nhds (x := (1 : ℝ))).add hxi).const_mul (1 - μ)
      · simpa [hr4bpMoonPos] using heta.const_mul (1 - μ)
      · simpa [hr4bpMoonPos] using tendsto_const_nhds
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi
  have hE_inv : Filter.Tendsto
      (fun i ↦ (1 - μ) / ‖qp.1 - hr4bpEarthPos μ (xi i) (eta i) τ‖)
      l (nhds ((1 - μ) / ‖qp.1 - !₂[-μ, 0, 0]‖)) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub hE_pos).norm)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hE0))
  have hM_inv : Filter.Tendsto
      (fun i ↦ μ / ‖qp.1 - hr4bpMoonPos μ (xi i) (eta i) τ‖)
      l (nhds (μ / ‖qp.1 - !₂[1 - μ, 0, 0]‖)) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.sub hM_pos).norm)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hM0))
  have h1m : Filter.Tendsto (fun i ↦ 1 + m i) l (nhds (1 + 0)) :=
    tendsto_const_nhds.add hm
  have hm2 : Filter.Tendsto (fun i ↦ m i ^ 2) l (nhds (0 ^ 2)) := hm.pow 2
  have hquad : Filter.Tendsto
      (fun i ↦ (1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
        (1 / 2 : ℝ) * (1 + m i) ^ 2 * (qp.1 0 ^ 2 + qp.1 1 ^ 2) +
        (1 + m i) * (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
        ((1 / 2 : ℝ) * (1 + 2 * m i + (3 / 2 : ℝ) * m i ^ 2) * (qp.1 0 ^ 2 + qp.1 1 ^ 2) -
          (1 / 2 : ℝ) * m i ^ 2 * qp.1 2 ^ 2 +
          (3 / 4 : ℝ) * m i ^ 2 * ((qp.1 0 ^ 2 - qp.1 1 ^ 2) * Real.cos (2 * τ) -
            2 * qp.1 0 * qp.1 1 * Real.sin (2 * τ))))
      l (nhds ((1 / 2 : ℝ) * (qp.2 0 ^ 2 + qp.2 1 ^ 2 + qp.2 2 ^ 2) +
        (1 / 2 : ℝ) * (1 + (0 : ℝ)) ^ 2 * (qp.1 0 ^ 2 + qp.1 1 ^ 2) +
        (1 + (0 : ℝ)) * (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
        ((1 / 2 : ℝ) * (1 + 2 * (0 : ℝ) + (3 / 2 : ℝ) * (0 : ℝ) ^ 2) * (qp.1 0 ^ 2 + qp.1 1 ^ 2) -
          (1 / 2 : ℝ) * (0 : ℝ) ^ 2 * qp.1 2 ^ 2 +
          (3 / 4 : ℝ) * (0 : ℝ) ^ 2 * ((qp.1 0 ^ 2 - qp.1 1 ^ 2) * Real.cos (2 * τ) -
            2 * qp.1 0 * qp.1 1 * Real.sin (2 * τ))))) := by
    refine ((tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (h1m.pow 2)).mul tendsto_const_nhds)).add
      (h1m.mul tendsto_const_nhds)).sub ?_
    refine ((((tendsto_const_nhds.mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hm)).add
        (tendsto_const_nhds.mul hm2))).mul tendsto_const_nhds).sub
      ((tendsto_const_nhds.mul hm2).mul tendsto_const_nhds)).add
      ((tendsto_const_nhds.mul hm2).mul tendsto_const_nhds))
  have hpot : Filter.Tendsto
      (fun i ↦ scale i * ((1 - μ) / ‖qp.1 - hr4bpEarthPos μ (xi i) (eta i) τ‖ +
        μ / ‖qp.1 - hr4bpMoonPos μ (xi i) (eta i) τ‖))
      l (nhds ((1 - μ) / ‖qp.1 - !₂[-μ, 0, 0]‖ + μ / ‖qp.1 - !₂[1 - μ, 0, 0]‖)) := by
    simpa using hscale.mul (hE_inv.add hM_inv)
  convert hquad.sub hpot using 1
  · ext i; simp [hr4bpHamiltonian_def, hr4bpPotential_def]; ring
  · simp [cr3bpStandardHamiltonian_def, div_eq_mul_inv]; ring

/-- Configuration position $(1/2 - \mu, \pm \sqrt{3}/2, 0)$ of the triangular points $L_4$
(`s = 1`) and $L_5$ (`s = -1`) in the Earth–Moon rotating frame. -/
noncomputable def hr4bpTriangularPointPos (μ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 - μ, s * Real.sqrt 3 / 2, 0]

/-- Defining equality for `hr4bpTriangularPointPos`. -/
theorem hr4bpTriangularPointPos_def (μ s : ℝ) :
    hr4bpTriangularPointPos μ s = !₂[1 / 2 - μ, s * Real.sqrt 3 / 2, 0] := rfl

/-- Canonical phase-space equilibrium state $(q, p)$ at the triangular points $L_{4,5}$ (`s = ±1`),
where $\dot{q} = 0$ gives $p_x = -y = -s\sqrt{3}/2$, $p_y = x = 1/2 - \mu$, $p_z = 0$. -/
noncomputable def hr4bpTriangularPointState (μ s : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  hr4bpMomentumEquiv 0 (hr4bpTriangularPointPos μ s, 0)

/-- Defining equality for `hr4bpTriangularPointState`. -/
theorem hr4bpTriangularPointState_def (μ s : ℝ) :
    hr4bpTriangularPointState μ s = hr4bpMomentumEquiv 0 (hr4bpTriangularPointPos μ s, 0) := rfl

/-- For $s^2 = 1$ ($s = 1$ for $L_4$, $s = -1$ for $L_5$), the triangular point
`hr4bpTriangularPointPos μ s` lies at unit distance from both Earth $(-\mu, 0, 0)$ and Moon
$(1 - \mu, 0, 0)$ for every mass parameter $\mu \in \mathbb{R}$. -/
theorem hr4bpTriangularPointPos_dist (μ : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    ‖hr4bpTriangularPointPos μ s - !₂[-μ, 0, 0]‖ = 1 ∧
      ‖hr4bpTriangularPointPos μ s - !₂[1 - μ, 0, 0]‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hE_sq : ‖hr4bpTriangularPointPos μ s - !₂[-μ, 0, 0]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [hr4bpTriangularPointPos, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hs, h3]
  have hM_sq : ‖hr4bpTriangularPointPos μ s - !₂[1 - μ, 0, 0]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [hr4bpTriangularPointPos, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hs, h3]
  exact ⟨by nlinarith [hE_sq, norm_nonneg (hr4bpTriangularPointPos μ s - !₂[-μ, 0, 0])],
    by nlinarith [hM_sq, norm_nonneg (hr4bpTriangularPointPos μ s - !₂[1 - μ, 0, 0])]⟩

/-- **Triangular equilibrium theorem**: for every $\mu \in \mathbb{R}$ and $s^2 = 1$ ($L_4$ at
$s = 1$, $L_5$ at $s = -1$), `hr4bpTriangularPointState μ s` is an exact equilibrium point of the
CR3BP Hamiltonian vector field (`stdSymplecticForm.hamiltonianVectorField`). -/
theorem hamiltonianVectorField_cr3bp_triangularPoint (μ : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      (cr3bpStandardHamiltonian μ) (hr4bpTriangularPointState μ s) = 0 := by
  let q₀ : EuclideanSpace ℝ (Fin 3) := hr4bpTriangularPointPos μ s
  let z₀ := hr4bpTriangularPointState μ s
  have hdist := hr4bpTriangularPointPos_dist μ hs
  have hE1 : ‖q₀ - !₂[-μ, 0, 0]‖ = 1 := hdist.1
  have hM1 : ‖q₀ - !₂[1 - μ, 0, 0]‖ = 1 := hdist.2
  have hnorm_grad : ∀ c : EuclideanSpace ℝ (Fin 3), ‖q₀ - c‖ = 1 →
      HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖r - c‖)
        (-innerSL ℝ (q₀ - c)) q₀ := fun c hc ↦ by
    have hsq : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - c‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (q₀ - c)) q₀ := by
      refine (((hasFDerivAt_id q₀).sub_const c).norm_sq).congr_fderiv ?_
      ext v; simp [two_smul]
    have hsqrt : HasDerivAt Real.sqrt (1 / 2 : ℝ) (‖q₀ - c‖ ^ 2) := by
      rw [hc, one_pow]
      simpa using Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)
    have hnorm : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - c‖)
        (innerSL ℝ (q₀ - c)) q₀ := by
      have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - c‖) =
          fun r ↦ Real.sqrt (‖r - c‖ ^ 2) := by ext r; rw [Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      refine (hsqrt.comp_hasFDerivAt q₀ hsq).congr_fderiv ?_
      ext v; simp
    have hinv : HasDerivAt Inv.inv (-1 : ℝ) ‖q₀ - c‖ := by
      rw [hc]; simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖r - c‖) =
        fun r ↦ (‖r - c‖)⁻¹ := by ext r; exact one_div _
    rw [heq]
    refine (hinv.comp_hasFDerivAt q₀ hnorm).congr_fderiv ?_
    ext v; simp
  have hE_fd := (hnorm_grad !₂[-μ, 0, 0] hE1).const_mul (1 - μ)
  have hM_fd := (hnorm_grad !₂[1 - μ, 0, 0] hM1).const_mul μ
  have hq0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp z₀ hasFDerivAt_fst
  have hq1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp z₀ hasFDerivAt_fst
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp z₀ hasFDerivAt_snd
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp z₀ hasFDerivAt_snd
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ _ _)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp z₀ hasFDerivAt_snd
  have hH_fd : HasFDerivAt (cr3bpStandardHamiltonian μ)
      (0 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z₀ := by
    have hpot := (hE_fd.add hM_fd).comp z₀
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)))
    have hkin := ((((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2)).const_mul (1 / 2 : ℝ)).add
      ((hq1.mul hp0).sub (hq0.mul hp1))
    convert (hkin.sub hpot).congr_fderiv ?_ using 1
    · ext z
      simp only [cr3bpStandardHamiltonian_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Function.comp_apply]
      ring
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      simp [z₀, hr4bpTriangularPointState_def, hr4bpMomentumEquiv, q₀, hr4bpTriangularPointPos,
        PiLp.inner_apply, Fin.sum_univ_three]
      ring
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hH_fd.fderiv]
  intro w
  simp

end CR3BPLimitAndTriangularPoints

/-! ### 5. Discrete Fourier Rotation and Impulsive Lunar Departure $\Delta V$ -/

section DiscreteRotationAndTransport

/-- Discrete Fourier rotation operator $R_{-\rho}$ on $(2N + 1)$ equispaced nodes
$\theta_k = \frac{2\pi k}{2N+1}$ (`\label{sec:InvariantTori}`, lines 364–372), acting via DFT,
phase rotation $e^{-\mathrm{i} m \rho}$ for symmetric modes $m \in \{-N, \ldots, N\}$, and
inverse DFT. -/
noncomputable def discreteFourierRotation (N : ℕ) (ρ : ℝ) (U : Fin (2 * N + 1) → ℂ)
    (k : Fin (2 * N + 1)) : ℂ :=
  ((2 * N + 1 : ℂ))⁻¹ *
    ∑ m : Fin (2 * N + 1),
      Complex.exp ((-(m.1 : ℤ) + (N : ℤ)) * Complex.I * ρ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((m.1 : ℤ) - (N : ℤ)) * (k.1 : ℤ)) / (2 * N + 1 : ℂ)) *
        ∑ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I *
            (((m.1 : ℤ) - (N : ℤ)) * (j.1 : ℤ)) / (2 * N + 1 : ℂ)) * U j

/-- Defining equality for `discreteFourierRotation`. -/
theorem discreteFourierRotation_def (N : ℕ) (ρ : ℝ) (U : Fin (2 * N + 1) → ℂ)
    (k : Fin (2 * N + 1)) :
    discreteFourierRotation N ρ U k =
      ((2 * N + 1 : ℂ))⁻¹ *
        ∑ m : Fin (2 * N + 1),
          Complex.exp ((-(m.1 : ℤ) + (N : ℤ)) * Complex.I * ρ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((m.1 : ℤ) - (N : ℤ)) * (k.1 : ℤ)) / (2 * N + 1 : ℂ)) *
            ∑ j : Fin (2 * N + 1),
              Complex.exp (-2 * Real.pi * Complex.I *
                (((m.1 : ℤ) - (N : ℤ)) * (j.1 : ℤ)) / (2 * N + 1 : ℂ)) * U j :=
  rfl

/-- Shift-angle composition law $R_{-(\rho_1 + \rho_2)} U = R_{-\rho_1} (R_{-\rho_2} U)$ of the
discrete Fourier rotation operator on $(2N + 1)$ grid points. -/
theorem discreteFourierRotation_add (N : ℕ) (ρ₁ ρ₂ : ℝ) (U : Fin (2 * N + 1) → ℂ) :
    discreteFourierRotation N (ρ₁ + ρ₂) U =
      discreteFourierRotation N ρ₁ (discreteFourierRotation N ρ₂ U) := by
  ext k
  have hM_ne : (2 * N + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * N))
  let M : ℂ := 2 * N + 1
  let mode : Fin (2 * N + 1) → ℤ := fun m ↦ (m.1 : ℤ) - (N : ℤ)
  have horth : ∀ m m' : Fin (2 * N + 1),
      (∑ j : Fin (2 * N + 1),
        Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
          Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M)) =
      if m = m' then M else 0 := by
    intro m m'
    by_cases hmm' : m = m'
    · subst hmm'
      have hterm : ∀ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
            Complex.exp (2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) = 1 := fun j ↦ by
        rw [← Complex.exp_add]
        have h0 : -2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M +
            2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M = 0 := by ring
        rw [h0, Complex.exp_zero]
      simp only [↓reduceIte, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, M]
      push_cast; ring
    · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (mode m' - mode m) / M)
      have hz_ne1 : z ≠ 1 := by
        rw [ne_eq, Complex.exp_eq_one_iff]
        rintro ⟨r, hr⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul := congrArg (· * M) hr
        have hcancel : 2 * Real.pi * Complex.I * (mode m' - mode m) / M * M =
            2 * Real.pi * Complex.I * (mode m' - mode m) := div_mul_cancel₀ _ hM_ne
        rw [hcancel] at hmul
        have hmul' : (2 * Real.pi * Complex.I) * ((mode m' - mode m : ℤ) : ℂ) =
            (2 * Real.pi * Complex.I) * ((r * (2 * N + 1 : ℤ) : ℤ) : ℂ) := by
          push_cast [M] at hmul ⊢
          linear_combination hmul
        have hint_eq : (mode m' - mode m : ℤ) = r * (2 * N + 1 : ℤ) := by
          exact_mod_cast mul_left_cancel₀ hpi hmul'
        have hm_lt : m.1 < 2 * N + 1 := m.2
        have hm'_lt : m'.1 < 2 * N + 1 := m'.2
        have hbound : |(mode m' - mode m : ℤ)| < 2 * (N : ℤ) + 1 := by
          rw [abs_lt]; dsimp [mode]; omega
        have hdiff_ne : (mode m' - mode m : ℤ) ≠ 0 := by
          dsimp [mode]; intro h0; apply hmm'; ext; omega
        have hr_ne : r ≠ 0 := fun hr0 ↦ hdiff_ne (by simp [hint_eq, hr0])
        have hdiv_le : (2 * (N : ℤ) + 1 : ℤ) ≤ |r * (2 * N + 1 : ℤ)| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * N + 1)]
          nlinarith [Int.one_le_abs hr_ne]
        rw [hint_eq] at hbound
        omega
      have hgeom : (∑ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
            Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M)) =
          ∑ j : Fin (2 * N + 1), z ^ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      simp only [hmm', ↓reduceIte]
      rw [hgeom, Fin.sum_univ_eq_sum_range, geom_sum_eq hz_ne1]
      have hz_pow : z ^ (2 * N + 1) = 1 := by
        rw [← Complex.exp_nat_mul]
        have hcast : ((2 * N + 1 : ℕ) : ℂ) = M := by simp [M]
        have harg : ((2 * N + 1 : ℕ) : ℂ) *
            (2 * Real.pi * Complex.I * (mode m' - mode m) / M) =
            ((mode m' - mode m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hcast, mul_div_cancel₀ _ hM_ne]; push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      simp [hz_pow]
  have hmode : ∀ m : Fin (2 * N + 1),
      ((-(m.1 : ℤ) + (N : ℤ)) : ℂ) = -(mode m : ℂ) := fun m ↦ by
    dsimp [mode]; push_cast; ring
  have hmode2 : ∀ m : Fin (2 * N + 1),
      (((m.1 : ℤ) - (N : ℤ)) : ℂ) = (mode m : ℂ) := fun m ↦ by
    dsimp [mode]; push_cast; ring
  simp only [discreteFourierRotation_def]
  have hrew : ∀ (m : Fin (2 * N + 1)) (r : ℝ),
      Complex.exp ((-(m.1 : ℤ) + (N : ℤ)) * Complex.I * r) =
        Complex.exp (-mode m * Complex.I * r) := fun m r ↦ by
    rw [hmode]
  have hrew2 : ∀ (m j : Fin (2 * N + 1)) (c : ℂ),
      c * (((m.1 : ℤ) - (N : ℤ)) * (j.1 : ℤ)) = c * (mode m * (j.1 : ℤ)) := fun m j c ↦ by
    rw [hmode2]
  simp only [hrew, hrew2]
  have hM_def : (2 * N + 1 : ℂ) = M := rfl
  simp only [hM_def]
  change M⁻¹ * ∑ m : Fin (2 * N + 1),
      Complex.exp (-mode m * Complex.I * ((ρ₁ + ρ₂ : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (mode m * (k.1 : ℤ)) / M) *
        ∑ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) * U j =
    M⁻¹ * ∑ m : Fin (2 * N + 1),
      Complex.exp (-mode m * Complex.I * ρ₁) *
        Complex.exp (2 * Real.pi * Complex.I * (mode m * (k.1 : ℤ)) / M) *
        ∑ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
            (M⁻¹ * ∑ m' : Fin (2 * N + 1),
              Complex.exp (-mode m' * Complex.I * ρ₂) *
                Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M) *
                ∑ l : Fin (2 * N + 1),
                  Complex.exp (-2 * Real.pi * Complex.I * (mode m' * (l.1 : ℤ)) / M) * U l)
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : (∑ j : Fin (2 * N + 1),
      Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
        (M⁻¹ * ∑ m' : Fin (2 * N + 1),
          Complex.exp (-mode m' * Complex.I * ρ₂) *
            Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M) *
            ∑ l : Fin (2 * N + 1),
              Complex.exp (-2 * Real.pi * Complex.I * (mode m' * (l.1 : ℤ)) / M) * U l)) =
      Complex.exp (-mode m * Complex.I * ρ₂) *
        ∑ l : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (l.1 : ℤ)) / M) * U l := by
    calc
      (∑ j : Fin (2 * N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
            (M⁻¹ * ∑ m' : Fin (2 * N + 1),
              Complex.exp (-mode m' * Complex.I * ρ₂) *
                Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M) *
                ∑ l : Fin (2 * N + 1),
                  Complex.exp (-2 * Real.pi * Complex.I * (mode m' * (l.1 : ℤ)) / M) * U l))
          = M⁻¹ * ∑ m' : Fin (2 * N + 1),
              (Complex.exp (-mode m' * Complex.I * ρ₂) *
                ∑ l : Fin (2 * N + 1),
                  Complex.exp (-2 * Real.pi * Complex.I * (mode m' * (l.1 : ℤ)) / M) * U l) *
              (∑ j : Fin (2 * N + 1),
                Complex.exp (-2 * Real.pi * Complex.I * (mode m * (j.1 : ℤ)) / M) *
                  Complex.exp (2 * Real.pi * Complex.I * (mode m' * (j.1 : ℤ)) / M)) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = M⁻¹ * ((Complex.exp (-mode m * Complex.I * ρ₂) *
            ∑ l : Fin (2 * N + 1),
              Complex.exp (-2 * Real.pi * Complex.I * (mode m * (l.1 : ℤ)) / M) * U l) * M) := by
            simp only [horth, mul_ite, mul_zero]
            rw [Finset.sum_ite_eq]
            simp
      _ = Complex.exp (-mode m * Complex.I * ρ₂) *
            ∑ l : Fin (2 * N + 1),
              Complex.exp (-2 * Real.pi * Complex.I * (mode m * (l.1 : ℤ)) / M) * U l := by
            rw [mul_comm _ M, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
  rw [hinner]
  have hexp_add : Complex.exp (-mode m * Complex.I * ((ρ₁ + ρ₂ : ℝ) : ℂ)) =
      Complex.exp (-mode m * Complex.I * ρ₁) * Complex.exp (-mode m * Complex.I * ρ₂) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_add]; ring

/-- Single-impulsive maneuver cost $\Delta V = \|\mathbf{v}_{\mathrm{man}} -
\mathbf{v}_{\mathrm{surf}}\|$ required to inject from a rotating lunar surface state onto a
stable-manifold arrival trajectory (`\label{sec:Transport}`, line 656). -/
noncomputable def impulsiveDeltaV (vManifold vSurface : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖vManifold - vSurface‖

/-- Defining equality for `impulsiveDeltaV`. -/
theorem impulsiveDeltaV_def (vManifold vSurface : EuclideanSpace ℝ (Fin 3)) :
    impulsiveDeltaV vManifold vSurface = ‖vManifold - vSurface‖ := rfl

/-- Nonnegativity of `impulsiveDeltaV`. -/
theorem impulsiveDeltaV_nonneg (vManifold vSurface : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ impulsiveDeltaV vManifold vSurface := norm_nonneg _

/-- Lower bound $|\|\mathbf{v}_{\mathrm{man}}\| - \|\mathbf{v}_{\mathrm{surf}}\|| \le
\Delta V$ from the reverse triangle inequality. -/
theorem impulsiveDeltaV_ge_abs_sub (vManifold vSurface : EuclideanSpace ℝ (Fin 3)) :
    |‖vManifold‖ - ‖vSurface‖| ≤ impulsiveDeltaV vManifold vSurface :=
  abs_norm_sub_norm_le vManifold vSurface

/-- When the surface rotation velocity is aligned with the arrival velocity
($\mathbf{v}_{\mathrm{surf}} = c \, \mathbf{v}_{\mathrm{man}}$ with $0 \le c \le 1$), rotational
assist reduces $\Delta V$ to $(1 - c)\|\mathbf{v}_{\mathrm{man}}\|$. -/
theorem impulsiveDeltaV_eq_sub_of_collinear (vManifold : EuclideanSpace ℝ (Fin 3)) {c : ℝ}
    (hc1 : c ≤ 1) :
    impulsiveDeltaV vManifold (c • vManifold) = (1 - c) * ‖vManifold‖ := by
  calc
    impulsiveDeltaV vManifold (c • vManifold) = ‖(1 : ℝ) • vManifold - c • vManifold‖ := by
      rw [impulsiveDeltaV_def, one_smul]
    _ = ‖(1 - c) • vManifold‖ := by rw [← sub_smul]
    _ = |1 - c| * ‖vManifold‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = (1 - c) * ‖vManifold‖ := by rw [abs_of_nonneg (sub_nonneg.mpr hc1)]

end DiscreteRotationAndTransport

end Papers.arxiv_2402_18081
