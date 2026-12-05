module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Martínez, J. Vidarte, and J. L. Zapata,
"Modeling and dynamics near irregular elongated asteroids", arXiv:2411.14240 (v1),
https://arxiv.org/abs/2411.14240. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2411_14240.EquilibriumLocus
public import Papers.arxiv_2411_14240.HamiltonianDynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reduced System, Periodic Circular Orbits, and Quasi-Periodic Reconstruction

This module formalizes Sections 4 and 5 (Periodic orbits and Quasi-periodic orbits, lines 311–431
and 434–504) of E. Martínez, J. Vidarte, and J. L. Zapata,
*Modeling and dynamics near irregular elongated asteroids*, `arXiv:2411.14240v1`.

## Main declarations

* **Reduced 4D Hamiltonian system and lifting**:
  - `reducedHamiltonian`, `IsReducedHamSolution`, `reconstructedAzimuth`
  - `isCylindricalHamSolution_of_isReducedHamSolution`,
    `isCartesianHamSolution_of_isReducedHamSolution`,
    `reducedHamiltonian_const_of_isReducedHamSolution`
* **Reduced equilibria and equivalence with `(F₁, F₂) = (0, 0)`**:
  - `IsReducedEquilibrium`, `isReducedEquilibrium_iff_reducedEq`,
    `isReducedEquilibrium_of_sd_eq_zero`
* **Circular orbit theorems and leftward displacement**:
  - `circularOrbitCartPos`, `circularOrbitCartMom`,
    `circularOrbit_isCartesianHamSolution_of_isReducedEquilibrium`,
    `circularOrbitCartPos_minimal_period`
  - `circular_orbit_existence_and_uniqueness` (Theorem 4.2 and eq. (18))
  - `perturbedCircularRadius`, `perturbedCircularAxial`,
    `smallA_circular_orbit_continuation` (Theorem 4.1, lines 352–361),
    `circular_orbit_leftward_shift_smallA` (Remark 2, eq. (19))
* **Quasi-periodic reconstruction of reduced-periodic orbits**:
  - `reducedAzimuthAdvance`, `reconstructedTorusMap`,
    `quasiperiodic_reconstruction_of_reduced_periodic` (Section 5)

## Source correspondence

* Reduced Hamiltonian system (Section 4, eq. (13), lines 314–320):
  `reducedHamiltonian`, `IsReducedHamSolution`, `isCylindricalHamSolution_of_isReducedHamSolution`.
* Reduced equilibrium equivalence (Section 4, eq. (16),
  lines 335–346): `IsReducedEquilibrium`, `isReducedEquilibrium_iff_reducedEq`,
  `isReducedEquilibrium_of_sd_eq_zero`.
* Theorem 4.1 (lines 352–361) and Remark 2 (eq. (19), lines 414–421):
  `smallA_circular_orbit_continuation`, `circular_orbit_leftward_shift_smallA`.
* Theorem 4.2 (lines 396–412) and circular solution (eq. (18), lines 405–410):
  `circularOrbitCartPos`, `circularOrbitCartMom`,
  `circular_orbit_existence_and_uniqueness`.
* Section 5 (lines 434–504): `reducedAzimuthAdvance`,
  `reconstructedTorusMap`, `quasiperiodic_reconstruction_of_reduced_periodic`.

## Formalization notes

* None beyond the upstream discrepancies documented in `HamiltonianDynamics.lean` and
  `EquilibriumLocus.lean` (the factor-of-4 numerator in $\dot{P}_x$ in eq. (13) and the
  prefactor $1/4$ vs $1/2$ in $|c^*|$); the repaired formulas yield exact global solutions of the
  full Cartesian and cylindrical Hamiltonian systems.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_14240

/-! ### 1. Reduced 4D Hamiltonian System and Lifting to 6D Cylindrical/Cartesian Systems -/

/-- Reduced 4D Hamiltonian
$\mathcal{H}_{\mathrm{red}}(r, x, P_r, P_x; A, c) =
\frac{1}{2}(P_r^2 + P_x^2) + \frac{c^2}{2 r^2} + U(r, x; A)$
at fixed polar angular momentum $P_\theta = c$. -/
noncomputable def reducedHamiltonian (A c r x Pr Px : ℝ) : ℝ :=
  (1 / 2) * (Pr ^ 2 + Px ^ 2) + c ^ 2 / (2 * r ^ 2) + cylindricalPotential A r x

/-- Definitional unfolding of `reducedHamiltonian`. -/
theorem reducedHamiltonian_def (A c r x Pr Px : ℝ) :
    reducedHamiltonian A c r x Pr Px =
      (1 / 2) * (Pr ^ 2 + Px ^ 2) + c ^ 2 / (2 * r ^ 2) + cylindricalPotential A r x :=
  rfl

/-- Agreement between `reducedHamiltonian` and `cylindricalHamiltonian` at $P_\theta = c$. -/
theorem reducedHamiltonian_eq_cylindricalHamiltonian (A c r x Pr Px : ℝ) :
    reducedHamiltonian A c r x Pr Px = cylindricalHamiltonian A r x Pr c Px := by
  rw [reducedHamiltonian_def, cylindricalHamiltonian_def]
  ring

/-- A smooth trajectory $t \mapsto (r(t), x(t), P_r(t), P_x(t))$ with $r(t) > 0$ solves the 4D
reduced Hamiltonian system (Section 4, eq. (13)) at polar angular momentum parameter $c$. -/
def IsReducedHamSolution (A c : ℝ) (r x Pr Px : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    let s := cylindricalDistSum A (r t) (x t)
    let d := cylindricalDistDiff A (r t) (x t)
    0 < r t ∧
      HasDerivAt r (Pr t) t ∧
      HasDerivAt x (Px t) t ∧
      HasDerivAt Pr
        (c ^ 2 / r t ^ 3 - 16 * r t * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2))) t ∧
      HasDerivAt Px
        (4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2))) t

/-- Reconstructed azimuthal angle $\theta(t) = \theta_0 + \int_0^t \frac{c}{r(\tau)^2} d\tau$
associated with a reduced trajectory $r(\tau) > 0$ and angular momentum $P_\theta = c$. -/
noncomputable def reconstructedAzimuth (c : ℝ) (r : ℝ → ℝ) (θ₀ t : ℝ) : ℝ :=
  θ₀ + ∫ τ in (0 : ℝ)..t, c / r τ ^ 2

/-- Along any reduced Hamiltonian solution, `reconstructedAzimuth c r θ₀` has derivative
$c / r(t)^2$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_reconstructedAzimuth {A c : ℝ} {r x Pr Px : ℝ → ℝ}
    (hsol : IsReducedHamSolution A c r x Pr Px) (θ₀ t : ℝ) :
    HasDerivAt (reconstructedAzimuth c r θ₀) (c / r t ^ 2) t := by
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun s ↦ (hsol s).2.1.differentiableAt.continuousAt
  have hint_cont : Continuous (fun τ : ℝ ↦ c / r τ ^ 2) :=
    continuous_const.div (hr_cont.pow 2) fun s ↦ pow_ne_zero 2 (hsol s).1.ne'
  have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, c / r τ ^ 2) (c / r t ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable (0 : ℝ) t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  exact hint_deriv.const_add θ₀

/-- Lifting any 4D reduced Hamiltonian solution with initial angle $\theta_0$ produces a global
solution of the full 6D cylindrical Hamiltonian system (Section 3, eq. (12)). -/
theorem isCylindricalHamSolution_of_isReducedHamSolution {A c : ℝ} {r x Pr Px : ℝ → ℝ}
    (hsol : IsReducedHamSolution A c r x Pr Px) (θ₀ : ℝ) :
    IsCylindricalHamSolution A r (reconstructedAzimuth c r θ₀) x Pr (fun _ ↦ c) Px := by
  intro t
  obtain ⟨hr_pos, hr_d, hx_d, hPr_d, hPx_d⟩ := hsol t
  exact ⟨hr_pos, hr_d, hasDerivAt_reconstructedAzimuth hsol θ₀ t, hx_d, hPr_d,
    hasDerivAt_const t c, hPx_d⟩

/-- Lifting any 4D reduced Hamiltonian solution with initial angle $\theta_0$ produces a global
solution of the full 6D Cartesian Hamiltonian system (Section 3, eq. (10)). -/
theorem isCartesianHamSolution_of_isReducedHamSolution {A c : ℝ} {r x Pr Px : ℝ → ℝ}
    (hsol : IsReducedHamSolution A c r x Pr Px) (θ₀ : ℝ) :
    IsCartesianHamSolution A
      (fun t ↦ cylindricalPosToCart (r t) (reconstructedAzimuth c r θ₀ t) (x t))
      (fun t ↦ cylindricalMomToCart (r t) (reconstructedAzimuth c r θ₀ t) (Pr t) c (Px t)) :=
  isCartesianHamSolution_of_isCylindricalHamSolution
    (isCylindricalHamSolution_of_isReducedHamSolution hsol θ₀)

/-- Conservation of the reduced Hamiltonian $\mathcal{H}_{\mathrm{red}}$ along every reduced
solution. -/
theorem reducedHamiltonian_const_of_isReducedHamSolution {A c : ℝ} {r x Pr Px : ℝ → ℝ}
    (hsol : IsReducedHamSolution A c r x Pr Px) (t : ℝ) :
    reducedHamiltonian A c (r t) (x t) (Pr t) (Px t) =
      reducedHamiltonian A c (r 0) (x 0) (Pr 0) (Px 0) := by
  rw [reducedHamiltonian_eq_cylindricalHamiltonian, reducedHamiltonian_eq_cylindricalHamiltonian]
  exact cylindricalHamiltonian_const (isCylindricalHamSolution_of_isReducedHamSolution hsol 0) t

/-! ### 2. Equilibria of the Reduced System and Algebraic-Logarithmic System `(F₁, F₂) = (0, 0)` -/

/-- Equilibrium condition for the 4D reduced Hamiltonian system
(Section 4, eq. (13)) on $r > 0$. -/
def IsReducedEquilibrium (A c r x Pr Px : ℝ) : Prop :=
  let s := cylindricalDistSum A r x
  let d := cylindricalDistDiff A r x
  0 < r ∧
    Pr = 0 ∧
    Px = 0 ∧
    c ^ 2 / r ^ 3 - 16 * r * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) = 0 ∧
    4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2)) = 0

/-- For $r > 0$, $(r, x, P_r, P_x)$ is an equilibrium of the reduced system if and only if
$P_r = P_x = 0$ and $(s(r, x), d(r, x))$ solves $F_1(A, c, s, d) = 0$ and $F_2(A, s, d) = 0$
(Section 4, eq. (16)). -/
theorem isReducedEquilibrium_iff_reducedEq {A c r x Pr Px : ℝ} (hr : 0 < r) :
    IsReducedEquilibrium A c r x Pr Px ↔
      Pr = 0 ∧ Px = 0 ∧
        reducedEqF1 A c (cylindricalDistSum A r x) (cylindricalDistDiff A r x) = 0 ∧
        reducedEqF2 A (cylindricalDistSum A r x) (cylindricalDistDiff A r x) = 0 := by
  set s := cylindricalDistSum A r x
  set d := cylindricalDistDiff A r x
  have hs_gt : 2 < s := two_lt_cylindricalDistSum_of_pos hr
  have hd_mem : d ∈ Set.Ioo (-2) 2 := cylindricalDistDiff_mem_Ioo_of_pos hr
  have hs2_pos : 0 < s ^ 2 - 4 := by nlinarith
  have hsd_pos : 0 < s ^ 2 - d ^ 2 := cylindricalDistSum_sq_sub_cylindricalDistDiff_sq_pos hr.ne'
  have hr_eq : r = radiusOfSD s d := (radiusOfSD_cylindrical hr.le).symm
  have hr4 : 16 * r ^ 4 = ((s ^ 2 - 4) * (4 - d ^ 2)) ^ 2 / 16 := by
    rw [hr_eq, radiusOfSD_def]
    have hrad : 0 ≤ (s ^ 2 - 4) * (4 - d ^ 2) :=
      mul_nonneg hs2_pos.le (by nlinarith [hd_mem.1, hd_mem.2])
    calc
      16 * (√((s ^ 2 - 4) * (4 - d ^ 2)) / 4) ^ 4 =
          16 * ((√((s ^ 2 - 4) * (4 - d ^ 2)) ^ 2) ^ 2 / 256) := by ring
      _ = ((s ^ 2 - 4) * (4 - d ^ 2)) ^ 2 / 16 := by
          rw [Real.sq_sqrt hrad]; ring
  simp only [IsReducedEquilibrium, hr, true_and]
  refine ⟨fun ⟨hPr, hPx, h1, h2⟩ ↦ ⟨hPr, hPx, ?_, ?_⟩,
    fun ⟨hPr, hPx, hF1, hF2⟩ ↦ ⟨hPr, hPx, ?_, ?_⟩⟩
  · have h1' : c ^ 2 / r ^ 3 = 16 * r * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) := by
      linarith
    have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
    have hden_ne : (s ^ 2 - 4) * (s ^ 2 - d ^ 2) ≠ 0 := by positivity
    rw [div_eq_div_iff hr3_ne hden_ne] at h1'
    have h1'' : c ^ 2 * (s ^ 2 - 4) * (s ^ 2 - d ^ 2) =
        (16 * r ^ 4) * (3 * A * d + s) := by
      calc
        c ^ 2 * (s ^ 2 - 4) * (s ^ 2 - d ^ 2) =
            c ^ 2 * ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) := by ring
        _ = 16 * r * (3 * A * d + s) * r ^ 3 := h1'
        _ = (16 * r ^ 4) * (3 * A * d + s) := by ring
    rw [hr4] at h1''
    have hcancel : (s ^ 2 - 4) * reducedEqF1 A c s d = 0 := by
      rw [reducedEqF1_def]
      linear_combination -16 * h1''
    exact (mul_eq_zero.mp hcancel).resolve_left hs2_pos.ne'
  · have h2' : 4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) = 3 * A * Real.log ((s + 2) / (s - 2)) := by
      linarith
    rw [div_eq_iff hsd_pos.ne'] at h2'
    rw [reducedEqF2_def]
    linarith
  · rw [reducedEqF1_def] at hF1
    have h1'' : c ^ 2 * (s ^ 2 - 4) * (s ^ 2 - d ^ 2) = (16 * r ^ 4) * (3 * A * d + s) := by
      rw [hr4]
      linear_combination -(1 / 16 : ℝ) * (s ^ 2 - 4) * hF1
    have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
    have hden_ne : (s ^ 2 - 4) * (s ^ 2 - d ^ 2) ≠ 0 := by positivity
    have h1' : c ^ 2 / r ^ 3 = 16 * r * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) := by
      rw [div_eq_div_iff hr3_ne hden_ne]
      linarith [show c ^ 2 * (s ^ 2 - 4) * (s ^ 2 - d ^ 2) =
          c ^ 2 * ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) by ring,
        show (16 * r ^ 4) * (3 * A * d + s) = 16 * r * (3 * A * d + s) * r ^ 3 by ring]
    linarith
  · rw [reducedEqF2_def] at hF2
    have h2' : 4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) = 3 * A * Real.log ((s + 2) / (s - 2)) := by
      rw [div_eq_iff hsd_pos.ne']
      linarith
    linarith

/-- Any root $(s, d) \in (2, +\infty) \times (-2, 2)$ of $(F_1, F_2) = (0, 0)$ yields a reduced
equilibrium $(r(s, d), x(s, d), 0, 0)$. -/
theorem isReducedEquilibrium_of_sd_eq_zero {A c s d : ℝ} (hs : 2 < s) (hd : d ∈ Set.Ioo (-2) 2)
    (hF1 : reducedEqF1 A c s d = 0) (hF2 : reducedEqF2 A s d = 0) :
    IsReducedEquilibrium A c (radiusOfSD s d) (axialOfSD A s d) 0 0 := by
  have hr_pos : 0 < radiusOfSD s d := radiusOfSD_pos hs hd
  rw [isReducedEquilibrium_iff_reducedEq hr_pos,
    cylindricalDistSum_of_sd hs hd.1 hd.2, cylindricalDistDiff_of_sd hs hd.1 hd.2]
  exact ⟨rfl, rfl, hF1, hF2⟩

/-! ### 3. Circular Orbits, Periodicity, and Global Existence (Theorem 4.2) -/

/-- Cartesian position trajectory (Section 4, eq. (18)) of a circular
orbit of radius $r^*$ in the plane $\xi = x^*$ with angular momentum $c^*$ and phase $\theta_0$. -/
noncomputable def circularOrbitCartPos (rStar xStar cStar θ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cylindricalPosToCart rStar ((cStar / rStar ^ 2) * t + θ₀) xStar

/-- Cartesian momentum trajectory of a circular orbit of radius $r^*$ with angular momentum
$c^*$ and initial phase $\theta_0$. -/
noncomputable def circularOrbitCartMom (rStar cStar θ₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cylindricalMomToCart rStar ((cStar / rStar ^ 2) * t + θ₀) 0 cStar 0

/-- Every reduced equilibrium $(r^*, x^*, 0, 0)$ at angular momentum $c^*$ lifts to a global
circular solution of the full Cartesian Hamiltonian system (Section 3, eq. (10))
with radius $r^*$ in the plane $\xi = x^*$. -/
theorem circularOrbit_isCartesianHamSolution_of_isReducedEquilibrium {A cStar rStar xStar : ℝ}
    (heq : IsReducedEquilibrium A cStar rStar xStar 0 0) (θ₀ : ℝ) :
    IsCartesianHamSolution A (circularOrbitCartPos rStar xStar cStar θ₀)
      (circularOrbitCartMom rStar cStar θ₀) := by
  obtain ⟨hr_pos, _, _, h1, h2⟩ := heq
  have hred : IsReducedHamSolution A cStar (fun _ ↦ rStar) (fun _ ↦ xStar)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    intro t
    exact ⟨hr_pos, hasDerivAt_const t rStar, hasDerivAt_const t xStar,
      by simpa [h1] using hasDerivAt_const t (0 : ℝ),
      by simpa [h2] using hasDerivAt_const t (0 : ℝ)⟩
  have haz : ∀ t : ℝ, reconstructedAzimuth cStar (fun _ ↦ rStar) θ₀ t =
      (cStar / rStar ^ 2) * t + θ₀ := by
    intro t
    simp [reconstructedAzimuth]
    ring
  have hcart := isCartesianHamSolution_of_isReducedHamSolution hred θ₀
  intro t
  obtain ⟨hnotMem, hQ_d, hP_d⟩ := hcart t
  have hQ_eq : (fun τ ↦ cylindricalPosToCart rStar (reconstructedAzimuth cStar (fun _ ↦ rStar) θ₀ τ)
      xStar) = circularOrbitCartPos rStar xStar cStar θ₀ := by
    ext τ i; fin_cases i <;> simp [circularOrbitCartPos, haz]
  have hP_eq : (fun τ ↦ cylindricalMomToCart rStar (reconstructedAzimuth cStar (fun _ ↦ rStar) θ₀ τ)
      0 cStar 0) = circularOrbitCartMom rStar cStar θ₀ := by
    ext τ i; fin_cases i <;> simp [circularOrbitCartMom, haz]
  rw [hQ_eq] at hnotMem hQ_d hP_d
  rw [hP_eq] at hQ_d hP_d
  exact ⟨hnotMem, hQ_d, hP_d⟩

/-- Periodicity of `circularOrbitCartPos` with minimal positive period
$T = 2 \pi r^{*2} / |c^*|$ for $r^* > 0$ and $c^* \neq 0$. -/
theorem circularOrbitCartPos_minimal_period {rStar xStar cStar θ₀ : ℝ}
    (hr : 0 < rStar) (hc : cStar ≠ 0) :
    let T : ℝ := 2 * Real.pi * rStar ^ 2 / |cStar|
    0 < T ∧
      (∀ t : ℝ, circularOrbitCartPos rStar xStar cStar θ₀ (t + T) =
        circularOrbitCartPos rStar xStar cStar θ₀ t) ∧
      (∀ t τ : ℝ, 0 < τ → τ < T →
        circularOrbitCartPos rStar xStar cStar θ₀ (t + τ) ≠
          circularOrbitCartPos rStar xStar cStar θ₀ t) := by
  dsimp only
  set T : ℝ := 2 * Real.pi * rStar ^ 2 / |cStar|
  have habs_pos : 0 < |cStar| := abs_pos.mpr hc
  have hr2_pos : 0 < rStar ^ 2 := sq_pos_of_ne_zero hr.ne'
  have hT_pos : 0 < T := by positivity
  refine ⟨hT_pos, ?_, ?_⟩
  · intro t
    have hshift : (cStar / rStar ^ 2) * (t + T) + θ₀ =
        ((cStar / rStar ^ 2) * t + θ₀) + (cStar / |cStar|) * (2 * Real.pi) := by
      dsimp only [T]
      field_simp [hr2_pos.ne', habs_pos.ne']
      ring
    rcases le_or_gt 0 cStar with hc0 | hc0
    · have hsign : cStar / |cStar| = 1 := by
        rw [abs_of_nonneg hc0, div_self hc]
      ext i; fin_cases i
      · simp [circularOrbitCartPos]
      · simp [circularOrbitCartPos, hshift, hsign, Real.cos_add_two_pi]
      · simp [circularOrbitCartPos, hshift, hsign, Real.sin_add_two_pi]
    · have hsign : cStar / |cStar| = -1 := by
        rw [abs_of_neg hc0, div_neg, div_self hc]
      have hshift_neg : (cStar / rStar ^ 2) * (t + T) + θ₀ =
          ((cStar / rStar ^ 2) * t + θ₀) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hshift, hsign]
        ring
      ext i; fin_cases i
      · simp [circularOrbitCartPos]
      · simp [circularOrbitCartPos, hshift_neg, ← sub_eq_add_neg, Real.cos_sub_two_pi]
      · simp [circularOrbitCartPos, hshift_neg, ← sub_eq_add_neg, Real.sin_sub_two_pi]
  · intro t τ hτ0 hτT heq
    set α : ℝ := (cStar / rStar ^ 2) * t + θ₀
    set δ : ℝ := (cStar / rStar ^ 2) * τ
    have hcos_eq : Real.cos (α + δ) = Real.cos α := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
      simp only [circularOrbitCartPos, cylindricalPosToCart_apply_one] at h1
      have h1' : rStar * Real.cos (α + δ) = rStar * Real.cos α := by
        convert h1 using 2; dsimp only [α, δ]; ring
      exact mul_left_cancel₀ hr.ne' h1'
    have hsin_eq : Real.sin (α + δ) = Real.sin α := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
      simp only [circularOrbitCartPos, cylindricalPosToCart_apply_two] at h2
      have h2' : rStar * Real.sin (α + δ) = rStar * Real.sin α := by
        convert h2 using 2; dsimp only [α, δ]; ring
      exact mul_left_cancel₀ hr.ne' h2'
    have hcos_δ : Real.cos δ = 1 := by
      have hadd := Real.cos_add α δ
      have hsinadd := Real.sin_add α δ
      have hsq := Real.cos_sq_add_sin_sq α
      linear_combination hcos_eq * Real.cos α + hsin_eq * Real.sin α -
        hadd * Real.cos α - hsinadd * Real.sin α + (1 - Real.cos δ) * hsq
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff δ).mp hcos_δ
    have hδ_pos : 0 < |δ| := by
      dsimp only [δ]
      rw [abs_mul, abs_div, abs_of_pos hr2_pos, abs_of_pos hτ0]
      positivity
    have hδ_lt : |δ| < 2 * Real.pi := by
      dsimp only [δ]
      rw [abs_mul, abs_div, abs_of_pos hr2_pos, abs_of_pos hτ0]
      dsimp only [T] at hτT
      have hτT' : τ * |cStar| < 2 * Real.pi * rStar ^ 2 := by
        rw [lt_div_iff₀ habs_pos] at hτT
        linarith [mul_comm τ |cStar|]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr2_pos]
      linarith
    have hk_ne : k ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul] at hk
      rw [← hk] at hδ_pos
      simp only [abs_zero, lt_self_iff_false] at hδ_pos
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk_ne
    have hδ_ge : 2 * Real.pi ≤ |δ| := by
      rw [← hk, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    linarith

/-- **Theorem 4.2 (Global Circular Orbit Theorem)**:
For every linear density parameter $A \in (0, 1/3]$ and every fixed bipolar sum $s^* > 2$,
let $d^* = d_+(s^*; A) \in (0, 2)$, $c_{\mathrm{mag}}^* = \mathrm{circularAngMomMag}(A, s^*, d^*)$,
$r^* = r(s^*, d^*) > 0$, and $x^* = x(s^*, d^*)$. Then:
1. Both the prograde ($c^* = c_{\mathrm{mag}}^*$) and retrograde ($c^* = -c_{\mathrm{mag}}^*$)
   circular orbits (Section 4, eq. (18)) solve the full Cartesian Hamiltonian
   system (Section 3, eq. (10)) and are periodic with minimal positive period
   $T = 2 \pi r^{*2} / |c^*|$;
2. Among all reduced equilibria $(r_0, x_0, 0, 0)$ ($r_0 > 0$) with bipolar sum $s(r_0, x_0) = s^*$,
   $(r_0, x_0, c_0)$ is uniquely determined up to orientation $c_0 \in \{c_{\mathrm{mag}}^*,
   -c_{\mathrm{mag}}^*\}$;
3. The orbital plane $\xi = x^*$ satisfies $x^* < -A < 0$ (strictly to the left of the
   $\eta\zeta$-plane). -/
theorem circular_orbit_existence_and_uniqueness {A sStar : ℝ}
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 3) (hs : 2 < sStar) :
    let dStar : ℝ := circularDiffPlus A sStar
    let cMag : ℝ := circularAngMomMag A sStar dStar
    let rStar : ℝ := radiusOfSD sStar dStar
    let xStar : ℝ := axialOfSD A sStar dStar
    0 < rStar ∧
      0 < cMag ∧
      (∀ cStar : ℝ, (cStar = cMag ∨ cStar = -cMag) → ∀ θ₀ : ℝ,
        IsCartesianHamSolution A (circularOrbitCartPos rStar xStar cStar θ₀)
          (circularOrbitCartMom rStar cStar θ₀) ∧
        (∀ t : ℝ, circularOrbitCartPos rStar xStar cStar θ₀
            (t + 2 * Real.pi * rStar ^ 2 / |cStar|) =
          circularOrbitCartPos rStar xStar cStar θ₀ t) ∧
        (∀ t τ : ℝ, 0 < τ → τ < 2 * Real.pi * rStar ^ 2 / |cStar| →
          circularOrbitCartPos rStar xStar cStar θ₀ (t + τ) ≠
            circularOrbitCartPos rStar xStar cStar θ₀ t)) ∧
      (∀ r₀ x₀ c₀ : ℝ, 0 < r₀ → cylindricalDistSum A r₀ x₀ = sStar →
        (IsReducedEquilibrium A c₀ r₀ x₀ 0 0 ↔
          r₀ = rStar ∧ x₀ = xStar ∧ (c₀ = cMag ∨ c₀ = -cMag))) ∧
      xStar < -A := by
  dsimp only
  set dStar : ℝ := circularDiffPlus A sStar
  set cMag : ℝ := circularAngMomMag A sStar dStar
  set rStar : ℝ := radiusOfSD sStar dStar
  set xStar : ℝ := axialOfSD A sStar dStar
  have hd_pos_Ioo : dStar ∈ Set.Ioo 0 2 := circularDiffPlus_mem_Ioo hA0 hs
  have hd_Ioo : dStar ∈ Set.Ioo (-2) 2 := ⟨by linarith [hd_pos_Ioo.1], hd_pos_Ioo.2⟩
  have hA_Icc : A ∈ Set.Icc (-(1 / 3)) (1 / 3) := ⟨by linarith, hA1⟩
  have hr_pos : 0 < rStar := radiusOfSD_pos hs hd_Ioo
  have hc_pos : 0 < cMag := circularAngMomMag_pos hA_Icc hs hd_Ioo
  have hF2 : reducedEqF2 A sStar dStar = 0 :=
    (reducedEqF2_eq_zero_iff hs hA0.ne').mpr (Or.inl rfl)
  refine ⟨hr_pos, hc_pos, ?_, ?_, ?_⟩
  · intro cStar hc_or θ₀
    have hc_ne : cStar ≠ 0 := by
      rcases hc_or with rfl | rfl <;> linarith
    have hF1 : reducedEqF1 A cStar sStar dStar = 0 := by
      rw [reducedEqF1_eq_zero_iff_abs_eq hA_Icc hs hd_Ioo]
      rcases hc_or with rfl | rfl
      · exact abs_of_pos hc_pos
      · rw [abs_neg, abs_of_pos hc_pos]
    have heq : IsReducedEquilibrium A cStar rStar xStar 0 0 :=
      isReducedEquilibrium_of_sd_eq_zero hs hd_Ioo hF1 hF2
    obtain ⟨_, hper, hmin⟩ := circularOrbitCartPos_minimal_period (xStar := xStar) (θ₀ := θ₀)
      hr_pos hc_ne
    exact ⟨circularOrbit_isCartesianHamSolution_of_isReducedEquilibrium heq θ₀, hper, hmin⟩
  · intro r₀ x₀ c₀ hr₀ hs₀
    rw [isReducedEquilibrium_iff_reducedEq hr₀, hs₀]
    set d₀ := cylindricalDistDiff A r₀ x₀
    have hd₀_Ioo : d₀ ∈ Set.Ioo (-2) 2 := cylindricalDistDiff_mem_Ioo_of_pos hr₀
    have hd₀_Icc : d₀ ∈ Set.Icc (-2) 2 := ⟨hd₀_Ioo.1.le, hd₀_Ioo.2.le⟩
    constructor
    · rintro ⟨_, _, hF1_0, hF2_0⟩
      have hd₀_eq : d₀ = dStar :=
        (existsUnique_mem_Icc_reducedEqF2_eq_zero hA0 hA1 hs).unique ⟨hd₀_Icc, hF2_0⟩
          ⟨⟨by linarith [hd_pos_Ioo.1], hd_pos_Ioo.2.le⟩, hF2⟩
      have hr₀_eq : r₀ = rStar := by
        calc
          r₀ = radiusOfSD (cylindricalDistSum A r₀ x₀) (cylindricalDistDiff A r₀ x₀) :=
              (radiusOfSD_cylindrical hr₀.le).symm
          _ = rStar := by rw [hs₀]; dsimp only [d₀] at hd₀_eq; rw [hd₀_eq]
      have hx₀_eq : x₀ = xStar := by
        calc
          x₀ = axialOfSD A (cylindricalDistSum A r₀ x₀) (cylindricalDistDiff A r₀ x₀) :=
              (axialOfSD_cylindrical A r₀ x₀).symm
          _ = xStar := by rw [hs₀]; dsimp only [d₀] at hd₀_eq; rw [hd₀_eq]
      rw [hd₀_eq, reducedEqF1_eq_zero_iff_abs_eq hA_Icc hs hd_Ioo, abs_eq hc_pos.le] at hF1_0
      exact ⟨hr₀_eq, hx₀_eq, hF1_0⟩
    · rintro ⟨rfl, rfl, hc₀⟩
      have hd₀_eq : d₀ = dStar := cylindricalDistDiff_of_sd hs hd_Ioo.1 hd_Ioo.2
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [hd₀_eq, reducedEqF1_eq_zero_iff_abs_eq hA_Icc hs hd_Ioo, abs_eq hc_pos.le]
        exact hc₀
      · rw [hd₀_eq]
        exact hF2
  · dsimp only [xStar]
    rw [axialOfSD_def]
    have hprod : 0 < dStar * sStar := mul_pos hd_pos_Ioo.1 (by linarith)
    linarith

/-! ### 4. Small-`A` Continuation (Theorem 4.1) and Leftward Orbital Shift (Remark 2) -/

/-- Perturbed circular-orbit radius $r(A) = r(s(A), d(A))$ along the implicit-function branch
for $c \neq 0$. -/
noncomputable def perturbedCircularRadius (c A : ℝ) : ℝ :=
  radiusOfSD (perturbedCircularSum c A) (perturbedCircularDiff c A)

/-- Perturbed circular-orbit axial position $x(A) = x(s(A), d(A))$ along the implicit-function
branch for $c \neq 0$. -/
noncomputable def perturbedCircularAxial (c A : ℝ) : ℝ :=
  axialOfSD A (perturbedCircularSum c A) (perturbedCircularDiff c A)

/-- At $A = 0$, the circular orbit lies in the equatorial $\eta\zeta$-plane ($x(0) = 0$). -/
@[simp]
theorem perturbedCircularAxial_zero (c : ℝ) : perturbedCircularAxial c 0 = 0 := by
  simp [perturbedCircularAxial, axialOfSD_def]

/-- **Theorem 4.1 (Small-$A$ continuation of circular orbits, lines 352–361)**:
For every nonzero angular momentum $c \neq 0$ and all $A$ sufficiently close to $0$,
$(r(A), x(A), 0, 0)$ is a reduced equilibrium with $r(A) > 0$, lifting to a family of periodic
circular orbits of eq. (10) with minimal period
$T(A) = 2 \pi r(A)^2 / |c|$. -/
theorem smallA_circular_orbit_continuation {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ A in 𝓝 (0 : ℝ),
      0 < perturbedCircularRadius c A ∧
        IsReducedEquilibrium A c (perturbedCircularRadius c A) (perturbedCircularAxial c A) 0 0 ∧
        (∀ θ₀ : ℝ,
          IsCartesianHamSolution A
            (circularOrbitCartPos (perturbedCircularRadius c A) (perturbedCircularAxial c A) c θ₀)
            (circularOrbitCartMom (perturbedCircularRadius c A) c θ₀)) := by
  filter_upwards [eventually_reducedEq_perturbedCircular hc,
    eventually_perturbedCircular_admissible hc] with A ⟨hF1, hF2⟩ ⟨hs_gt, hd_Ioo⟩
  have hr_pos : 0 < perturbedCircularRadius c A := radiusOfSD_pos hs_gt hd_Ioo
  have heq : IsReducedEquilibrium A c (perturbedCircularRadius c A)
      (perturbedCircularAxial c A) 0 0 :=
    isReducedEquilibrium_of_sd_eq_zero hs_gt hd_Ioo hF1 hF2
  exact ⟨hr_pos, heq, fun θ₀ ↦ circularOrbit_isCartesianHamSolution_of_isReducedEquilibrium heq θ₀⟩

/-- **Remark 2 (eq. (19), lines 414–421)**:
For every nonzero angular momentum $c \neq 0$, $d'(0) > 0$, so for all sufficiently small
$A > 0$ we have $d(A) > 0$ and $x(A) = -A - \frac{d(A) s(A)}{4} < 0$: the circular orbit
shifts strictly to the left of the $\eta\zeta$-plane. -/
theorem circular_orbit_leftward_shift_smallA {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ A in 𝓝[>] (0 : ℝ),
      0 < perturbedCircularDiff c A ∧ perturbedCircularAxial c A < 0 := by
  have hd_at0 : HasDerivAt (perturbedCircularDiff c) (deriv (perturbedCircularDiff c) 0) 0 :=
    ((contDiffAt_perturbedCircularDiff hc).differentiableAt (by simp)).hasDerivAt
  have hd_pos_slope : 0 < deriv (perturbedCircularDiff c) 0 :=
    deriv_perturbedCircularDiff_zero_pos hc
  have hd_ev : ∀ᶠ A in 𝓝[>] (0 : ℝ), 0 < perturbedCircularDiff c A := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd_at0).mono_left
      (nhdsWithin_mono (0 : ℝ) hsub)
    have hpos_ev := hlim.eventually (isOpen_Ioi.mem_nhds hd_pos_slope)
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with A hslope (hA : 0 < A)
    rw [zero_add] at hslope
    have hsmul : 0 < A • (A⁻¹ • (perturbedCircularDiff c A - perturbedCircularDiff c 0)) :=
      smul_pos hA hslope
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul,
      perturbedCircularDiff_zero, sub_zero] at hsmul
    exact hsmul
  have hs_ev : ∀ᶠ A in 𝓝[>] (0 : ℝ), 2 < perturbedCircularSum c A :=
    nhdsWithin_le_nhds ((eventually_perturbedCircular_admissible hc).mono fun _ h ↦ h.1)
  filter_upwards [hd_ev, hs_ev, self_mem_nhdsWithin] with A hd_pos hs_gt (hA : 0 < A)
  refine ⟨hd_pos, ?_⟩
  rw [perturbedCircularAxial, axialOfSD_def]
  have hprod : 0 < perturbedCircularDiff c A * perturbedCircularSum c A :=
    mul_pos hd_pos (by linarith)
  linarith

/-! ### 5. Quasi-Periodic Reconstruction (Section 5) -/

/-- Azimuthal angle advance $\Delta\theta = \int_0^T \frac{c}{r(\tau)^2} d\tau$ accumulated over
one period $T$ of a reduced trajectory. -/
noncomputable def reducedAzimuthAdvance (c : ℝ) (r : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, c / r τ ^ 2

/-- Periodic azimuthal fluctuation $\psi(t) = \int_0^t \frac{c}{r(\tau)^2} d\tau -
\frac{\Delta\theta}{T} t$ around linear drift. -/
noncomputable def reducedAzimuthFluctuation (c : ℝ) (r : ℝ → ℝ) (T t : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..t, c / r τ ^ 2) - (reducedAzimuthAdvance c r T / T) * t

/-- Two-angle torus embedding
$\Phi(\phi_1, \phi_2) = (x(t(\phi_1)), r(t(\phi_1))\cos(\phi_2 + \psi(t(\phi_1))),
r(t(\phi_1))\sin(\phi_2 + \psi(t(\phi_1))))$ with $t(\phi_1) = \phi_1 T / (2\pi)$,
parameterizing the invariant 2-torus generated by a $T$-periodic reduced trajectory. -/
noncomputable def reconstructedTorusMap (c : ℝ) (r x : ℝ → ℝ) (T φ₁ φ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let t := φ₁ * T / (2 * Real.pi)
  cylindricalPosToCart (r t) (φ₂ + reducedAzimuthFluctuation c r T t) (x t)

/-- **Section 5 Reconstruction Theorem (lines 436 & 499)**:
Let $(r, x, P_r, P_x)$ be a $T$-periodic solution ($T > 0$) of the reduced system
(Section 4, eq. (13)) at angular momentum $P_\theta = c$,
and let $\Delta\theta = \int_0^T \frac{c}{r(\tau)^2} d\tau$. Then:
1. The reconstructed 3D trajectory $Q(t) = (x(t), r(t)\cos\theta(t), r(t)\sin\theta(t))$ solves the
   full Cartesian Hamiltonian system (Section 3, eq. (10));
2. $Q(t) = \Phi(\omega_1 t, \theta_0 + \omega_2 t)$ where $\omega_1 = 2\pi / T$,
   $\omega_2 = \Delta\theta / T$, and $\Phi(\phi_1, \phi_2)$ is $2\pi$-periodic in both angles;
3. For every $k \in \mathbb{Z}$, $\theta(t + k T) = \theta(t) + k \Delta\theta$;
4. If the rotation number $\Delta\theta / (2\pi) = p / q$ ($q \in \mathbb{N}, q > 0$) is rational,
   $Q(t)$ is periodic of period $q T$;
5. If the rotation number $\Delta\theta / (2\pi)$ is irrational, then $(\omega_1, \omega_2)$ are
   $\mathbb{Q}$-linearly independent and $Q(t + k T) \neq Q(t)$ for every $k \in \mathbb{Z}
   \setminus \{0\}$ (quasi-periodic motion). -/
theorem quasiperiodic_reconstruction_of_reduced_periodic {A c T : ℝ} (hT : 0 < T)
    {r x Pr Px : ℝ → ℝ} (hsol : IsReducedHamSolution A c r x Pr Px)
    (hper : ∀ t : ℝ, r (t + T) = r t ∧ x (t + T) = x t) (θ₀ : ℝ) :
    let Δθ : ℝ := reducedAzimuthAdvance c r T
    let ω₁ : ℝ := 2 * Real.pi / T
    let ω₂ : ℝ := Δθ / T
    let θ : ℝ → ℝ := reconstructedAzimuth c r θ₀
    let Q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ cylindricalPosToCart (r t) (θ t) (x t)
    IsCartesianHamSolution A Q
        (fun t ↦ cylindricalMomToCart (r t) (θ t) (Pr t) c (Px t)) ∧
      (∀ t : ℝ, Q t = reconstructedTorusMap c r x T (ω₁ * t) (θ₀ + ω₂ * t)) ∧
      (∀ φ₁ φ₂ : ℝ,
        reconstructedTorusMap c r x T (φ₁ + 2 * Real.pi) φ₂ =
          reconstructedTorusMap c r x T φ₁ φ₂ ∧
        reconstructedTorusMap c r x T φ₁ (φ₂ + 2 * Real.pi) =
          reconstructedTorusMap c r x T φ₁ φ₂) ∧
      (∀ (t : ℝ) (k : ℤ), θ (t + (k : ℝ) * T) = θ t + (k : ℝ) * Δθ) ∧
      (∀ (p : ℤ) (q : ℕ), 0 < q → Δθ / (2 * Real.pi) = (p : ℝ) / q →
        ∀ t : ℝ, Q (t + (q : ℝ) * T) = Q t) ∧
      ((∀ (p : ℤ) (q : ℕ), 0 < q → Δθ / (2 * Real.pi) ≠ (p : ℝ) / q) →
        (∀ (a b : ℚ), (a : ℝ) * ω₁ + (b : ℝ) * ω₂ = 0 → a = 0 ∧ b = 0) ∧
        (∀ (t : ℝ) (k : ℤ), k ≠ 0 → Q (t + (k : ℝ) * T) ≠ Q t)) := by
  dsimp only
  set Δθ : ℝ := reducedAzimuthAdvance c r T
  set ω₁ : ℝ := 2 * Real.pi / T
  set ω₂ : ℝ := Δθ / T
  set θ : ℝ → ℝ := reconstructedAzimuth c r θ₀
  set Q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ cylindricalPosToCart (r t) (θ t) (x t)
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun s ↦ (hsol s).2.1.differentiableAt.continuousAt
  have hf_cont : Continuous (fun τ : ℝ ↦ c / r τ ^ 2) :=
    continuous_const.div (hr_cont.pow 2) fun s ↦ pow_ne_zero 2 (hsol s).1.ne'
  have hf_per : ∀ τ : ℝ, c / r (τ + T) ^ 2 = c / r τ ^ 2 := fun τ ↦ by
    rw [(hper τ).1]
  have hθ_step : ∀ t : ℝ, θ (t + T) = θ t + Δθ := by
    intro t
    dsimp only [θ, Δθ, reconstructedAzimuth, reducedAzimuthAdvance]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf_cont.intervalIntegrable (0 : ℝ) t) (hf_cont.intervalIntegrable t (t + T))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf_cont.intervalIntegrable (0 : ℝ) T) (hf_cont.intervalIntegrable T (t + T))
    have hcomp := intervalIntegral.integral_comp_add_right (f := fun τ ↦ c / r τ ^ 2)
      (a := (0 : ℝ)) (b := t) T
    have hshift : ∫ τ in (0 : ℝ)..t, c / r (τ + T) ^ 2 = ∫ τ in (0 : ℝ)..t, c / r τ ^ 2 :=
      intervalIntegral.integral_congr fun τ _ ↦ hf_per τ
    rw [zero_add] at hcomp
    linarith
  have hψ_step : ∀ t : ℝ,
      reducedAzimuthFluctuation c r T (t + T) = reducedAzimuthFluctuation c r T t := by
    intro t
    have h1 := hθ_step t
    dsimp only [θ, Δθ, reconstructedAzimuth] at h1
    dsimp only [reducedAzimuthFluctuation]
    have hdiv : (reducedAzimuthAdvance c r T / T) * T = reducedAzimuthAdvance c r T :=
      div_mul_cancel₀ _ hT.ne'
    linarith [show (reducedAzimuthAdvance c r T / T) * (t + T) =
      (reducedAzimuthAdvance c r T / T) * t + (reducedAzimuthAdvance c r T / T) * T by ring]
  have hθ_nat : ∀ (s : ℝ) (n : ℕ), θ (s + (n : ℝ) * T) = θ s + (n : ℝ) * Δθ := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : s + ((n + 1 : ℕ) : ℝ) * T = (s + (n : ℝ) * T) + T := by
        push_cast; ring
      rw [heq, hθ_step, ih]
      push_cast; ring
  have hθ_int : ∀ (t : ℝ) (k : ℤ), θ (t + (k : ℝ) * T) = θ t + (k : ℝ) * Δθ := by
    intro t k
    cases k with
    | ofNat n => simpa using hθ_nat t n
    | negSucc n =>
      have h1 := hθ_nat (t + (Int.negSucc n : ℤ) * T) (n + 1)
      have heq : t + (Int.negSucc n : ℤ) * T + ((n + 1 : ℕ) : ℝ) * T = t := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq] at h1
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h1 ⊢
      linarith
  have hnat_rx : ∀ (s : ℝ) (n : ℕ), r (s + (n : ℝ) * T) = r s ∧ x (s + (n : ℝ) * T) = x s := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : s + ((n + 1 : ℕ) : ℝ) * T = (s + (n : ℝ) * T) + T := by
        push_cast; ring
      rw [heq]
      exact ⟨(hper _).1.trans ih.1, (hper _).2.trans ih.2⟩
  have hr_int : ∀ (t : ℝ) (k : ℤ), r (t + (k : ℝ) * T) = r t ∧ x (t + (k : ℝ) * T) = x t := by
    intro t k
    cases k with
    | ofNat n => simpa using hnat_rx t n
    | negSucc n =>
      obtain ⟨hr1, hx1⟩ := hnat_rx (t + (Int.negSucc n : ℤ) * T) (n + 1)
      have heq : t + (Int.negSucc n : ℤ) * T + ((n + 1 : ℕ) : ℝ) * T = t := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq] at hr1 hx1
      exact ⟨hr1.symm, hx1.symm⟩
  refine ⟨isCartesianHamSolution_of_isReducedHamSolution hsol θ₀, ?_, ?_, hθ_int, ?_, ?_⟩
  · intro t
    have harg : ω₁ * t * T / (2 * Real.pi) = t := by
      dsimp only [ω₁]
      field_simp [hT.ne', Real.two_pi_pos.ne']
    have hang : (θ₀ + ω₂ * t) + reducedAzimuthFluctuation c r T t = θ t := by
      dsimp only [θ, ω₂, Δθ, reconstructedAzimuth, reducedAzimuthFluctuation]
      ring
    dsimp only [Q, reconstructedTorusMap]
    rw [harg, hang]
  · intro φ₁ φ₂
    constructor
    · have harg : (φ₁ + 2 * Real.pi) * T / (2 * Real.pi) = φ₁ * T / (2 * Real.pi) + T := by
        field_simp [Real.two_pi_pos.ne']
      dsimp only [reconstructedTorusMap]
      rw [harg, (hper _).1, (hper _).2, hψ_step]
    · dsimp only [reconstructedTorusMap]
      have hang : (φ₂ + 2 * Real.pi) + reducedAzimuthFluctuation c r T (φ₁ * T / (2 * Real.pi)) =
          (φ₂ + reducedAzimuthFluctuation c r T (φ₁ * T / (2 * Real.pi))) +
            ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        ring
      ext i; fin_cases i
      · simp
      · simp only; rw [hang]; simp
      · simp only; rw [hang]; simp
  · intro p q hq hrat t
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hΔθ : (q : ℝ) * Δθ = (p : ℝ) * (2 * Real.pi) := by
      rw [div_eq_div_iff Real.two_pi_pos.ne' hq_ne] at hrat
      linarith [mul_comm Δθ (q : ℝ)]
    have hθ_q : θ (t + (q : ℝ) * T) = θ t + (p : ℝ) * (2 * Real.pi) := by
      have h1 := hθ_int t (q : ℤ)
      simpa [hΔθ] using h1
    obtain ⟨hr_q, hx_q⟩ := hr_int t (q : ℤ)
    simp only [Int.cast_natCast] at hr_q hx_q
    ext i; fin_cases i
    · simp [hx_q]
    · simp only; rw [hr_q, hθ_q]; simp
    · simp only; rw [hr_q, hθ_q]; simp
  · intro hirr
    refine ⟨?_, ?_⟩
    · intro a b hlin
      have hcomb : (a : ℝ) * (2 * Real.pi) + (b : ℝ) * Δθ = 0 := by
        dsimp only [ω₁, ω₂] at hlin
        have hmul := congrArg (· * T) hlin
        rw [add_mul, mul_assoc (a : ℝ), div_mul_cancel₀ _ hT.ne',
          mul_assoc (b : ℝ), div_mul_cancel₀ _ hT.ne', zero_mul] at hmul
        exact hmul
      by_cases hb : b = 0
      · subst hb
        simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero,
          Real.two_pi_pos.ne', or_false] at hcomb
        exact ⟨Rat.cast_eq_zero.mp hcomb, rfl⟩
      · exfalso
        have hrat : Δθ / (2 * Real.pi) = (-a / b : ℚ) := by
          have hb_ne : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
          rw [Rat.cast_div, Rat.cast_neg, div_eq_div_iff Real.two_pi_pos.ne' hb_ne]
          linarith [mul_comm Δθ (b : ℝ), mul_comm (-(a : ℝ)) (2 * Real.pi)]
        set q0 : ℚ := -a / b
        exact hirr q0.num q0.den q0.den_pos (by simpa [Rat.cast_def] using hrat)
    · intro t k hk heq
      obtain ⟨hr_k, _⟩ := hr_int t k
      have hr_pos : 0 < r t := (hsol t).1
      have hθ_k : θ (t + (k : ℝ) * T) = θ t + (k : ℝ) * Δθ := hθ_int t k
      have hcos_eq : Real.cos (θ t + (k : ℝ) * Δθ) = Real.cos (θ t) := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
        simp only [cylindricalPosToCart_apply_one, hr_k, hθ_k] at h1
        exact mul_left_cancel₀ hr_pos.ne' h1
      have hsin_eq : Real.sin (θ t + (k : ℝ) * Δθ) = Real.sin (θ t) := by
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
        simp only [cylindricalPosToCart_apply_two, hr_k, hθ_k] at h2
        exact mul_left_cancel₀ hr_pos.ne' h2
      have hcos_δ : Real.cos ((k : ℝ) * Δθ) = 1 := by
        have hadd := Real.cos_add (θ t) ((k : ℝ) * Δθ)
        have hsinadd := Real.sin_add (θ t) ((k : ℝ) * Δθ)
        have hsq := Real.cos_sq_add_sin_sq (θ t)
        linear_combination hcos_eq * Real.cos (θ t) + hsin_eq * Real.sin (θ t) -
          hadd * Real.cos (θ t) - hsinadd * Real.sin (θ t) + (1 - Real.cos ((k : ℝ) * Δθ)) * hsq
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff ((k : ℝ) * Δθ)).mp hcos_δ
      rcases lt_trichotomy 0 k with hk_pos | rfl | hk_neg
      · have hrat : Δθ / (2 * Real.pi) = (m : ℝ) / (k.toNat : ℕ) := by
          have hk_eq : (k : ℝ) = (k.toNat : ℕ) := by
            exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
          have hq_pos : 0 < k.toNat := Int.pos_iff_toNat_pos.mp hk_pos
          have hq_ne : ((k.toNat : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          rw [div_eq_div_iff Real.two_pi_pos.ne' hq_ne]
          rw [hk_eq] at hm
          linarith [mul_comm Δθ ((k.toNat : ℕ) : ℝ)]
        exact hirr m k.toNat (Int.pos_iff_toNat_pos.mp hk_pos) hrat
      · exact hk rfl
      · have hk_neg_pos : 0 < -k := Int.neg_pos.mpr hk_neg
        have hq_pos : 0 < (-k).toNat := Int.pos_iff_toNat_pos.mp hk_neg_pos
        have hk_eq : (k : ℝ) = -(((-k).toNat : ℕ) : ℝ) := by
          have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hk_neg_pos.le
          have h2 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast h1
          linarith
        have hq_ne : (((-k).toNat : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have hrat : Δθ / (2 * Real.pi) = (-m : ℤ) / ((-k).toNat : ℕ) := by
          rw [Int.cast_neg, div_eq_div_iff Real.two_pi_pos.ne' hq_ne]
          rw [hk_eq] at hm
          linarith [mul_comm Δθ (((-k).toNat : ℕ) : ℝ)]
        exact hirr (-m) (-k).toNat hq_pos hrat

end Papers.arxiv_2411_14240

end
