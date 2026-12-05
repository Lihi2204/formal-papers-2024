module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Physical Applications and Steady-State Benchmarks of the Kuramoto Model

This module formalizes the physical applications and benchmark steady-state dynamics in Section 4
of Abhiram Gorle, *Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`):

1. **Lossless AC Power Network**: nodal admittance matrices with zero row-sums, voltage phasors,
   Kirchhoff current injections, complex power balance, active power extraction for purely
   susceptive transmission lines, and equivalence between first-order power-balance integrators
   and the Kuramoto model.
2. **Coupled Spring-Oscillator Ring**: pairwise chord-squared spring potential on the unit circle,
   cosine difference identity, elastic torque via differentiation, and overdamped limit to the
   Kuramoto dynamics.
3. **Kuramoto–Vicsek Vehicle Coordination**: unit-speed planar kinematics under zero control
   (straight-line motion) and nonzero constant angular velocity control (circular motion of radius
   `1 / |ω|`), total pairwise ring potential, its Fréchet and coordinate partial derivatives, and
   the negative-gradient heading control law.
4. **Steady-State Benchmarks**: uncoupled linear phase evolution (`A = 0`) and the equally-spaced
   5-oscillator cyclic splay solution with vanishing coupling sum and constant angular velocity `5`.

(Numerical simulation plots and interactive visualizations in the remainder of Section 4 are
descriptive rather than theorem-bearing and are not formalized here.)

## Main declarations

* `Papers.«arxiv-2411.17925».admittanceMatrix`,
  `Papers.«arxiv-2411.17925».admittanceMatrix_mulVec_one`: nodal admittance matrix and zero
  row-sum property `Y *ᵥ 1 = 0`.
* `Papers.«arxiv-2411.17925».voltagePhasor`, `Papers.«arxiv-2411.17925».currentInjection`,
  `Papers.«arxiv-2411.17925».complexPowerInjection`,
  `Papers.«arxiv-2411.17925».complexPowerInjection_eq`,
  `Papers.«arxiv-2411.17925».powerNetwork_activePower_eq`,
  `Papers.«arxiv-2411.17925».powerNetwork_kuramoto_eq`: AC power flow balance and equivalence with
  Kuramoto phase dynamics.
* `Papers.«arxiv-2411.17925».springPotential`, `Papers.«arxiv-2411.17925».springPotential_eq_cos`,
  `Papers.«arxiv-2411.17925».hasDerivAt_springPotential`,
  `Papers.«arxiv-2411.17925».overdampedSpring_kuramoto_eq`: elastic ring potential and overdamped
  spring-oscillator equations.
* `Papers.«arxiv-2411.17925».vicsek_zeroControl_line`,
  `Papers.«arxiv-2411.17925».vicsek_constControl_circle`,
  `Papers.«arxiv-2411.17925».totalRingPotential`,
  `Papers.«arxiv-2411.17925».hasFDerivAt_totalRingPotential`,
  `Papers.«arxiv-2411.17925».vicsek_gradientControl_eq`: Kuramoto–Vicsek kinematic trajectories and
  negative-gradient heading control law.
* `Papers.«arxiv-2411.17925».manim_caseA_solution`,
  `Papers.«arxiv-2411.17925».manim_caseB_cycle5_splay_solution`: uncoupled linear
  trajectory and 5-cycle splay steady-state benchmark.

## Source correspondence

Corresponds to Section 4 (`Applications and Simulations`) of
`main.tex` (`arXiv:2411.17925`):

- Section 4.1 (`Kuramoto in a Power Network`): `admittanceMatrix`, `admittanceMatrix_mulVec_one`,
  `voltagePhasor`, `currentInjection`, `complexPowerInjection`, `complexPowerInjection_eq`,
  `powerNetwork_activePower_eq`, `powerNetwork_kuramoto_eq`.
- Section 4.2 (`Coupled Oscillator Network`): `springPotential`, `springPotential_eq_cos`,
  `hasDerivAt_springPotential`, `neg_deriv_springPotential`, `overdampedSpring_kuramoto_eq`.
- Section 4.3 (`Vehicle Coordination: Kuramoto-Vicsek Model`): `vicsek_zeroControl_line`,
  `vicsek_constControl_circle`, `totalRingPotential`, `hasFDerivAt_totalRingPotential`,
  `fderiv_totalRingPotential_single`, `vicsek_gradientControl_eq`.
- Section 4.6 (`Manim Animations`, Cases A and B): `manim_caseA_solution`, `cycle5Coupling`,
  `manim_caseB_cycle5_coupling_sum_eq_zero`, `manim_caseB_cycle5_splay_solution`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17925

open scoped Matrix

/-! ### Section 4.1: Kuramoto in a Lossless AC Power Network -/

section PowerNetwork

/-- Nodal admittance matrix `Y` associated with off-diagonal branch admittances `y i j`
(representing `-1 / Z_{ij}`): off-diagonal entries `(i, j)` (`i ≠ j`) equal `y i j`, and
diagonal entries `(i, i)` equal `-∑ k ∈ Finset.univ.erase i, y i k` so that row sums vanish. -/
def admittanceMatrix {V : Type*} [Fintype V] [DecidableEq V] (y : V → V → ℂ) :
    Matrix V V ℂ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, y i k else y i j

@[simp]
theorem admittanceMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → V → ℂ) (i j : V) :
    admittanceMatrix y i j = if i = j then -∑ k ∈ Finset.univ.erase i, y i k else y i j :=
  rfl

/-- Diagonal entry of the nodal admittance matrix `admittanceMatrix y`. -/
theorem admittanceMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → V → ℂ) (i : V) :
    admittanceMatrix y i i = -∑ k ∈ Finset.univ.erase i, y i k := by
  simp

/-- Off-diagonal entry of the nodal admittance matrix `admittanceMatrix y`. -/
theorem admittanceMatrix_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → V → ℂ) {i j : V} (hij : i ≠ j) :
    admittanceMatrix y i j = y i j := by
  simp [hij]

/-- Symmetry of off-diagonal branch admittances implies symmetry of `admittanceMatrix y`. -/
theorem admittanceMatrix_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → V → ℂ) (hy : ∀ i j, y i j = y j i) :
    (admittanceMatrix y)ᵀ = admittanceMatrix y := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.transpose_apply, admittanceMatrix_diag]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    rw [Matrix.transpose_apply, admittanceMatrix_offDiag y hij,
      admittanceMatrix_offDiag y hji, hy j i]

/-- Every row of `admittanceMatrix y` sums to zero (`Y *ᵥ 1 = 0`). -/
theorem admittanceMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → V → ℂ) :
    admittanceMatrix y *ᵥ 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ admittanceMatrix y i j) (Finset.mem_univ i)]
  rw [admittanceMatrix_diag]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, admittanceMatrix y i j =
        ∑ j ∈ Finset.univ.erase i, y i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact admittanceMatrix_offDiag y (Finset.ne_of_mem_erase hj).symm
  rw [hsum, neg_add_cancel]

/-- Nodal voltage phasor `V_i = |V_i| exp(i θ_i)` at bus `i`. -/
noncomputable def voltagePhasor {V : Type*} (Vmag θ : V → ℝ) (i : V) : ℂ :=
  (Vmag i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)

/-- Definitional unfolding lemma for `voltagePhasor`. -/
theorem voltagePhasor_def {V : Type*} (Vmag θ : V → ℝ) (i : V) :
    voltagePhasor Vmag θ i = (Vmag i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) :=
  rfl

/-- Nodal current injection vector `I = Y *ᵥ V` determined by Kirchhoff's current law. -/
noncomputable def currentInjection {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (Vmag θ : V → ℝ) : V → ℂ :=
  Y *ᵥ voltagePhasor Vmag θ

/-- Definitional unfolding lemma for `currentInjection`. -/
theorem currentInjection_def {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (Vmag θ : V → ℝ) :
    currentInjection Y Vmag θ = Y *ᵥ voltagePhasor Vmag θ :=
  rfl

/-- Entrywise expansion of `currentInjection` at node `i`. -/
theorem currentInjection_apply {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (Vmag θ : V → ℝ) (i : V) :
    currentInjection Y Vmag θ i = ∑ j : V, Y i j * voltagePhasor Vmag θ j :=
  rfl

/-- Complex power injection `S_i = V_i * conj(I_i)` at node `i`. -/
noncomputable def complexPowerInjection {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (Vmag θ : V → ℝ) (i : V) : ℂ :=
  voltagePhasor Vmag θ i * starRingEnd ℂ (currentInjection Y Vmag θ i)

/-- Definitional unfolding lemma for `complexPowerInjection`. -/
theorem complexPowerInjection_def {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (Vmag θ : V → ℝ) (i : V) :
    complexPowerInjection Y Vmag θ i =
      voltagePhasor Vmag θ i * starRingEnd ℂ (currentInjection Y Vmag θ i) :=
  rfl

/-- AC power balance identity expressing complex power injection `S_i` in terms of voltage
magnitudes, phase differences, and conjugated admittance entries. -/
theorem complexPowerInjection_eq {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (Vmag θ : V → ℝ) (i : V) :
    complexPowerInjection Y Vmag θ i =
      ∑ j : V, starRingEnd ℂ (Y i j) * (Vmag i : ℂ) * (Vmag j : ℂ) *
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
  rw [complexPowerInjection_def, currentInjection_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, voltagePhasor_def, voltagePhasor_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hexp :
      Complex.exp ((θ i : ℂ) * Complex.I) * Complex.exp ((θ j : ℂ) * -Complex.I) =
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Vmag i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) *
        (starRingEnd ℂ (Y i j) * ((Vmag j : ℂ) * Complex.exp ((θ j : ℂ) * -Complex.I)))
      = starRingEnd ℂ (Y i j) * (Vmag i : ℂ) * (Vmag j : ℂ) *
          (Complex.exp ((θ i : ℂ) * Complex.I) * Complex.exp ((θ j : ℂ) * -Complex.I)) := by
        ring
    _ = starRingEnd ℂ (Y i j) * (Vmag i : ℂ) * (Vmag j : ℂ) *
          Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
        rw [hexp]

/-- Active power injection `P_i = Re(S_i)` for a lossless transmission network with purely
susceptive off-diagonal admittances `Y_{ij} = i B_{ij}` (`i ≠ j`). -/
theorem powerNetwork_activePower_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Y : Matrix V V ℂ) (B : V → V → ℝ)
    (hY : Y = admittanceMatrix (fun i j ↦ (B i j : ℂ) * Complex.I))
    (Vmag θ : V → ℝ) (i : V) :
    (complexPowerInjection Y Vmag θ i).re =
      ∑ j : V, (Vmag i * Vmag j * B i j) * Real.sin (θ i - θ j) := by
  rw [complexPowerInjection_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  subst hY
  by_cases hij : i = j
  · subst hij
    rw [admittanceMatrix_diag, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, Real.sin_zero, mul_zero]
    simp [Complex.mul_re]
  · rw [admittanceMatrix_offDiag _ hij, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Equivalence between the first-order power-balance integrator model
`θ'_i = P_i - Re(S_i)` and the Kuramoto oscillator equation for a lossless AC network. -/
theorem powerNetwork_kuramoto_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Y : Matrix V V ℂ) (B : V → V → ℝ)
    (hY : Y = admittanceMatrix (fun i j ↦ (B i j : ℂ) * Complex.I))
    (Vmag P : V → ℝ) (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i) (P i - (complexPowerInjection Y Vmag (θ t) i).re) t ↔
      HasDerivAt (fun s ↦ θ s i)
        (P i - ∑ j : V, (Vmag i * Vmag j * B i j) * Real.sin (θ t i - θ t j)) t := by
  rw [powerNetwork_activePower_eq Y B hY Vmag (θ t) i]

end PowerNetwork

/-! ### Section 4.2: Coupled Spring-Oscillator Ring -/

section SpringRing

/-- Elastic potential energy `(k / 2) * ((cos θ₁ - cos θ₂)^2 + (sin θ₁ - sin θ₂)^2)` of an
ideal spring with stiffness `k` connecting two particles on the unit circle at angles `θ₁, θ₂`. -/
noncomputable def springPotential (k θ₁ θ₂ : ℝ) : ℝ :=
  (k / 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2)

/-- Definitional unfolding lemma for `springPotential`. -/
theorem springPotential_def (k θ₁ θ₂ : ℝ) :
    springPotential k θ₁ θ₂ =
      (k / 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) :=
  rfl

/-- Trigonometric reduction of the pairwise spring potential on the unit circle:
`springPotential k θ₁ θ₂ = k * (1 - cos (θ₁ - θ₂))`. -/
theorem springPotential_eq_cos (k θ₁ θ₂ : ℝ) :
    springPotential k θ₁ θ₂ = k * (1 - Real.cos (θ₁ - θ₂)) := by
  rw [springPotential_def, Real.cos_sub]
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  linear_combination (k / 2) * h1 + (k / 2) * h2

/-- Derivative of `x ↦ springPotential k x θ₂` with respect to `x` is `k * sin (x - θ₂)`. -/
theorem hasDerivAt_springPotential (k x θ₂ : ℝ) :
    HasDerivAt (fun y ↦ springPotential k y θ₂) (k * Real.sin (x - θ₂)) x := by
  have hfn : (fun y ↦ springPotential k y θ₂) = (fun y ↦ k * (1 - Real.cos (y - θ₂))) := by
    ext y
    exact springPotential_eq_cos k y θ₂
  rw [hfn]
  have hsub : HasDerivAt (fun y : ℝ ↦ y - θ₂) 1 x := (hasDerivAt_id x).sub_const θ₂
  have hdiff : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos (y - θ₂)) (0 - -Real.sin (x - θ₂) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hsub.cos
  convert hdiff.const_mul k using 1
  ring

/-- Elastic torque `-∂/∂x springPotential k x θ₂` acting on particle `1` equals
`-k * sin (x - θ₂)`. -/
theorem neg_deriv_springPotential (k x θ₂ : ℝ) :
    -deriv (fun y ↦ springPotential k y θ₂) x = -k * Real.sin (x - θ₂) := by
  rw [(hasDerivAt_springPotential k x θ₂).deriv]
  ring

/-- Overdamped limit (`m = 0`, `d > 0`) of Newton's second law for a ring of spring-coupled
particles, yielding natural frequencies `τ_i / d` and coupling strengths `k_{ij} / d`. -/
theorem overdampedSpring_kuramoto_eq {V : Type*} [Fintype V] (d τ : ℝ) (hd : 0 < d)
    (k : V → V → ℝ) (θ : V → ℝ) (θ' : ℝ) (i : V) :
    d * θ' = τ - ∑ j : V, k i j * Real.sin (θ i - θ j) ↔
      θ' = τ / d - ∑ j : V, (k i j / d) * Real.sin (θ i - θ j) := by
  have hsum :
      ∑ j : V, (k i j / d) * Real.sin (θ i - θ j) =
        (∑ j : V, k i j * Real.sin (θ i - θ j)) / d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_eq_mul_div]
  rw [hsum, ← sub_div, eq_div_iff hd.ne', mul_comm]

/-- Derivative-level equivalence for the overdamped (`m = 0`, `d > 0`) spring-oscillator
ring dynamics. -/
theorem overdampedSpring_hasDerivAt_eq {V : Type*} [Fintype V] (d τ : ℝ) (hd : 0 < d)
    (k : V → V → ℝ) (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i) ((τ - ∑ j : V, k i j * Real.sin (θ t i - θ t j)) / d) t ↔
      HasDerivAt (fun s ↦ θ s i) (τ / d - ∑ j : V, (k i j / d) * Real.sin (θ t i - θ t j)) t := by
  have hval :
      (τ - ∑ j : V, k i j * Real.sin (θ t i - θ t j)) / d =
        τ / d - ∑ j : V, (k i j / d) * Real.sin (θ t i - θ t j) :=
    (overdampedSpring_kuramoto_eq d τ hd k (θ t)
      ((τ - ∑ j : V, k i j * Real.sin (θ t i - θ t j)) / d) i).mp
      (mul_div_cancel₀ _ hd.ne')
  rw [hval]

end SpringRing

/-! ### Section 4.3: Vehicle Coordination — Kuramoto–Vicsek Model -/

section Vicsek

/-- Under zero angular control (`θ' = 0`), a unit-speed planar vehicle `r' = exp(i θ)` moves
along a straight line with constant heading `θ 0`. -/
theorem vicsek_zeroControl_line (r : ℝ → ℂ) (θ : ℝ → ℝ)
    (hr : ∀ t, HasDerivAt r (Complex.exp ((θ t : ℂ) * Complex.I)) t)
    (hθ : ∀ t, HasDerivAt θ 0 t) :
    ∀ t, r t = r 0 + (t : ℂ) * Complex.exp ((θ 0 : ℂ) * Complex.I) := by
  have hθ_const : ∀ t, θ t = θ 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s ↦ (hθ s).differentiableAt)
      (fun s ↦ (hθ s).deriv) t 0
  let c : ℂ := Complex.exp ((θ 0 : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun s ↦ r s - (r 0 + (s : ℂ) * c)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ r 0 + (x : ℂ) * c) (0 + 1 * c) s :=
      (hasDerivAt_const s (r 0)).add ((hasDerivAt_id s).ofReal_comp.mul_const c)
    have hrs : HasDerivAt r c s := by
      simpa [c, hθ_const s] using hr s
    convert hrs.sub hlin using 1
    ring
  intro t
  have hgt : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 0 := by
    simp [g]
  rw [hg0] at hgt
  exact sub_eq_zero.mp hgt

/-- Under nonzero constant angular velocity control (`θ' = ω ≠ 0`), a unit-speed planar vehicle
`r' = exp(i θ)` traverses a circle of radius `1 / |ω|`. -/
theorem vicsek_constControl_circle (r : ℝ → ℂ) (θ : ℝ → ℝ) (ω : ℝ) (hω : ω ≠ 0)
    (hθ : ∀ t, HasDerivAt θ ω t)
    (hr : ∀ t, HasDerivAt r (Complex.exp ((θ t : ℂ) * Complex.I)) t) :
    ∀ t, ‖r t - (r 0 + (Complex.I / (ω : ℂ)) * Complex.exp ((θ 0 : ℂ) * Complex.I))‖ =
      1 / |ω| := by
  have hθ_lin : ∀ t, θ t = θ 0 + ω * t := by
    intro t
    let dθ : ℝ → ℝ := fun s ↦ θ s - (θ 0 + ω * s)
    have hdθ : ∀ s, HasDerivAt dθ 0 s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ ↦ θ 0 + ω * x) (0 + ω * 1) s :=
        (hasDerivAt_const s (θ 0)).add ((hasDerivAt_id s).const_mul ω)
      convert (hθ s).sub h1 using 1
      ring
    have h0 : dθ 0 = 0 := by simp [dθ]
    have ht : dθ t = dθ 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hdθ s).differentiableAt)
        (fun s ↦ (hdθ s).deriv) t 0
    rw [h0] at ht
    exact sub_eq_zero.mp ht
  let c₀ : ℂ := r 0 + (Complex.I / (ω : ℂ)) * Complex.exp ((θ 0 : ℂ) * Complex.I)
  let φ : ℝ → ℂ := fun s ↦
    r s - (c₀ - (Complex.I / (ω : ℂ)) * Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I))
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hφ_deriv : ∀ s, HasDerivAt φ 0 s := by
    intro s
    have harg :
        HasDerivAt (fun x : ℝ ↦ ((θ 0 + ω * x : ℝ) : ℂ) * Complex.I)
          ((ω : ℂ) * Complex.I) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((θ 0 + ω * x : ℝ) : ℂ)) (ω : ℂ) s := by
        have hre : HasDerivAt (fun x : ℝ ↦ θ 0 + ω * x) (0 + ω * 1) s :=
          (hasDerivAt_const s (θ 0)).add ((hasDerivAt_id s).const_mul ω)
        simpa using hre.ofReal_comp
      simpa using h1.mul_const Complex.I
    have hexp :
        HasDerivAt (fun x : ℝ ↦ Complex.exp (((θ 0 + ω * x : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) s :=
      (Complex.hasDerivAt_exp _).comp s harg
    have hscaled :
        HasDerivAt
          (fun x : ℝ ↦
            c₀ - (Complex.I / (ω : ℂ)) * Complex.exp (((θ 0 + ω * x : ℝ) : ℂ) * Complex.I))
          (0 - (Complex.I / (ω : ℂ)) *
            (Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I))) s :=
      (hasDerivAt_const s c₀).sub (hexp.const_mul (Complex.I / (ω : ℂ)))
    have hcoeff :
        0 - (Complex.I / (ω : ℂ)) *
            (Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) =
          Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I) := by
      field_simp [hωC]
      rw [Complex.I_sq]
      ring
    have hrs : HasDerivAt r (Complex.exp (((θ 0 + ω * s : ℝ) : ℂ) * Complex.I)) s := by
      simpa [hθ_lin s] using hr s
    convert hrs.sub hscaled using 1
    rw [hcoeff, sub_self]
  intro t
  have hφt : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ (hφ_deriv s).deriv) t 0
  have hφ0 : φ 0 = 0 := by
    simp [φ, c₀]
  rw [hφ0] at hφt
  have hdiff :
      r t - c₀ = -(Complex.I / (ω : ℂ)) * Complex.exp (((θ 0 + ω * t : ℝ) : ℂ) * Complex.I) := by
    linear_combination hφt
  rw [hdiff, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Total pairwise spring potential `(1 / 2) * ∑ u, ∑ v, springPotential (a u v) (θ u) (θ v)`
for a vehicle formation with coupling matrix `a`. -/
noncomputable def totalRingPotential {V : Type*} [Fintype V] (a : V → V → ℝ) (θ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, springPotential (a u v) (θ u) (θ v)

/-- Definitional unfolding lemma for `totalRingPotential`. -/
theorem totalRingPotential_def {V : Type*} [Fintype V] (a : V → V → ℝ) (θ : V → ℝ) :
    totalRingPotential a θ =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, springPotential (a u v) (θ u) (θ v) :=
  rfl

/-- Total Fréchet derivative of `totalRingPotential a` at heading configuration `θ`. -/
theorem hasFDerivAt_totalRingPotential {V : Type*} [Fintype V] (a : V → V → ℝ)
    (θ : V → ℝ) :
    HasFDerivAt (totalRingPotential a)
      ((1 / 2 : ℝ) • ∑ u : V, ∑ v : V,
        (a u v * Real.sin (θ u - θ v)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) θ := by
  have hterm :
      ∀ u v : V,
        HasFDerivAt (fun x : V → ℝ ↦ springPotential (a u v) (x u) (x v))
          ((a u v * Real.sin (θ u - θ v)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) θ := by
    intro u v
    let L : (V → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    have hL : HasFDerivAt (fun x : V → ℝ ↦ x u - x v) L θ := L.hasFDerivAt
    have hd : HasDerivAt (fun y : ℝ ↦ springPotential (a u v) y 0)
        (a u v * Real.sin (θ u - θ v)) (θ u - θ v) := by
      simpa using hasDerivAt_springPotential (a u v) (θ u - θ v) 0
    have hcomp :
        HasFDerivAt (fun x : V → ℝ ↦ springPotential (a u v) (x u - x v) 0)
          ((a u v * Real.sin (θ u - θ v)) • L) θ :=
      hd.comp_hasFDerivAt (f := fun x : V → ℝ ↦ x u - x v) θ hL
    have hfn :
        (fun x : V → ℝ ↦ springPotential (a u v) (x u - x v) 0) =
          (fun x : V → ℝ ↦ springPotential (a u v) (x u) (x v)) := by
      ext x
      simp [springPotential_eq_cos]
    rwa [hfn] at hcomp
  have hsum :
      HasFDerivAt (fun x : V → ℝ ↦ ∑ u : V, ∑ v : V, springPotential (a u v) (x u) (x v))
        (∑ u : V, ∑ v : V,
          (a u v * Real.sin (θ u - θ v)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) u -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) θ :=
    HasFDerivAt.fun_sum fun u _ ↦ HasFDerivAt.fun_sum fun v _ ↦ hterm u v
  exact hsum.const_smul (1 / 2 : ℝ)

/-- Coordinate partial derivative `∂/∂θ_i (totalRingPotential a θ)` along standard basis
vector `Pi.single i 1` when `a` is symmetric. -/
theorem fderiv_totalRingPotential_single {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (ha : ∀ u v, a u v = a v u) (θ : V → ℝ) (i : V) :
    fderiv ℝ (totalRingPotential a) θ (Pi.single i 1) =
      ∑ j : V, a i j * Real.sin (θ i - θ j) := by
  rw [(hasFDerivAt_totalRingPotential a θ).fderiv]
  simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have hfirst :
      ∑ u : V, ∑ v : V, a u v * Real.sin (θ u - θ v) * (Pi.single i (1 : ℝ) : V → ℝ) u =
        ∑ j : V, a i j * Real.sin (θ i - θ j) := by
    have hcollapse :
        ∑ u : V, ∑ v : V, a u v * Real.sin (θ u - θ v) * (Pi.single i (1 : ℝ) : V → ℝ) u =
          ∑ v : V, a i v * Real.sin (θ i - θ v) * (Pi.single i (1 : ℝ) : V → ℝ) i :=
      Finset.sum_eq_single i (fun u _ hui ↦ by simp [Pi.single_eq_of_ne hui])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [hcollapse]
    simp
  have hsecond :
      ∑ u : V, ∑ v : V, a u v * Real.sin (θ u - θ v) * (Pi.single i (1 : ℝ) : V → ℝ) v =
        -∑ j : V, a i j * Real.sin (θ i - θ j) := by
    rw [Finset.sum_comm]
    have hcollapse :
        ∑ v : V, ∑ u : V, a u v * Real.sin (θ u - θ v) * (Pi.single i (1 : ℝ) : V → ℝ) v =
          ∑ u : V, a u i * Real.sin (θ u - θ i) * (Pi.single i (1 : ℝ) : V → ℝ) i :=
      Finset.sum_eq_single i (fun v _ hvi ↦ by simp [Pi.single_eq_of_ne hvi])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [hcollapse, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub : θ u - θ i = -(θ i - θ u) := by ring
    rw [Pi.single_eq_same, mul_one, ha u i, hsub, Real.sin_neg, mul_neg]
  rw [hfirst, hsecond]
  ring

/-- Affine negative-gradient heading control law `ω₀ - K * ∂_i (totalRingPotential a θ)`
reduces to the Kuramoto coupling law `ω₀ - K * ∑ j, a_{ij} sin(θ_i - θ_j)` when `a` is
symmetric. -/
theorem vicsek_gradientControl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (ha : ∀ u v, a u v = a v u) (ω₀ K : ℝ) (θ : V → ℝ) (i : V) :
    ω₀ - K * fderiv ℝ (totalRingPotential a) θ (Pi.single i 1) =
      ω₀ - K * ∑ j : V, a i j * Real.sin (θ i - θ j) := by
  rw [fderiv_totalRingPotential_single a ha θ i]

/-- Derivative-level equivalence between the affine negative-gradient heading control dynamics
and the Kuramoto heading dynamics for symmetric coupling `a`. -/
theorem vicsek_gradientControl_hasDerivAt_eq {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (ha : ∀ u v, a u v = a v u) (ω₀ K : ℝ)
    (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i)
        (ω₀ - K * fderiv ℝ (totalRingPotential a) (θ t) (Pi.single i 1)) t ↔
      HasDerivAt (fun s ↦ θ s i)
        (ω₀ - K * ∑ j : V, a i j * Real.sin (θ t i - θ t j)) t := by
  rw [vicsek_gradientControl_eq a ha ω₀ K (θ t) i]

end Vicsek

/-! ### Section 4.6: Manim Simulation Steady-State Benchmarks -/

section ManimBenchmarks

/-- Uncoupled benchmark (`A = 0`): linear phase trajectories `θ_i(t) = θ₀_i + ω_i * t` solve
the Kuramoto system with constant angular velocities `ω_i`. -/
theorem manim_caseA_solution {V : Type*} [Fintype V] (A : V → V → ℝ) (hA : A = 0)
    (θ₀ ω : V → ℝ) (θ : ℝ → V → ℝ) (hθ : ∀ t i, θ t i = θ₀ i + ω i * t)
    (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i) (ω i - ∑ j : V, A i j * Real.sin (θ t i - θ t j)) t := by
  subst hA
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hfn : (fun s ↦ θ s i) = (fun s ↦ θ₀ i + ω i * s) := by
    ext s
    exact hθ s i
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ ↦ θ₀ i + ω i * s) (0 + ω i * 1) t :=
    (hasDerivAt_const t (θ₀ i)).add ((hasDerivAt_id t).const_mul (ω i))
  simpa using hd

/-- Symmetric coupling matrix of strength `3` on the 5-cycle graph `Fin 5`. -/
def cycle5Coupling (i j : Fin 5) : ℝ :=
  if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 3 else 0

/-- Definitional unfolding lemma for `cycle5Coupling`. -/
theorem cycle5Coupling_def (i j : Fin 5) :
    cycle5Coupling i j =
      if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 3 else 0 :=
  rfl

/-- `cycle5Coupling` is symmetric. -/
theorem cycle5Coupling_symm (i j : Fin 5) :
    cycle5Coupling i j = cycle5Coupling j i := by
  simp only [cycle5Coupling_def, or_comm]

private lemma sin_neg_eight_pi_div_five :
    Real.sin (-8 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
  have h : -8 * Real.pi / 5 = 2 * Real.pi / 5 - 2 * Real.pi := by ring
  rw [h, Real.sin_sub_two_pi]

private lemma sin_eight_pi_div_five :
    Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
  have h : 8 * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_neg]

/-- For the 5-cycle coupling matrix with weight `3` and the equally-spaced splay state
`θ_k(t) = 2πk/5 + 5t`, the pairwise sine coupling sum vanishes identically for all `t` and `k`. -/
theorem manim_caseB_cycle5_coupling_sum_eq_zero (A : Fin 5 → Fin 5 → ℝ)
    (hA : ∀ i j, A i j =
      if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 3 else 0)
    (θ : ℝ → Fin 5 → ℝ)
    (hθ : ∀ t k, θ t k = 2 * Real.pi * (k : ℝ) / 5 + 5 * t)
    (t : ℝ) (k : Fin 5) :
    ∑ j : Fin 5, A k j * Real.sin (θ t k - θ t j) = 0 := by
  have hdiff :
      ∀ a b : Fin 5, θ t a - θ t b = 2 * Real.pi * ((a : ℝ) - (b : ℝ)) / 5 := by
    intro a b
    rw [hθ t a, hθ t b]
    ring
  simp only [Fin.sum_univ_five, hA, hdiff]
  fin_cases k <;> norm_num
  · have h1 : -(2 * Real.pi) / 5 = -(2 * Real.pi / 5) := by ring
    have h4 : -(2 * Real.pi * 4) / 5 = -8 * Real.pi / 5 := by ring
    rw [h1, h4, Real.sin_neg, sin_neg_eight_pi_div_five]
    ring
  · have h2 : -(2 * Real.pi) / 5 = -(2 * Real.pi / 5) := by ring
    rw [h2, Real.sin_neg]
    ring
  · have h3 : -(2 * Real.pi) / 5 = -(2 * Real.pi / 5) := by ring
    rw [h3, Real.sin_neg]
    ring
  · have h4 : -(2 * Real.pi) / 5 = -(2 * Real.pi / 5) := by ring
    rw [h4, Real.sin_neg]
    ring
  · have h0 : 2 * Real.pi * 4 / 5 = 8 * Real.pi / 5 := by ring
    rw [h0, sin_eight_pi_div_five]
    ring

/-- On the 5-cycle graph with coupling weight `3` and uniform natural frequencies `ω_k = 5`,
the equally-spaced splay state `θ_k(t) = 2πk/5 + 5t` is an exact steady-state solution with
vanishing coupling sum and constant angular velocity `5`. -/
theorem manim_caseB_cycle5_splay_solution (A : Fin 5 → Fin 5 → ℝ)
    (hA : ∀ i j, A i j =
      if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 3 else 0)
    (ω : Fin 5 → ℝ) (hω : ∀ i, ω i = 5) (θ : ℝ → Fin 5 → ℝ)
    (hθ : ∀ t k, θ t k = 2 * Real.pi * (k : ℝ) / 5 + 5 * t) :
    (∀ t k, ∑ j : Fin 5, A k j * Real.sin (θ t k - θ t j) = 0) ∧
      (∀ t k, HasDerivAt (fun s ↦ θ s k)
        (ω k - ∑ j : Fin 5, A k j * Real.sin (θ t k - θ t j)) t) ∧
      (∀ t k, HasDerivAt (fun s ↦ θ s k) 5 t) := by
  have hsum : ∀ t k, ∑ j : Fin 5, A k j * Real.sin (θ t k - θ t j) = 0 :=
    manim_caseB_cycle5_coupling_sum_eq_zero A hA θ hθ
  have hderiv : ∀ t k, HasDerivAt (fun s ↦ θ s k) 5 t := by
    intro t k
    have hfn : (fun s ↦ θ s k) = (fun s ↦ 2 * Real.pi * (k : ℝ) / 5 + 5 * s) := by
      ext s
      exact hθ s k
    rw [hfn]
    have hd :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k : ℝ) / 5 + 5 * s) (0 + 5 * 1) t :=
      (hasDerivAt_const t (2 * Real.pi * (k : ℝ) / 5)).add
        ((hasDerivAt_id t).const_mul 5)
    simpa using hd
  refine ⟨hsum, ?_, hderiv⟩
  intro t k
  rw [hω k, hsum t k, sub_zero]
  exact hderiv t k

end ManimBenchmarks

end Papers.arxiv_2411_17925
