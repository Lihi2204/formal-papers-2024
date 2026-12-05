module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.ExactSolutions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

/-!
# Benchmark Wavepacket Profiles, Relative Energy Content, and L²(Ωᵢ) Error Functionals

Companion module to `Papers/arxiv_2405_16291/ExactSolutions.lean` formalizing the Section 6
benchmark parameter tables (`cgTableA`, `cgTableB`, `thetaTypeA`, `thetaTypeB`, `hgOrderTable`),
multi-component `IIA`/`IIB` Chirped-Gaussian and Hermite-Gaussian wavepacket superpositions,
relative interior energy content `E_{Ωᵢ}(t)`, and relative `L²(Ωᵢ)` evolution and convergence error
metrics under standard Lean axioms.

## Main declarations

* **Benchmark parameter tables and wavepacket profiles**:
  `cgTableA`, `cgTableB`, `thetaTypeA`, `thetaTypeB`, `benchmarkSpeeds`, `chirpedProfileIIA`,
  `chirpedProfileIIB`, `schrodingerOp2D_chirpedProfileIIA`, `schrodingerOp2D_chirpedProfileIIB`,
  `hgOrderTable`, `hermiteProfileIIA`, `hermiteProfileIIB`, `schrodingerOp2D_hermiteProfileIIA`,
  `schrodingerOp2D_hermiteProfileIIB`.
* **Relative domain energy and error functionals**:
  `benchmarkRectDomain`, `benchmarkRectDomain_isNonDegenerate`, `benchmarkInteriorDomain`,
  `benchmarkInteriorDomain_eq_interiorSet`, `domainL2Energy`, `relativeEnergyContent`,
  `relativeEvolutionError`, `maxRelativeEvolutionError`, `relativeEnergyContent_zero`,
  `relativeEvolutionError_self`, `relativeEvolutionError_triangle`,
  `relativeEvolutionError_le_maxRelativeEvolutionError`, and positivity of initial $L^2(\Omega_i)$
  energy for the benchmark IIA and IIB profiles.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 6.1.1, Table 1,
  Equation `(95)`, Section 6.1.2, Table 2,
  and Sections 6.2–6.3, Tables 3–4, Equations
  `(101)`–`(102)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_16291

/-- Benchmark width parameter table `(a_j ∈ ℝ²_+)_{j=1}^4` shared by the Chirped-Gaussian and
Hermite-Gaussian numerical experiments:
`a₁ = (1/2.5, 1/2.4)`, `a₂ = (1/2.3, 1/2.2)`, `a₃ = (1/2.7, 1/2.6)`, `a₄ = (1/2.2, 1/2.5)`. -/
def cgTableA : Fin 4 → ℝ × ℝ
  | 0 => (1 / (5 / 2), 1 / (12 / 5))
  | 1 => (1 / (23 / 10), 1 / (11 / 5))
  | 2 => (1 / (27 / 10), 1 / (13 / 5))
  | 3 => (1 / (11 / 5), 1 / (5 / 2))

/-- Explicit unfolding of `cgTableA`. -/
theorem cgTableA_def (j : Fin 4) :
    cgTableA j = match j with
      | 0 => (1 / (5 / 2), 1 / (12 / 5))
      | 1 => (1 / (23 / 10), 1 / (11 / 5))
      | 2 => (1 / (27 / 10), 1 / (13 / 5))
      | 3 => (1 / (11 / 5), 1 / (5 / 2)) := rfl

/-- Positivity of both components of `cgTableA j` for all `j : Fin 4`. -/
theorem cgTableA_pos (j : Fin 4) : 0 < (cgTableA j).1 ∧ 0 < (cgTableA j).2 := by
  fin_cases j <;> norm_num [cgTableA]

/-- Benchmark chirp parameter table `b_j = (1/2, 1/2)` for `j = 1, …, 4`. -/
def cgTableB : Fin 4 → ℝ × ℝ := fun _ ↦ (1 / 2, 1 / 2)

/-- Explicit unfolding of `cgTableB`. -/
theorem cgTableB_def (j : Fin 4) : cgTableB j = (1 / 2, 1 / 2) := rfl

/-- Type `A` propagation angle vector `θ_A = (0, π/2, π, 3π/2)`, directing the four wavepackets
normally toward the four boundary segments of a square domain. -/
def thetaTypeA : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.pi / 2
  | 2 => Real.pi
  | 3 => 3 * Real.pi / 2

/-- Explicit unfolding of `thetaTypeA`. -/
theorem thetaTypeA_def (j : Fin 4) :
    thetaTypeA j = match j with
      | 0 => 0
      | 1 => Real.pi / 2
      | 2 => Real.pi
      | 3 => 3 * Real.pi / 2 := rfl

/-- Type `B` propagation angle vector `θ_B = θ_A + (π/4) (1, 1, 1, 1)`, directing the four
wavepackets diagonally toward the four corners of a square domain. -/
def thetaTypeB : Fin 4 → ℝ := fun j ↦ thetaTypeA j + Real.pi / 4

/-- Explicit unfolding of `thetaTypeB`. -/
theorem thetaTypeB_def (j : Fin 4) : thetaTypeB j = thetaTypeA j + Real.pi / 4 := rfl

/-- Benchmark speeds `c₀ ∈ {4, 8, 12, 16}` tested in the numerical experiments. -/
def benchmarkSpeeds : Finset ℝ := {4, 8, 12, 16}

/-- Explicit unfolding of `benchmarkSpeeds`. -/
theorem benchmarkSpeeds_def : benchmarkSpeeds = ({4, 8, 12, 16} : Finset ℝ) := rfl

/-- Type `IIA` benchmark Chirped-Gaussian wavepacket superposition (`A₀ = 2`, `n = 4`,
`θ = θ_A`). -/
def chirpedProfileIIA (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeA x t

/-- Explicit unfolding of `chirpedProfileIIA`. -/
theorem chirpedProfileIIA_def (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    chirpedProfileIIA c₀ x t =
      chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeA x t := rfl

/-- Type `IIB` benchmark Chirped-Gaussian wavepacket superposition (`A₀ = 2`, `n = 4`,
`θ = θ_B`). -/
def chirpedProfileIIB (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeB x t

/-- Explicit unfolding of `chirpedProfileIIB`. -/
theorem chirpedProfileIIB_def (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    chirpedProfileIIB c₀ x t =
      chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeB x t := rfl

/-- `chirpedProfileIIA c₀` is an exact solution of the 2D free Schrödinger equation on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_chirpedProfileIIA (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (chirpedProfileIIA c₀) x t = 0 :=
  schrodingerOp2D_chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeA cgTableA_pos x t

/-- `chirpedProfileIIB c₀` is an exact solution of the 2D free Schrödinger equation on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_chirpedProfileIIB (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (chirpedProfileIIB c₀) x t = 0 :=
  schrodingerOp2D_chirpedGaussianSuperposition c₀ 2 cgTableA cgTableB thetaTypeB cgTableA_pos x t

/-- At the origin `x = (0, 0)` and initial time `t = 0`, `chirpedProfileIIA c₀ (0, 0) 0 = 8`. -/
@[simp, grind =]
theorem chirpedProfileIIA_origin_zero (c₀ : ℝ) : chirpedProfileIIA c₀ (0, 0) 0 = 8 := by
  rw [chirpedProfileIIA, chirpedGaussianSuperposition_def]
  simp only [chirpedGaussian2D_zero, chirpedGaussian1D_zero, galileanPhase2D_zero]
  norm_num

/-- At the origin `x = (0, 0)` and initial time `t = 0`, `chirpedProfileIIB c₀ (0, 0) 0 = 8`. -/
@[simp, grind =]
theorem chirpedProfileIIB_origin_zero (c₀ : ℝ) : chirpedProfileIIB c₀ (0, 0) 0 = 8 := by
  rw [chirpedProfileIIB, chirpedGaussianSuperposition_def]
  simp only [chirpedGaussian2D_zero, chirpedGaussian1D_zero, galileanPhase2D_zero]
  norm_num

/-- Benchmark mode order table `(m_j ∈ ℕ₀²)_{j=1}^4` for the Hermite-Gaussian experiments:
`m₁ = (1, 2)`, `m₂ = (2, 1)`, `m₃ = (2, 1)`, `m₄ = (1, 2)`. -/
def hgOrderTable : Fin 4 → ℕ × ℕ
  | 0 => (1, 2)
  | 1 => (2, 1)
  | 2 => (2, 1)
  | 3 => (1, 2)

/-- Explicit unfolding of `hgOrderTable`. -/
theorem hgOrderTable_def (j : Fin 4) :
    hgOrderTable j = match j with
      | 0 => (1, 2)
      | 1 => (2, 1)
      | 2 => (2, 1)
      | 3 => (1, 2) := rfl

/-- Type `IIA` benchmark Hermite-Gaussian wavepacket superposition (`A₀ = 2`, `n = 4`,
`θ = θ_A`). -/
def hermiteProfileIIA (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeA x t

/-- Explicit unfolding of `hermiteProfileIIA`. -/
theorem hermiteProfileIIA_def (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    hermiteProfileIIA c₀ x t =
      hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeA x t := rfl

/-- Type `IIB` benchmark Hermite-Gaussian wavepacket superposition (`A₀ = 2`, `n = 4`,
`θ = θ_B`). -/
def hermiteProfileIIB (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeB x t

/-- Explicit unfolding of `hermiteProfileIIB`. -/
theorem hermiteProfileIIB_def (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    hermiteProfileIIB c₀ x t =
      hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeB x t := rfl

/-- `hermiteProfileIIA c₀` is an exact solution of the 2D free Schrödinger equation on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_hermiteProfileIIA (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (hermiteProfileIIA c₀) x t = 0 :=
  schrodingerOp2D_hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeA cgTableA_pos
    x t

/-- `hermiteProfileIIB c₀` is an exact solution of the 2D free Schrödinger equation on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_hermiteProfileIIB (c₀ : ℝ) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (hermiteProfileIIB c₀) x t = 0 :=
  schrodingerOp2D_hermiteGaussianSuperposition c₀ 2 hgOrderTable cgTableA thetaTypeB cgTableA_pos
    x t

/-! ### Relative Interior Energy, Benchmark Domains, and L²(Ωᵢ) Error Metrics -/

/-- Benchmark rectangular domain `(-10, 10) × (-10, 10)` used in Tables 3–4 and Figure `wp2d`. -/
def benchmarkRectDomain : RectDomain :=
  ⟨-10, 10, -10, 10⟩

/-- Explicit unfolding of `benchmarkRectDomain`. -/
theorem benchmarkRectDomain_def :
    benchmarkRectDomain = (⟨-10, 10, -10, 10⟩ : RectDomain) :=
  rfl

/-- Non-degeneracy of `benchmarkRectDomain`. -/
theorem benchmarkRectDomain_isNonDegenerate : benchmarkRectDomain.IsNonDegenerate := by
  simp [benchmarkRectDomain_def, RectDomain.isNonDegenerate_iff]

/-- Benchmark computational interior domain `Ωᵢ = (-10, 10) × (-10, 10)` used in Tables 3–4 and
Figure `wp2d`. -/
def benchmarkInteriorDomain : Set (ℝ × ℝ) :=
  Set.Ioo (-10 : ℝ) 10 ×ˢ Set.Ioo (-10 : ℝ) 10

/-- Explicit unfolding of `benchmarkInteriorDomain`. -/
theorem benchmarkInteriorDomain_def :
    benchmarkInteriorDomain = Set.Ioo (-10 : ℝ) 10 ×ˢ Set.Ioo (-10 : ℝ) 10 := rfl

/-- Exact identification `benchmarkInteriorDomain = benchmarkRectDomain.interiorSet`. -/
theorem benchmarkInteriorDomain_eq_interiorSet :
    benchmarkInteriorDomain = benchmarkRectDomain.interiorSet :=
  rfl

/-- Measurability of `benchmarkInteriorDomain`. -/
theorem measurableSet_benchmarkInteriorDomain : MeasurableSet benchmarkInteriorDomain :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- `(0, 0)` belongs to `benchmarkInteriorDomain`. -/
theorem origin_mem_benchmarkInteriorDomain : (0, 0) ∈ benchmarkInteriorDomain := by
  simp [benchmarkInteriorDomain]

/-- Evolution-error benchmark parameters from Table 3 (`T_max = 5`, `N_t = 5000 + 1`,
`Δt = 10⁻³ = T_max / (N_t - 1)`, and `(N + 1) × (N + 1) = 200 × 200` LGL points). -/
def evolutionTestTmax : ℝ := 5

/-- Number of time-steps `N_t = 5000 + 1` in Table 3. -/
def evolutionTestNt : ℕ := 5001

/-- Time-step `Δt = 10⁻³ = T_max / (N_t - 1)` in Table 3. -/
def evolutionTestDt : ℝ := 1 / 1000

/-- Number of LGL points `N + 1 = 200` per spatial coordinate in Tables 3–4 (`N = 199`). -/
def benchmarkLGLOrder : ℕ := 199

/-- Consistency identity `Δt = T_max / (N_t - 1)` for Table 3. -/
theorem evolutionTestDt_eq :
    evolutionTestDt = evolutionTestTmax / ((evolutionTestNt - 1 : ℕ) : ℝ) := by
  norm_num [evolutionTestDt, evolutionTestTmax, evolutionTestNt]

/-- Set of time-step counts `ℕ_t = {2⁸, 2⁹, …, 2¹⁶}` in Table 4 for convergence analysis. -/
def convergenceNtSet : Finset ℕ := (Finset.Icc 8 16).image (fun k ↦ 2 ^ k)

/-- Explicit unfolding of `convergenceNtSet`. -/
theorem convergenceNtSet_def :
    convergenceNtSet = (Finset.Icc 8 16).image (fun k ↦ 2 ^ k) := rfl

/-- Time-step `Δt(N_t) = T_max / (N_t - 1)` associated with `N_t ∈ convergenceNtSet`. -/
def convergenceDt (Nt : ℕ) : ℝ := evolutionTestTmax / ((Nt - 1 : ℕ) : ℝ)

/-- Every `N_t ∈ convergenceNtSet` satisfies `2 ≤ N_t`, so `Δt(N_t) > 0`. -/
theorem convergenceDt_pos {Nt : ℕ} (hNt : Nt ∈ convergenceNtSet) : 0 < convergenceDt Nt := by
  rw [convergenceNtSet, Finset.mem_image] at hNt
  rcases hNt with ⟨k, hk, rfl⟩
  have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
  have h2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk8)
  have hsub : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (by norm_num [evolutionTestTmax]) hsub

/-- Squared `L²(Ω)` energy `∫_{Ω} |u(x)|² dx` of a complex field `u : ℝ² → ℂ` over a measurable
subset `Ω ⊆ ℝ²` with respect to two-dimensional Lebesgue measure `volume`. -/
def domainL2Energy (Ω : Set (ℝ × ℝ)) (u : (ℝ × ℝ) → ℂ) : ℝ :=
  ∫ x in Ω, ‖u x‖ ^ 2

/-- Explicit unfolding of `domainL2Energy`. -/
theorem domainL2Energy_def (Ω : Set (ℝ × ℝ)) (u : (ℝ × ℝ) → ℂ) :
    domainL2Energy Ω u = ∫ x in Ω, ‖u x‖ ^ 2 := rfl

/-- Nonnegativity of `domainL2Energy`. -/
theorem domainL2Energy_nonneg (Ω : Set (ℝ × ℝ)) (u : (ℝ × ℝ) → ℂ) :
    0 ≤ domainL2Energy Ω u :=
  setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Connection between `domainL2Energy` and the `L²(Ω)` norm: when `u` is
`AEStronglyMeasurable` on `Ω`, `domainL2Energy Ω u = (lpNorm u 2 (volume.restrict Ω))²`. -/
theorem domainL2Energy_eq_sq_lpNorm {Ω : Set (ℝ × ℝ)} {u : (ℝ × ℝ) → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict Ω)) :
    domainL2Energy Ω u = lpNorm u 2 (volume.restrict Ω) ^ 2 := by
  have h2 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
  have hlp := lpNorm_nnreal_eq_integral_norm_rpow (p := (2 : NNReal)) (by norm_num) hu_meas
  rw [h2] at hlp
  rw [domainL2Energy, hlp]
  have hr : ((2 : NNReal) : ℝ) = 2 := by norm_num
  rw [hr]
  simp_rw [Real.rpow_two]
  have hnn : 0 ≤ ∫ x in Ω, ‖u x‖ ^ 2 :=
    setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

/-- Relative energy content within `Ω` at time `t`:
`E_Ω(t) = (∫_Ω |G(x, t)|² d²x) / (∫_Ω |G(x, 0)|² d²x)` (`(95)`).
Evaluates to `0` when the initial energy vanishes (`domainL2Energy Ω (G · 0) = 0`), matching the
division-by-zero totalization convention. -/
def relativeEnergyContent (Ω : Set (ℝ × ℝ)) (G : (ℝ × ℝ) → ℝ → ℂ) (t : ℝ) : ℝ :=
  domainL2Energy Ω (fun x ↦ G x t) / domainL2Energy Ω (fun x ↦ G x 0)

/-- Explicit unfolding of `relativeEnergyContent`. -/
theorem relativeEnergyContent_def (Ω : Set (ℝ × ℝ)) (G : (ℝ × ℝ) → ℝ → ℂ) (t : ℝ) :
    relativeEnergyContent Ω G t =
      domainL2Energy Ω (fun x ↦ G x t) / domainL2Energy Ω (fun x ↦ G x 0) := rfl

/-- Nonnegativity of `relativeEnergyContent`. -/
theorem relativeEnergyContent_nonneg (Ω : Set (ℝ × ℝ)) (G : (ℝ × ℝ) → ℝ → ℂ) (t : ℝ) :
    0 ≤ relativeEnergyContent Ω G t :=
  div_nonneg (domainL2Energy_nonneg Ω _) (domainL2Energy_nonneg Ω _)

/-- When the initial domain energy is nonzero, the relative energy content at `t = 0` equals `1`:
`E_Ω(0) = 1`. -/
theorem relativeEnergyContent_zero {Ω : Set (ℝ × ℝ)} {G : (ℝ × ℝ) → ℝ → ℂ}
    (h0 : domainL2Energy Ω (fun x ↦ G x 0) ≠ 0) :
    relativeEnergyContent Ω G 0 = 1 :=
  div_self h0

/-- Relative `L²(Ω)` evolution error at time `t_j` (`(101)`):
`e(t_j) = (∫_Ω |u(x, t_j) - u_num(x, t_j)|² d²x)^{1/2} / (∫_Ω |u₀(x)|² d²x)^{1/2}`.
Evaluates to `0` if `∫_Ω |u₀|² = 0`. -/
def relativeEvolutionError (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (domainL2Energy Ω (fun x ↦ u x t - uNum x t)) /
    Real.sqrt (domainL2Energy Ω u0)

/-- Explicit unfolding of `relativeEvolutionError`. -/
theorem relativeEvolutionError_def (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (t : ℝ) :
    relativeEvolutionError Ω u uNum u0 t =
      Real.sqrt (domainL2Energy Ω (fun x ↦ u x t - uNum x t)) /
        Real.sqrt (domainL2Energy Ω u0) := rfl

/-- Nonnegativity of `relativeEvolutionError`. -/
theorem relativeEvolutionError_nonneg (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (t : ℝ) :
    0 ≤ relativeEvolutionError Ω u uNum u0 t :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact reproduction gives zero evolution error: `e(t) = 0` when `uNum = u`. -/
@[simp, grind =]
theorem relativeEvolutionError_self (Ω : Set (ℝ × ℝ)) (u : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (t : ℝ) :
    relativeEvolutionError Ω u u u0 t = 0 := by
  simp [relativeEvolutionError, domainL2Energy]

/-- Symmetry `e(u, v) = e(v, u)` of `relativeEvolutionError`. -/
theorem relativeEvolutionError_symm (Ω : Set (ℝ × ℝ)) (u v : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (t : ℝ) :
    relativeEvolutionError Ω u v u0 t = relativeEvolutionError Ω v u u0 t := by
  simp only [relativeEvolutionError, domainL2Energy, norm_sub_rev]

/-- Relative evolution error agrees with the ratio of `L²(Ω)` norms when `u - uNum` and `u0` are
`AEStronglyMeasurable` on `Ω`. -/
theorem relativeEvolutionError_eq_lpNorm_div {Ω : Set (ℝ × ℝ)} {u uNum : (ℝ × ℝ) → ℝ → ℂ}
    {u0 : (ℝ × ℝ) → ℂ} {t : ℝ}
    (hd_meas : AEStronglyMeasurable (fun x ↦ u x t - uNum x t) (volume.restrict Ω))
    (h0_meas : AEStronglyMeasurable u0 (volume.restrict Ω)) :
    relativeEvolutionError Ω u uNum u0 t =
      lpNorm (fun x ↦ u x t - uNum x t) 2 (volume.restrict Ω) /
        lpNorm u0 2 (volume.restrict Ω) := by
  rw [relativeEvolutionError, domainL2Energy_eq_sq_lpNorm hd_meas,
    domainL2Energy_eq_sq_lpNorm h0_meas, Real.sqrt_sq lpNorm_nonneg, Real.sqrt_sq lpNorm_nonneg]

private lemma memLp_two_of_integrableOn_sq {Ω : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) Ω) :
    MemLp f 2 (volume.restrict Ω) :=
  (memLp_two_iff_integrable_sq_norm hf_meas).2 hf_int

/-- Triangle inequality for the relative `L²(Ω)` evolution error over square-integrable fields. -/
theorem relativeEvolutionError_triangle {Ω : Set (ℝ × ℝ)} {u v w : (ℝ × ℝ) → ℝ → ℂ}
    {u0 : (ℝ × ℝ) → ℂ} {t : ℝ}
    (huv_meas : AEStronglyMeasurable (fun x ↦ u x t - v x t) (volume.restrict Ω))
    (huv_int : IntegrableOn (fun x ↦ ‖u x t - v x t‖ ^ 2) Ω)
    (hvw_meas : AEStronglyMeasurable (fun x ↦ v x t - w x t) (volume.restrict Ω))
    (huw_meas : AEStronglyMeasurable (fun x ↦ u x t - w x t) (volume.restrict Ω))
    (h0_meas : AEStronglyMeasurable u0 (volume.restrict Ω)) :
    relativeEvolutionError Ω u w u0 t ≤
      relativeEvolutionError Ω u v u0 t + relativeEvolutionError Ω v w u0 t := by
  rw [relativeEvolutionError_eq_lpNorm_div huw_meas h0_meas,
    relativeEvolutionError_eq_lpNorm_div huv_meas h0_meas,
    relativeEvolutionError_eq_lpNorm_div hvw_meas h0_meas, ← add_div]
  refine div_le_div_of_nonneg_right ?_ lpNorm_nonneg
  have hmem1 := memLp_two_of_integrableOn_sq huv_meas huv_int
  have hsub_eq : (fun x ↦ u x t - w x t) =
      (fun x ↦ u x t - v x t) + (fun x ↦ v x t - w x t) := by
    ext x; simp [Pi.add_apply]
  rw [hsub_eq]
  exact lpNorm_add_le hmem1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Maximum relative `L²(Ω)` convergence error over `N_t` discrete time levels `t_j` (`(102)`):
`e = max { e(t_j) | j = 0, …, N_t - 1 }` (returning `0` when `N_t = 0`). -/
def maxRelativeEvolutionError (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (Nt : ℕ) (tGrid : ℕ → ℝ) : ℝ :=
  if hNt : 0 < Nt then
    (Finset.range Nt).sup' (Finset.nonempty_range_iff.mpr hNt.ne')
      fun j ↦ relativeEvolutionError Ω u uNum u0 (tGrid j)
  else 0

/-- Explicit unfolding of `maxRelativeEvolutionError` for `0 < N_t`. -/
theorem maxRelativeEvolutionError_pos_def (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) {Nt : ℕ} (hNt : 0 < Nt) (tGrid : ℕ → ℝ) :
    maxRelativeEvolutionError Ω u uNum u0 Nt tGrid =
      (Finset.range Nt).sup' (Finset.nonempty_range_iff.mpr hNt.ne')
        fun j ↦ relativeEvolutionError Ω u uNum u0 (tGrid j) := by
  simp [maxRelativeEvolutionError, hNt]

/-- Nonnegativity of `maxRelativeEvolutionError`. -/
theorem maxRelativeEvolutionError_nonneg (Ω : Set (ℝ × ℝ)) (u uNum : (ℝ × ℝ) → ℝ → ℂ)
    (u0 : (ℝ × ℝ) → ℂ) (Nt : ℕ) (tGrid : ℕ → ℝ) :
    0 ≤ maxRelativeEvolutionError Ω u uNum u0 Nt tGrid := by
  by_cases hNt : 0 < Nt
  · rw [maxRelativeEvolutionError_pos_def _ _ _ _ hNt]
    exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr hNt)
      (relativeEvolutionError_nonneg _ _ _ _ _)
  · simp [maxRelativeEvolutionError, hNt]

/-- Every discrete time-level evolution error `e(t_j)` for `j < N_t` is bounded above by the
maximum relative evolution error `e`. -/
theorem relativeEvolutionError_le_maxRelativeEvolutionError (Ω : Set (ℝ × ℝ))
    (u uNum : (ℝ × ℝ) → ℝ → ℂ) (u0 : (ℝ × ℝ) → ℂ) {Nt j : ℕ} (hj : j < Nt)
    (tGrid : ℕ → ℝ) :
    relativeEvolutionError Ω u uNum u0 (tGrid j) ≤
      maxRelativeEvolutionError Ω u uNum u0 Nt tGrid := by
  have hNt : 0 < Nt := Nat.zero_lt_of_lt hj
  rw [maxRelativeEvolutionError_pos_def _ _ _ _ hNt]
  exact Finset.le_sup' (fun k ↦ relativeEvolutionError Ω u uNum u0 (tGrid k))
    (Finset.mem_range.mpr hj)

/-- For any continuous complex field `u` on `ℝ²` that is nonzero at some point of an open box
`Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`, the squared `L²` domain energy on that box is strictly positive. -/
theorem domainL2Energy_pos_of_continuous_ne_zero {a₁ b₁ a₂ b₂ : ℝ}
    {u : (ℝ × ℝ) → ℂ} (hu_cont : Continuous u) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) (hne : u x₀ ≠ 0) :
    0 < domainL2Energy (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) u := by
  set Ω : Set (ℝ × ℝ) := Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂
  set K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩ_sub_K : Ω ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf_cont : Continuous (fun x ↦ ‖u x‖ ^ 2) := (hu_cont.norm).pow 2
  have hf_int : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω :=
    (hf_cont.continuousOn.integrableOn_compact hK_compact).mono_set hΩ_sub_K
  rw [domainL2Energy, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf_int]
  have hsupp_open : IsOpen (Function.support (fun x ↦ ‖u x‖ ^ 2) ∩ Ω) := by
    have hsup : Function.support (fun x ↦ ‖u x‖ ^ 2) = {x | u x ≠ 0} := by
      ext x; simp [Function.mem_support]
    rw [hsup]
    exact (isOpen_ne_fun hu_cont continuous_const).inter hΩ_open
  have hmem : x₀ ∈ Function.support (fun x ↦ ‖u x‖ ^ 2) ∩ Ω :=
    ⟨by simp [Function.mem_support, hne], hx₀⟩
  exact hsupp_open.measure_pos volume ⟨x₀, hmem⟩

private lemma continuous_chirpedGaussian1D_x (a b t : ℝ) :
    Continuous (fun z ↦ chirpedGaussian1D a b z t) := by
  simp_rw [chirpedGaussian1D_def]
  exact continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))

private lemma continuous_chirpedGaussian2D_x (a b c : ℝ × ℝ) (t : ℝ) :
    Continuous (fun x ↦ chirpedGaussian2D a b c x t) := by
  simp_rw [chirpedGaussian2D_def, galileanPhase2D_def]
  refine (((continuous_chirpedGaussian1D_x a.1 b.1 t).comp
      (continuous_fst.sub continuous_const)).mul
    ((continuous_chirpedGaussian1D_x a.2 b.2 t).comp
      (continuous_snd.sub continuous_const))).mul (Complex.continuous_exp.comp ?_)
  refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).sub continuous_const
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

private lemma continuous_finSum {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {n : ℕ} (f : Fin n → α → β)
    (hf : ∀ j, Continuous (f j)) : Continuous (fun x ↦ ∑ j : Fin n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih (fun j ↦ f j.castSucc) fun j ↦ hf j.castSucc).add (hf (Fin.last n))

/-- Initial `L²(Ωᵢ)` energy of `chirpedProfileIIA` on `Ωᵢ = (-10, 10)²` is strictly positive,
ensuring `E_{Ωᵢ}(0) = 1` and well-normalized error metrics `e(t_j)`. -/
theorem domainL2Energy_chirpedProfileIIA_zero_pos (c₀ : ℝ) :
    0 < domainL2Energy benchmarkInteriorDomain (fun x ↦ chirpedProfileIIA c₀ x 0) := by
  refine domainL2Energy_pos_of_continuous_ne_zero ?_ origin_mem_benchmarkInteriorDomain ?_
  · simp_rw [chirpedProfileIIA_def, chirpedGaussianSuperposition_def]
    exact continuous_const.mul
      (continuous_finSum _ fun j ↦ continuous_chirpedGaussian2D_x _ _ _ 0)
  · rw [chirpedProfileIIA_origin_zero]; norm_num

/-- Initial `L²(Ωᵢ)` energy of `chirpedProfileIIB` on `Ωᵢ = (-10, 10)²` is strictly positive,
ensuring `E_{Ωᵢ}(0) = 1` and well-normalized error metrics `e(t_j)`. -/
theorem domainL2Energy_chirpedProfileIIB_zero_pos (c₀ : ℝ) :
    0 < domainL2Energy benchmarkInteriorDomain (fun x ↦ chirpedProfileIIB c₀ x 0) := by
  refine domainL2Energy_pos_of_continuous_ne_zero ?_ origin_mem_benchmarkInteriorDomain ?_
  · simp_rw [chirpedProfileIIB_def, chirpedGaussianSuperposition_def]
    exact continuous_const.mul
      (continuous_finSum _ fun j ↦ continuous_chirpedGaussian2D_x _ _ _ 0)
  · rw [chirpedProfileIIB_origin_zero]; norm_num

/-- Initial relative energy content of `chirpedProfileIIA` on `Ωᵢ = (-10, 10)²` equals `1`:
`E_{Ωᵢ}(0) = 1`. -/
theorem relativeEnergyContent_chirpedProfileIIA_zero (c₀ : ℝ) :
    relativeEnergyContent benchmarkInteriorDomain (chirpedProfileIIA c₀) 0 = 1 :=
  relativeEnergyContent_zero (domainL2Energy_chirpedProfileIIA_zero_pos c₀).ne'

/-- Initial relative energy content of `chirpedProfileIIB` on `Ωᵢ = (-10, 10)²` equals `1`:
`E_{Ωᵢ}(0) = 1`. -/
theorem relativeEnergyContent_chirpedProfileIIB_zero (c₀ : ℝ) :
    relativeEnergyContent benchmarkInteriorDomain (chirpedProfileIIB c₀) 0 = 1 :=
  relativeEnergyContent_zero (domainL2Energy_chirpedProfileIIB_zero_pos c₀).ne'

private lemma continuous_hermiteGaussian1D_x (m : ℕ) (a t : ℝ) :
    Continuous (fun z ↦ hermiteGaussian1D m a z t) := by
  simp_rw [hermiteGaussian1D_def]
  have hpoly : Continuous (fun z : ℝ ↦
      ((Polynomial.aeval (Real.sqrt (2 * a) * z / hgWidth a t)
        (Polynomial.physicistsHermite m) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    exact (Polynomial.physicistsHermite m).continuous_aeval.comp
      ((continuous_const.mul continuous_id).div_const _)
  have hexp : Continuous (fun z : ℝ ↦
      Complex.exp (-hgMu a t * (z : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).sub continuous_const)
  exact ((continuous_const.mul hpoly).mul continuous_const).mul hexp

private lemma continuous_hermiteGaussian2D_x (m : ℕ × ℕ) (a c : ℝ × ℝ) (t : ℝ) :
    Continuous (fun x ↦ hermiteGaussian2D m a c x t) := by
  simp_rw [hermiteGaussian2D_def, galileanPhase2D_def]
  refine (((continuous_hermiteGaussian1D_x m.1 a.1 t).comp
      (continuous_fst.sub continuous_const)).mul
    ((continuous_hermiteGaussian1D_x m.2 a.2 t).comp
      (continuous_snd.sub continuous_const))).mul (Complex.continuous_exp.comp ?_)
  refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).sub continuous_const
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

private lemma hermiteGaussian1D_one_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    hermiteGaussian1D 1 a x 0 =
      (((hgNormFactor 1 a)⁻¹ * (2 * Real.sqrt (2 * a) * x) * Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
  rw [hermiteGaussian1D_zero 1 ha x, Polynomial.aeval_physicistsHermite_one]
  push_cast; ring

private lemma hermiteGaussian1D_two_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    hermiteGaussian1D 2 a x 0 =
      (((hgNormFactor 2 a)⁻¹ * (4 * (2 * a) * x ^ 2 - 2) * Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
  rw [hermiteGaussian1D_zero 2 ha x, Polynomial.aeval_physicistsHermite_succ 1,
    Polynomial.aeval_physicistsHermite_one, Polynomial.aeval_physicistsHermite_zero]
  have hsq : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hlin : (2 * (Real.sqrt (2 * a) * x) * (2 * (Real.sqrt (2 * a) * x)) - 2 * 1 * 1 : ℝ) =
      4 * (2 * a) * x ^ 2 - 2 := by
    calc 2 * (Real.sqrt (2 * a) * x) * (2 * (Real.sqrt (2 * a) * x)) - 2 * 1 * 1
        = 4 * Real.sqrt (2 * a) ^ 2 * x ^ 2 - 2 := by ring
      _ = 4 * (2 * a) * x ^ 2 - 2 := by rw [hsq]
  push_cast
  have hce : (2 * ((Real.sqrt (2 * a) : ℂ) * (x : ℂ)) *
        (2 * ((Real.sqrt (2 * a) : ℂ) * (x : ℂ))) - 2 * 1 * 1) =
      ((4 * (2 * a) * x ^ 2 - 2 : ℝ) : ℂ) := by
    rw [← hlin]; push_cast; ring
  rw [hce]
  push_cast; ring

/-- Initial `L²(Ωᵢ)` energy of any nondegenerate `hermiteGaussianSuperposition` (`n = 4`,
`A₀ ≠ 0`, `m = hgOrderTable`, `a = cgTableA`) on `Ωᵢ = (-10, 10)²` is strictly positive: choosing a
small positive point `(x, x)` with `0 < x < 1/4` and `(|c₀| + 1) x ≤ 1/2` ensures every phase
factor `cos(c_j·(x,x)/2)` is strictly positive and the dominant factor
`H₁(√(2 a₁) x) H₂(√(2 a₂) x)` has strictly negative sign for all `j ∈ Fin 4`. -/
theorem domainL2Energy_hermiteOrderProfile_zero_pos {A₀ : ℝ} (hA : A₀ ≠ 0) (c₀ : ℝ)
    (θ : Fin 4 → ℝ) :
    0 < domainL2Energy benchmarkInteriorDomain
      (fun x ↦ hermiteGaussianSuperposition c₀ A₀ hgOrderTable cgTableA θ x 0) := by
  set x₀ : ℝ := (4 * (|c₀| + 1))⁻¹
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_le_quarter : x₀ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ 4 * (|c₀| + 1) := by linarith [abs_nonneg c₀]
    calc x₀ = (4 * (|c₀| + 1))⁻¹ := rfl
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 1 / 4 := by norm_num
  have hx₀_mem : (x₀, x₀) ∈ benchmarkInteriorDomain := by
    simp only [benchmarkInteriorDomain, Set.mem_prod, Set.mem_Ioo]
    constructor <;> constructor <;> linarith
  refine domainL2Energy_pos_of_continuous_ne_zero ?_ hx₀_mem ?_
  · simp_rw [hermiteGaussianSuperposition_def]
    exact continuous_const.mul (continuous_finSum _ fun j ↦
      continuous_hermiteGaussian2D_x (hgOrderTable j) (cgTableA j) _ 0)
  · rw [hermiteGaussianSuperposition_def]
    rw [mul_ne_zero_iff]
    refine ⟨Complex.ofReal_ne_zero.mpr hA, ?_⟩
    have hterm_neg : ∀ j : Fin 4,
        (hermiteGaussian2D (hgOrderTable j) (cgTableA j)
          (polarVelocity c₀ (θ j)) (x₀, x₀) 0).re < 0 := by
      intro j
      set cj := polarVelocity c₀ (θ j)
      have ha₁ : 0 < (cgTableA j).1 := (cgTableA_pos j).1
      have ha₂ : 0 < (cgTableA j).2 := (cgTableA_pos j).2
      have ha_le1 : (cgTableA j).1 ≤ 1 := by fin_cases j <;> norm_num [cgTableA]
      have ha_le2 : (cgTableA j).2 ≤ 1 := by fin_cases j <;> norm_num [cgTableA]
      have hphase :
          (galileanPhase2D cj (x₀, x₀) 0).re = Real.cos ((cj.1 * x₀ + cj.2 * x₀) / 2) := by
        simp only [galileanPhase2D_zero]
        rw [show Complex.I * (1 / 2 : ℂ) * ((cj.1 * x₀ + cj.2 * x₀ : ℝ) : ℂ) =
          (((cj.1 * x₀ + cj.2 * x₀) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      have harg_bd : |(cj.1 * x₀ + cj.2 * x₀) / 2| ≤ 1 / 2 := by
        have hc1 : |cj.1| ≤ |c₀| := by
          simp only [cj, polarVelocity_def, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        have hc2 : |cj.2| ≤ |c₀| := by
          simp only [cj, polarVelocity_def, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have hsum : |cj.1 * x₀ + cj.2 * x₀| ≤ 2 * |c₀| * x₀ := by
          calc |cj.1 * x₀ + cj.2 * x₀|
              ≤ |cj.1 * x₀| + |cj.2 * x₀| := abs_add_le _ _
            _ = |cj.1| * x₀ + |cj.2| * x₀ := by
                rw [abs_mul, abs_mul, abs_of_pos hx₀_pos]
            _ ≤ |c₀| * x₀ + |c₀| * x₀ := by gcongr
            _ = 2 * |c₀| * x₀ := by ring
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : 2 * |c₀| * x₀ ≤ 1 := by
          calc 2 * |c₀| * x₀ = 2 * |c₀| * (4 * (|c₀| + 1))⁻¹ := rfl
            _ ≤ 2 * (|c₀| + 1) * (4 * (|c₀| + 1))⁻¹ := by gcongr; linarith
            _ = 1 / 2 := by
                have hp : |c₀| + 1 ≠ 0 := by linarith [abs_nonneg c₀]
                field_simp [hp]; ring
            _ ≤ 1 := by norm_num
        linarith
      have hcos_pos : 0 < (galileanPhase2D cj (x₀, x₀) 0).re := by
        rw [hphase]
        have hmem : (cj.1 * x₀ + cj.2 * x₀) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          have hab := abs_le.mp harg_bd
          have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
          exact ⟨by linarith, by linarith⟩
        exact Real.cos_pos_of_mem_Ioo hmem
      have hf1_pos : ∀ {a₁ : ℝ}, 0 < a₁ →
          0 < (hgNormFactor 1 a₁)⁻¹ * (2 * Real.sqrt (2 * a₁) * x₀) * Real.exp (-a₁ * x₀ ^ 2) := by
        intro a₁ h1p
        have hn := inv_pos.mpr (hgNormFactor_pos 1 h1p)
        have hs := Real.sqrt_pos.mpr (by linarith : 0 < 2 * a₁)
        have he := Real.exp_pos (-a₁ * x₀ ^ 2)
        positivity
      have hf2_neg : ∀ {a₂ : ℝ}, 0 < a₂ → a₂ ≤ 1 →
          (hgNormFactor 2 a₂)⁻¹ * (4 * (2 * a₂) * x₀ ^ 2 - 2) * Real.exp (-a₂ * x₀ ^ 2) < 0 := by
        intro a₂ h2p h2l
        have hn := inv_pos.mpr (hgNormFactor_pos 2 h2p)
        have he := Real.exp_pos (-a₂ * x₀ ^ 2)
        have hpoly : 4 * (2 * a₂) * x₀ ^ 2 - 2 < 0 := by
          have hx2 : x₀ ^ 2 ≤ 1 / 16 := by nlinarith
          nlinarith
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hpoly) he
      have hre_mul : ∀ r : ℝ, r < 0 →
          ((r : ℂ) * galileanPhase2D cj (x₀, x₀) 0).re < 0 := fun r hr ↦ by
        rw [Complex.re_ofReal_mul]; exact mul_neg_of_neg_of_pos hr hcos_pos
      fin_cases j
      · simp only [hermiteGaussian2D_zero, hgOrderTable.eq_def]
        rw [hermiteGaussian1D_one_zero ha₁, hermiteGaussian1D_two_zero ha₂, ← Complex.ofReal_mul]
        exact hre_mul _ (mul_neg_of_pos_of_neg (hf1_pos ha₁) (hf2_neg ha₂ ha_le2))
      · simp only [hermiteGaussian2D_zero, hgOrderTable.eq_def]
        rw [hermiteGaussian1D_two_zero ha₁, hermiteGaussian1D_one_zero ha₂, ← Complex.ofReal_mul]
        exact hre_mul _ (mul_neg_of_neg_of_pos (hf2_neg ha₁ ha_le1) (hf1_pos ha₂))
      · simp only [hermiteGaussian2D_zero, hgOrderTable.eq_def]
        rw [hermiteGaussian1D_two_zero ha₁, hermiteGaussian1D_one_zero ha₂, ← Complex.ofReal_mul]
        exact hre_mul _ (mul_neg_of_neg_of_pos (hf2_neg ha₁ ha_le1) (hf1_pos ha₂))
      · simp only [hermiteGaussian2D_zero, hgOrderTable.eq_def]
        rw [hermiteGaussian1D_one_zero ha₁, hermiteGaussian1D_two_zero ha₂, ← Complex.ofReal_mul]
        exact hre_mul _ (mul_neg_of_pos_of_neg (hf1_pos ha₁) (hf2_neg ha₂ ha_le2))
    intro hsum
    have hre := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hneg : (∑ j : Fin 4, (hermiteGaussian2D (hgOrderTable j) (cgTableA j)
        (polarVelocity c₀ (θ j)) (x₀, x₀) 0).re) < 0 :=
      Finset.sum_neg (fun j _ ↦ hterm_neg j) Finset.univ_nonempty
    linarith

/-- Initial `L²(Ωᵢ)` energy of `hermiteProfileIIA` on `Ωᵢ = (-10, 10)²` is strictly positive. -/
theorem domainL2Energy_hermiteProfileIIA_zero_pos (c₀ : ℝ) :
    0 < domainL2Energy benchmarkInteriorDomain (fun x ↦ hermiteProfileIIA c₀ x 0) :=
  domainL2Energy_hermiteOrderProfile_zero_pos (by norm_num) c₀ thetaTypeA

/-- Initial `L²(Ωᵢ)` energy of `hermiteProfileIIB` on `Ωᵢ = (-10, 10)²` is strictly positive. -/
theorem domainL2Energy_hermiteProfileIIB_zero_pos (c₀ : ℝ) :
    0 < domainL2Energy benchmarkInteriorDomain (fun x ↦ hermiteProfileIIB c₀ x 0) :=
  domainL2Energy_hermiteOrderProfile_zero_pos (by norm_num) c₀ thetaTypeB

/-- Initial relative energy content of `hermiteProfileIIA` on `Ωᵢ = (-10, 10)²` equals `1`:
`E_{Ωᵢ}(0) = 1`. -/
theorem relativeEnergyContent_hermiteProfileIIA_zero (c₀ : ℝ) :
    relativeEnergyContent benchmarkInteriorDomain (hermiteProfileIIA c₀) 0 = 1 :=
  relativeEnergyContent_zero (domainL2Energy_hermiteProfileIIA_zero_pos c₀).ne'

/-- Initial relative energy content of `hermiteProfileIIB` on `Ωᵢ = (-10, 10)²` equals `1`:
`E_{Ωᵢ}(0) = 1`. -/
theorem relativeEnergyContent_hermiteProfileIIB_zero (c₀ : ℝ) :
    relativeEnergyContent benchmarkInteriorDomain (hermiteProfileIIB c₀) 0 = 1 :=
  relativeEnergyContent_zero (domainL2Energy_hermiteProfileIIB_zero_pos c₀).ne'

end Papers.arxiv_2405_16291
