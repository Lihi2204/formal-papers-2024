module

/- Source paper attribution (adapted work):
   Title: An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic
   Creators: Shouwei Hui, Michael Zhang
   Source: arXiv:2407.20554 (2024-07-30), https://arxiv.org/abs/2407.20554
   Copyright: Copyright © 2024 Shouwei Hui, Michael Zhang
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Finite-Volume HLL Scheme, Fundamental Diagram, and Initial Profiles

Formalization of the Section 5 numerical discretization (`\label{sec35}`, `\eqref{numscheme}`),
equilibrium velocity fundamental diagram, ARZ pressure function, sinusoidal initial wave, and
even/segregated mixed-autonomy initial distributions from Shouwei Hui and Michael Zhang,
*An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic*
(`arXiv:2407.20554`, `draftTRR.tex`).

## Main declarations

- **Fundamental diagram & pressure (lines 269–279)**: `greenshieldsTriangularFD`,
  `arzPressure`, `greenshieldsTriangularFD_continuous`,
  `antitone_greenshieldsTriangularFD`,
  `greenshieldsTriangularFD_mem_Icc`,
  `hasDerivAt_greenshieldsTriangularFD_of_mem_Ioo`,
  `not_differentiableAt_greenshieldsTriangularFD_free`,
  `not_differentiableAt_greenshieldsTriangularFD_jam`,
  `hasDerivAt_arzPressure_of_mem_Ioo`,
  `strictMonoOn_arzPressure`.
- **Initial traffic distributions (lines 282, 435–440)**:
  `sinusoidalInitialDensity`, `sinusoidalInitialVelocity`,
  `sinusoidalInitialDensity_periodic`,
  `sinusoidalInitialDensity_mem_Icc`,
  `sinusoidalInitialDensity_mem_Ioo_sec5`,
  `periodicMass_sinusoidalInitialDensity`,
  `evenCAVDensity`, `evenHDVDensity`,
  `segregatedCAVDensity`, `segregatedHDVDensity`,
  `periodicMass_evenCAVDensity`,
  `periodicMass_segregatedCAVDensity`.
- **Conservative ARZ states, fluxes & HLL scheme (lines 258–267)**:
  `arzConsState`, `arzVelocity`, `arzPhysFlux`,
  `arzHLLFlux`, `discreteDensityStep`,
  `discreteLookAhead`, `discreteFluxStep`,
  `sum_Icc_discreteDensityStep_periodic`,
  `sum_Icc_discreteDensityStep_arzHLL_periodic`,
  `discreteLookAhead_const`, `discreteLookAhead_mem_Icc`,
  `discreteLookAhead_periodic_full`,
  `discreteFluxStep_equilibrium_eq`,
  `discreteARZFullStep_equilibrium`,
  `discreteARZFullStep_sec5_equilibrium`.
- **Erratum 5 disproofs (`\eqref{numscheme}`, lines 258–266)**:
  `printedDiscreteLookAhead`, `printedDiscreteFluxStep`,
  `errata_printedDiscreteLookAhead_const_in_cell`,
  `errata_printedDiscreteFluxStep_not_equilibrium`,
  `errata_printedDiscreteFluxStep_sec5_witness`.

## Source correspondence

Anchored to `draftTRR.tex` (Section 5,
lines 256–442):
- `\eqref{numscheme}` (lines 258–267): `arzConsState`, `arzPhysFlux`, `arzHLLFlux`,
  `discreteDensityStep`, `discreteLookAhead`, `discreteFluxStep`,
  `sum_Icc_discreteDensityStep_periodic`, `discreteARZFullStep_equilibrium`.
- Equilibrium speed & pressure (lines 269–279): `greenshieldsTriangularFD`, `arzPressure`.
- Sinusoidal & mixed initial data (lines 280–284, 434–441): `sinusoidalInitialDensity`,
  `sinusoidalInitialVelocity`, `evenCAVDensity`, `evenHDVDensity`, `segregatedCAVDensity`,
  `segregatedHDVDensity`.

## Formalization Notes

One compound statement discrepancy in Section 5, Eq. `\eqref{numscheme}` (lines 258–266) of
`draftTRR.tex` is formalized with compiling counterexamples and
repaired formulations:
1. Line 258/262 uses `L_D / Δt` (time step instead of spatial cell width `Δx`) and sums over the
   unshifted range `j = 1 .. N` independent of cell index `i`
   (`errata_printedDiscreteLookAhead_const_in_cell`).
2. Line 263 omits `ρ_i^{n+1}` and `q_i`, and inverts the relaxation sign in the `q` update, failing
   uniform steady-state preservation (`errata_printedDiscreteFluxStep_not_equilibrium`), whereas the
   consistent semi-implicit balance update `discreteFluxStep` preserves every uniform equilibrium.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_20554

open Filter MeasureTheory Set Topology
open NumericalAnalysis.FiniteVolume

/-! ### 1. Fundamental Diagram, Pressure Function, and Initial Distributions -/

section PhysicalFunctions

/-- Equilibrium speed model (lines 270–278) combining free-flow speed `v_f` below `ρ_f`, linear
Greenshields–Triangular decay on `[ρ_f, ρ_j]`, and zero speed above jam density `ρ_j`. -/
def greenshieldsTriangularFD (vf ρf ρj ρ : ℝ) : ℝ :=
  if ρ ≤ ρf then vf
  else if ρ ≤ ρj then vf * (1 - (ρ - ρf) / (ρj - ρf))
  else 0

/-- ARZ pressure function (line 269): `h(ρ) = 8 * √((ρ - ρ_f) / (ρ_j - ρ))`. -/
def arzPressure (ρf ρj ρ : ℝ) : ℝ :=
  8 * Real.sqrt ((ρ - ρf) / (ρj - ρ))

/-- Sinusoidal initial density wave (line 282): `ρ₀(x) = 0.4 ρ_j + 0.1 ρ_j sin(2πx / L)`. -/
def sinusoidalInitialDensity (ρj L x : ℝ) : ℝ :=
  (2 / 5 : ℝ) * ρj + (1 / 10 : ℝ) * ρj * Real.sin (2 * Real.pi * x / L)

/-- Initial equilibrium velocity `v₀(x) = V(ρ₀(x))` (line 284). -/
def sinusoidalInitialVelocity (vf ρf ρj L x : ℝ) : ℝ :=
  greenshieldsTriangularFD vf ρf ρj (sinusoidalInitialDensity ρj L x)

/-- Evenly distributed CAV density `r * ρ^s` for penetration rate `r`. -/
def evenCAVDensity (r ρs : ℝ) : ℝ := r * ρs

/-- Evenly distributed HDV density `(1 - r) * ρ^s` for penetration rate `r`. -/
def evenHDVDensity (r ρs : ℝ) : ℝ := (1 - r) * ρs

/-- Segregated initial CAV density (lines 435–440): `0.999 ρ^s` on `((1 - r)/2 L, (1 + r)/2 L)`
and `0.001 ρ^s` elsewhere. -/
def segregatedCAVDensity (r L ρs x : ℝ) : ℝ :=
  if (1 - r) / 2 * L < x ∧ x < (1 + r) / 2 * L then (999 / 1000 : ℝ) * ρs
  else (1 / 1000 : ℝ) * ρs

/-- Segregated initial HDV density `ρ^h = ρ^s - ρ^c` (line 441). -/
def segregatedHDVDensity (r L ρs x : ℝ) : ℝ :=
  ρs - segregatedCAVDensity r L ρs x

theorem greenshieldsTriangularFD_def (vf ρf ρj ρ : ℝ) :
    greenshieldsTriangularFD vf ρf ρj ρ =
      if ρ ≤ ρf then vf else if ρ ≤ ρj then vf * (1 - (ρ - ρf) / (ρj - ρf)) else 0 := rfl

@[simp]
theorem greenshieldsTriangularFD_of_le {vf ρf ρj ρ : ℝ} (h : ρ ≤ ρf) :
    greenshieldsTriangularFD vf ρf ρj ρ = vf := by
  simp [greenshieldsTriangularFD_def, h]

theorem greenshieldsTriangularFD_of_mem_Icc {vf ρf ρj ρ : ℝ} (h1 : ρf ≤ ρ) (h2 : ρ ≤ ρj) :
    greenshieldsTriangularFD vf ρf ρj ρ = vf * (1 - (ρ - ρf) / (ρj - ρf)) := by
  rw [greenshieldsTriangularFD_def]
  by_cases hle1 : ρ ≤ ρf
  · have heq : ρ = ρf := le_antisymm hle1 h1
    subst heq
    simp [sub_self, zero_div]
  · simp [hle1, h2]

@[simp]
theorem greenshieldsTriangularFD_of_jam_le {vf ρf ρj ρ : ℝ} (hlt : ρf < ρj) (h : ρj ≤ ρ) :
    greenshieldsTriangularFD vf ρf ρj ρ = 0 := by
  rw [greenshieldsTriangularFD_def]
  split_ifs with hle1 hle2
  · linarith
  · have heq : ρ = ρj := le_antisymm hle2 h
    subst heq
    rw [div_self (sub_ne_zero.mpr hlt.ne'), sub_self, mul_zero]
  · rfl

theorem arzPressure_def (ρf ρj ρ : ℝ) :
    arzPressure ρf ρj ρ = 8 * Real.sqrt ((ρ - ρf) / (ρj - ρ)) := rfl

@[simp, grind =]
theorem arzPressure_free (ρf ρj : ℝ) : arzPressure ρf ρj ρf = 0 := by
  simp [arzPressure_def]

theorem arzPressure_nonneg (ρf ρj ρ : ℝ) : 0 ≤ arzPressure ρf ρj ρ := by
  rw [arzPressure_def]
  positivity

theorem arzPressure_pos_of_mem_Ioo {ρf ρj ρ : ℝ} (h1 : ρf < ρ) (h2 : ρ < ρj) :
    0 < arzPressure ρf ρj ρ := by
  rw [arzPressure_def]
  have hpos : 0 < (ρ - ρf) / (ρj - ρ) := div_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)

theorem sinusoidalInitialDensity_def (ρj L x : ℝ) :
    sinusoidalInitialDensity ρj L x =
      (2 / 5 : ℝ) * ρj + (1 / 10 : ℝ) * ρj * Real.sin (2 * Real.pi * x / L) := rfl

theorem sinusoidalInitialVelocity_def (vf ρf ρj L x : ℝ) :
    sinusoidalInitialVelocity vf ρf ρj L x =
      greenshieldsTriangularFD vf ρf ρj (sinusoidalInitialDensity ρj L x) := rfl

theorem evenCAVDensity_def (r ρs : ℝ) : evenCAVDensity r ρs = r * ρs := rfl

theorem evenHDVDensity_def (r ρs : ℝ) : evenHDVDensity r ρs = (1 - r) * ρs := rfl

@[simp, grind =]
theorem evenHDVDensity_add_evenCAVDensity (r ρs : ℝ) :
    evenHDVDensity r ρs + evenCAVDensity r ρs = ρs := by
  simp [evenHDVDensity_def, evenCAVDensity_def]
  ring

theorem segregatedCAVDensity_def (r L ρs x : ℝ) :
    segregatedCAVDensity r L ρs x =
      if (1 - r) / 2 * L < x ∧ x < (1 + r) / 2 * L then (999 / 1000 : ℝ) * ρs
      else (1 / 1000 : ℝ) * ρs := rfl

theorem segregatedHDVDensity_def (r L ρs x : ℝ) :
    segregatedHDVDensity r L ρs x = ρs - segregatedCAVDensity r L ρs x := rfl

@[simp, grind =]
theorem segregatedHDVDensity_add_segregatedCAVDensity (r L ρs x : ℝ) :
    segregatedHDVDensity r L ρs x + segregatedCAVDensity r L ρs x = ρs := by
  simp [segregatedHDVDensity_def]

theorem segregatedCAVDensity_pos {r L ρs : ℝ} (hρs : 0 < ρs) (x : ℝ) :
    0 < segregatedCAVDensity r L ρs x := by
  rw [segregatedCAVDensity_def]
  split_ifs <;> positivity

theorem segregatedHDVDensity_pos {r L ρs : ℝ} (hρs : 0 < ρs) (x : ℝ) :
    0 < segregatedHDVDensity r L ρs x := by
  rw [segregatedHDVDensity_def, segregatedCAVDensity_def]
  split_ifs <;> linarith

/-- Global continuity of `greenshieldsTriangularFD` whenever `ρf < ρj`. -/
theorem greenshieldsTriangularFD_continuous {vf ρf ρj : ℝ} (hlt : ρf < ρj) :
    Continuous (greenshieldsTriangularFD vf ρf ρj) := by
  have hmid : Continuous (fun ρ : ℝ ↦ vf * (1 - (ρ - ρf) / (ρj - ρf))) := by fun_prop
  have hinner : Continuous (fun ρ : ℝ ↦
      if ρ ≤ ρj then vf * (1 - (ρ - ρf) / (ρj - ρf)) else 0) := by
    refine Continuous.if_le hmid continuous_const continuous_id continuous_const fun ρ hρ ↦ ?_
    rw [hρ, div_self (sub_ne_zero.mpr hlt.ne'), sub_self, mul_zero]
  have houter : Continuous (fun ρ : ℝ ↦
      if ρ ≤ ρf then vf else if ρ ≤ ρj then vf * (1 - (ρ - ρf) / (ρj - ρf)) else 0) := by
    refine Continuous.if_le continuous_const hinner continuous_id continuous_const fun ρ hρ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hρ ▸ hlt.le) h), hρ, sub_self, zero_div, sub_zero,
      mul_one]
  exact houter

/-- Monotone nonincreasing property of `greenshieldsTriangularFD` when `0 ≤ vf` and `ρf < ρj`. -/
theorem antitone_greenshieldsTriangularFD {vf ρf ρj : ℝ} (hvf : 0 ≤ vf) (hlt : ρf < ρj) :
    Antitone (greenshieldsTriangularFD vf ρf ρj) := by
  intro a b hab
  have hden : 0 < ρj - ρf := sub_pos.mpr hlt
  rw [greenshieldsTriangularFD_def, greenshieldsTriangularFD_def]
  by_cases ha1 : a ≤ ρf
  · simp only [ha1, ↓reduceIte]
    by_cases hb1 : b ≤ ρf
    · simp [hb1]
    · simp only [hb1, ↓reduceIte]
      by_cases hb2 : b ≤ ρj
      · simp only [hb2, ↓reduceIte]
        have hpos : 0 ≤ (b - ρf) / (ρj - ρf) := div_nonneg (by linarith) hden.le
        nlinarith
      · simp [hb2, hvf]
  · simp only [ha1, ↓reduceIte]
    have hb1 : ¬ b ≤ ρf := fun hb ↦ ha1 (hab.trans hb)
    simp only [hb1, ↓reduceIte]
    by_cases ha2 : a ≤ ρj
    · simp only [ha2, ↓reduceIte]
      by_cases hb2 : b ≤ ρj
      · simp only [hb2, ↓reduceIte]
        have hdiv : (a - ρf) / (ρj - ρf) ≤ (b - ρf) / (ρj - ρf) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        nlinarith
      · simp only [hb2, ↓reduceIte]
        have ha_le : (a - ρf) / (ρj - ρf) ≤ 1 := (div_le_one hden).mpr (by linarith)
        nlinarith
    · have hb2 : ¬ b ≤ ρj := fun hb ↦ ha2 (hab.trans hb)
      simp [ha2, hb2]

/-- Global `[0, v_f]` velocity bounds for `greenshieldsTriangularFD` when `0 ≤ v_f` and
`ρ_f < ρ_j`. -/
theorem greenshieldsTriangularFD_mem_Icc {vf ρf ρj : ℝ} (hvf : 0 ≤ vf) (hlt : ρf < ρj) (ρ : ℝ) :
    0 ≤ greenshieldsTriangularFD vf ρf ρj ρ ∧ greenshieldsTriangularFD vf ρf ρj ρ ≤ vf := by
  have hden : 0 < ρj - ρf := sub_pos.mpr hlt
  rw [greenshieldsTriangularFD_def]
  split_ifs with h1 h2
  · exact ⟨hvf, le_rfl⟩
  · have ha : 0 ≤ (ρ - ρf) / (ρj - ρf) := div_nonneg (by linarith) hden.le
    have hb : (ρ - ρf) / (ρj - ρf) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨le_rfl, hvf⟩

/-- Exact derivative `-v_f / (ρ_j - ρ_f)` of `greenshieldsTriangularFD` on the open interior
interval `(ρ_f, ρ_j)`. -/
theorem hasDerivAt_greenshieldsTriangularFD_of_mem_Ioo {vf ρf ρj ρ : ℝ}
    (h1 : ρf < ρ) (h2 : ρ < ρj) :
    HasDerivAt (greenshieldsTriangularFD vf ρf ρj) (-vf / (ρj - ρf)) ρ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ vf * (1 - (r - ρf) / (ρj - ρf))) (-vf / (ρj - ρf)) ρ := by
    have hd : HasDerivAt (fun r : ℝ ↦ 1 - (r - ρf) / (ρj - ρf)) (-(1 / (ρj - ρf))) ρ := by
      have hsub := ((hasDerivAt_id ρ).sub_const ρf).div_const (ρj - ρf)
      exact (hsub.const_sub 1).congr_deriv (by ring)
    refine (hd.const_mul vf).congr_deriv ?_
    ring
  refine hlin.congr_of_eventuallyEq ?_
  have hIoo : Set.Ioo ρf ρj ∈ 𝓝 ρ := isOpen_Ioo.mem_nhds ⟨h1, h2⟩
  refine Filter.eventually_of_mem hIoo fun r hr ↦ ?_
  exact greenshieldsTriangularFD_of_mem_Icc hr.1.le hr.2.le

/-- `greenshieldsTriangularFD` is not differentiable at the free-flow kink `ρ_f` whenever
`v_f ≠ 0` and `ρ_f < ρ_j`. -/
theorem not_differentiableAt_greenshieldsTriangularFD_free {vf ρf ρj : ℝ}
    (hvf : vf ≠ 0) (hlt : ρf < ρj) :
    ¬ DifferentiableAt ℝ (greenshieldsTriangularFD vf ρf ρj) ρf := by
  intro hdiff
  let d := deriv (greenshieldsTriangularFD vf ρf ρj) ρf
  have hd : HasDerivAt (greenshieldsTriangularFD vf ρf ρj) d ρf := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt (greenshieldsTriangularFD vf ρf ρj) 0 (Set.Iic ρf) ρf := by
    refine (hasDerivWithinAt_const ρf (Set.Iic ρf) vf).congr ?_ (by simp)
    intro r hr
    exact greenshieldsTriangularFD_of_le hr
  have hright : HasDerivWithinAt (greenshieldsTriangularFD vf ρf ρj)
      (-vf / (ρj - ρf)) (Set.Icc ρf ρj) ρf := by
    have hlin : HasDerivAt (fun r : ℝ ↦ vf * (1 - (r - ρf) / (ρj - ρf))) (-vf / (ρj - ρf)) ρf := by
      have h0 : HasDerivAt (fun r : ℝ ↦ 1 - (r - ρf) / (ρj - ρf)) (-(1 / (ρj - ρf))) ρf := by
        have hsub := ((hasDerivAt_id ρf).sub_const ρf).div_const (ρj - ρf)
        exact (hsub.const_sub 1).congr_deriv (by ring)
      exact (h0.const_mul vf).congr_deriv (by ring)
    refine hlin.hasDerivWithinAt.congr ?_ ?_
    · intro r hr
      exact greenshieldsTriangularFD_of_mem_Icc hr.1 hr.2
    · exact greenshieldsTriangularFD_of_mem_Icc le_rfl hlt.le
  have hd_left : d = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Iic ρf).eq hd.hasDerivWithinAt hleft)
    simpa using h
  have hd_right : d = -vf / (ρj - ρf) := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Icc hlt ρf ⟨le_rfl, hlt.le⟩).eq hd.hasDerivWithinAt hright)
    simpa using h
  have hzero : -vf / (ρj - ρf) = 0 := hd_right.symm.trans hd_left
  rw [div_eq_zero_iff, neg_eq_zero] at hzero
  rcases hzero with h0 | h1
  · exact hvf h0
  · exact (sub_ne_zero.mpr hlt.ne') h1

/-- `greenshieldsTriangularFD` is not differentiable at the jam-density kink `ρ_j` whenever
`v_f ≠ 0` and `ρ_f < ρ_j`. -/
theorem not_differentiableAt_greenshieldsTriangularFD_jam {vf ρf ρj : ℝ}
    (hvf : vf ≠ 0) (hlt : ρf < ρj) :
    ¬ DifferentiableAt ℝ (greenshieldsTriangularFD vf ρf ρj) ρj := by
  intro hdiff
  let d := deriv (greenshieldsTriangularFD vf ρf ρj) ρj
  have hd : HasDerivAt (greenshieldsTriangularFD vf ρf ρj) d ρj := hdiff.hasDerivAt
  have hright : HasDerivWithinAt (greenshieldsTriangularFD vf ρf ρj) 0 (Set.Ici ρj) ρj := by
    refine (hasDerivWithinAt_const ρj (Set.Ici ρj) 0).congr ?_ (by simp [hlt])
    intro r hr
    exact greenshieldsTriangularFD_of_jam_le hlt hr
  have hleft : HasDerivWithinAt (greenshieldsTriangularFD vf ρf ρj)
      (-vf / (ρj - ρf)) (Set.Icc ρf ρj) ρj := by
    have hlin : HasDerivAt (fun r : ℝ ↦ vf * (1 - (r - ρf) / (ρj - ρf))) (-vf / (ρj - ρf)) ρj := by
      have h0 : HasDerivAt (fun r : ℝ ↦ 1 - (r - ρf) / (ρj - ρf)) (-(1 / (ρj - ρf))) ρj := by
        have hsub := ((hasDerivAt_id ρj).sub_const ρf).div_const (ρj - ρf)
        exact (hsub.const_sub 1).congr_deriv (by ring)
      exact (h0.const_mul vf).congr_deriv (by ring)
    refine hlin.hasDerivWithinAt.congr ?_ ?_
    · intro r hr
      exact greenshieldsTriangularFD_of_mem_Icc hr.1 hr.2
    · exact greenshieldsTriangularFD_of_mem_Icc hlt.le le_rfl
  have hd_right : d = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Ici ρj).eq hd.hasDerivWithinAt hright)
    simpa using h
  have hd_left : d = -vf / (ρj - ρf) := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Icc hlt ρj ⟨hlt.le, le_rfl⟩).eq hd.hasDerivWithinAt hleft)
    simpa using h
  have hzero : -vf / (ρj - ρf) = 0 := hd_left.symm.trans hd_right
  rw [div_eq_zero_iff, neg_eq_zero] at hzero
  rcases hzero with h0 | h1
  · exact hvf h0
  · exact (sub_ne_zero.mpr hlt.ne') h1

/-- Exact strictly positive derivative of `arzPressure ρf ρj` on `(ρ_f, ρ_j)`:
`h'(ρ) = 4 * (ρ_j - ρ_f) / (√((ρ - ρ_f) / (ρ_j - ρ)) * (ρ_j - ρ) ^ 2)`. -/
theorem hasDerivAt_arzPressure_of_mem_Ioo {ρf ρj ρ : ℝ} (h1 : ρf < ρ) (h2 : ρ < ρj) :
    HasDerivAt (arzPressure ρf ρj)
      (4 * (ρj - ρf) / (Real.sqrt ((ρ - ρf) / (ρj - ρ)) * (ρj - ρ) ^ 2)) ρ ∧
      0 < 4 * (ρj - ρf) / (Real.sqrt ((ρ - ρf) / (ρj - ρ)) * (ρj - ρ) ^ 2) := by
  have hnum_pos : 0 < ρ - ρf := sub_pos.mpr h1
  have hden_pos : 0 < ρj - ρ := sub_pos.mpr h2
  have hspan_pos : 0 < ρj - ρf := sub_pos.mpr (h1.trans h2)
  have harg_pos : 0 < (ρ - ρf) / (ρj - ρ) := div_pos hnum_pos hden_pos
  have hnum : HasDerivAt (fun r : ℝ ↦ r - ρf) 1 ρ := (hasDerivAt_id ρ).sub_const ρf
  have hden : HasDerivAt (fun r : ℝ ↦ ρj - r) (-1) ρ := (hasDerivAt_id ρ).const_sub ρj
  have harg : HasDerivAt (fun r : ℝ ↦ (r - ρf) / (ρj - r))
      ((1 * (ρj - ρ) - (ρ - ρf) * (-1)) / (ρj - ρ) ^ 2) ρ :=
    hnum.fun_div hden hden_pos.ne'
  have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt ((r - ρf) / (ρj - r)))
      (((1 * (ρj - ρ) - (ρ - ρf) * (-1)) / (ρj - ρ) ^ 2) /
        (2 * Real.sqrt ((ρ - ρf) / (ρj - ρ)))) ρ :=
    harg.sqrt harg_pos.ne'
  have hmul : HasDerivAt (arzPressure ρf ρj)
      (8 * (((1 * (ρj - ρ) - (ρ - ρf) * (-1)) / (ρj - ρ) ^ 2) /
        (2 * Real.sqrt ((ρ - ρf) / (ρj - ρ))))) ρ :=
    hsqrt.const_mul 8
  have heq : 8 * (((1 * (ρj - ρ) - (ρ - ρf) * (-1)) / (ρj - ρ) ^ 2) /
        (2 * Real.sqrt ((ρ - ρf) / (ρj - ρ)))) =
      4 * (ρj - ρf) / (Real.sqrt ((ρ - ρf) / (ρj - ρ)) * (ρj - ρ) ^ 2) := by
    have hs : Real.sqrt ((ρ - ρf) / (ρj - ρ)) ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
    field_simp [hden_pos.ne', hs]
    ring
  have hd_pos : 0 < 4 * (ρj - ρf) / (Real.sqrt ((ρ - ρf) / (ρj - ρ)) * (ρj - ρ) ^ 2) := by
    have hs : 0 < Real.sqrt ((ρ - ρf) / (ρj - ρ)) := Real.sqrt_pos.mpr harg_pos
    positivity
  exact ⟨hmul.congr_deriv heq, hd_pos⟩

/-- Strict monotonicity of the ARZ pressure `arzPressure ρf ρj` on `[ρ_f, ρ_j)`. -/
theorem strictMonoOn_arzPressure {ρf ρj : ℝ} (hlt : ρf < ρj) :
    StrictMonoOn (arzPressure ρf ρj) (Set.Ico ρf ρj) := by
  intro x hx y hy hxy
  rw [arzPressure_def, arzPressure_def]
  have harg_lt : (x - ρf) / (ρj - x) < (y - ρf) / (ρj - y) := by
    have hx_den : 0 < ρj - x := sub_pos.mpr hx.2
    have hy_den : 0 < ρj - y := sub_pos.mpr hy.2
    rw [div_lt_div_iff₀ hx_den hy_den]
    nlinarith [hlt]
  have hy_nonneg : 0 ≤ (y - ρf) / (ρj - y) :=
    div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2.le)
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hx.1)
    (sub_nonneg.mpr hx.2.le)) harg_lt) (by norm_num)

private lemma continuous_sinusoidalInitialDensity (ρj L : ℝ) :
    Continuous (sinusoidalInitialDensity ρj L) := by
  unfold sinusoidalInitialDensity
  fun_prop

/-- Periodicity of `sinusoidalInitialDensity` on `[0, L]` whenever `L ≠ 0`. -/
theorem sinusoidalInitialDensity_periodic (ρj : ℝ) {L : ℝ} (hL : L ≠ 0) :
    Function.Periodic (sinusoidalInitialDensity ρj L) L := by
  intro x
  rw [sinusoidalInitialDensity_def, sinusoidalInitialDensity_def]
  have harg : 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi := by
    field_simp [hL]
  rw [harg, Real.sin_add_two_pi]

/-- Range enclosure `[0.3 ρ_j, 0.5 ρ_j]` for `sinusoidalInitialDensity` when `0 ≤ ρ_j`. -/
theorem sinusoidalInitialDensity_mem_Icc {ρj : ℝ} (hρj : 0 ≤ ρj) (L x : ℝ) :
    (3 / 10 : ℝ) * ρj ≤ sinusoidalInitialDensity ρj L x ∧
      sinusoidalInitialDensity ρj L x ≤ (1 / 2 : ℝ) * ρj := by
  rw [sinusoidalInitialDensity_def]
  have h1 : -1 ≤ Real.sin (2 * Real.pi * x / L) := Real.neg_one_le_sin _
  have h2 : Real.sin (2 * Real.pi * x / L) ≤ 1 := Real.sin_le_one _
  constructor <;> nlinarith

/-- For Section 5's parameters (`ρ_f = 10`, `ρ_j = 140`, `L = 1000`), the sinusoidal initial
density takes values in `[42, 70] ⊂ (10, 140)`, staying strictly inside the smooth interior regime
of `greenshieldsTriangularFD` and `arzPressure`. -/
theorem sinusoidalInitialDensity_mem_Ioo_sec5 (x : ℝ) :
    sinusoidalInitialDensity 140 1000 x ∈ Set.Ioo (10 : ℝ) 140 := by
  have ⟨hlo, hhi⟩ := sinusoidalInitialDensity_mem_Icc (ρj := 140) (by norm_num) 1000 x
  exact ⟨by linarith, by linarith⟩

/-- Exact periodic ring mass `∫_0^L ρ₀(x) dx = 0.4 ρ_j L` for `sinusoidalInitialDensity`. -/
theorem periodicMass_sinusoidalInitialDensity (ρj : ℝ) {L : ℝ} (hL : L ≠ 0) :
    TauCeti.PDE.periodicMass 0 L (sinusoidalInitialDensity ρj L) = (2 / 5 : ℝ) * ρj * L := by
  rw [TauCeti.PDE.periodicMass_def, zero_add]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun y ↦ (2 / 5 : ℝ) * ρj * y -
          (1 / 10 : ℝ) * ρj * (L / (2 * Real.pi)) * Real.cos (2 * Real.pi * y / L))
        (sinusoidalInitialDensity ρj L x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 / 5 : ℝ) * ρj * y) ((2 / 5 : ℝ) * ρj * 1) x :=
      (hasDerivAt_id x).const_mul _
    have harg : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y / L) (2 * Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y / L))
        (-Real.sin (2 * Real.pi * x / L) * (2 * Real.pi / L)) x := harg.cos
    have h2 := hcos.const_mul ((1 / 10 : ℝ) * ρj * (L / (2 * Real.pi)))
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [sinusoidalInitialDensity_def]
    field_simp [hL, hpi]
    ring
  have hint : IntervalIntegrable (sinusoidalInitialDensity ρj L) volume 0 L :=
    (continuous_sinusoidalInitialDensity ρj L).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  have hargL : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp [hL]
  rw [hargL, Real.cos_two_pi]
  ring

/-- Exact periodic CAV ring mass for the evenly distributed Section 5 profile:
`∫_0^L r ρ₀(x) dx = r * (0.4 ρ_j L)`. -/
theorem periodicMass_evenCAVDensity (r ρj : ℝ) {L : ℝ} (hL : L ≠ 0) :
    TauCeti.PDE.periodicMass 0 L (fun x ↦ evenCAVDensity r (sinusoidalInitialDensity ρj L x)) =
      r * ((2 / 5 : ℝ) * ρj * L) := by
  rw [TauCeti.PDE.periodicMass_def, zero_add]
  simp only [evenCAVDensity_def]
  rw [intervalIntegral.integral_const_mul, ← periodicMass_sinusoidalInitialDensity ρj hL,
    TauCeti.PDE.periodicMass_def, zero_add]

/-- Exact periodic CAV ring mass for the segregated Section 5 profile (`0 ≤ r ≤ 1`, `0 < L`):
because `sin(2πx / L)` integrates to `0` over the symmetric centered interval
`((1 - r)/2 L, (1 + r)/2 L)`, the total CAV mass equals `(0.001 + 0.998 r) * (0.4 ρ_j L)`. -/
theorem periodicMass_segregatedCAVDensity {r ρj L : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hL : 0 < L) :
    TauCeti.PDE.periodicMass 0 L
        (fun x ↦ segregatedCAVDensity r L (sinusoidalInitialDensity ρj L x) x) =
      ((1 / 1000 : ℝ) + (998 / 1000 : ℝ) * r) * ((2 / 5 : ℝ) * ρj * L) := by
  let a : ℝ := (1 - r) / 2 * L
  let b : ℝ := (1 + r) / 2 * L
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hbL : b ≤ L := by dsimp [b]; nlinarith
  let ρs : ℝ → ℝ := sinusoidalInitialDensity ρj L
  have hρs_cont : Continuous ρs := continuous_sinusoidalInitialDensity ρj L
  have hdecomp : (fun x ↦ segregatedCAVDensity r L (ρs x) x) =
      fun x ↦ (1 / 1000 : ℝ) * ρs x +
        (Set.Ioo a b).indicator (fun y ↦ (998 / 1000 : ℝ) * ρs y) x := by
    ext x
    rw [segregatedCAVDensity_def, Set.indicator_apply]
    by_cases hx : a < x ∧ x < b
    · have ha : (1 - r) / 2 * L < x ∧ x < (1 + r) / 2 * L := hx
      simp [hx, ha]
      ring
    · have ha : ¬ ((1 - r) / 2 * L < x ∧ x < (1 + r) / 2 * L) := hx
      simp [hx, ha]
  have hint_full : IntervalIntegrable (fun x ↦ (1 / 1000 : ℝ) * ρs x) volume 0 L :=
    (continuous_const.mul hρs_cont).intervalIntegrable 0 L
  have hcont_seg : Continuous (fun y ↦ (998 / 1000 : ℝ) * ρs y) :=
    continuous_const.mul hρs_cont
  have hint_ind : IntervalIntegrable
      (fun x ↦ (Set.Ioo a b).indicator (fun y ↦ (998 / 1000 : ℝ) * ρs y) x) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact ((hcont_seg.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ioo
  rw [TauCeti.PDE.periodicMass_def, zero_add, hdecomp,
    intervalIntegral.integral_add hint_full hint_ind]
  have hI_full : (∫ x in (0 : ℝ)..L, (1 / 1000 : ℝ) * ρs x) =
      (1 / 1000 : ℝ) * ((2 / 5 : ℝ) * ρj * L) := by
    rw [intervalIntegral.integral_const_mul,
      ← periodicMass_sinusoidalInitialDensity ρj hL.ne', TauCeti.PDE.periodicMass_def, zero_add]
  have hI_ind : (∫ x in (0 : ℝ)..L,
      (Set.Ioo a b).indicator (fun y ↦ (998 / 1000 : ℝ) * ρs y) x) =
      (998 / 1000 : ℝ) * r * ((2 / 5 : ℝ) * ρj * L) := by
    rw [intervalIntegral.integral_of_le hL.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioc (0 : ℝ) L ∩ Set.Ioo a b = Set.Ioo a b :=
      Set.inter_eq_right.mpr fun x hx ↦ ⟨ha0.trans_lt hx.1, hx.2.le.trans hbL⟩
    rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y ↦ (2 / 5 : ℝ) * ρj * y -
            (1 / 10 : ℝ) * ρj * (L / (2 * Real.pi)) * Real.cos (2 * Real.pi * y / L))
          (ρs x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ (2 / 5 : ℝ) * ρj * y) ((2 / 5 : ℝ) * ρj * 1) x :=
        (hasDerivAt_id x).const_mul _
      have harg : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y / L) (2 * Real.pi / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      have hcos := harg.cos.const_mul ((1 / 10 : ℝ) * ρj * (L / (2 * Real.pi)))
      refine (h1.sub hcos).congr_deriv ?_
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [show ρs x = (2 / 5 : ℝ) * ρj + (1 / 10 : ℝ) * ρj * Real.sin (2 * Real.pi * x / L) from
        rfl]
      field_simp [hL.ne', hpi]
      ring
    have hint_ab : IntervalIntegrable ρs volume a b :=
      hρs_cont.intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ab]
    have ha_arg : 2 * Real.pi * a / L = Real.pi - Real.pi * r := by
      dsimp [a]
      field_simp [hL.ne']
    have hb_arg : 2 * Real.pi * b / L = Real.pi * r + Real.pi := by
      dsimp [b]
      field_simp [hL.ne']
      ring
    have hcos_eq : Real.cos (2 * Real.pi * b / L) = Real.cos (2 * Real.pi * a / L) := by
      rw [ha_arg, hb_arg, Real.cos_pi_sub, Real.cos_add_pi]
    have hba : b - a = r * L := by
      dsimp [a, b]
      ring
    rw [hcos_eq]
    linear_combination (998 / 1000 : ℝ) * ((2 / 5 : ℝ) * ρj) * hba
  rw [hI_full, hI_ind]
  ring

end PhysicalFunctions

/-! ### 2. Finite-Volume HLL Scheme, Discrete Look-Ahead, and Erratum 5 -/

section FiniteVolumeScheme

/-- Conservative ARZ state vector `(ρ, q)` in `Fin 2 → ℝ`, where `q = ρ * (v + h(ρ))`. -/
def arzConsState (h : ℝ → ℝ) (ρ v : ℝ) : Fin 2 → ℝ :=
  ![ρ, ρ * (v + h ρ)]

/-- Velocity recovered from conservative state `U = (ρ, q)`: `v = q / ρ - h(ρ)`. -/
def arzVelocity (h : ℝ → ℝ) (U : Fin 2 → ℝ) : ℝ :=
  U 1 / U 0 - h (U 0)

/-- Physical ARZ flux vector `F(U) = (ρ v, q v)`. -/
def arzPhysFlux (h : ℝ → ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 0 * arzVelocity h U, U 1 * arzVelocity h U]

/-- Harten–Lax–van Leer (HLL) approximate Riemann solver numerical flux for the conservative ARZ
variables, instantiated directly from `NumericalAnalysis.FiniteVolume.hllFlux`. -/
def arzHLLFlux (h : ℝ → ℝ) (sL sR : ℝ) (UL UR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  hllFlux sL sR UL UR (arzPhysFlux h UL) (arzPhysFlux h UR)

/-- Discrete density conservation update `\eqref{numscheme}` (line 261) built from
`NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
def discreteDensityStep (dt dx : ℝ) (F : ℤ → Fin 2 → ℝ) (U : ℤ → Fin 2 → ℝ) (i : ℤ) : ℝ :=
  conservativeUpdate dt dx (fun j ↦ (U j) 0) (fun j ↦ (F j) 0) i

theorem discreteDensityStep_def (dt dx : ℝ) (F : ℤ → Fin 2 → ℝ) (U : ℤ → Fin 2 → ℝ) (i : ℤ) :
    discreteDensityStep dt dx F U i =
      conservativeUpdate dt dx (fun j ↦ (U j) 0) (fun j ↦ (F j) 0) i := rfl

/-- Repaired cell-local discrete Riemann-sum look-ahead average (lines 258, 262):
uses `N = L_D / Δx` spatial cells shifted at cell index `i`: `(∑_{j=0}^{N-1} ρ_{i+j}) / N`. -/
def discreteLookAhead (N : ℕ) (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (∑ j ∈ Finset.range N, ρ (i + (j : ℤ))) / (N : ℝ)

/-- Printed discrete look-ahead formula in `\eqref{numscheme}` (line 262):
unshifted sum `∑_{j=1}^N ρ_j / N` (independent of cell index `i`). -/
def printedDiscreteLookAhead (N : ℕ) (ρ : ℤ → ℝ) (_i : ℤ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), ρ j) / (N : ℝ)

/-- Repaired semi-implicit conservative update for `q = ρ(v + h(ρ))` consistent with
`∂_t q + ∂_x (q v) = (ρ (V(ρ^*) + h(ρ)) - q) / τ`:
`q_i^{n+1} = (q_i^n - (Δt/Δx)(F_{q,i+1/2} - F_{q,i-1/2}) +
(Δt/τ) ρ_i^{n+1}(V(ρ_i^*) + h(ρ_i^{n+1}))) / (1 + Δt/τ)`. -/
def discreteFluxStep (dt dx τ : ℝ) (V h : ℝ → ℝ)
    (ρNext qCur FqL FqR ρStar : ℝ) : ℝ :=
  (qCur - (dt / dx) * (FqR - FqL) + (dt / τ) * (ρNext * (V ρStar + h ρNext))) / (1 + dt / τ)

/-- Printed `q`-update formula in `\eqref{numscheme}` (line 263):
`q_i^{n+1} = q_i^n - (Δt/Δx)(F_{q,i+1/2} - F_{q,i-1/2}) - (Δt/τ)(V(ρ_i^*) + h(ρ_i^{n+1}))`. -/
def printedDiscreteFluxStep (dt dx τ : ℝ) (V h : ℝ → ℝ)
    (ρNext qCur FqL FqR ρStar : ℝ) : ℝ :=
  qCur - (dt / dx) * (FqR - FqL) - (dt / τ) * (V ρStar + h ρNext)

@[simp, grind =]
theorem arzConsState_zero (h : ℝ → ℝ) (ρ v : ℝ) : arzConsState h ρ v 0 = ρ := rfl

@[simp, grind =]
theorem arzConsState_one (h : ℝ → ℝ) (ρ v : ℝ) : arzConsState h ρ v 1 = ρ * (v + h ρ) := rfl

theorem arzVelocity_arzConsState (h : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ) :
    arzVelocity h (arzConsState h ρ v) = v := by
  simp [arzVelocity, mul_div_cancel_left₀ _ hρ]

theorem arzPhysFlux_arzConsState (h : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ) :
    arzPhysFlux h (arzConsState h ρ v) = ![ρ * v, ρ * (v + h ρ) * v] := by
  ext k
  fin_cases k <;> simp [arzPhysFlux, arzVelocity_arzConsState h hρ v]

/-- Consistency of the ARZ HLL flux with the physical flux `arzPhysFlux` whenever `s_L < s_R`. -/
theorem arzHLLFlux_self (h : ℝ → ℝ) {sL sR : ℝ} (hs : sL < sR) (U : Fin 2 → ℝ) :
    arzHLLFlux h sL sR U U = arzPhysFlux h U :=
  hllFlux_self hs U (arzPhysFlux h U)

/-- Exact discrete mass conservation on a periodic finite-volume ring of cells `[a, b]` (`a ≤ b`):
when the outgoing right-boundary flux `F b` matches the incoming left-boundary flux `F (a - 1)`,
total discrete density satisfies `∑_{i=a}^b ρ_i^{n+1} = ∑_{i=a}^b ρ_i^n`. -/
theorem sum_Icc_discreteDensityStep_periodic (dt dx : ℝ) (F : ℤ → Fin 2 → ℝ)
    (U : ℤ → Fin 2 → ℝ) {a b : ℤ} (hab : a ≤ b) (hper : F b = F (a - 1)) :
    ∑ i ∈ Finset.Icc a b, discreteDensityStep dt dx F U i =
      ∑ i ∈ Finset.Icc a b, (U i) 0 := by
  have hcons := sum_Icc_conservativeUpdate dt dx (fun j ↦ (U j) 0) (fun j ↦ (F j) 0) hab
  have hflux : (F b) 0 = (F (a - 1)) 0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hper
  dsimp [discreteDensityStep]
  rw [hcons, hflux, sub_self, smul_zero, sub_zero]

/-- Periodic discrete mass conservation for the HLL flux scheme when the cell state vector `U`
is periodic with period `M = b - a + 1` (`F j = arzHLLFlux h sL sR (U j) (U (j + 1))`). -/
theorem sum_Icc_discreteDensityStep_arzHLL_periodic (dt dx : ℝ) (h : ℝ → ℝ) (sL sR : ℝ)
    (U : ℤ → Fin 2 → ℝ) {a b : ℤ} (hab : a ≤ b)
    (hper : ∀ j : ℤ, U (j + (b - a + 1)) = U j) :
    let F : ℤ → Fin 2 → ℝ := fun j ↦ arzHLLFlux h sL sR (U j) (U (j + 1))
    ∑ i ∈ Finset.Icc a b, discreteDensityStep dt dx F U i =
      ∑ i ∈ Finset.Icc a b, (U i) 0 := by
  intro F
  refine sum_Icc_discreteDensityStep_periodic dt dx F U hab ?_
  have hU0 : U b = U (a - 1) := by
    rw [show b = (a - 1) + (b - a + 1) by omega, hper (a - 1)]
  have hU1 : U (b + 1) = U (a - 1 + 1) := by
    rw [show b + 1 = a + (b - a + 1) by omega, hper a, show a - 1 + 1 = a by omega]
  dsimp [F]
  rw [hU0, hU1]

/-- Constant density reproduction for `discreteLookAhead` whenever `N > 0`. -/
@[simp]
theorem discreteLookAhead_const {N : ℕ} (hN : 0 < N) (c : ℝ) (i : ℤ) :
    discreteLookAhead N (fun _ ↦ c) i = c := by
  rw [discreteLookAhead, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Convex interval bounds preservation for `discreteLookAhead`: if all cell densities in the
window `[i, i + N)` lie in `[m, M]`, then `discreteLookAhead N ρ i ∈ [m, M]`. -/
theorem discreteLookAhead_mem_Icc {N : ℕ} (hN : 0 < N) {ρ : ℤ → ℝ} {i : ℤ} {m M : ℝ}
    (hbounds : ∀ j ∈ Finset.range N, m ≤ ρ (i + (j : ℤ)) ∧ ρ (i + (j : ℤ)) ≤ M) :
    m ≤ discreteLookAhead N ρ i ∧ discreteLookAhead N ρ i ≤ M := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * m ≤ ∑ j ∈ Finset.range N, ρ (i + (j : ℤ)) := by
    calc (N : ℝ) * m = ∑ _j ∈ Finset.range N, m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, ρ (i + (j : ℤ)) :=
          Finset.sum_le_sum fun j hj ↦ (hbounds j hj).1
  have h2 : ∑ j ∈ Finset.range N, ρ (i + (j : ℤ)) ≤ (N : ℝ) * M := by
    calc ∑ j ∈ Finset.range N, ρ (i + (j : ℤ)) ≤ ∑ _j ∈ Finset.range N, M :=
          Finset.sum_le_sum fun j hj ↦ (hbounds j hj).2
      _ = (N : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [discreteLookAhead]
  exact ⟨(le_div_iff₀ hN_pos).mpr (by linarith), (div_le_iff₀ hN_pos).mpr (by linarith)⟩

/-- Full ring-road look-ahead invariance: when `ρ` is `N`-periodic on `ℤ` (`N > 0`),
`discreteLookAhead N ρ i` is independent of cell `i` and equals `discreteLookAhead N ρ 0`. -/
theorem discreteLookAhead_periodic_full {N : ℕ} (hN : 0 < N) {ρ : ℤ → ℝ}
    (hper : ∀ j : ℤ, ρ (j + (N : ℤ)) = ρ j) (i : ℤ) :
    discreteLookAhead N ρ i = discreteLookAhead N ρ 0 := by
  suffices hstep : ∀ k : ℤ, discreteLookAhead N ρ (k + 1) = discreteLookAhead N ρ k by
    have heq : ∀ n : ℕ, discreteLookAhead N ρ (n : ℤ) = discreteLookAhead N ρ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => simpa [Nat.cast_succ] using (hstep (n : ℤ)).trans ih
    have heq_neg : ∀ n : ℕ, discreteLookAhead N ρ (-(n : ℤ)) = discreteLookAhead N ρ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hstep (-(n + 1 : ℕ) : ℤ)
        have hidx : (-(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
        rw [hidx] at h1
        exact h1.symm.trans ih
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · exact heq n
    · exact heq_neg n
  intro k
  rw [discreteLookAhead, discreteLookAhead]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hshift : (∑ j ∈ Finset.range m, ρ (k + 1 + (j : ℤ))) =
      ∑ j ∈ Finset.range m, ρ (k + ((j + 1 : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  rw [hshift, show k + ((0 : ℕ) : ℤ) = k by omega,
    show k + 1 + ((m : ℕ) : ℤ) = k + ((m + 1 : ℕ) : ℤ) by omega, hper k]

/-- Equilibrium fixed-point property of the repaired semi-implicit update `discreteFluxStep`:
at any uniform equilibrium `ρ₀`, `v₀ = V ρ₀`, `q₀ = ρ₀ * (v₀ + h ρ₀)`, with equal interface fluxes
and `ρ^* = ρ₀`, `discreteFluxStep` equals `q₀` (`0 ≤ dt`, `0 < τ`). -/
theorem discreteFluxStep_equilibrium_eq {dt τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (dx : ℝ) (V h : ℝ → ℝ) (ρ₀ Fq : ℝ) :
    let q₀ := ρ₀ * (V ρ₀ + h ρ₀)
    discreteFluxStep dt dx τ V h ρ₀ q₀ Fq Fq ρ₀ = q₀ := by
  intro q₀
  have hpos : 0 < 1 + dt / τ := by positivity
  rw [discreteFluxStep]
  field_simp [hpos.ne']
  ring

/-- End-to-end uniform equilibrium fixed-point property of the coupled HLL + Riemann-sum +
semi-implicit ARZ finite-volume step: a constant equilibrium state `U ≡ arzConsState h ρ₀ (V ρ₀)`
with right-interface flux `F j = arzHLLFlux h sL sR (U j) (U (j + 1))` is preserved identically
at every cell `i`. -/
theorem discreteARZFullStep_equilibrium {dt τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (dx : ℝ) {N : ℕ} (hN : 0 < N) {sL sR : ℝ} (hs : sL < sR) (V h : ℝ → ℝ) (ρ₀ : ℝ) (i : ℤ) :
    let U : ℤ → Fin 2 → ℝ := fun _ ↦ arzConsState h ρ₀ (V ρ₀)
    let F : ℤ → Fin 2 → ℝ := fun j ↦ arzHLLFlux h sL sR (U j) (U (j + 1))
    let ρNext := discreteDensityStep dt dx F U i
    let ρStar := discreteLookAhead N (fun j ↦ discreteDensityStep dt dx F U j) i
    ρNext = ρ₀ ∧
      discreteFluxStep dt dx τ V h ρNext ((U i) 1) ((F (i - 1)) 1) ((F i) 1) ρStar = (U i) 1 := by
  intro U F ρNext ρStar
  have hF_const : ∀ j, F j = arzPhysFlux h (arzConsState h ρ₀ (V ρ₀)) :=
    fun j ↦ arzHLLFlux_self h hs (arzConsState h ρ₀ (V ρ₀))
  have hρ_next_all : ∀ j, discreteDensityStep dt dx F U j = ρ₀ := by
    intro j
    simp [discreteDensityStep, conservativeUpdate_def, U, hF_const]
  have hρStar : ρStar = ρ₀ := by
    dsimp [ρStar]
    have heq : (fun j ↦ discreteDensityStep dt dx F U j) = fun _ ↦ ρ₀ :=
      funext hρ_next_all
    rw [heq, discreteLookAhead_const hN]
  have hq : discreteFluxStep dt dx τ V h ρNext ((U i) 1) ((F (i - 1)) 1) ((F i) 1) ρStar =
      (U i) 1 := by
    dsimp [ρNext]
    rw [hρ_next_all i, hρStar, hF_const i]
    simpa [U] using discreteFluxStep_equilibrium_eq hdt hτ dx V h ρ₀
      ((arzPhysFlux h (arzConsState h ρ₀ (V ρ₀))) 1)
  exact ⟨hρ_next_all i, hq⟩

/-- Specialization of `discreteARZFullStep_equilibrium` to Section 5's exact model parameters
(`Δt = 0.05`, `Δx = 5`, `τ = 3`, `N = L_D / Δx = 3`, `v_f = 20`, `ρ_f = 10`, `ρ_j = 140`,
base density `ρ₀ = 56`). -/
theorem discreteARZFullStep_sec5_equilibrium {sL sR : ℝ} (hs : sL < sR) (i : ℤ) :
    let V := greenshieldsTriangularFD 20 10 140
    let h := arzPressure 10 140
    let U : ℤ → Fin 2 → ℝ := fun _ ↦ arzConsState h 56 (V 56)
    let F : ℤ → Fin 2 → ℝ := fun j ↦ arzHLLFlux h sL sR (U j) (U (j + 1))
    let ρNext := discreteDensityStep (1 / 20) 5 F U i
    let ρStar := discreteLookAhead 3 (fun j ↦ discreteDensityStep (1 / 20) 5 F U j) i
    ρNext = 56 ∧
      discreteFluxStep (1 / 20) 5 3 V h ρNext ((U i) 1) ((F (i - 1)) 1) ((F i) 1) ρStar =
        (U i) 1 :=
  discreteARZFullStep_equilibrium (by norm_num) (by norm_num) 5 (by norm_num) hs
    (greenshieldsTriangularFD 20 10 140) (arzPressure 10 140) 56 i

/-- **Erratum 5 counterexample (Part 1, `\eqref{numscheme}`, lines 258 & 262)**:
1. Using Section 5's values `L_D = 15`, `Δt = 0.05`, `Δx = 5`, `L_D / Δt = 300 ≠ 3 = L_D / Δx`.
2. For any `N`, the printed formula `printedDiscreteLookAhead N ρ i` sums over the fixed range
   `j = 1 .. N` and is completely independent of cell index `i`, whereas for non-uniform density
   profiles (e.g. `ρ(j) = j`) the repaired local window `discreteLookAhead 3 ρ` strictly varies
   between cells `1` and `2`. -/
theorem errata_printedDiscreteLookAhead_const_in_cell :
    (15 : ℝ) / (1 / 20 : ℝ) ≠ (15 : ℝ) / (5 : ℝ) ∧
      (∀ N ρ (i₁ i₂ : ℤ),
        printedDiscreteLookAhead N ρ i₁ = printedDiscreteLookAhead N ρ i₂) ∧
      (let ρ : ℤ → ℝ := fun j ↦ (j : ℝ)
       printedDiscreteLookAhead 3 ρ 1 = printedDiscreteLookAhead 3 ρ 2 ∧
         discreteLookAhead 3 ρ 1 ≠ discreteLookAhead 3 ρ 2) := by
  refine ⟨by norm_num, fun N ρ i₁ i₂ ↦ rfl, ?_⟩
  dsimp only
  refine ⟨rfl, ?_⟩
  simp [discreteLookAhead, Finset.sum_range_succ]
  norm_num

/-- **Erratum 5 counterexample (Part 2, `\eqref{numscheme}`, line 263)**:
for any `dt > 0`, `τ > 0`, `dx : ℝ`, uniform equilibrium `ρ₀`, `q₀ = ρ₀ * (V ρ₀ + h ρ₀)`, and
matching fluxes `FqL = FqR = Fq`, the printed update `printedDiscreteFluxStep` shifts `q₀` by
`-(dt / τ) * (V ρ₀ + h ρ₀) ≠ 0` whenever `V ρ₀ + h ρ₀ ≠ 0`. -/
theorem errata_printedDiscreteFluxStep_not_equilibrium {dt τ : ℝ} (hdt : 0 < dt)
    (hτ : 0 < τ) (dx : ℝ) (V h : ℝ → ℝ) {ρ₀ : ℝ} (hne : V ρ₀ + h ρ₀ ≠ 0) (Fq : ℝ) :
    let q₀ := ρ₀ * (V ρ₀ + h ρ₀)
    printedDiscreteFluxStep dt dx τ V h ρ₀ q₀ Fq Fq ρ₀ =
        q₀ - (dt / τ) * (V ρ₀ + h ρ₀) ∧
      printedDiscreteFluxStep dt dx τ V h ρ₀ q₀ Fq Fq ρ₀ ≠ q₀ := by
  intro q₀
  have hval : printedDiscreteFluxStep dt dx τ V h ρ₀ q₀ Fq Fq ρ₀ =
      q₀ - (dt / τ) * (V ρ₀ + h ρ₀) := by
    simp [printedDiscreteFluxStep]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hzero : (dt / τ) * (V ρ₀ + h ρ₀) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact (div_pos hdt hτ).ne' h1
  · exact hne h2

/-- Instantiation of Erratum 5 Part 2 directly on the paper's Section 5 fundamental diagram,
pressure function, time step `Δt = 0.05`, grid size `Δx = 5`, relaxation `τ = 3`, and base
density `ρ₀ = 56`. -/
theorem errata_printedDiscreteFluxStep_sec5_witness :
    let V := greenshieldsTriangularFD 20 10 140
    let h := arzPressure 10 140
    let ρ₀ : ℝ := 56
    let q₀ := ρ₀ * (V ρ₀ + h ρ₀)
    let Fq := q₀ * V ρ₀
    printedDiscreteFluxStep (1 / 20) 5 3 V h ρ₀ q₀ Fq Fq ρ₀ ≠ q₀ ∧
      discreteFluxStep (1 / 20) 5 3 V h ρ₀ q₀ Fq Fq ρ₀ = q₀ := by
  intro V h ρ₀ q₀ Fq
  have hV : 0 < V ρ₀ := by
    rw [show V ρ₀ = greenshieldsTriangularFD 20 10 140 56 from rfl,
      greenshieldsTriangularFD_of_mem_Icc (by norm_num) (by norm_num)]
    norm_num
  have hh : 0 ≤ h ρ₀ := arzPressure_nonneg 10 140 56
  have hne : V ρ₀ + h ρ₀ ≠ 0 := by linarith
  refine ⟨(errata_printedDiscreteFluxStep_not_equilibrium (by norm_num)
    (by norm_num) 5 V h hne Fq).2, ?_⟩
  exact discreteFluxStep_equilibrium_eq (by norm_num) (by norm_num) 5 V h ρ₀ Fq

end FiniteVolumeScheme

end Papers.arxiv_2407_20554
