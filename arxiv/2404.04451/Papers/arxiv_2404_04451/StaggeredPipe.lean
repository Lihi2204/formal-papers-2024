module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2404_04451.EquationOfState
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Explicit Staggered-Grid Discretization for a Single Pipe

This module formalizes the explicit staggered finite-difference discretization scheme for
multi-component gas mixture dynamics on a single pipe under standard Lean axioms.

On a pipe of length `L` partitioned into `N` cells of width `Δx = L / N` with time step `Δt`,
constituent partial densities `d^α` live at integer time levels `t_n = n Δt` and half-integer cell
centers `x_i = (r + 1/2) Δx`, while total mass flux `φ` lives at half-integer time levels
`t_m = (n + 1/2) Δt` and integer cell interfaces `x_j = j Δx`. We formalize:

1. **Staggered spatial and temporal grid geometry**: strict monotonicity, cell midpoint relations,
   uniform cell and step widths, boundary coincidence at `0` and `L`, and interior cell-center
   inclusion in `(0, L)`.
2. **Upwind constituent mass flux and discrete mass conservation**: direction-dependent upwind
   component fluxes, summation recovery of total interface mass flux, equivalence between vanishing
   discrete mass residual and the explicit cell-density update, exact telescoping mass balance
   across a pipe of `N` cells, compatibility with `totalDensity`, and partial-density positivity
   preservation under the outgoing Courant-Friedrichs-Lewy (CFL) step restriction.
3. **Discrete momentum conservation and signed quadratic flux update**: staggered Darcy-Weisbach
   friction averaging, equivalence between the discrete momentum balance and the signed quadratic
   equation `a * sign(φ) * φ^2 + φ - c = 0`, strict monotonicity, closed-form unique root
   `explicitFluxUpdate`, sign preservation, nonlinear friction damping `|φ_{m+1}| ≤ |c|`, oddness,
   conjugate rationalization, the frictionless limit `a → 0⁺`, and non-ideal pressure coupling via
   `linearMixturePressure` and `stepInteriorFluxNonIdeal`.

## Main declarations

* `Papers.arxiv_2404_04451.pipeStepSize`, `Papers.arxiv_2404_04451.staggeredSpacePoint`,
  `Papers.arxiv_2404_04451.mainSpacePoint`, `Papers.arxiv_2404_04451.mainTimePoint`,
  `Papers.arxiv_2404_04451.staggeredTimePoint`: staggered spatial and temporal grid coordinates
  with monotonicity, midpoint, width, and interior-inclusion theorems.
* `Papers.arxiv_2404_04451.upwindComponentFlux`, `Papers.arxiv_2404_04451.discreteMassResidual`,
  `Papers.arxiv_2404_04451.stepCellDensity`,
  `Papers.arxiv_2404_04451.sum_stepCellDensity_telescoping`,
  `Papers.arxiv_2404_04451.totalDensity_stepCellDensity`,
  `Papers.arxiv_2404_04451.stepCellDensity_upwind_nonneg`: upwind species flux, explicit density
  update, exact pipe-wide telescoping mass conservation, total-density consistency, and outgoing
  CFL positivity preservation.
* `Papers.arxiv_2404_04451.staggeredFriction`,
  `Papers.arxiv_2404_04451.discreteMomentumResidual`, `Papers.arxiv_2404_04451.realSign`,
  `Papers.arxiv_2404_04451.signedQuadraticLHS`, `Papers.arxiv_2404_04451.explicitFluxUpdate`,
  `Papers.arxiv_2404_04451.existsUnique_signedQuadratic_root`,
  `Papers.arxiv_2404_04451.tendsto_explicitFluxUpdate_nhdsGT_zero`: staggered momentum residual,
  signed quadratic operator, unique explicit flux update, damping bounds, and frictionless limit.
* `Papers.arxiv_2404_04451.momentumQuadA`, `Papers.arxiv_2404_04451.momentumQuadC`,
  `Papers.arxiv_2404_04451.discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate`,
  `Papers.arxiv_2404_04451.stepInteriorFluxNonIdeal`: dimensional quadratic momentum coefficients
  and non-ideal interior flux update coupled to `linearMixturePressure`.
* `Papers.arxiv_2404_04451.printedMomentumQuadA`,
  `Papers.arxiv_2404_04451.printedMomentumQuadC`,
  `Papers.arxiv_2404_04451.discreteMomentumResidual_printed_eq`,
  `Papers.arxiv_2404_04451.erratum1_printedMomentumQuad_counterexample`: pipe-length-scaled
  coefficients from the source display, residual scaling identity, and counterexample.

## Source correspondence

* `\label{sec:staggered_onepipe}` (Section 3.1, Explicit Staggered-Grid Discretization for a Single
  Pipe):
  - `\label{eq:grid_points_xi}`,
    `\label{eq:grid_points_tj}`: `pipeStepSize`, `staggeredSpacePoint`, `mainSpacePoint`,
    `mainTimePoint`, `staggeredTimePoint`, `strictMono_staggeredSpacePoint`,
    `strictMono_mainSpacePoint`, `strictMono_mainTimePoint`, `strictMono_staggeredTimePoint`,
    `staggeredSpacePoint_eq_midpoint`, `staggeredTimePoint_eq_midpoint`,
    `mainSpacePoint_succ_sub_castSucc`, `mainSpacePoint_last`, `staggeredSpacePoint_mem_Ioo`.
  - `\label{eq:conservation_of_mass_discrete}`, `\label{eq:mass_flux_upwinding}` (noting that
    `F^α_{m,j}` in `\label{eq:conservation_of_mass_discrete}` denotes the upwind per-area component
    mass flux `φ^α_{m,j}` defined in `\label{eq:mass_flux_upwinding}`): `upwindComponentFlux`,
    `sum_upwindComponentFlux_eq`, `discreteMassResidual`, `stepCellDensity`,
    `discreteMassResidual_eq_zero_iff_eq_stepCellDensity`, `sum_stepCellDensity_telescoping`,
    `totalDensity_stepCellDensity`, `stepCellDensity_upwind_nonneg`.
  - `\label{eq:conservation_of_momentum_discrete}`, `\label{eq:explicit_solution_for_flux_phi}`:
    `staggeredFriction`, `discreteMomentumResidual`, `realSign`, `signedQuadraticLHS`,
    `explicitFluxUpdate`, `strictMono_signedQuadraticLHS`, `signedQuadraticLHS_explicitFluxUpdate`,
    `eq_explicitFluxUpdate_iff_signedQuadratic`, `existsUnique_signedQuadratic_root`,
    `momentumQuadA`, `momentumQuadC`, `discreteMomentumResidual_eq_zero_iff_signedQuadratic`,
    `discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate`, `stepInteriorFluxNonIdeal`.

## Formalization Notes

* **Section 3.1 (`\label{sec:staggered_onepipe}`, unnumbered display on lines 430 and 433 of
  `arXiv:2404.04451v1` following `\label{eq:quadratic_equation}`)**: The displayed formulas for the
  quadratic momentum coefficients `a` and `c` contain an extra factor of pipe length `L`, writing
  `λ L / (2 D)` in place of `λ / (2 D)`. Because the spatial grid `\label{eq:grid_points_xj}`, the
  discrete momentum equation `\label{eq:conservation_of_momentum_discrete}`, and the staggered
  friction term `\label{eq:friction_discrete}` are formulated in dimensional spatial coordinates
  `x ∈ [0, L]` with `Δx = L / N` (consistent with `\label{eq:multigaspde1b}`), multiplying
  `\label{eq:conservation_of_momentum_discrete}` by `Δt` yields `momentumQuadA` and `momentumQuadC`
  with factor `λ / (2 D)`. We formalize both the repaired coefficients (`momentumQuadA`,
  `momentumQuadC`) and the printed `L`-scaled coefficients (`printedMomentumQuadA`,
  `printedMomentumQuadC`), prove that they coincide at `L = 1` (`printedMomentumQuadA_one`,
  `printedMomentumQuadC_one`) and leave residual `(1 - L) * staggeredFriction` in general
  (`discreteMomentumResidual_printed_eq`), and verify on steady-state single-pipe parameters from
  Section 5.1 (`\label{sec:onepipe_example}`, `L = 100000`, `D = 0.5`, `λ = 0.011`, `Δt = 1`,
  `Δx = 500`, `d = 45`, `φ = 289`) that the printed `L`-scaled update reverses flow sign and gives
  a nonzero discrete momentum residual whereas the repaired update preserves the steady state with
  zero residual (`erratum1_printedMomentumQuad_counterexample`,
  `erratum1_nonIdealMixture_counterexample`).
-/

public section

namespace Papers.arxiv_2404_04451

open scoped Topology

/-! ### Staggered Spatial and Temporal Grid Geometry -/

section StaggeredGridGeometry

/-- Spatial grid step size `Δx = L / N` on a pipe of length `L` partitioned into `N` cells. -/
noncomputable def pipeStepSize (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

lemma pipeStepSize_def (L : ℝ) (N : ℕ) : pipeStepSize L N = L / (N : ℝ) := by rfl

@[simp, grind =]
lemma pipeStepSize_zero_left (N : ℕ) : pipeStepSize 0 N = 0 := by simp [pipeStepSize]

@[simp, grind =]
lemma pipeStepSize_zero_right (L : ℝ) : pipeStepSize L 0 = 0 := by simp [pipeStepSize]

/-- Strict positivity of `pipeStepSize L N` for positive pipe length `0 < L` and `0 < N`. -/
lemma pipeStepSize_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) : 0 < pipeStepSize L N :=
  div_pos hL (Nat.cast_pos.mpr hN)

/-- Nonnegativity of `pipeStepSize L N` for `0 ≤ L`. -/
lemma pipeStepSize_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) : 0 ≤ pipeStepSize L N :=
  div_nonneg hL (Nat.cast_nonneg N)

/-- Nonvanishing of `pipeStepSize L N` when `L ≠ 0` and `N ≠ 0`. -/
lemma pipeStepSize_ne_zero {L : ℝ} {N : ℕ} (hL : L ≠ 0) (hN : N ≠ 0) : pipeStepSize L N ≠ 0 :=
  div_ne_zero hL (Nat.cast_ne_zero.mpr hN)

/-- Multiplying `pipeStepSize L N` by `N` recovers `L` whenever `N ≠ 0`. -/
lemma natCast_mul_pipeStepSize (L : ℝ) {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * pipeStepSize L N = L :=
  mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN)

/-- Half-integer staggered cell-center coordinate `x_{r + 1/2} = (r + 1/2) * dx` for `r : Fin N`. -/
noncomputable def staggeredSpacePoint {N : ℕ} (dx : ℝ) (r : Fin N) : ℝ := ((r : ℝ) + 1 / 2) * dx

lemma staggeredSpacePoint_def {N : ℕ} (dx : ℝ) (r : Fin N) :
    staggeredSpacePoint dx r = ((r : ℝ) + 1 / 2) * dx := by rfl

@[simp, grind =]
lemma staggeredSpacePoint_zero_dx {N : ℕ} (r : Fin N) : staggeredSpacePoint 0 r = 0 := by
  simp [staggeredSpacePoint]

/-- Integer cell-interface coordinate `x_j = j * dx` for `j : Fin (N + 1)`. -/
def mainSpacePoint {N : ℕ} (dx : ℝ) (j : Fin (N + 1)) : ℝ := (j : ℝ) * dx

lemma mainSpacePoint_def {N : ℕ} (dx : ℝ) (j : Fin (N + 1)) :
    mainSpacePoint dx j = (j : ℝ) * dx := by rfl

@[simp, grind =]
lemma mainSpacePoint_zero_dx {N : ℕ} (j : Fin (N + 1)) : mainSpacePoint 0 j = 0 := by
  simp [mainSpacePoint]

/-- The left pipe endpoint `j = 0` on the main spatial grid lies at `0`. -/
@[simp, grind =]
lemma mainSpacePoint_zero {N : ℕ} (dx : ℝ) : mainSpacePoint dx (0 : Fin (N + 1)) = 0 := by
  simp [mainSpacePoint]

/-- Integer time-layer coordinate `t_n = n * dt` at step `n : ℕ`. -/
def mainTimePoint (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt

lemma mainTimePoint_def (dt : ℝ) (n : ℕ) : mainTimePoint dt n = (n : ℝ) * dt := by rfl

@[simp, grind =]
lemma mainTimePoint_zero_dt (n : ℕ) : mainTimePoint 0 n = 0 := by simp [mainTimePoint]

@[simp, grind =]
lemma mainTimePoint_zero (dt : ℝ) : mainTimePoint dt 0 = 0 := by simp [mainTimePoint]

/-- Half-integer staggered time-layer coordinate `t_{n + 1/2} = (n + 1/2) * dt` at step `n : ℕ`. -/
noncomputable def staggeredTimePoint (dt : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * dt

lemma staggeredTimePoint_def (dt : ℝ) (n : ℕ) :
    staggeredTimePoint dt n = ((n : ℝ) + 1 / 2) * dt := by rfl

@[simp, grind =]
lemma staggeredTimePoint_zero_dt (n : ℕ) : staggeredTimePoint 0 n = 0 := by
  simp [staggeredTimePoint]

/-- Strict monotonicity of the staggered spatial grid points when `0 < dx`. -/
theorem strictMono_staggeredSpacePoint {N : ℕ} {dx : ℝ} (hdx : 0 < dx) :
    StrictMono (staggeredSpacePoint (N := N) dx) := fun _ _ hr ↦
  mul_lt_mul_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hr]) hdx

/-- Strict monotonicity of the main spatial interface grid points when `0 < dx`. -/
theorem strictMono_mainSpacePoint {N : ℕ} {dx : ℝ} (hdx : 0 < dx) :
    StrictMono (mainSpacePoint (N := N) dx) := fun _ _ hj ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) hdx

/-- Strict monotonicity of the integer time grid points when `0 < dt`. -/
theorem strictMono_mainTimePoint {dt : ℝ} (hdt : 0 < dt) : StrictMono (mainTimePoint dt) :=
  fun _ _ hn ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hdt

/-- Strict monotonicity of the half-integer staggered time grid points when `0 < dt`. -/
theorem strictMono_staggeredTimePoint {dt : ℝ} (hdt : 0 < dt) :
    StrictMono (staggeredTimePoint dt) := fun _ _ hn ↦
  mul_lt_mul_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hn]) hdt

/-- Every staggered cell center `staggeredSpacePoint dx r` is the midpoint of its adjacent cell
interfaces `mainSpacePoint dx r.castSucc` and `mainSpacePoint dx r.succ`. -/
theorem staggeredSpacePoint_eq_midpoint {N : ℕ} (dx : ℝ) (r : Fin N) :
    staggeredSpacePoint dx r = (mainSpacePoint dx r.castSucc + mainSpacePoint dx r.succ) / 2 := by
  simp only [staggeredSpacePoint, mainSpacePoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Every staggered time point `staggeredTimePoint dt n` is the midpoint of `mainTimePoint dt n`
and `mainTimePoint dt (n + 1)`. -/
theorem staggeredTimePoint_eq_midpoint (dt : ℝ) (n : ℕ) :
    staggeredTimePoint dt n = (mainTimePoint dt n + mainTimePoint dt (n + 1)) / 2 := by
  simp only [staggeredTimePoint, mainTimePoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform spatial cell width `x_{r + 1} - x_r = dx` between adjacent main grid interfaces. -/
@[simp]
theorem mainSpacePoint_succ_sub_castSucc {N : ℕ} (dx : ℝ) (r : Fin N) :
    mainSpacePoint dx r.succ - mainSpacePoint dx r.castSucc = dx := by
  simp only [mainSpacePoint, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform step size `t_{n + 1} - t_n = dt` between consecutive main time layers. -/
@[simp]
lemma mainTimePoint_succ_sub (dt : ℝ) (n : ℕ) :
    mainTimePoint dt (n + 1) - mainTimePoint dt n = dt := by
  simp only [mainTimePoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform step size `t_{n + 3/2} - t_{n + 1/2} = dt` between consecutive staggered time layers. -/
@[simp]
lemma staggeredTimePoint_succ_sub (dt : ℝ) (n : ℕ) :
    staggeredTimePoint dt (n + 1) - staggeredTimePoint dt n = dt := by
  simp only [staggeredTimePoint, Nat.cast_add, Nat.cast_one]
  ring

/-- For `0 < N`, the right pipe endpoint `Fin.last N` on the main spatial grid equals `L`. -/
theorem mainSpacePoint_last (L : ℝ) {N : ℕ} (hN : 0 < N) :
    mainSpacePoint (pipeStepSize L N) (Fin.last N) = L := by
  simpa [mainSpacePoint] using natCast_mul_pipeStepSize L hN.ne'

/-- Every main spatial grid interface lies in `[0, L]` when `0 ≤ L`. -/
lemma mainSpacePoint_mem_Icc {L : ℝ} {N : ℕ} (hL : 0 ≤ L) (j : Fin (N + 1)) :
    mainSpacePoint (pipeStepSize L N) j ∈ Set.Icc 0 L := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨by simp, by simpa [mainSpacePoint] using hL⟩
  · refine ⟨mul_nonneg (Nat.cast_nonneg j) (pipeStepSize_nonneg hL N), ?_⟩
    have hj : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    exact (mul_le_mul_of_nonneg_right hj (pipeStepSize_nonneg hL N)).trans_eq
      (natCast_mul_pipeStepSize L hN.ne')

/-- Every staggered cell center lies strictly in the pipe interior `(0, L)` when `0 < L`. -/
theorem staggeredSpacePoint_mem_Ioo {L : ℝ} {N : ℕ} (hL : 0 < L) (r : Fin N) :
    staggeredSpacePoint (pipeStepSize L N) r ∈ Set.Ioo 0 L := by
  have hN : 0 < N := Fin.pos r
  have hdx : 0 < pipeStepSize L N := pipeStepSize_pos hL hN
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr_le : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
  refine ⟨mul_pos (by linarith) hdx, ?_⟩
  exact (mul_lt_mul_of_pos_right (by linarith : (r : ℝ) + 1 / 2 < (N : ℝ)) hdx).trans_eq
    (natCast_mul_pipeStepSize L hN.ne')

/-- Combined endpoint and interior inclusion summary for a pipe of length `0 < L` with `0 < N`
discretization cells. -/
theorem pipeGrid_endpoints_and_interior {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) :
    mainSpacePoint (pipeStepSize L N) (0 : Fin (N + 1)) = 0 ∧
      mainSpacePoint (pipeStepSize L N) (Fin.last N) = L ∧
      ∀ r : Fin N, staggeredSpacePoint (pipeStepSize L N) r ∈ Set.Ioo 0 L :=
  ⟨mainSpacePoint_zero _, mainSpacePoint_last L hN, staggeredSpacePoint_mem_Ioo hL⟩

end StaggeredGridGeometry

/-! ### Upwind Constituent Mass Flux and Discrete Mass Conservation -/

section UpwindMassConservation

/-- First-order upwind per-area mass flux of constituent `α` across a cell interface carrying total
mass flux `phi`, selecting the left cell mass fraction when `0 ≤ phi` and the right cell mass
fraction when `phi < 0`. -/
noncomputable def upwindComponentFlux {n : ℕ} (phi : ℝ) (dLeft dRight : Fin n → ℝ)
    (α : Fin n) : ℝ :=
  if 0 ≤ phi then phi * massFraction dLeft α else phi * massFraction dRight α

lemma upwindComponentFlux_def {n : ℕ} (phi : ℝ) (dLeft dRight : Fin n → ℝ) (α : Fin n) :
    upwindComponentFlux phi dLeft dRight α =
      if 0 ≤ phi then phi * massFraction dLeft α else phi * massFraction dRight α := by rfl

/-- For nonnegative interface flow `0 ≤ phi`, `upwindComponentFlux` uses the upstream left cell. -/
lemma upwindComponentFlux_of_nonneg {n : ℕ} {phi : ℝ} (hphi : 0 ≤ phi)
    (dLeft dRight : Fin n → ℝ) (α : Fin n) :
    upwindComponentFlux phi dLeft dRight α = phi * massFraction dLeft α := by
  rw [upwindComponentFlux]; split_ifs; rfl

/-- For negative interface flow `phi < 0`, `upwindComponentFlux` uses the upstream right cell. -/
lemma upwindComponentFlux_of_neg {n : ℕ} {phi : ℝ} (hphi : phi < 0)
    (dLeft dRight : Fin n → ℝ) (α : Fin n) :
    upwindComponentFlux phi dLeft dRight α = phi * massFraction dRight α := by
  rw [upwindComponentFlux]
  split_ifs with h
  · linarith
  · rfl

@[simp, grind =]
lemma upwindComponentFlux_zero {n : ℕ} (dLeft dRight : Fin n → ℝ) (α : Fin n) :
    upwindComponentFlux 0 dLeft dRight α = 0 := by simp [upwindComponentFlux]

@[simp]
lemma upwindComponentFlux_same {n : ℕ} (phi : ℝ) (d : Fin n → ℝ) (α : Fin n) :
    upwindComponentFlux phi d d α = phi * massFraction d α := by
  rw [upwindComponentFlux]; split_ifs <;> rfl

/-- Summing `upwindComponentFlux` over all `n` constituents recovers the total interface mass flux
`phi` whenever the active upstream cell has nonzero total density. -/
theorem sum_upwindComponentFlux_eq {n : ℕ} {phi : ℝ} {dLeft dRight : Fin n → ℝ}
    (hLeft : 0 ≤ phi → totalDensity dLeft ≠ 0)
    (hRight : phi < 0 → totalDensity dRight ≠ 0) :
    ∑ α, upwindComponentFlux phi dLeft dRight α = phi := by
  by_cases hphi : 0 ≤ phi
  · simp_rw [upwindComponentFlux_of_nonneg hphi, ← Finset.mul_sum,
      sum_massFraction_eq_one (hLeft hphi), mul_one]
  · have hneg : phi < 0 := lt_of_not_ge hphi
    simp_rw [upwindComponentFlux_of_neg hneg, ← Finset.mul_sum,
      sum_massFraction_eq_one (hRight hneg), mul_one]

/-- Staggered finite-difference residual `(dNext - dCurr) / dt + (fluxRight - fluxLeft) / dx` of
the constituent conservation-of-mass law on a single cell. -/
noncomputable def discreteMassResidual (dt dx dNext dCurr fluxRight fluxLeft : ℝ) : ℝ :=
  (dNext - dCurr) / dt + (fluxRight - fluxLeft) / dx

lemma discreteMassResidual_def (dt dx dNext dCurr fluxRight fluxLeft : ℝ) :
    discreteMassResidual dt dx dNext dCurr fluxRight fluxLeft =
      (dNext - dCurr) / dt + (fluxRight - fluxLeft) / dx := by rfl

/-- Explicit time-stepping formula `dCurr - (dt / dx) * (fluxRight - fluxLeft)` updating a cell
partial density from adjacent interface component fluxes. -/
noncomputable def stepCellDensity (dt dx dCurr fluxRight fluxLeft : ℝ) : ℝ :=
  dCurr - (dt / dx) * (fluxRight - fluxLeft)

lemma stepCellDensity_def (dt dx dCurr fluxRight fluxLeft : ℝ) :
    stepCellDensity dt dx dCurr fluxRight fluxLeft =
      dCurr - (dt / dx) * (fluxRight - fluxLeft) := by rfl

@[simp, grind =]
lemma stepCellDensity_zero_dt (dx dCurr fluxRight fluxLeft : ℝ) :
    stepCellDensity 0 dx dCurr fluxRight fluxLeft = dCurr := by simp [stepCellDensity]

@[simp, grind =]
lemma stepCellDensity_same_flux (dt dx dCurr flux : ℝ) :
    stepCellDensity dt dx dCurr flux flux = dCurr := by simp [stepCellDensity]

/-- For `dt ≠ 0` and `dx ≠ 0`, the discrete conservation-of-mass residual vanishes if and only if
`dNext` equals `stepCellDensity dt dx dCurr fluxRight fluxLeft`. -/
theorem discreteMassResidual_eq_zero_iff_eq_stepCellDensity {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (dNext dCurr fluxRight fluxLeft : ℝ) :
    discreteMassResidual dt dx dNext dCurr fluxRight fluxLeft = 0 ↔
      dNext = stepCellDensity dt dx dCurr fluxRight fluxLeft := by
  rw [discreteMassResidual, stepCellDensity]
  field_simp
  constructor <;> intro h <;> linarith

/-- Substituting `stepCellDensity` into `discreteMassResidual` yields `0` when `dt ≠ 0` and
`dx ≠ 0`. -/
lemma discreteMassResidual_stepCellDensity {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (dCurr fluxRight fluxLeft : ℝ) :
    discreteMassResidual dt dx (stepCellDensity dt dx dCurr fluxRight fluxLeft)
      dCurr fluxRight fluxLeft = 0 :=
  (discreteMassResidual_eq_zero_iff_eq_stepCellDensity hdt hdx _ _ _ _).mpr rfl

private lemma sum_fin_succ_sub_castSucc :
    ∀ {N : ℕ} (g : Fin (N + 1) → ℝ),
      ∑ r : Fin N, (g r.succ - g r.castSucc) = g (Fin.last N) - g 0
  | 0, g => by
      have h0 : Fin.last 0 = (0 : Fin (0 + 1)) := Fin.ext rfl
      simp [h0]
  | N + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have hcongr :
          (∑ r : Fin N, (g r.castSucc.succ - g r.castSucc.castSucc)) =
            ∑ r : Fin N, (g r.succ.castSucc - g r.castSucc.castSucc) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr, sum_fin_succ_sub_castSucc (fun j ↦ g j.castSucc), Fin.succ_last]
      have hzero : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
      rw [hzero]; ring

/-- Exact discrete telescoping mass conservation across all `N` cells of a pipe for constituent
`α`: the change in total discrete cell mass `dx * ∑ r, dNext r α - dx * ∑ r, dCurr r α` equals the
net boundary mass inflow `dt * (F 0 α - F (Fin.last N) α)`. -/
theorem sum_stepCellDensity_telescoping {N n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (dt : ℝ)
    (dCurr : Fin N → Fin n → ℝ) (F : Fin (N + 1) → Fin n → ℝ) (α : Fin n) :
    dx * (∑ r : Fin N, stepCellDensity dt dx (dCurr r α) (F r.succ α) (F r.castSucc α)) -
        dx * (∑ r : Fin N, dCurr r α) =
      dt * (F 0 α - F (Fin.last N) α) := by
  have hsum :
      (∑ r : Fin N, stepCellDensity dt dx (dCurr r α) (F r.succ α) (F r.castSucc α)) =
        (∑ r : Fin N, dCurr r α) - (dt / dx) * (F (Fin.last N) α - F 0 α) := by
    simp only [stepCellDensity]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_succ_sub_castSucc (fun j ↦ F j α)]
  rw [hsum]
  calc
    dx * ((∑ r : Fin N, dCurr r α) - (dt / dx) * (F (Fin.last N) α - F 0 α)) -
        dx * (∑ r : Fin N, dCurr r α) =
        -(dx * (dt / dx)) * (F (Fin.last N) α - F 0 α) := by ring
    _ = -dt * (F (Fin.last N) α - F 0 α) := by rw [mul_div_cancel₀ dt hdx]
    _ = dt * (F 0 α - F (Fin.last N) α) := by ring

/-- Total mixture density consistency of `stepCellDensity`: summing the constituent updates over
`α : Fin n` produces the single-gas density update driven by the summed interface fluxes `φ_R` and
`φ_L`. -/
theorem totalDensity_stepCellDensity {n : ℕ} (dt dx : ℝ) (dCurr F_R F_L : Fin n → ℝ)
    {φ_R φ_L : ℝ} (hR : ∑ α, F_R α = φ_R) (hL : ∑ α, F_L α = φ_L) :
    totalDensity (fun α ↦ stepCellDensity dt dx (dCurr α) (F_R α) (F_L α)) =
      stepCellDensity dt dx (totalDensity dCurr) φ_R φ_L := by
  rw [totalDensity_def, totalDensity_def]
  simp only [stepCellDensity, Finset.sum_sub_distrib, ← Finset.mul_sum, hR, hL]

/-- Total mixture density consistency specialized to `upwindComponentFlux` at both cell
interfaces. -/
theorem totalDensity_stepCellDensity_upwind {n : ℕ} (dt dx phiRight phiLeft : ℝ)
    {dCurr dLeft dRight : Fin n → ℝ}
    (hR_pos : 0 ≤ phiRight → totalDensity dCurr ≠ 0)
    (hR_neg : phiRight < 0 → totalDensity dRight ≠ 0)
    (hL_pos : 0 ≤ phiLeft → totalDensity dLeft ≠ 0)
    (hL_neg : phiLeft < 0 → totalDensity dCurr ≠ 0) :
    totalDensity
        (fun α ↦ stepCellDensity dt dx (dCurr α)
          (upwindComponentFlux phiRight dCurr dRight α)
          (upwindComponentFlux phiLeft dLeft dCurr α)) =
      stepCellDensity dt dx (totalDensity dCurr) phiRight phiLeft :=
  totalDensity_stepCellDensity dt dx dCurr _ _
    (sum_upwindComponentFlux_eq hR_pos hR_neg) (sum_upwindComponentFlux_eq hL_pos hL_neg)

/-- Positivity preservation of partial densities under the outgoing CFL condition: if all current
and neighbor partial densities are nonnegative, `0 < totalDensity dCurr`, and
`(dt / dx) * (max phiRight 0 + max (-phiLeft) 0) ≤ totalDensity dCurr`, then every updated
constituent partial density remains nonnegative. -/
theorem stepCellDensity_upwind_nonneg {n : ℕ} {dt dx phiRight phiLeft : ℝ}
    {dCurr dLeft dRight : Fin n → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hdCurr : ∀ α, 0 ≤ dCurr α) (hdLeft : ∀ α, 0 ≤ dLeft α) (hdRight : ∀ α, 0 ≤ dRight α)
    (htot : 0 < totalDensity dCurr)
    (hcfl : (dt / dx) * (max phiRight 0 + max (-phiLeft) 0) ≤ totalDensity dCurr) (α : Fin n) :
    0 ≤ stepCellDensity dt dx (dCurr α)
      (upwindComponentFlux phiRight dCurr dRight α)
      (upwindComponentFlux phiLeft dLeft dCurr α) := by
  have hc_nonneg : 0 ≤ massFraction dCurr α := massFraction_nonneg hdCurr α
  have hfluxR :
      upwindComponentFlux phiRight dCurr dRight α ≤ max phiRight 0 * massFraction dCurr α := by
    by_cases hR : 0 ≤ phiRight
    · rw [upwindComponentFlux_of_nonneg hR, max_eq_left hR]
    · have hR_neg : phiRight < 0 := lt_of_not_ge hR
      rw [upwindComponentFlux_of_neg hR_neg, max_eq_right hR_neg.le, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hR_neg.le (massFraction_nonneg hdRight α)
  have hfluxL :
      -upwindComponentFlux phiLeft dLeft dCurr α ≤ max (-phiLeft) 0 * massFraction dCurr α := by
    by_cases hL : 0 ≤ phiLeft
    · rw [upwindComponentFlux_of_nonneg hL, max_eq_right (neg_nonpos.mpr hL), zero_mul, neg_nonpos]
      exact mul_nonneg hL (massFraction_nonneg hdLeft α)
    · have hL_neg : phiLeft < 0 := lt_of_not_ge hL
      rw [upwindComponentFlux_of_neg hL_neg, max_eq_left (neg_nonneg.mpr hL_neg.le)]
      ring_nf; exact le_rfl
  have hdiff :
      upwindComponentFlux phiRight dCurr dRight α -
          upwindComponentFlux phiLeft dLeft dCurr α ≤
        (max phiRight 0 + max (-phiLeft) 0) * massFraction dCurr α := by linarith
  have hstep_le :
      (dt / dx) * (upwindComponentFlux phiRight dCurr dRight α -
          upwindComponentFlux phiLeft dLeft dCurr α) ≤ dCurr α :=
    calc
      (dt / dx) * (upwindComponentFlux phiRight dCurr dRight α -
            upwindComponentFlux phiLeft dLeft dCurr α) ≤
          (dt / dx) * ((max phiRight 0 + max (-phiLeft) 0) * massFraction dCurr α) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg hdt hdx.le)
      _ = ((dt / dx) * (max phiRight 0 + max (-phiLeft) 0)) * massFraction dCurr α := by ring
      _ ≤ totalDensity dCurr * massFraction dCurr α := mul_le_mul_of_nonneg_right hcfl hc_nonneg
      _ = dCurr α := totalDensity_mul_massFraction htot.ne' α
  rw [stepCellDensity]; linarith

end UpwindMassConservation

/-! ### Discrete Conservation of Momentum, Signed Quadratic Equation, and Explicit Flux Solution -/

section DiscreteMomentumAndSignedQuadratic

/-- Staggered Darcy-Weisbach friction term averaging `φ |φ|` across consecutive staggered time
levels and total density across adjacent staggered spatial cells. -/
noncomputable def staggeredFriction (lam D phiNext phiCurr dRight dLeft : ℝ) : ℝ :=
  (lam / (2 * D)) * ((phiNext * |phiNext| + phiCurr * |phiCurr|) / (dRight + dLeft))

lemma staggeredFriction_def (lam D phiNext phiCurr dRight dLeft : ℝ) :
    staggeredFriction lam D phiNext phiCurr dRight dLeft =
      (lam / (2 * D)) * ((phiNext * |phiNext| + phiCurr * |phiCurr|) / (dRight + dLeft)) := by
  rfl

@[simp, grind =]
lemma staggeredFriction_zero_flux (lam D dRight dLeft : ℝ) :
    staggeredFriction lam D 0 0 dRight dLeft = 0 := by simp [staggeredFriction]

@[simp, grind =]
lemma staggeredFriction_zero_lam (D phiNext phiCurr dRight dLeft : ℝ) :
    staggeredFriction 0 D phiNext phiCurr dRight dLeft = 0 := by simp [staggeredFriction]

/-- Staggered finite-difference residual of the momentum conservation law at an interface grid
point. -/
noncomputable def discreteMomentumResidual
    (dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft : ℝ) : ℝ :=
  (phiNext - phiCurr) / dt + (pRight - pLeft) / dx +
    staggeredFriction lam D phiNext phiCurr dRight dLeft

lemma discreteMomentumResidual_def
    (dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft : ℝ) :
    discreteMomentumResidual dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft =
      (phiNext - phiCurr) / dt + (pRight - pLeft) / dx +
        staggeredFriction lam D phiNext phiCurr dRight dLeft := by rfl

/-- Real signum function taking values `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp, grind =]
lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- `realSign x = 1` for strictly positive `x`. -/
lemma realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by rw [realSign]; split_ifs; rfl

/-- `realSign x = -1` for strictly negative `x`. -/
lemma realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  rw [realSign]
  split_ifs with hpos
  · linarith
  · rfl

/-- Oddness of `realSign`. -/
@[simp]
lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

/-- Decomposition `realSign x * |x| = x` for every real number `x`. -/
lemma realSign_mul_abs (x : ℝ) : realSign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx, one_mul]

/-- Signed square identity `realSign x * x ^ 2 = x * |x|` rewriting the Darcy-Weisbach quadratic
term. -/
lemma realSign_mul_sq_eq_mul_abs (x : ℝ) : realSign x * x ^ 2 = x * |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx]; ring

/-- Left-hand side `a * sign(x) * x ^ 2 + x` of the signed quadratic momentum equation. -/
noncomputable def signedQuadraticLHS (a x : ℝ) : ℝ := a * realSign x * x ^ 2 + x

lemma signedQuadraticLHS_def (a x : ℝ) : signedQuadraticLHS a x = a * realSign x * x ^ 2 + x := by
  rfl

@[simp, grind =]
lemma signedQuadraticLHS_zero_right (a : ℝ) : signedQuadraticLHS a 0 = 0 := by
  simp [signedQuadraticLHS]

@[simp, grind =]
lemma signedQuadraticLHS_zero_left (x : ℝ) : signedQuadraticLHS 0 x = x := by
  simp [signedQuadraticLHS]

@[simp]
lemma signedQuadraticLHS_neg (a x : ℝ) : signedQuadraticLHS a (-x) = -signedQuadraticLHS a x := by
  simp only [signedQuadraticLHS, realSign_neg, even_two.neg_pow]; ring

/-- Rewrite of `signedQuadraticLHS a x` as `a * (x * |x|) + x`. -/
lemma signedQuadraticLHS_eq_mul_abs (a x : ℝ) : signedQuadraticLHS a x = a * (x * |x|) + x := by
  rw [signedQuadraticLHS, mul_assoc, realSign_mul_sq_eq_mul_abs]

/-- Explicit closed-form root `sign(c) * (-1 + √(1 + 4 a |c|)) / (2 a)` of the signed quadratic
equation `signedQuadraticLHS a x - c = 0` for `0 < a`. -/
noncomputable def explicitFluxUpdate (a c : ℝ) : ℝ :=
  realSign c * ((-1 + Real.sqrt (1 + 4 * a * |c|)) / (2 * a))

lemma explicitFluxUpdate_def (a c : ℝ) :
    explicitFluxUpdate a c = realSign c * ((-1 + Real.sqrt (1 + 4 * a * |c|)) / (2 * a)) := by rfl

@[simp, grind =]
lemma explicitFluxUpdate_zero_right (a : ℝ) : explicitFluxUpdate a 0 = 0 := by
  simp [explicitFluxUpdate]

/-- Oddness of `explicitFluxUpdate` with respect to its forcing argument `c`. -/
@[simp]
theorem explicitFluxUpdate_neg (a c : ℝ) : explicitFluxUpdate a (-c) = -explicitFluxUpdate a c := by
  simp only [explicitFluxUpdate, realSign_neg, abs_neg]; ring

private lemma monotone_mul_abs : Monotone (fun x : ℝ ↦ x * |x|) := by
  intro x y hxy; dsimp only
  rcases lt_or_ge x 0 with hx | hx
  · rcases lt_or_ge y 0 with hy | hy
    · rw [abs_of_neg hx, abs_of_neg hy]
      have hmul : (-y) * (-y) ≤ (-x) * (-x) :=
        mul_le_mul (neg_le_neg hxy) (neg_le_neg hxy) (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hx.le)
      linarith
    · exact (mul_nonpos_of_nonpos_of_nonneg hx.le (abs_nonneg x)).trans
        (mul_nonneg hy (abs_nonneg y))
  · have hy : 0 ≤ y := hx.trans hxy
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact mul_le_mul hxy hxy hx hy

/-- Strict monotonicity of `signedQuadraticLHS a` on `ℝ` whenever `0 ≤ a`. -/
theorem strictMono_signedQuadraticLHS {a : ℝ} (ha : 0 ≤ a) : StrictMono (signedQuadraticLHS a) := by
  have hfun : signedQuadraticLHS a = fun x ↦ a * (x * |x|) + x :=
    funext (signedQuadraticLHS_eq_mul_abs a)
  rw [hfun]
  exact (monotone_mul_abs.const_mul ha).add_strictMono strictMono_id

/-- For `0 < a` and every `c : ℝ`, `explicitFluxUpdate a c` solves
`signedQuadraticLHS a (explicitFluxUpdate a c) = c`. -/
theorem signedQuadraticLHS_explicitFluxUpdate {a : ℝ} (ha : 0 < a) (c : ℝ) :
    signedQuadraticLHS a (explicitFluxUpdate a c) = c := by
  let s : ℝ := Real.sqrt (1 + 4 * a * |c|)
  let u : ℝ := (-1 + s) / (2 * a)
  have hsq : s ^ 2 = 1 + 4 * a * |c| := Real.sq_sqrt (by positivity)
  have hu_quad : a * u ^ 2 + u = |c| := by
    have ha_ne : a ≠ 0 := ha.ne'
    calc
      a * u ^ 2 + u = (s ^ 2 - 1) / (4 * a) := by dsimp [u]; field_simp; ring
      _ = (4 * a * |c|) / (4 * a) := by rw [hsq]; ring_nf
      _ = |c| := mul_div_cancel_left₀ |c| (by positivity)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hrad_gt : 1 < 1 + 4 * a * |c| := by linarith [mul_pos ha (abs_pos.mpr hc.ne)]
    have hsqrt_gt : 1 < s := by simpa [s] using Real.sqrt_lt_sqrt zero_le_one hrad_gt
    have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
    have hexp : explicitFluxUpdate a c = -u := by
      change realSign c * u = -u; rw [realSign_of_neg hc]; ring
    rw [hexp, signedQuadraticLHS_neg, signedQuadraticLHS, realSign_of_pos hu_pos]
    linarith [hu_quad, abs_of_neg hc]
  · simp
  · have hrad_gt : 1 < 1 + 4 * a * |c| := by linarith [mul_pos ha (abs_pos.mpr hc.ne')]
    have hsqrt_gt : 1 < s := by simpa [s] using Real.sqrt_lt_sqrt zero_le_one hrad_gt
    have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
    have hexp : explicitFluxUpdate a c = u := by
      change realSign c * u = u; rw [realSign_of_pos hc, one_mul]
    rw [hexp, signedQuadraticLHS, realSign_of_pos hu_pos]
    linarith [hu_quad, abs_of_pos hc]

/-- Zero-residual form `signedQuadraticLHS a (explicitFluxUpdate a c) - c = 0` for `0 < a`. -/
lemma signedQuadraticLHS_explicitFluxUpdate_sub_eq_zero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    signedQuadraticLHS a (explicitFluxUpdate a c) - c = 0 := by
  rw [signedQuadraticLHS_explicitFluxUpdate ha, sub_self]

/-- Characterization of the root of `signedQuadraticLHS a x - c = 0` for `0 < a`. -/
theorem eq_explicitFluxUpdate_iff_signedQuadratic {a : ℝ} (ha : 0 < a) (x c : ℝ) :
    signedQuadraticLHS a x - c = 0 ↔ x = explicitFluxUpdate a c := by
  rw [sub_eq_zero]
  nth_rw 1 [← signedQuadraticLHS_explicitFluxUpdate ha c]
  exact (strictMono_signedQuadraticLHS ha.le).injective.eq_iff

/-- Existence and uniqueness of a real root to `a * realSign x * x ^ 2 + x - c = 0` when
`0 < a`. -/
theorem existsUnique_signedQuadratic_root {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃! x : ℝ, a * realSign x * x ^ 2 + x - c = 0 :=
  ⟨explicitFluxUpdate a c, signedQuadraticLHS_explicitFluxUpdate_sub_eq_zero ha c,
    fun x hx ↦ (eq_explicitFluxUpdate_iff_signedQuadratic ha x c).mp hx⟩

/-- Strict positivity preservation: for `0 < a`, `0 < explicitFluxUpdate a c ↔ 0 < c`. -/
theorem explicitFluxUpdate_pos_iff {a : ℝ} (ha : 0 < a) (c : ℝ) :
    0 < explicitFluxUpdate a c ↔ 0 < c := by
  rw [← (strictMono_signedQuadraticLHS ha.le).lt_iff_lt, signedQuadraticLHS_zero_right,
    signedQuadraticLHS_explicitFluxUpdate ha]

/-- Strict negativity preservation: for `0 < a`, `explicitFluxUpdate a c < 0 ↔ c < 0`. -/
theorem explicitFluxUpdate_neg_iff {a : ℝ} (ha : 0 < a) (c : ℝ) :
    explicitFluxUpdate a c < 0 ↔ c < 0 := by
  rw [← (strictMono_signedQuadraticLHS ha.le).lt_iff_lt, signedQuadraticLHS_explicitFluxUpdate ha,
    signedQuadraticLHS_zero_right]

/-- Zero preservation: for `0 < a`, `explicitFluxUpdate a c = 0 ↔ c = 0`. -/
theorem explicitFluxUpdate_eq_zero_iff {a : ℝ} (ha : 0 < a) (c : ℝ) :
    explicitFluxUpdate a c = 0 ↔ c = 0 := by
  rw [← (strictMono_signedQuadraticLHS ha.le).injective.eq_iff,
    signedQuadraticLHS_explicitFluxUpdate ha, signedQuadraticLHS_zero_right]

/-- Exact sign preservation `realSign (explicitFluxUpdate a c) = realSign c` for `0 < a`. -/
lemma realSign_explicitFluxUpdate {a : ℝ} (ha : 0 < a) (c : ℝ) :
    realSign (explicitFluxUpdate a c) = realSign c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [realSign_of_neg ((explicitFluxUpdate_neg_iff ha c).mpr hc), realSign_of_neg hc]
  · simp
  · rw [realSign_of_pos ((explicitFluxUpdate_pos_iff ha c).mpr hc), realSign_of_pos hc]

/-- Nonlinear Darcy-Weisbach damping bound `|explicitFluxUpdate a c| ≤ |c|` for `0 < a`. -/
theorem abs_explicitFluxUpdate_le {a : ℝ} (ha : 0 < a) (c : ℝ) :
    |explicitFluxUpdate a c| ≤ |c| := by
  let x : ℝ := explicitFluxUpdate a c
  have hx_eq : signedQuadraticLHS a x = c := signedQuadraticLHS_explicitFluxUpdate ha c
  have habs_lhs : |signedQuadraticLHS a x| = a * |x| ^ 2 + |x| := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hval : signedQuadraticLHS a x = -(a * (-x) ^ 2 + (-x)) := by
        rw [signedQuadraticLHS, realSign_of_neg hx]; ring
      have hpos : 0 ≤ a * (-x) ^ 2 + (-x) := by have := neg_nonneg.mpr hx.le; positivity
      rw [hval, abs_neg, abs_of_nonneg hpos, abs_of_neg hx]
    · simp [hx]
    · have hval : signedQuadraticLHS a x = a * x ^ 2 + x := by
        rw [signedQuadraticLHS, realSign_of_pos hx]; ring
      have hpos : 0 ≤ a * x ^ 2 + x := by have := hx.le; positivity
      rw [hval, abs_of_nonneg hpos, abs_of_pos hx]
  have hnonneg : 0 ≤ a * |x| ^ 2 := by positivity
  change |x| ≤ |c|
  rw [← hx_eq, habs_lhs]; linarith

/-- Conjugate-rationalized form `(2 * c) / (1 + √(1 + 4 a |c|))` of `explicitFluxUpdate a c` for
`0 < a`, removing the removable singularity at `a = 0`. -/
theorem explicitFluxUpdate_eq_rationalized {a : ℝ} (ha : 0 < a) (c : ℝ) :
    explicitFluxUpdate a c = (2 * c) / (1 + Real.sqrt (1 + 4 * a * |c|)) := by
  have hsq : Real.sqrt (1 + 4 * a * |c|) ^ 2 = 1 + 4 * a * |c| := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 * a * |c|) := by positivity
  have ha2_ne : 2 * a ≠ 0 := by linarith
  have hfrac : (-1 + Real.sqrt (1 + 4 * a * |c|)) / (2 * a) =
      (2 * |c|) / (1 + Real.sqrt (1 + 4 * a * |c|)) := by
    rw [div_eq_div_iff ha2_ne hden_pos.ne']; nlinarith [hsq]
  rw [explicitFluxUpdate, hfrac, ← mul_div_assoc]
  congr 1
  calc
    realSign c * (2 * |c|) = 2 * (realSign c * |c|) := by ring
    _ = 2 * c := by rw [realSign_mul_abs]

/-- Frictionless limit: as `a → 0⁺`, `explicitFluxUpdate a c` converges to `c`. -/
theorem tendsto_explicitFluxUpdate_nhdsGT_zero (c : ℝ) :
    Filter.Tendsto (fun a ↦ explicitFluxUpdate a c) (𝓝[>] 0) (𝓝 c) := by
  let g : ℝ → ℝ := fun a ↦ (2 * c) / (1 + Real.sqrt (1 + 4 * a * |c|))
  have hev : g =ᶠ[𝓝[>] 0] fun a ↦ explicitFluxUpdate a c := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (explicitFluxUpdate_eq_rationalized ha c).symm
  have hcont : ContinuousAt g 0 := by
    have hinner : Continuous (fun a : ℝ ↦ 1 + Real.sqrt (1 + 4 * a * |c|)) :=
      continuous_const.add (((continuous_const.add
        ((continuous_const.mul continuous_id).mul continuous_const))).sqrt)
    exact continuousAt_const.div hinner.continuousAt (by norm_num)
  have hg0 : g 0 = c := by dsimp [g]; norm_num
  exact (hg0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

end DiscreteMomentumAndSignedQuadratic

/-! ### Repaired vs. Pipe-Length-Scaled Momentum Quadratic Coefficients -/

section MomentumCoefficientsAndErratum

/-- Dimensional quadratic friction coefficient `a = dt * (lam / (2 * D)) * (1 / (dRight + dLeft))`
obtained by multiplying the discrete momentum balance by `dt`. -/
noncomputable def momentumQuadA (dt lam D dRight dLeft : ℝ) : ℝ :=
  dt * (lam / (2 * D)) * (1 / (dRight + dLeft))

lemma momentumQuadA_def (dt lam D dRight dLeft : ℝ) :
    momentumQuadA dt lam D dRight dLeft = dt * (lam / (2 * D)) * (1 / (dRight + dLeft)) := by rfl

/-- Strict positivity of `momentumQuadA` for `0 < dt`, `0 < lam`, `0 < D`, and
`0 < dRight + dLeft`. -/
lemma momentumQuadA_pos {dt lam D dRight dLeft : ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hD : 0 < D) (hd : 0 < dRight + dLeft) :
    0 < momentumQuadA dt lam D dRight dLeft := by rw [momentumQuadA]; positivity

/-- Dimensional constant term `c` of the signed quadratic momentum equation obtained by multiplying
the discrete momentum balance by `dt`. -/
noncomputable def momentumQuadC
    (dt dx lam D phiCurr pRight pLeft dRight dLeft : ℝ) : ℝ :=
  phiCurr - (dt / dx) * (pRight - pLeft) -
    dt * (lam / (2 * D)) * (realSign phiCurr * phiCurr ^ 2 / (dRight + dLeft))

lemma momentumQuadC_def (dt dx lam D phiCurr pRight pLeft dRight dLeft : ℝ) :
    momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft =
      phiCurr - (dt / dx) * (pRight - pLeft) -
        dt * (lam / (2 * D)) * (realSign phiCurr * phiCurr ^ 2 / (dRight + dLeft)) := by rfl

/-- For `dt ≠ 0`, the discrete momentum residual vanishes if and only if `phiNext` satisfies the
signed quadratic equation with dimensional coefficients `momentumQuadA` and `momentumQuadC`. -/
theorem discreteMomentumResidual_eq_zero_iff_signedQuadratic {dt : ℝ} (hdt : dt ≠ 0)
    (dx lam D phiNext phiCurr pRight pLeft dRight dLeft : ℝ) :
    discreteMomentumResidual dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft = 0 ↔
      signedQuadraticLHS (momentumQuadA dt lam D dRight dLeft) phiNext -
        momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft = 0 := by
  have hmul :
      dt * discreteMomentumResidual dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft =
        signedQuadraticLHS (momentumQuadA dt lam D dRight dLeft) phiNext -
          momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft := by
    rw [discreteMomentumResidual, staggeredFriction, signedQuadraticLHS_eq_mul_abs, momentumQuadA,
      momentumQuadC, realSign_mul_sq_eq_mul_abs]
    calc
      dt * ((phiNext - phiCurr) / dt + (pRight - pLeft) / dx +
          (lam / (2 * D)) * ((phiNext * |phiNext| + phiCurr * |phiCurr|) / (dRight + dLeft))) =
          dt * ((phiNext - phiCurr) / dt) + dt * ((pRight - pLeft) / dx) +
            dt * ((lam / (2 * D)) *
              ((phiNext * |phiNext| + phiCurr * |phiCurr|) / (dRight + dLeft))) := by ring
      _ = (phiNext - phiCurr) + dt * ((pRight - pLeft) / dx) +
            dt * ((lam / (2 * D)) *
              ((phiNext * |phiNext| + phiCurr * |phiCurr|) / (dRight + dLeft))) := by
        rw [mul_div_cancel₀ _ hdt]
      _ = dt * (lam / (2 * D)) * (1 / (dRight + dLeft)) * (phiNext * |phiNext|) + phiNext -
            (phiCurr - dt / dx * (pRight - pLeft) -
              dt * (lam / (2 * D)) * (phiCurr * |phiCurr| / (dRight + dLeft))) := by
        simp only [div_eq_mul_inv]; ring
  exact ⟨fun h ↦ by rw [← hmul, h, mul_zero],
    fun h ↦ (mul_eq_zero.mp (hmul.trans h)).resolve_left hdt⟩

/-- Equivalence between vanishing discrete momentum residual and the explicit closed-form flux
update `explicitFluxUpdate (momentumQuadA ...) (momentumQuadC ...)` under positive physical
parameters `0 < dt`, `0 < lam`, `0 < D`, and `0 < dRight + dLeft`. -/
theorem discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate
    {dt lam D dRight dLeft : ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hD : 0 < D) (hd : 0 < dRight + dLeft)
    (dx phiNext phiCurr pRight pLeft : ℝ) :
    discreteMomentumResidual dt dx lam D phiNext phiCurr pRight pLeft dRight dLeft = 0 ↔
      phiNext =
        explicitFluxUpdate (momentumQuadA dt lam D dRight dLeft)
          (momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft) := by
  rw [discreteMomentumResidual_eq_zero_iff_signedQuadratic hdt.ne']
  exact eq_explicitFluxUpdate_iff_signedQuadratic (momentumQuadA_pos hdt hlam hD hd) _ _

/-- Evaluating `discreteMomentumResidual` at the repaired `explicitFluxUpdate` yields `0`. -/
lemma discreteMomentumResidual_explicitFluxUpdate_eq_zero
    {dt lam D dRight dLeft : ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hD : 0 < D) (hd : 0 < dRight + dLeft)
    (dx phiCurr pRight pLeft : ℝ) :
    discreteMomentumResidual dt dx lam D
      (explicitFluxUpdate (momentumQuadA dt lam D dRight dLeft)
        (momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft))
      phiCurr pRight pLeft dRight dLeft = 0 :=
  (discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate hdt hlam hD hd _ _ _ _ _).mpr rfl

/-- Explicit interior interface flux update coupled to the non-ideal mixture equation of state
`linearMixturePressure R a T` on adjacent staggered cells `dRight` and `dLeft`. -/
noncomputable def stepInteriorFluxNonIdeal {n : ℕ} (dt dx lam D : ℝ) (R a : Fin n → ℝ)
    (T phiCurr : ℝ) (dRight dLeft : Fin n → ℝ) : ℝ :=
  explicitFluxUpdate
    (momentumQuadA dt lam D (totalDensity dRight) (totalDensity dLeft))
    (momentumQuadC dt dx lam D phiCurr
      (linearMixturePressure R a T dRight) (linearMixturePressure R a T dLeft)
      (totalDensity dRight) (totalDensity dLeft))

lemma stepInteriorFluxNonIdeal_def {n : ℕ} (dt dx lam D : ℝ) (R a : Fin n → ℝ)
    (T phiCurr : ℝ) (dRight dLeft : Fin n → ℝ) :
    stepInteriorFluxNonIdeal dt dx lam D R a T phiCurr dRight dLeft =
      explicitFluxUpdate
        (momentumQuadA dt lam D (totalDensity dRight) (totalDensity dLeft))
        (momentumQuadC dt dx lam D phiCurr
          (linearMixturePressure R a T dRight) (linearMixturePressure R a T dLeft)
          (totalDensity dRight) (totalDensity dLeft)) := by rfl

/-- Exact equivalence between the non-ideal discrete momentum balance (with cell pressures evaluated
via `linearMixturePressure R a T`) and `stepInteriorFluxNonIdeal`. -/
theorem discreteMomentumResidual_eq_zero_iff_eq_stepInteriorFluxNonIdeal {n : ℕ}
    {dt lam D : ℝ} {dRight dLeft : Fin n → ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hD : 0 < D)
    (hd : 0 < totalDensity dRight + totalDensity dLeft)
    (dx : ℝ) (R a : Fin n → ℝ) (T phiNext phiCurr : ℝ) :
    discreteMomentumResidual dt dx lam D phiNext phiCurr
        (linearMixturePressure R a T dRight) (linearMixturePressure R a T dLeft)
        (totalDensity dRight) (totalDensity dLeft) = 0 ↔
      phiNext = stepInteriorFluxNonIdeal dt dx lam D R a T phiCurr dRight dLeft :=
  discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate hdt hlam hD hd _ _ _ _ _

/-- In the ideal-gas limit `a = 0`, `stepInteriorFluxNonIdeal` evaluates cell pressures via
`idealMixturePressure R T`. -/
@[simp]
lemma stepInteriorFluxNonIdeal_zero_slope {n : ℕ} (dt dx lam D : ℝ) (R : Fin n → ℝ)
    (T phiCurr : ℝ) (dRight dLeft : Fin n → ℝ) :
    stepInteriorFluxNonIdeal dt dx lam D R 0 T phiCurr dRight dLeft =
      explicitFluxUpdate
        (momentumQuadA dt lam D (totalDensity dRight) (totalDensity dLeft))
        (momentumQuadC dt dx lam D phiCurr
          (idealMixturePressure R T dRight) (idealMixturePressure R T dLeft)
          (totalDensity dRight) (totalDensity dLeft)) := by
  simp [stepInteriorFluxNonIdeal, linearMixturePressure_zero_slope]

/-- Pipe-length-scaled quadratic coefficient `dt * (lam * L / (2 * D)) * (1 / (dRight + dLeft))`
appearing in the unnumbered display following the signed quadratic momentum equation. -/
noncomputable def printedMomentumQuadA (dt lam L D dRight dLeft : ℝ) : ℝ :=
  dt * (lam * L / (2 * D)) * (1 / (dRight + dLeft))

lemma printedMomentumQuadA_def (dt lam L D dRight dLeft : ℝ) :
    printedMomentumQuadA dt lam L D dRight dLeft =
      dt * (lam * L / (2 * D)) * (1 / (dRight + dLeft)) := by rfl

/-- `printedMomentumQuadA` equals `L * momentumQuadA`. -/
lemma printedMomentumQuadA_eq_mul_momentumQuadA (dt lam L D dRight dLeft : ℝ) :
    printedMomentumQuadA dt lam L D dRight dLeft = L * momentumQuadA dt lam D dRight dLeft := by
  rw [printedMomentumQuadA, momentumQuadA]; ring

/-- Pipe-length-scaled constant term `c` appearing in the unnumbered display following the signed
quadratic momentum equation. -/
noncomputable def printedMomentumQuadC
    (dt dx lam L D phiCurr pRight pLeft dRight dLeft : ℝ) : ℝ :=
  phiCurr - (dt / dx) * (pRight - pLeft) -
    dt * (lam * L / (2 * D)) * (realSign phiCurr * phiCurr ^ 2 / (dRight + dLeft))

lemma printedMomentumQuadC_def
    (dt dx lam L D phiCurr pRight pLeft dRight dLeft : ℝ) :
    printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft =
      phiCurr - (dt / dx) * (pRight - pLeft) -
        dt * (lam * L / (2 * D)) * (realSign phiCurr * phiCurr ^ 2 / (dRight + dLeft)) := by rfl

/-- At unit pipe length `L = 1`, `printedMomentumQuadA` coincides with `momentumQuadA`. -/
@[simp, grind =]
lemma printedMomentumQuadA_one (dt lam D dRight dLeft : ℝ) :
    printedMomentumQuadA dt lam 1 D dRight dLeft = momentumQuadA dt lam D dRight dLeft := by
  simp [printedMomentumQuadA, momentumQuadA]

/-- At unit pipe length `L = 1`, `printedMomentumQuadC` coincides with `momentumQuadC`. -/
@[simp, grind =]
lemma printedMomentumQuadC_one (dt dx lam D phiCurr pRight pLeft dRight dLeft : ℝ) :
    printedMomentumQuadC dt dx lam 1 D phiCurr pRight pLeft dRight dLeft =
      momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft := by
  simp [printedMomentumQuadC, momentumQuadC]

/-- Exact momentum-residual identity for the `L`-scaled flux update: when `0 < dt`, `0 < lam`,
`0 < L`, `0 < D`, and `0 < dRight + dLeft`, evaluating `discreteMomentumResidual` at
`phiPrint = explicitFluxUpdate (printedMomentumQuadA ...) (printedMomentumQuadC ...)` leaves
residual `(1 - L) * staggeredFriction lam D phiPrint phiCurr dRight dLeft`. -/
theorem discreteMomentumResidual_printed_eq
    {dt lam L D dRight dLeft : ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hL : 0 < L) (hD : 0 < D) (hd : 0 < dRight + dLeft)
    (dx phiCurr pRight pLeft : ℝ) :
    let phiPrint :=
      explicitFluxUpdate (printedMomentumQuadA dt lam L D dRight dLeft)
        (printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft)
    discreteMomentumResidual dt dx lam D phiPrint phiCurr pRight pLeft dRight dLeft =
      (1 - L) * staggeredFriction lam D phiPrint phiCurr dRight dLeft := by
  intro phiPrint
  have haL_pos : 0 < printedMomentumQuadA dt lam L D dRight dLeft := by
    rw [printedMomentumQuadA_eq_mul_momentumQuadA]
    exact mul_pos hL (momentumQuadA_pos hdt hlam hD hd)
  have hroot :
      signedQuadraticLHS (printedMomentumQuadA dt lam L D dRight dLeft) phiPrint -
        printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft = 0 :=
    signedQuadraticLHS_explicitFluxUpdate_sub_eq_zero haL_pos _
  have hscaled :
      discreteMomentumResidual dt dx (lam * L) D phiPrint phiCurr pRight pLeft dRight dLeft =
        0 := by
    refine (discreteMomentumResidual_eq_zero_iff_signedQuadratic hdt.ne' dx (lam * L) D
      phiPrint phiCurr pRight pLeft dRight dLeft).mpr ?_
    simpa [momentumQuadA, momentumQuadC, printedMomentumQuadA, printedMomentumQuadC] using hroot
  have hfric : staggeredFriction (lam * L) D phiPrint phiCurr dRight dLeft =
      L * staggeredFriction lam D phiPrint phiCurr dRight dLeft := by
    simp only [staggeredFriction, div_eq_mul_inv]; ring
  rw [discreteMomentumResidual, hfric] at hscaled
  rw [discreteMomentumResidual]; linarith

/-- General mismatch criterion: for positive physical parameters, the `L`-scaled flux update gives
a nonzero discrete momentum residual if and only if `L ≠ 1` and
`phiPrint * |phiPrint| + phiCurr * |phiCurr| ≠ 0`. -/
theorem discreteMomentumResidual_printed_ne_zero_iff
    {dt lam L D dRight dLeft : ℝ}
    (hdt : 0 < dt) (hlam : 0 < lam) (hL : 0 < L) (hD : 0 < D) (hd : 0 < dRight + dLeft)
    (dx phiCurr pRight pLeft : ℝ) :
    let phiPrint :=
      explicitFluxUpdate (printedMomentumQuadA dt lam L D dRight dLeft)
        (printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft)
    discreteMomentumResidual dt dx lam D phiPrint phiCurr pRight pLeft dRight dLeft ≠ 0 ↔
      L ≠ 1 ∧ phiPrint * |phiPrint| + phiCurr * |phiCurr| ≠ 0 := by
  intro phiPrint
  have hres := discreteMomentumResidual_printed_eq hdt hlam hL hD hd dx phiCurr pRight pLeft
  dsimp only at hres
  rw [hres, staggeredFriction]
  have hfac_pos : 0 < lam / (2 * D) := by positivity
  constructor
  · intro hne
    refine ⟨(sub_ne_zero.mp fun h0 ↦ hne (by rw [h0, zero_mul])).symm, fun h0 ↦ hne ?_⟩
    rw [h0, zero_div, mul_zero, mul_zero]
  · rintro ⟨hL1, hsum⟩
    exact mul_ne_zero (sub_ne_zero.mpr hL1.symm)
      (mul_ne_zero hfac_pos.ne' (div_ne_zero hsum hd.ne'))

/-- Whenever `L ≠ 1`, `0 < phiCurr`, and pressure does not increase downstream (`pRight ≤ pLeft`),
the `L`-scaled flux update strictly violates the discrete momentum balance. -/
theorem discreteMomentumResidual_printed_ne_zero_of_pressure_drop
    {dt dx lam L D phiCurr pRight pLeft dRight dLeft : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hlam : 0 < lam) (hL : 0 < L) (hL1 : L ≠ 1)
    (hD : 0 < D) (hd : 0 < dRight + dLeft) (hphi : 0 < phiCurr) (hp : pRight ≤ pLeft) :
    let phiPrint :=
      explicitFluxUpdate (printedMomentumQuadA dt lam L D dRight dLeft)
        (printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft)
    discreteMomentumResidual dt dx lam D phiPrint phiCurr pRight pLeft dRight dLeft ≠ 0 := by
  intro phiPrint
  refine (discreteMomentumResidual_printed_ne_zero_iff hdt hlam hL hD hd dx phiCurr
    pRight pLeft).mpr ⟨hL1, ?_⟩
  rcases le_or_gt 0 phiPrint with hnonneg | hneg
  · linarith [mul_nonneg hnonneg (abs_nonneg phiPrint), mul_pos hphi (abs_pos.mpr hphi.ne')]
  · have haL_pos : 0 < printedMomentumQuadA dt lam L D dRight dLeft := by
      rw [printedMomentumQuadA_eq_mul_momentumQuadA]
      exact mul_pos hL (momentumQuadA_pos hdt hlam hD hd)
    have hroot :
        signedQuadraticLHS (printedMomentumQuadA dt lam L D dRight dLeft) phiPrint =
          printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft :=
      signedQuadraticLHS_explicitFluxUpdate haL_pos _
    rw [signedQuadraticLHS_eq_mul_abs, printedMomentumQuadC, realSign_mul_sq_eq_mul_abs] at hroot
    have hterm : dt * (lam * L / (2 * D)) * (phiCurr * |phiCurr| / (dRight + dLeft)) =
        printedMomentumQuadA dt lam L D dRight dLeft * (phiCurr * |phiCurr|) := by
      rw [printedMomentumQuadA]; simp only [div_eq_mul_inv]; ring
    rw [hterm] at hroot
    have hident : printedMomentumQuadA dt lam L D dRight dLeft *
        (phiPrint * |phiPrint| + phiCurr * |phiCurr|) =
          phiCurr - (dt / dx) * (pRight - pLeft) - phiPrint := by rw [mul_add]; linarith [hroot]
    have hp_drop : (dt / dx) * (pRight - pLeft) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdt.le hdx.le) (sub_nonpos.mpr hp)
    intro hzero; rw [hzero, mul_zero] at hident; linarith

/-- Concrete steady-state benchmark counterexample (`L = 100000`, `N = 200`, `dx = 500`,
`D = 0.5`, `lam = 0.011`, `dt = 1`, `dRight = 45`, `dLeft = 45`, `phiCurr = 289`, steady pressure
drop `pLeft = 6428700`, `pRight = 6428700 - 918731 / 90`):
1. `dx = pipeStepSize 100000 200`;
2. the repaired `momentumQuadA` / `momentumQuadC` update preserves the steady flux `289` and yields
   `discreteMomentumResidual = 0`;
3. the `L`-scaled `printedMomentumQuadA` / `printedMomentumQuadC` update reverses flow sign (`< 0`)
   and yields `discreteMomentumResidual ≠ 0`. -/
theorem erratum1_printedMomentumQuad_counterexample :
    let L : ℝ := 100000
    let D : ℝ := 0.5
    let lam : ℝ := 0.011
    let dt : ℝ := 1
    let dx : ℝ := 500
    let dRight : ℝ := 45
    let dLeft : ℝ := 45
    let phiCurr : ℝ := 289
    let pLeft : ℝ := 6428700
    let pRight : ℝ := 6428700 - 918731 / 90
    let phiRepaired :=
      explicitFluxUpdate (momentumQuadA dt lam D dRight dLeft)
        (momentumQuadC dt dx lam D phiCurr pRight pLeft dRight dLeft)
    let phiPrinted :=
      explicitFluxUpdate (printedMomentumQuadA dt lam L D dRight dLeft)
        (printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft dRight dLeft)
    dx = pipeStepSize L 200 ∧
      phiRepaired = phiCurr ∧
      discreteMomentumResidual dt dx lam D phiRepaired phiCurr pRight pLeft dRight dLeft = 0 ∧
      phiPrinted < 0 ∧
      discreteMomentumResidual dt dx lam D phiPrinted phiCurr pRight pLeft dRight dLeft ≠ 0 := by
  dsimp only
  have hdx_eq : (500 : ℝ) = pipeStepSize 100000 200 := by rw [pipeStepSize]; norm_num
  have hres_steady : discreteMomentumResidual 1 500 0.011 0.5 289 289
      (6428700 - 918731 / 90) 6428700 45 45 = 0 := by
    rw [discreteMomentumResidual, staggeredFriction]; norm_num
  have hrep_eq : explicitFluxUpdate (momentumQuadA 1 0.011 0.5 45 45)
      (momentumQuadC 1 500 0.011 0.5 289 (6428700 - 918731 / 90) 6428700 45 45) = 289 :=
    ((discreteMomentumResidual_eq_zero_iff_eq_explicitFluxUpdate (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 500 289 289 (6428700 - 918731 / 90) 6428700).mp
      hres_steady).symm
  have haPrint_pos : 0 < printedMomentumQuadA 1 0.011 100000 0.5 45 45 := by
    rw [printedMomentumQuadA]; norm_num
  have hcPrint_neg : printedMomentumQuadC 1 500 0.011 100000 0.5 289
      (6428700 - 918731 / 90) 6428700 45 45 < 0 := by
    rw [printedMomentumQuadC, realSign_of_pos (by norm_num : (0 : ℝ) < 289)]; norm_num
  have hprint_neg := (explicitFluxUpdate_neg_iff haPrint_pos _).mpr hcPrint_neg
  have hprint_ne := discreteMomentumResidual_printed_ne_zero_of_pressure_drop
    (dt := 1) (dx := 500) (lam := 0.011) (L := 100000) (D := 0.5) (phiCurr := 289)
    (pRight := 6428700 - 918731 / 90) (pLeft := 6428700) (dRight := 45) (dLeft := 45)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hdx_eq, hrep_eq, hrep_eq.symm ▸ hres_steady, hprint_neg, hprint_ne⟩

/-- Non-ideal two-gas mixture EOS-coupled counterexample (`Fin 2` hydrogen/natural-gas blend with
linear compressibility slopes `a = ![0.59e-8, -0.25e-7]` and pressures evaluated directly via
`linearMixturePressure R a T` on adjacent staggered cells): `stepInteriorFluxNonIdeal` satisfies
`discreteMomentumResidual = 0`, whereas the `L`-scaled quadratic update gives
`discreteMomentumResidual ≠ 0`. -/
theorem erratum1_nonIdealMixture_counterexample :
    let L : ℝ := 100000
    let D : ℝ := 0.5
    let lam : ℝ := 0.011
    let dt : ℝ := 1
    let dx : ℝ := 500
    let T : ℝ := 300
    let R : Fin 2 → ℝ := ![5808, 476.2]
    let a : Fin 2 → ℝ := ![0.59e-8, -0.25e-7]
    let dLeft : Fin 2 → ℝ := ![0.5, 44.5]
    let dRight : Fin 2 → ℝ := ![0.5, 44.4]
    let phiCurr : ℝ := 289
    let pRight := linearMixturePressure R a T dRight
    let pLeft := linearMixturePressure R a T dLeft
    let phiRepaired := stepInteriorFluxNonIdeal dt dx lam D R a T phiCurr dRight dLeft
    let phiPrinted :=
      explicitFluxUpdate
        (printedMomentumQuadA dt lam L D (totalDensity dRight) (totalDensity dLeft))
        (printedMomentumQuadC dt dx lam L D phiCurr pRight pLeft
          (totalDensity dRight) (totalDensity dLeft))
    0 < pRight ∧ pRight ≤ pLeft ∧
      discreteMomentumResidual dt dx lam D phiRepaired phiCurr pRight pLeft
        (totalDensity dRight) (totalDensity dLeft) = 0 ∧
      discreteMomentumResidual dt dx lam D phiPrinted phiCurr pRight pLeft
        (totalDensity dRight) (totalDensity dLeft) ≠ 0 := by
  dsimp only
  have hd_sum : 0 < totalDensity (![0.5, 44.4] : Fin 2 → ℝ) +
      totalDensity (![0.5, 44.5] : Fin 2 → ℝ) := by
    rw [totalDensity_def, totalDensity_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hpR_val : 0 < linearMixturePressure (![5808, 476.2] : Fin 2 → ℝ)
      (![0.59e-8, -0.25e-7] : Fin 2 → ℝ) 300 (![0.5, 44.4] : Fin 2 → ℝ) := by
    rw [linearMixturePressure_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hp_le : linearMixturePressure (![5808, 476.2] : Fin 2 → ℝ)
      (![0.59e-8, -0.25e-7] : Fin 2 → ℝ) 300 (![0.5, 44.4] : Fin 2 → ℝ) ≤
      linearMixturePressure (![5808, 476.2] : Fin 2 → ℝ)
        (![0.59e-8, -0.25e-7] : Fin 2 → ℝ) 300 (![0.5, 44.5] : Fin 2 → ℝ) := by
    rw [linearMixturePressure_def, linearMixturePressure_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨hpR_val, hp_le,
    (discreteMomentumResidual_eq_zero_iff_eq_stepInteriorFluxNonIdeal
      (by norm_num) (by norm_num) (by norm_num) hd_sum 500 _ _ 300 _ 289).mpr rfl,
    discreteMomentumResidual_printed_ne_zero_of_pressure_drop
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd_sum (by norm_num) hp_le⟩

end MomentumCoefficientsAndErratum

end Papers.arxiv_2404_04451
