module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v3), https://arxiv.org/abs/2405.20006v3. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import Papers.arxiv_2405_20006.OneDimFFSLCore

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# One-Dimensional Flux-Form Semi-Lagrangian Transport Schemes and Monotonicity

This module builds on `Papers.arxiv_2405_20006.OneDimFFSLCore` to formalize the 1D density,
advective, and consistent conservative tracer transport schemes (Sections 2.1.4–2.1.5 and 2.2 of
Bendall & Kent, `arXiv:2405.20006v3`), together with periodic conservation, divergence-linearity,
constant-preservation, the arbitrary-Courant 1D monotonicity and positivity theorem via cumulative
mass coordinate integration, and explicit counterexamples for the compiled-source statement
discrepancies in Sections 2.1.3 and 2.2.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `densityStep1D`, `advectiveIncrement1D`, `advectiveStep1D`, `tracerMassStep1D`,
  `tracerMixStep1D`: 1D density, advective, conservative tracer mass, and repaired mixing-ratio
  updates.
* `densityStep1D_conservation_periodic`, `tracerMassStep1D_conservation_periodic`: periodic global
  conservation.
* `densityStep1D_divergence_linear`, `advectiveStep1D_const`, `tracerMassStep1D_const`,
  `tracerMixStep1D_const`: divergence-linearity and tracer consistency.
* `cumMass`, `tracerMixStep1D_mem_Icc`, `tracerMixStep1D_ppmLimited_mem_Icc`,
  `tracerMixStep1D_nonneg`, `tracerMixStep1D_ppmLimited_nonneg`: arbitrary-Courant 1D monotonicity
  and positivity preservation for conservative tracer transport.
* `printedEq13IntFlux`, `printedEq14FracFlux`, `erratum1_printedEq13_counterexample`,
  `erratum1_printedEq14_counterexample`, `printedEq27TracerMix`,
  `erratum2_printedEq27_counterexample`: explicit counterexamples for compiled-source discrepancies.

## Source correspondence

* Sections 2.1.4–2.1.5: `densityStep1D`, `advectiveIncrement1D`, `advectiveStep1D`,
  `densityStep1D_conservation_periodic`, `densityStep1D_divergence_linear`, `advectiveStep1D_const`.
* Section 2.2: `tracerMassStep1D`, `tracerMixStep1D`, `tracerMassStep1D_conservation_periodic`,
  `tracerMassStep1D_const`, `tracerMixStep1D_const`, `tracerMixStep1D_mem_Icc`,
  `tracerMixStep1D_ppmLimited_mem_Icc`, `tracerMixStep1D_nonneg`,
  `tracerMixStep1D_ppmLimited_nonneg`.

## Formalization Notes

* Section 2.1.3, Eqs. (13), (14), and (16) (`arXiv:2405.20006v3`): `printedEq13IntFlux` omits the
  leading minus sign for `u < 0`, and `printedEq14FracFlux` indexes the departure cell as
  `i + 1 + c^{int}` rather than `i + 1 - c^{int}` for `u < 0`
  (`erratum1_printedEq13_counterexample`, `erratum1_printedEq14_counterexample`).
* Section 2.2, Eq. (27) (`arXiv:2405.20006v3`): `printedEq27TracerMix` divides `(\rho m)^n` by
  `\rho^n` instead of `(\rho m)^{n+1}` by `\rho^{n+1}` (`erratum2_printedEq27_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open MeasureTheory Finset

/-! ## 1. Erratum 1 Counterexamples (Section 2.1.3) -/
section Erratum1

/-- Negative-velocity integer flux variant omitting the leading minus sign in the `u i < 0`
branch. -/
noncomputable def printedEq13IntFlux (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ u i then
    (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, q (i - (j : ℤ)) * V (i - (j : ℤ))) /
      (S i * dt)
  else
    (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
      q (i + 1 + (j : ℤ)) * V (i + 1 + (j : ℤ))) / (S i * dt)

/-- Negative-velocity fractional flux variant indexing the departure cell volume as
`V (i + 1 + cInt)` instead of `V (i + 1 - cInt)`. -/
noncomputable def printedEq14FracFlux (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  let cInt := intCourant u S dt V i
  let cFrac := fracCourant u S dt V i
  if 0 ≤ u i then (V (i - cInt) / (S i * dt)) * ∫ ξ in (1 - cFrac)..1, (subgrid q (i - cInt)).eval ξ
  else -(V (i + 1 + cInt) / (S i * dt)) *
    ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid q (i + 1 + cInt)).eval ξ

/-- Counterexample for the signless negative-velocity integer flux: on `q ≡ 1`, `V ≡ 1`, `S ≡ 1`,
`dt = 1`, `u ≡ -1`, `printedEq13IntFlux` (`+1`) plus `ffslFracFlux` (`0`) gives `+1 ≠ -1 = 1 * u 0`.
-/
theorem erratum1_printedEq13_counterexample :
    let q : ℤ → ℝ := fun _ ↦ 1
    let u : ℤ → ℝ := fun _ ↦ -1
    let S : ℤ → ℝ := fun _ ↦ 1
    let V : ℤ → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    IsUniformlyPositive V ∧ (∀ k, 0 < S k) ∧ 0 < dt ∧
      printedEq13IntFlux q u S dt V 0 + ffslFracFlux ppmLimitedSubgrid q u S dt V 0 ≠
        1 * u 0 := by
  intro q u S V dt
  have hVpos : IsUniformlyPositive V := isUniformlyPositive_const one_pos
  have hswept : sweptCellsNeg (|u 0| * S 0 * dt) V 0 = 1 := by
    rw [sweptCellsNeg_eq_iff (by norm_num [u, S, dt]) hVpos]
    refine ⟨by norm_num [u, S, dt, V], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [u, S, dt, V]
  have hnot : ¬ (0 ≤ u 0) := by norm_num [u]
  have hcInt : intCourant u S dt V 0 = -1 := by
    rw [intCourant_def, ite_eq_right hnot, hswept]; norm_num
  have hfw : fracWind u S dt V 0 = 0 := by
    rw [fracWind_def, ite_eq_right hnot, hcInt]; norm_num [u, S, V, dt]
  have hcFrac : fracCourant u S dt V 0 = 0 := by
    rw [fracCourant_def, ite_eq_right hnot, hfw]; norm_num
  refine ⟨hVpos, fun _ ↦ one_pos, one_pos, ?_⟩
  rw [printedEq13IntFlux, ffslFracFlux_def]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnot, hcInt, hcFrac]
  norm_num [q, S, V, dt, u]

/-- Counterexample for the shifted negative-velocity departure-cell index: on the positive mesh
`V k = 1` (`k ≠ 2`), `V 2 = 4`, with `q ≡ 1`, `S ≡ 1`, `dt = 1`, `u ≡ -1.5`, the departure cell is
`k = 2` (`cInt = -1`) whereas the index `i + 1 + cInt = 0` picks `V 0 = 1`, violating
`F^{frac} = \widehat{u}^{frac}`. -/
theorem erratum1_printedEq14_counterexample :
    let q : ℤ → ℝ := fun _ ↦ 1
    let u : ℤ → ℝ := fun _ ↦ -(3 / 2 : ℝ)
    let S : ℤ → ℝ := fun _ ↦ 1
    let V : ℤ → ℝ := fun k ↦ if k = 2 then 4 else 1
    let dt : ℝ := 1
    IsUniformlyPositive V ∧ (∀ k, 0 < S k) ∧ 0 < dt ∧
      printedEq14FracFlux ppmLimitedSubgrid q u S dt V 0 ≠ fracWind u S dt V 0 * 1 := by
  intro q u S V dt
  have hVpos : IsUniformlyPositive V :=
    ⟨1, one_pos, fun k ↦ by dsimp only [V]; split_ifs <;> norm_num⟩
  have hswept : sweptCellsNeg (|u 0| * S 0 * dt) V 0 = 1 := by
    rw [sweptCellsNeg_eq_iff (by norm_num [u, S, dt]) hVpos]
    refine ⟨by norm_num [u, S, dt, V], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [u, S, dt, V]
  have hnot : ¬ (0 ≤ u 0) := by norm_num [u]
  have hcInt : intCourant u S dt V 0 = -1 := by
    rw [intCourant_def, ite_eq_right hnot, hswept]; norm_num
  have hfw : fracWind u S dt V 0 = -(1 / 2 : ℝ) := by
    rw [fracWind_def, ite_eq_right hnot, hcInt]; norm_num [u, S, V, dt]
  have hcFrac : fracCourant u S dt V 0 = -(1 / 8 : ℝ) := by
    rw [fracCourant_def, ite_eq_right hnot, hcInt, hfw]; norm_num [S, V, dt]
  refine ⟨hVpos, fun _ ↦ one_pos, one_pos, ?_⟩
  rw [printedEq14FracFlux, ite_eq_right hnot]
  rw [hcInt, hcFrac]
  have hV0 : V (0 + 1 + (-1)) = 1 := by norm_num [V]
  have hsub : ppmLimitedSubgrid q (0 + 1 + (-1)) = ⟨1, 0, 0⟩ := ppmLimitedSubgrid_const 1 _
  rw [hV0, hsub]
  simp only [S, dt, mul_one, div_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))
    (fun ξ _ ↦ QuadPoly.eval_const 1 ξ), intervalIntegral.integral_const, smul_eq_mul, hfw]
  norm_num

end Erratum1

/-! ## 2. 1D Transport Schemes & Arbitrary-Courant Monotonicity -/
section OneDSchemes

/-- One-dimensional FFSL density transport step. -/
noncomputable def densityStep1D (subgrid : SubgridScheme) (ρ u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  ρ i - dt * div1D (ffslFlux1D subgrid ρ u S dt V) S V i

@[simp, grind =]
lemma densityStep1D_def (subgrid : SubgridScheme) (ρ u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    densityStep1D subgrid ρ u S dt V i =
      ρ i - dt * div1D (ffslFlux1D subgrid ρ u S dt V) S V i := rfl

/-- One-dimensional FFSL advective increment `\Delta t \mathcal{A}^x(m, u)`. -/
noncomputable def advectiveIncrement1D (subgrid : SubgridScheme) (m u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  m i - (m i - dt * div1D (ffslFlux1D subgrid m u S dt V) S V i) /
    (1 - dt * div1D (ffslFlux1D subgrid (fun _ ↦ 1) u S dt V) S V i)

@[simp, grind =]
lemma advectiveIncrement1D_def (subgrid : SubgridScheme) (m u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    advectiveIncrement1D subgrid m u S dt V i =
      m i - (m i - dt * div1D (ffslFlux1D subgrid m u S dt V) S V i) /
        (1 - dt * div1D (ffslFlux1D subgrid (fun _ ↦ 1) u S dt V) S V i) := rfl

/-- One-dimensional FFSL advective update `m^{n+1} = m^n - \Delta t \mathcal{A}^x(m^n, u)`. -/
noncomputable def advectiveStep1D (subgrid : SubgridScheme) (m u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  (m i - dt * div1D (ffslFlux1D subgrid m u S dt V) S V i) /
    (1 - dt * div1D (ffslFlux1D subgrid (fun _ ↦ 1) u S dt V) S V i)

@[simp, grind =]
lemma advectiveStep1D_def (subgrid : SubgridScheme) (m u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    advectiveStep1D subgrid m u S dt V i =
      (m i - dt * div1D (ffslFlux1D subgrid m u S dt V) S V i) /
        (1 - dt * div1D (ffslFlux1D subgrid (fun _ ↦ 1) u S dt V) S V i) := rfl

lemma advectiveStep1D_eq_sub_increment (subgrid : SubgridScheme) (m u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    advectiveStep1D subgrid m u S dt V i = m i - advectiveIncrement1D subgrid m u S dt V i := by
  rw [advectiveStep1D_def, advectiveIncrement1D_def]; ring

/-- One-dimensional FFSL conservative tracer mass step `(\rho m)^{n+1}` reusing the dry mass
flux `F`. -/
noncomputable def tracerMassStep1D (subgrid : SubgridScheme) (ρ m F S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  ρ i * m i - dt * div1D (ffslFlux1D subgrid m F S dt (fun k ↦ ρ k * V k)) S V i

@[simp, grind =]
lemma tracerMassStep1D_def (subgrid : SubgridScheme) (ρ m F S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    tracerMassStep1D subgrid ρ m F S dt V i =
      ρ i * m i - dt * div1D (ffslFlux1D subgrid m F S dt (fun k ↦ ρ k * V k)) S V i := rfl

/-- Repaired one-dimensional FFSL mixing-ratio update `m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}`
using the updated density `\rho^{n+1} = \rho^n - \Delta t \nabla_x \cdot F`. -/
noncomputable def tracerMixStep1D (subgrid : SubgridScheme) (ρ m F S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  tracerMassStep1D subgrid ρ m F S dt V i / (ρ i - dt * div1D F S V i)

@[simp, grind =]
lemma tracerMixStep1D_def (subgrid : SubgridScheme) (ρ m F S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    tracerMixStep1D subgrid ρ m F S dt V i =
      tracerMassStep1D subgrid ρ m F S dt V i / (ρ i - dt * div1D F S V i) := rfl

lemma densityStep1D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {M : ℕ} {ρ u S V : ℤ → ℝ} {dt : ℝ}
    (hρ : Function.Periodic ρ (M : ℤ)) (hu : Function.Periodic u (M : ℤ))
    (hS : Function.Periodic S (M : ℤ)) (hV : Function.Periodic V (M : ℤ)) :
    Function.Periodic (densityStep1D subgrid ρ u S dt V) (M : ℤ) := fun i ↦ by
  simp only [densityStep1D_def]
  rw [hρ i, periodic_div1D (ffslFlux1D_periodic hsh hρ hu hS hV) hS hV i]

lemma tracerMassStep1D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {M : ℕ} {ρ m F S V : ℤ → ℝ} {dt : ℝ}
    (hρ : Function.Periodic ρ (M : ℤ)) (hm : Function.Periodic m (M : ℤ))
    (hF : Function.Periodic F (M : ℤ)) (hS : Function.Periodic S (M : ℤ))
    (hV : Function.Periodic V (M : ℤ)) :
    Function.Periodic (tracerMassStep1D subgrid ρ m F S dt V) (M : ℤ) := fun i ↦ by
  simp only [tracerMassStep1D_def]
  have hρV : Function.Periodic (fun k ↦ ρ k * V k) (M : ℤ) := fun k ↦ by
    simp only [hρ k, hV k]
  rw [hρ i, hm i, periodic_div1D (ffslFlux1D_periodic hsh hm hF hS hρV) hS hV i]

theorem densityStep1D_conservation_periodic (subgrid : SubgridScheme) {ρ u S V : ℤ → ℝ}
    {dt : ℝ} {N : ℕ} (hN : 0 < N)
    (hF : Function.Periodic (ffslFlux1D subgrid ρ u S dt V) (N : ℤ))
    (hS : Function.Periodic S (N : ℤ))
    (hV : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * densityStep1D subgrid ρ u S dt V i =
      ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * ρ i := by
  have hsum : ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * densityStep1D subgrid ρ u S dt V i =
      (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * ρ i) -
        dt * ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          V i * div1D (ffslFlux1D subgrid ρ u S dt V) S V i := by
    simp only [densityStep1D_def, mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum, sum_Ico_mul_div1D_eq_zero hN hF hS hV]; ring

theorem tracerMassStep1D_conservation_periodic (subgrid : SubgridScheme) {ρ m F S V : ℤ → ℝ}
    {dt : ℝ} {N : ℕ} (hN : 0 < N)
    (hFlux : Function.Periodic (ffslFlux1D subgrid m F S dt (fun k ↦ ρ k * V k)) (N : ℤ))
    (hS : Function.Periodic S (N : ℤ))
    (hV : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * tracerMassStep1D subgrid ρ m F S dt V i =
      ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * (ρ i * m i) := by
  have hsum : ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * tracerMassStep1D subgrid ρ m F S dt V i =
      (∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * (ρ i * m i)) -
        dt * ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          V i * div1D (ffslFlux1D subgrid m F S dt (fun k ↦ ρ k * V k)) S V i := by
    simp only [tracerMassStep1D_def, mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum, sum_Ico_mul_div1D_eq_zero hN hFlux hS hV]; ring

theorem densityStep1D_divergence_linear {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {u S V : ℤ → ℝ} {dt : ℝ} (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt) :
    densityStep1D subgrid (fun _ ↦ K) u S dt V i = K * (1 - dt * div1D u S V i) := by
  have hFi : ffslFlux1D subgrid (fun _ ↦ K) u S dt V i = K * u i :=
    ffslFlux1D_const hconst K u S dt V i hV (hS i) hdt
  have hFp : ffslFlux1D subgrid (fun _ ↦ K) u S dt V (i - 1) = K * u (i - 1) :=
    ffslFlux1D_const hconst K u S dt V (i - 1) hV (hS (i - 1)) hdt
  rw [densityStep1D_def, div1D_def, hFi, hFp, div1D_def]; ring

theorem advectiveIncrement1D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {u S V : ℤ → ℝ} {dt : ℝ} (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hne : 1 - dt * div1D u S V i ≠ 0) :
    advectiveIncrement1D subgrid (fun _ ↦ K) u S dt V i = 0 := by
  have hFKi : ffslFlux1D subgrid (fun _ ↦ K) u S dt V i = K * u i :=
    ffslFlux1D_const hconst K u S dt V i hV (hS i) hdt
  have hFKp : ffslFlux1D subgrid (fun _ ↦ K) u S dt V (i - 1) = K * u (i - 1) :=
    ffslFlux1D_const hconst K u S dt V (i - 1) hV (hS (i - 1)) hdt
  have hF1i : ffslFlux1D subgrid (fun _ ↦ 1) u S dt V i = 1 * u i :=
    ffslFlux1D_const hconst 1 u S dt V i hV (hS i) hdt
  have hF1p : ffslFlux1D subgrid (fun _ ↦ 1) u S dt V (i - 1) = 1 * u (i - 1) :=
    ffslFlux1D_const hconst 1 u S dt V (i - 1) hV (hS (i - 1)) hdt
  rw [advectiveIncrement1D_def, div1D_def, div1D_def, hFKi, hFKp, hF1i, hF1p]
  have hdivK : ((K * u i) * S i - (K * u (i - 1)) * S (i - 1)) / V i = K * div1D u S V i := by
    rw [div1D_def]; ring
  have hdiv1 : ((1 * u i) * S i - (1 * u (i - 1)) * S (i - 1)) / V i = div1D u S V i := by
    rw [div1D_def]; ring
  rw [hdivK, hdiv1]
  have hnum : K - dt * (K * div1D u S V i) = K * (1 - dt * div1D u S V i) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hne]; ring

theorem advectiveStep1D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {u S V : ℤ → ℝ} {dt : ℝ} (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hne : 1 - dt * div1D u S V i ≠ 0) :
    advectiveStep1D subgrid (fun _ ↦ K) u S dt V i = K := by
  rw [advectiveStep1D_eq_sub_increment,
    advectiveIncrement1D_const hconst K i hV hS hdt hne, sub_zero]

theorem tracerMassStep1D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ F S V : ℤ → ℝ} {dt : ℝ} (i : ℤ)
    (hM : IsUniformlyPositive (fun k ↦ ρ k * V k)) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt) :
    tracerMassStep1D subgrid ρ (fun _ ↦ K) F S dt V i = K * (ρ i - dt * div1D F S V i) := by
  have hFi : ffslFlux1D subgrid (fun _ ↦ K) F S dt (fun k ↦ ρ k * V k) i = K * F i :=
    ffslFlux1D_const hconst K F S dt (fun k ↦ ρ k * V k) i hM (hS i) hdt
  have hFp : ffslFlux1D subgrid (fun _ ↦ K) F S dt (fun k ↦ ρ k * V k) (i - 1) = K * F (i - 1) :=
    ffslFlux1D_const hconst K F S dt (fun k ↦ ρ k * V k) (i - 1) hM (hS (i - 1)) hdt
  rw [tracerMassStep1D_def, div1D_def, hFi, hFp, div1D_def]; ring

theorem tracerMixStep1D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ F S V : ℤ → ℝ} {dt : ℝ} (i : ℤ)
    (hM : IsUniformlyPositive (fun k ↦ ρ k * V k)) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hρNext : ρ i - dt * div1D F S V i ≠ 0) :
    tracerMixStep1D subgrid ρ (fun _ ↦ K) F S dt V i = K := by
  rw [tracerMixStep1D_def, tracerMassStep1D_const hconst K i hM hS hdt,
    mul_div_cancel_right₀ _ hρNext]

/-- Mixing-ratio update variant `(\rho m)^n / \rho^n` dividing time-level-`n` tracer mass by
time-level-`n` density rather than the updated time-level-`(n+1)` quantities. -/
noncomputable def printedEq27TracerMix (ρ m : ℤ → ℝ) (i : ℤ) : ℝ := (ρ i * m i) / ρ i

/-- Counterexample for the time-level-`n` mixing-ratio quotient: for `ρ ≡ 1`, `V ≡ 1`, `S ≡ 1`,
`dt = 1`, `F ≡ 1`, and step tracer `m 0 = 0`, `m (-1) = 1`, `printedEq27TracerMix` returns `0`,
failing the tracer mass budget `ρ^{n+1}_0 * m^{n+1}_0 = (ρ m)^{n+1}_0 = 1`. -/
theorem erratum2_printedEq27_counterexample :
    let ρ : ℤ → ℝ := fun _ ↦ 1
    let m : ℤ → ℝ := fun k ↦ if k < 0 then 1 else 0
    let F : ℤ → ℝ := fun _ ↦ 1
    let S : ℤ → ℝ := fun _ ↦ 1
    let V : ℤ → ℝ := fun _ ↦ 1
    let dt : ℝ := 1
    let ρNext := ρ 0 - dt * div1D F S V 0
    0 < ρNext ∧
      ρNext * printedEq27TracerMix ρ m 0 ≠ tracerMassStep1D ppmLimitedSubgrid ρ m F S dt V 0 := by
  intro ρ m F S V dt ρNext
  have hMpos : IsUniformlyPositive (fun k ↦ ρ k * V k) := by
    simpa [ρ, V] using isUniformlyPositive_const one_pos
  have hdiv : div1D F S V 0 = 0 := by norm_num [div1D_def, F, S, V]
  have hρNext : ρNext = 1 := by norm_num [ρNext, ρ, hdiv]
  have hswept0 : sweptCellsPos (|F 0| * S 0 * dt) (fun k ↦ ρ k * V k) 0 = 1 := by
    rw [sweptCellsPos_eq_iff (by norm_num [F, S, dt]) hMpos]
    refine ⟨by norm_num [F, S, dt, ρ, V], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [F, S, dt, ρ, V]
  have hsweptm1 : sweptCellsPos (|F (-1)| * S (-1) * dt) (fun k ↦ ρ k * V k) (-1) = 1 := by
    rw [sweptCellsPos_eq_iff (by norm_num [F, S, dt]) hMpos]
    refine ⟨by norm_num [F, S, dt, ρ, V], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [F, S, dt, ρ, V]
  have hge0 : 0 ≤ F 0 := by norm_num [F]
  have hgem1 : 0 ≤ F (-1) := by norm_num [F]
  have hcInt0 : intCourant F S dt (fun k ↦ ρ k * V k) 0 = 1 := by
    rw [intCourant_def, ite_eq_left hge0, hswept0]; norm_num
  have hcIntm1 : intCourant F S dt (fun k ↦ ρ k * V k) (-1) = 1 := by
    rw [intCourant_def, ite_eq_left hgem1, hsweptm1]; norm_num
  have hfw0 : fracWind F S dt (fun k ↦ ρ k * V k) 0 = 0 := by
    rw [fracWind_def, ite_eq_left hge0, hcInt0]; norm_num [F, S, ρ, V, dt]
  have hfwm1 : fracWind F S dt (fun k ↦ ρ k * V k) (-1) = 0 := by
    rw [fracWind_def, ite_eq_left hgem1, hcIntm1]; norm_num [F, S, ρ, V, dt]
  have hcFrac0 : fracCourant F S dt (fun k ↦ ρ k * V k) 0 = 0 := by
    rw [fracCourant_def, ite_eq_left hge0, hfw0]; norm_num
  have hcFracm1 : fracCourant F S dt (fun k ↦ ρ k * V k) (-1) = 0 := by
    rw [fracCourant_def, ite_eq_left hgem1, hfwm1]; norm_num
  have hF0 : ffslFlux1D ppmLimitedSubgrid m F S dt (fun k ↦ ρ k * V k) 0 = 0 := by
    rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def, ite_eq_left hge0]
    dsimp only; rw [ite_eq_left hge0, hcInt0, hcFrac0]
    norm_num [S, ρ, V, dt, m]
  have hFm1 : ffslFlux1D ppmLimitedSubgrid m F S dt (fun k ↦ ρ k * V k) (-1) = 1 := by
    rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def, ite_eq_left hgem1]
    dsimp only; rw [ite_eq_left hgem1, hcIntm1, hcFracm1]
    have hm_neg1 : m (-1) = 1 := by simp [m]
    norm_num [S, ρ, V, dt, hm_neg1]
  have hmass : tracerMassStep1D ppmLimitedSubgrid ρ m F S dt V 0 = 1 := by
    rw [tracerMassStep1D_def, div1D_def, hF0]
    have hsub : (0 : ℤ) - 1 = -1 := by ring
    rw [hsub, hFm1]; norm_num [ρ, m, S, V, dt]
  refine ⟨by linarith, ?_⟩
  rw [hρNext, hmass]; norm_num [printedEq27TracerMix, ρ, m]

/-! ### Cumulative Mass Coordinate and Arbitrary-Courant Monotonicity Proof -/

/-- Cumulative cell mass (or volume) coordinate `cumMass M k` normalized by `cumMass M 0 = 0`,
with `cumMass M (k + 1) - cumMass M k = M k` for every cell `k : ℤ`. -/
noncomputable def cumMass (M : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ j ∈ Finset.range k.toNat, M (j : ℤ)
  else -∑ j ∈ Finset.range (-k).toNat, M (-1 - (j : ℤ))

private lemma cumMass_succ (M : ℤ → ℝ) (k : ℤ) : cumMass M (k + 1) = cumMass M k + M k := by
  rw [cumMass, cumMass]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left (by omega : 0 ≤ k + 1), ite_eq_left hk]
    have hto : (k + 1).toNat = k.toNat + 1 := by omega
    have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    rw [hto, Finset.sum_range_succ, hcast]
  · by_cases hk1 : k + 1 = 0
    · have hkeq : k = -1 := by omega
      subst hkeq; norm_num [Finset.range_one]
    · have hk1lt : ¬ 0 ≤ k + 1 := by omega
      rw [ite_eq_right hk1lt, ite_eq_right hk]
      have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      have hidx : -1 - (((-(k + 1)).toNat : ℕ) : ℤ) = k := by omega
      rw [hto, Finset.sum_range_succ, hidx]; ring

private lemma cumMass_strictMono {M : ℤ → ℝ} (hM : IsUniformlyPositive M) :
    StrictMono (cumMass M) :=
  strictMono_int_of_lt_succ fun k ↦ by rw [cumMass_succ]; linarith [hM.pos k]

private lemma cumMass_sub_cumMass_pos (M : ℤ → ℝ) (i : ℤ) (N : ℕ) :
    cumMass M (i + 1) - cumMass M (i + 1 - (N : ℤ)) = ∑ j ∈ Finset.range N, M (i - (j : ℤ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : i + 1 - (n : ℤ) = (i + 1 - ((n + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
    have hidx : i + 1 - ((n + 1 : ℕ) : ℤ) = i - (n : ℤ) := by push_cast; ring
    have hsucc : cumMass M (i + 1 - (n : ℤ)) =
        cumMass M (i + 1 - ((n + 1 : ℕ) : ℤ)) + M (i - (n : ℤ)) := by
      rw [hstep, cumMass_succ, hidx]
    rw [Finset.sum_range_succ, ← ih]; linarith

private lemma cumMass_sub_cumMass_neg (M : ℤ → ℝ) (i : ℤ) (N : ℕ) :
    cumMass M (i + 1 + (N : ℤ)) - cumMass M (i + 1) =
      ∑ j ∈ Finset.range N, M (i + 1 + (j : ℤ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : i + 1 + ((n + 1 : ℕ) : ℤ) = (i + 1 + (n : ℤ)) + 1 := by push_cast; ring
    rw [hstep, cumMass_succ, Finset.sum_range_succ, ← ih]; ring

private lemma cumMass_tendsto_atTop {M : ℤ → ℝ} (hM : IsUniformlyPositive M) (y : ℝ) :
    ∃ k : ℤ, y < cumMass M k := by
  rcases hM with ⟨vMin, hv, hle⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (y / vMin)
  refine ⟨(N : ℤ), ?_⟩
  have hcum : cumMass M (N : ℤ) = ∑ j ∈ Finset.range N, M (j : ℤ) := by simp [cumMass]
  have hlb : (N : ℝ) * vMin ≤ cumMass M (N : ℤ) := by
    rw [hcum]
    calc (N : ℝ) * vMin = ∑ _ ∈ Finset.range N, vMin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, M (j : ℤ) := Finset.sum_le_sum fun j _ ↦ hle (j : ℤ)
  linarith [(div_lt_iff₀ hv).mp hN]

private lemma cumMass_tendsto_atBot {M : ℤ → ℝ} (hM : IsUniformlyPositive M) (y : ℝ) :
    ∃ k : ℤ, cumMass M k ≤ y := by
  rcases hM with ⟨vMin, hv, hle⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((-y) / vMin)
  refine ⟨-(N : ℤ), ?_⟩
  have hcum : cumMass M (-(N : ℤ)) = -∑ j ∈ Finset.range N, M (-1 - (j : ℤ)) := by
    by_cases hN0 : N = 0
    · subst hN0; simp [cumMass]
    · rw [cumMass, ite_eq_right (by omega : ¬ 0 ≤ -(N : ℤ))]; simp
  have hlb : (N : ℝ) * vMin ≤ ∑ j ∈ Finset.range N, M (-1 - (j : ℤ)) := by
    calc (N : ℝ) * vMin = ∑ _ ∈ Finset.range N, vMin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, M (-1 - (j : ℤ)) := Finset.sum_le_sum fun j _ ↦ hle (-1 - (j : ℤ))
  linarith [(div_lt_iff₀ hv).mp hN]

private noncomputable def massCellIndex (M : ℤ → ℝ) (_hM : IsUniformlyPositive M) (y : ℝ) : ℤ :=
  sSup {k : ℤ | cumMass M k ≤ y}

private lemma massCellIndex_spec {M : ℤ → ℝ} (hM : IsUniformlyPositive M) (y : ℝ) :
    cumMass M (massCellIndex M hM y) ≤ y ∧ y < cumMass M (massCellIndex M hM y + 1) := by
  have hne : {k : ℤ | cumMass M k ≤ y}.Nonempty := cumMass_tendsto_atBot hM y
  obtain ⟨kU, hkU⟩ := cumMass_tendsto_atTop hM y
  have hbdd : BddAbove {k : ℤ | cumMass M k ≤ y} := by
    refine ⟨kU, fun k hk ↦ ?_⟩
    by_contra hlt
    have hmono : cumMass M kU < cumMass M k := cumMass_strictMono hM (not_le.mp hlt)
    have hkm : cumMass M k ≤ y := hk
    linarith
  have hmem : massCellIndex M hM y ∈ {k : ℤ | cumMass M k ≤ y} := Int.csSup_mem hne hbdd
  have hsucc : ¬ cumMass M (massCellIndex M hM y + 1) ≤ y := by
    intro hle
    have hle_sup : massCellIndex M hM y + 1 ≤ massCellIndex M hM y := le_csSup hbdd hle
    omega
  exact ⟨hmem, not_le.mp hsucc⟩

private lemma massCellIndex_monotone {M : ℤ → ℝ} (hM : IsUniformlyPositive M) :
    Monotone (massCellIndex M hM) := by
  intro y1 y2 hy
  have h1 := massCellIndex_spec hM y1; have h2 := massCellIndex_spec hM y2
  by_contra hlt
  have hmono : cumMass M (massCellIndex M hM y2 + 1) ≤ cumMass M (massCellIndex M hM y1) :=
    (cumMass_strictMono hM).monotone (by omega)
  linarith

private lemma massCellIndex_eq_of_mem_Ico {M : ℤ → ℝ} (hM : IsUniformlyPositive M) {k : ℤ}
    {y : ℝ} (hy1 : cumMass M k ≤ y) (hy2 : y < cumMass M (k + 1)) :
    massCellIndex M hM y = k := by
  have hsp := massCellIndex_spec hM y
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(cumMass_strictMono hM).monotone (by omega : massCellIndex M hM y + 1 ≤ k)]
  · linarith [(cumMass_strictMono hM).monotone (by omega : k + 1 ≤ massCellIndex M hM y)]

private noncomputable def pwMassRecon (subgrid : SubgridScheme) (m M : ℤ → ℝ)
    (hM : IsUniformlyPositive M) (y : ℝ) : ℝ :=
  let k := massCellIndex M hM y
  (subgrid m k).eval ((y - cumMass M k) / M k)

private lemma pwMassRecon_measurable (subgrid : SubgridScheme) (m M : ℤ → ℝ)
    (hM : IsUniformlyPositive M) : Measurable (pwMassRecon subgrid m M hM) := by
  have hk_meas : Measurable (massCellIndex M hM) := (massCellIndex_monotone hM).measurable
  have ha0 : Measurable (fun y ↦ (subgrid m (massCellIndex M hM y)).a0) :=
    (measurable_from_top (f := fun k ↦ (subgrid m k).a0)).comp hk_meas
  have ha1 : Measurable (fun y ↦ (subgrid m (massCellIndex M hM y)).a1) :=
    (measurable_from_top (f := fun k ↦ (subgrid m k).a1)).comp hk_meas
  have ha2 : Measurable (fun y ↦ (subgrid m (massCellIndex M hM y)).a2) :=
    (measurable_from_top (f := fun k ↦ (subgrid m k).a2)).comp hk_meas
  have hcm : Measurable (fun y ↦ cumMass M (massCellIndex M hM y)) :=
    (measurable_from_top (f := fun k ↦ cumMass M k)).comp hk_meas
  have hm : Measurable (fun y ↦ M (massCellIndex M hM y)) :=
    (measurable_from_top (f := fun k ↦ M k)).comp hk_meas
  have hξ : Measurable
      (fun y ↦ (y - cumMass M (massCellIndex M hM y)) / M (massCellIndex M hM y)) :=
    (measurable_id.sub hcm).div hm
  change Measurable (fun y ↦ (subgrid m (massCellIndex M hM y)).a0 +
    (subgrid m (massCellIndex M hM y)).a1 *
      ((y - cumMass M (massCellIndex M hM y)) / M (massCellIndex M hM y)) +
    (subgrid m (massCellIndex M hM y)).a2 *
      ((y - cumMass M (massCellIndex M hM y)) / M (massCellIndex M hM y)) ^ 2)
  exact (ha0.add (ha1.mul hξ)).add (ha2.mul (hξ.pow_const 2))

private lemma pwMassRecon_mem_Icc (subgrid : SubgridScheme)
    (hrange : IsRangeBoundedSubgrid subgrid) (m M : ℤ → ℝ) (hM : IsUniformlyPositive M)
    {mMin mMax : ℝ} (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax) (y : ℝ) :
    mMin ≤ pwMassRecon subgrid m M hM y ∧ pwMassRecon subgrid m M hM y ≤ mMax := by
  have hsp := massCellIndex_spec hM y
  set k := massCellIndex M hM y
  have hMk : 0 < M k := hM.pos k
  have hξ1 : (y - cumMass M k) / M k ≤ 1 := by
    rw [div_le_one hMk]; linarith [hsp.2, cumMass_succ M k]
  exact hrange m mMin mMax hm k _ ⟨div_nonneg (sub_nonneg.mpr hsp.1) hMk.le, hξ1⟩

private lemma pwMassRecon_intervalIntegrable (subgrid : SubgridScheme)
    (hrange : IsRangeBoundedSubgrid subgrid) (m M : ℤ → ℝ) (hM : IsUniformlyPositive M)
    {mMin mMax : ℝ} (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax) (a b : ℝ) :
    IntervalIntegrable (pwMassRecon subgrid m M hM) volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) ≠ ⊤ := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded hfin
    (pwMassRecon_measurable subgrid m M hM).aestronglyMeasurable
    (M := max |mMin| |mMax|) (ae_of_all _ fun y ↦ ?_)
  have hb := pwMassRecon_mem_Icc subgrid hrange m M hM hm y
  rw [Real.norm_eq_abs, abs_le]
  have hle_max : mMax ≤ max |mMin| |mMax| := le_trans (le_abs_self _) (le_max_right _ _)
  have hneg_min : -(max |mMin| |mMax|) ≤ mMin := by
    have h1 : -mMin ≤ max |mMin| |mMax| :=
      le_trans (neg_le_abs mMin) (le_max_left |mMin| |mMax|)
    linarith
  exact ⟨le_trans hneg_min hb.1, le_trans hb.2 hle_max⟩

private lemma pwMassRecon_integral_subinterval (subgrid : SubgridScheme) (m M : ℤ → ℝ)
    (hM : IsUniformlyPositive M) (k : ℤ) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc12 : c1 ≤ c2)
    (hc2 : c2 ≤ 1) :
    ∫ y in (cumMass M k + c1 * M k)..(cumMass M k + c2 * M k),
        pwMassRecon subgrid m M hM y =
      M k * ∫ ξ in c1..c2, (subgrid m k).eval ξ := by
  have hMk : 0 < M k := hM.pos k
  have hcongr_uIoo : (Set.uIoo (cumMass M k + c1 * M k) (cumMass M k + c2 * M k)).EqOn
      (pwMassRecon subgrid m M hM) (fun y ↦ (subgrid m k).eval ((y - cumMass M k) / M k)) := by
    intro y hy
    rw [Set.uIoo_of_le (by nlinarith)] at hy
    have hy1 : cumMass M k ≤ y := by nlinarith [hy.1]
    have hy2 : y < cumMass M (k + 1) := by rw [cumMass_succ]; nlinarith [hy.2]
    simp only [pwMassRecon, massCellIndex_eq_of_mem_Ico hM hy1 hy2]
  rw [intervalIntegral.integral_congr_uIoo hcongr_uIoo]
  have hMkne : M k ≠ 0 := hM.ne_zero k
  have hcomp := intervalIntegral.integral_comp_div_sub (f := (subgrid m k).eval)
    (a := cumMass M k + c1 * M k) (b := cumMass M k + c2 * M k) hMkne (cumMass M k / M k)
  have heq_fn : (fun x ↦ (subgrid m k).eval (x / M k - cumMass M k / M k)) =
      fun x ↦ (subgrid m k).eval ((x - cumMass M k) / M k) := by ext x; congr 1; ring
  have ha : (cumMass M k + c1 * M k) / M k - cumMass M k / M k = c1 := by field_simp [hMkne]; ring
  have hb : (cumMass M k + c2 * M k) / M k - cumMass M k / M k = c2 := by field_simp [hMkne]; ring
  rw [heq_fn, ha, hb, smul_eq_mul] at hcomp; exact hcomp

private lemma pwMassRecon_integral_cell (subgrid : SubgridScheme)
    (havg : IsCellAvgSubgrid subgrid) (m M : ℤ → ℝ) (hM : IsUniformlyPositive M) (k : ℤ) :
    ∫ y in cumMass M k..cumMass M (k + 1), pwMassRecon subgrid m M hM y = m k * M k := by
  have h1 : cumMass M k = cumMass M k + 0 * M k := by ring
  have h2 : cumMass M (k + 1) = cumMass M k + 1 * M k := by rw [cumMass_succ]; ring
  rw [h1, h2, pwMassRecon_integral_subinterval subgrid m M hM k le_rfl zero_le_one le_rfl,
    havg m k]; ring

private lemma pwMassRecon_integral_sum_pos (subgrid : SubgridScheme)
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    (m M : ℤ → ℝ) (hM : IsUniformlyPositive M)
    {mMin mMax : ℝ} (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax) (i : ℤ) (N : ℕ) :
    ∫ y in cumMass M (i + 1 - (N : ℤ))..cumMass M (i + 1), pwMassRecon subgrid m M hM y =
      ∑ j ∈ Finset.range N, m (i - (j : ℤ)) * M (i - (j : ℤ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : i + 1 - (n : ℤ) = (i + 1 - ((n + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm
        (cumMass M (i + 1 - ((n + 1 : ℕ) : ℤ))) (cumMass M (i + 1 - (n : ℤ))))
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm
        (cumMass M (i + 1 - (n : ℤ))) (cumMass M (i + 1)))
    rw [← hadj, ih]
    conv_lhs =>
      arg 1
      rw [hstep, pwMassRecon_integral_cell subgrid havg m M hM (i + 1 - ((n + 1 : ℕ) : ℤ))]
    have hidx : i + 1 - ((n + 1 : ℕ) : ℤ) = i - (n : ℤ) := by push_cast; ring
    rw [hidx, Finset.sum_range_succ]; ring

private lemma pwMassRecon_integral_sum_neg (subgrid : SubgridScheme)
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    (m M : ℤ → ℝ) (hM : IsUniformlyPositive M)
    {mMin mMax : ℝ} (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax) (i : ℤ) (N : ℕ) :
    ∫ y in cumMass M (i + 1)..cumMass M (i + 1 + (N : ℤ)), pwMassRecon subgrid m M hM y =
      ∑ j ∈ Finset.range N, m (i + 1 + (j : ℤ)) * M (i + 1 + (j : ℤ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : i + 1 + ((n + 1 : ℕ) : ℤ) = (i + 1 + (n : ℤ)) + 1 := by push_cast; ring
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm
        (cumMass M (i + 1)) (cumMass M (i + 1 + (n : ℤ))))
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm
        (cumMass M (i + 1 + (n : ℤ))) (cumMass M (i + 1 + ((n + 1 : ℕ) : ℤ))))
    rw [← hadj, ih]
    conv_lhs => arg 2; rw [hstep, pwMassRecon_integral_cell subgrid havg m M hM (i + 1 + (n : ℤ))]
    rw [Finset.sum_range_succ]

private lemma pwMassRecon_flux_eq_integral (subgrid : SubgridScheme)
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    (m F S M : ℤ → ℝ) (dt : ℝ) (i : ℤ) (hM : IsUniformlyPositive M)
    (hS : 0 < S i) (hdt : 0 < dt)
    {mMin mMax : ℝ} (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax) :
    S i * dt * ffslFlux1D subgrid m F S dt M i =
      ∫ y in (cumMass M (i + 1) - F i * S i * dt)..(cumMass M (i + 1)),
        pwMassRecon subgrid m M hM y := by
  rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def]; dsimp only
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  by_cases hFi : 0 ≤ F i
  · rw [ite_eq_left hFi, ite_eq_left hFi]
    set cInt := intCourant F S dt M i; set cFrac := fracCourant F S dt M i; set N := cInt.natAbs
    have hcInt_eq : cInt = (N : ℤ) := by simp only [cInt, N, intCourant_def, ite_eq_left hFi]; simp
    have hcFrac_bounds := fracCourant_range_of_nonneg hM hS hdt hFi
    have hsplit_pt : cumMass M (i + 1) - F i * S i * dt =
        cumMass M (i - cInt) + (1 - cFrac) * M (i - cInt) := by
      have hsucc : cumMass M (i + 1 - cInt) = cumMass M (i - cInt) + M (i - cInt) := by
        have h1 : i + 1 - cInt = (i - cInt) + 1 := by ring
        rw [h1, cumMass_succ]
      have hsub : cumMass M (i + 1) - cumMass M (i + 1 - cInt) =
          ∑ j ∈ Finset.range N, M (i - (j : ℤ)) := by rw [hcInt_eq, cumMass_sub_cumMass_pos]
      have hfw : fracWind F S dt M i * (S i * dt) =
          F i * S i * dt - ∑ j ∈ Finset.range N, M (i - (j : ℤ)) := by
        rw [fracWind_def, ite_eq_left hFi]; simp only [N, cInt]; field_simp [hSdt.ne']
      have hfrac : cFrac * M (i - cInt) = fracWind F S dt M i * (S i * dt) := by
        simp only [cFrac, cInt, fracCourant_def, ite_eq_left hFi]; field_simp [hM.ne_zero _]
      linarith
    have hint1 : S i * dt *
        ((∑ j ∈ Finset.range N, m (i - (j : ℤ)) * M (i - (j : ℤ))) / (S i * dt)) =
        ∫ y in cumMass M (i + 1 - cInt)..cumMass M (i + 1), pwMassRecon subgrid m M hM y := by
      rw [mul_div_cancel₀ _ hSdt.ne', hcInt_eq]
      exact (pwMassRecon_integral_sum_pos subgrid havg hrange m M hM hm i N).symm
    have hint2 : S i * dt * ((M (i - cInt) / (S i * dt)) *
          ∫ ξ in (1 - cFrac)..1, (subgrid m (i - cInt)).eval ξ) =
        ∫ y in (cumMass M (i + 1) - F i * S i * dt)..cumMass M (i + 1 - cInt),
          pwMassRecon subgrid m M hM y := by
      have hM_mul : S i * dt * ((M (i - cInt) / (S i * dt)) *
          ∫ ξ in (1 - cFrac)..1, (subgrid m (i - cInt)).eval ξ) =
          M (i - cInt) * ∫ ξ in (1 - cFrac)..1, (subgrid m (i - cInt)).eval ξ := by
        field_simp [hSdt.ne']
      rw [hM_mul, hsplit_pt]
      have hsucc : cumMass M (i + 1 - cInt) = cumMass M (i - cInt) + 1 * M (i - cInt) := by
        have h1 : i + 1 - cInt = (i - cInt) + 1 := by ring
        rw [h1, cumMass_succ, one_mul]
      rw [hsucc]
      exact (pwMassRecon_integral_subinterval subgrid m M hM (i - cInt)
        (sub_nonneg.mpr hcFrac_bounds.2.le) (by linarith [hcFrac_bounds.1]) le_rfl).symm
    rw [mul_add, hint2, hint1, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm _ _)
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm _ _)]
  · have hFi' : F i < 0 := not_le.mp hFi
    rw [ite_eq_right hFi, ite_eq_right hFi]
    set cInt := intCourant F S dt M i
    set cFrac := fracCourant F S dt M i
    set N := cInt.natAbs
    have hcInt_eq : cInt = -(N : ℤ) := by
      simp only [cInt, N, intCourant_def, ite_eq_right hFi]; simp
    have hcFrac_bounds := fracCourant_range_of_neg hM hS hdt hFi'
    have hsplit_pt : cumMass M (i + 1) - F i * S i * dt =
        cumMass M (i + 1 - cInt) + |cFrac| * M (i + 1 - cInt) := by
      have hsub : cumMass M (i + 1 - cInt) - cumMass M (i + 1) =
          ∑ j ∈ Finset.range N, M (i + 1 + (j : ℤ)) := by
        rw [hcInt_eq, sub_neg_eq_add, cumMass_sub_cumMass_neg]
      have hfw : fracWind F S dt M i * (S i * dt) =
          F i * S i * dt + ∑ j ∈ Finset.range N, M (i + 1 + (j : ℤ)) := by
        rw [fracWind_def, ite_eq_right hFi]; simp only [N, cInt]; field_simp [hSdt.ne']
      have hfrac : cFrac * M (i + 1 - cInt) = fracWind F S dt M i * (S i * dt) := by
        simp only [cFrac, cInt, fracCourant_def, ite_eq_right hFi]; field_simp [hM.ne_zero _]
      rw [abs_of_nonpos hcFrac_bounds.2]; linarith
    have hint1 : S i * dt *
        (-(∑ j ∈ Finset.range N, m (i + 1 + (j : ℤ)) * M (i + 1 + (j : ℤ))) / (S i * dt)) =
        ∫ y in cumMass M (i + 1 - cInt)..cumMass M (i + 1), pwMassRecon subgrid m M hM y := by
      have heq : S i * dt * (-(∑ j ∈ Finset.range N, m (i + 1 + (j : ℤ)) * M (i + 1 + (j : ℤ))) /
          (S i * dt)) = -(∑ j ∈ Finset.range N, m (i + 1 + (j : ℤ)) * M (i + 1 + (j : ℤ))) := by
        field_simp [hSdt.ne']
      rw [heq, hcInt_eq, sub_neg_eq_add, intervalIntegral.integral_symm,
        pwMassRecon_integral_sum_neg subgrid havg hrange m M hM hm i N]
    have hint2 : S i * dt * (-(M (i + 1 - cInt) / (S i * dt)) *
          ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid m (i + 1 - cInt)).eval ξ) =
        ∫ y in (cumMass M (i + 1) - F i * S i * dt)..cumMass M (i + 1 - cInt),
          pwMassRecon subgrid m M hM y := by
      have hM_mul : S i * dt * (-(M (i + 1 - cInt) / (S i * dt)) *
          ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid m (i + 1 - cInt)).eval ξ) =
          -(M (i + 1 - cInt) * ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid m (i + 1 - cInt)).eval ξ) := by
        field_simp [hSdt.ne']
      rw [hM_mul, hsplit_pt]
      have h0 : cumMass M (i + 1 - cInt) =
          cumMass M (i + 1 - cInt) + 0 * M (i + 1 - cInt) := by ring
      have hcFrac_le1 : |cFrac| ≤ 1 := by
        rw [abs_of_nonpos hcFrac_bounds.2]; linarith [hcFrac_bounds.1]
      have hsub_eq := pwMassRecon_integral_subinterval subgrid m M hM (i + 1 - cInt)
        le_rfl (abs_nonneg cFrac) hcFrac_le1
      rw [← h0] at hsub_eq
      rw [← hsub_eq, intervalIntegral.integral_symm, neg_neg]
    rw [mul_add, hint2, hint1, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm _ _)
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm _ _)]

/-- Arbitrary-Courant 1D monotonicity theorem for conservative tracer transport: for any
cell-average-preserving, range-bounded subgrid scheme (including `ppmLimitedSubgrid` and
`upwindSubgrid`), any positive dry mass field `M k = ρ k * V k`, any time step `dt > 0`, and any
Courant number, if `mMin ≤ m k ≤ mMax` everywhere and the updated density `ρ^{n+1}_i > 0`, then
`mMin ≤ m^{n+1}_i ≤ mMax`. -/
theorem tracerMixStep1D_mem_Icc {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {ρ m F S V : ℤ → ℝ} {dt : ℝ} {i : ℤ} {mMin mMax : ℝ}
    (hM : IsUniformlyPositive (fun k ↦ ρ k * V k))
    (hVi : 0 < V i) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax)
    (hρNext : 0 < ρ i - dt * div1D F S V i) :
    mMin ≤ tracerMixStep1D subgrid ρ m F S dt V i ∧
      tracerMixStep1D subgrid ρ m F S dt V i ≤ mMax := by
  set M : ℤ → ℝ := fun k ↦ ρ k * V k
  set ρNext := ρ i - dt * div1D F S V i
  set xL := cumMass M i - F (i - 1) * S (i - 1) * dt
  set xR := cumMass M (i + 1) - F i * S i * dt
  have hVi_ne : V i ≠ 0 := hVi.ne'
  have hMi_eq : cumMass M (i + 1) - cumMass M i = ρ i * V i := by
    rw [cumMass_succ]; simp only [M]; ring
  have hx_diff : xR - xL = V i * ρNext := by
    dsimp only [xR, xL, ρNext]; rw [div1D_def]
    have hdiv_cancel : V i * ((F i * S i - F (i - 1) * S (i - 1)) / V i) =
        F i * S i - F (i - 1) * S (i - 1) := mul_div_cancel₀ _ hVi_ne
    have hmul : V i * (ρ i - dt * ((F i * S i - F (i - 1) * S (i - 1)) / V i)) =
        V i * ρ i - dt * (V i * ((F i * S i - F (i - 1) * S (i - 1)) / V i)) := by ring
    rw [hmul, hdiv_cancel]; linarith [hMi_eq]
  have hx_le : xL ≤ xR := by have hpos : 0 < V i * ρNext := mul_pos hVi hρNext; linarith
  have hmass_int : V i * tracerMassStep1D subgrid ρ m F S dt V i =
      ∫ y in xL..xR, pwMassRecon subgrid m M hM y := by
    have hV_tracer : V i * tracerMassStep1D subgrid ρ m F S dt V i =
        m i * M i - (S i * dt * ffslFlux1D subgrid m F S dt M i -
          S (i - 1) * dt * ffslFlux1D subgrid m F S dt M (i - 1)) := by
      rw [tracerMassStep1D_def, div1D_def]
      set qf := ffslFlux1D subgrid m F S dt M
      have hdiv_cancel : V i * ((qf i * S i - qf (i - 1) * S (i - 1)) / V i) =
          qf i * S i - qf (i - 1) * S (i - 1) := mul_div_cancel₀ _ hVi_ne
      have hmul : V i * (ρ i * m i - dt * ((qf i * S i - qf (i - 1) * S (i - 1)) / V i)) =
          V i * (ρ i * m i) - dt * (V i * ((qf i * S i - qf (i - 1) * S (i - 1)) / V i)) := by ring
      change V i * (ρ i * m i - dt * ((qf i * S i - qf (i - 1) * S (i - 1)) / V i)) = _
      rw [hmul, hdiv_cancel]; simp only [M]; ring
    have hcell : m i * M i = ∫ y in cumMass M i..cumMass M (i + 1),
        pwMassRecon subgrid m M hM y :=
      (pwMassRecon_integral_cell subgrid havg m M hM i).symm
    have hfl_i := pwMassRecon_flux_eq_integral subgrid havg hrange m F S M dt i hM (hS i) hdt hm
    have hfl_im1 : S (i - 1) * dt * ffslFlux1D subgrid m F S dt M (i - 1) =
        ∫ y in xL..cumMass M i, pwMassRecon subgrid m M hM y := by
      have heq := pwMassRecon_flux_eq_integral subgrid havg hrange m F S M dt (i - 1) hM
        (hS (i - 1)) hdt hm
      have h1 : (i - 1) + 1 = i := by ring
      rw [h1] at heq; exact heq
    rw [hV_tracer, hcell, hfl_i, hfl_im1]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm xL (cumMass M i))
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm (cumMass M i) (cumMass M (i + 1)))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm xL xR)
      (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm xR (cumMass M (i + 1)))
    linarith
  have hint_lb : (xR - xL) * mMin ≤ ∫ y in xL..xR, pwMassRecon subgrid m M hM y := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hx_le intervalIntegrable_const
        (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm xL xR)
        fun y _ ↦ (pwMassRecon_mem_Icc subgrid hrange m M hM hm y).1
  have hint_ub : ∫ y in xL..xR, pwMassRecon subgrid m M hM y ≤ (xR - xL) * mMax := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hx_le
        (pwMassRecon_intervalIntegrable subgrid hrange m M hM hm xL xR) intervalIntegrable_const
        fun y _ ↦ (pwMassRecon_mem_Icc subgrid hrange m M hM hm y).2
  have hVρ_pos : 0 < V i * ρNext := mul_pos hVi hρNext
  have hmix : tracerMixStep1D subgrid ρ m F S dt V i =
      (V i * tracerMassStep1D subgrid ρ m F S dt V i) / (V i * ρNext) := by
    rw [tracerMixStep1D_def]
    change tracerMassStep1D subgrid ρ m F S dt V i / ρNext =
      (V i * tracerMassStep1D subgrid ρ m F S dt V i) / (V i * ρNext)
    field_simp [hVi_ne]
  rw [hmix, hmass_int]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hVρ_pos, mul_comm mMin (V i * ρNext), ← hx_diff]; exact hint_lb
  · rw [div_le_iff₀ hVρ_pos, mul_comm mMax (V i * ρNext), ← hx_diff]; exact hint_ub

/-- Arbitrary-Courant 1D monotonicity theorem specialized to `ppmLimitedSubgrid`. -/
theorem tracerMixStep1D_ppmLimited_mem_Icc {ρ m F S V : ℤ → ℝ} {dt : ℝ} {i : ℤ}
    {mMin mMax : ℝ} (hM : IsUniformlyPositive (fun k ↦ ρ k * V k))
    (hVi : 0 < V i) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hm : ∀ k : ℤ, mMin ≤ m k ∧ m k ≤ mMax)
    (hρNext : 0 < ρ i - dt * div1D F S V i) :
    mMin ≤ tracerMixStep1D ppmLimitedSubgrid ρ m F S dt V i ∧
      tracerMixStep1D ppmLimitedSubgrid ρ m F S dt V i ≤ mMax :=
  tracerMixStep1D_mem_Icc isCellAvgSubgrid_ppmLimited isRangeBoundedSubgrid_ppmLimited
    hM hVi hS hdt hm hρNext

/-- Arbitrary-Courant 1D positivity preservation for any cell-average-preserving, range-bounded
subgrid scheme when `m` is globally bounded above and non-negative. -/
theorem tracerMixStep1D_nonneg {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {ρ m F S V : ℤ → ℝ} {dt : ℝ} {i : ℤ} {mMax : ℝ}
    (hM : IsUniformlyPositive (fun k ↦ ρ k * V k))
    (hVi : 0 < V i) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hm : ∀ k : ℤ, 0 ≤ m k ∧ m k ≤ mMax)
    (hρNext : 0 < ρ i - dt * div1D F S V i) :
    0 ≤ tracerMixStep1D subgrid ρ m F S dt V i :=
  (tracerMixStep1D_mem_Icc havg hrange hM hVi hS hdt hm hρNext).1

/-- Arbitrary-Courant 1D positivity preservation specialized to `ppmLimitedSubgrid` without
requiring a global upper bound on `m` (by localizing `m` inside the finite stencil covering the
departure interval). -/
theorem tracerMixStep1D_ppmLimited_nonneg {ρ m F S V : ℤ → ℝ} {dt : ℝ} {i : ℤ}
    (hM : IsUniformlyPositive (fun k ↦ ρ k * V k))
    (hVi : 0 < V i) (hS : ∀ k : ℤ, 0 < S k) (hdt : 0 < dt)
    (hm : ∀ k : ℤ, 0 ≤ m k)
    (hρNext : 0 < ρ i - dt * div1D F S V i) :
    0 ≤ tracerMixStep1D ppmLimitedSubgrid ρ m F S dt V i := by
  classical
  let M : ℤ → ℝ := fun k ↦ ρ k * V k
  let cMax := max (intCourant F S dt M i).natAbs (intCourant F S dt M (i - 1)).natAbs + 3
  let K : ℤ := (cMax : ℤ)
  let s := Finset.Icc (i - K) (i + K)
  have hsne : s.Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let mMax := s.sup' hsne m
  let mCut : ℤ → ℝ := fun k ↦ if k ∈ s then m k else 0
  have hmCut : ∀ k : ℤ, 0 ≤ mCut k ∧ mCut k ≤ mMax := by
    intro k
    by_cases hk : k ∈ s
    · exact ⟨by simp [mCut, hk, hm k], by simpa [mCut, hk] using Finset.le_sup' m hk⟩
    · have hi_mem : i ∈ s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hmMax_nonneg : 0 ≤ mMax := le_trans (hm i) (Finset.le_sup' m hi_mem)
      simp [mCut, hk, hmMax_nonneg]
  have hmCut_eq : ∀ k : ℤ, i - K ≤ k → k ≤ i + K → mCut k = m k := by
    intro k hk1 hk2; exact ite_eq_left (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  have hsub_eq : ∀ {j : ℤ}, i - (K - 2) ≤ j → j ≤ i + (K - 2) →
      ppmLimitedSubgrid mCut j = ppmLimitedSubgrid m j := by
    intro j hj1 hj2
    have h4 : ∀ r : ℤ, i - (K - 1) ≤ r → r ≤ i + (K - 2) →
        ppmFacetInterp4 mCut r = ppmFacetInterp4 m r := by
      intro r hr1 hr2
      simp only [ppmFacetInterp4_def]
      rw [hmCut_eq (r - 1) (by omega) (by omega), hmCut_eq r (by omega) (by omega),
        hmCut_eq (r + 1) (by omega) (by omega), hmCut_eq (r + 2) (by omega) (by omega)]
    rw [ppmLimitedSubgrid_def, ppmLimitedSubgrid_def,
      hmCut_eq (j - 1) (by omega) (by omega), hmCut_eq j (by omega) (by omega),
      hmCut_eq (j + 1) (by omega) (by omega), h4 (j - 1) (by omega) (by omega),
      h4 j (by omega) (by omega)]
  have hflux_eq_at : ∀ {p : ℤ}, (p = i ∨ p = i - 1) →
      ffslFlux1D ppmLimitedSubgrid mCut F S dt M p = ffslFlux1D ppmLimitedSubgrid m F S dt M p := by
    intro p hp
    have hN_le : (intCourant F S dt M p).natAbs ≤ cMax - 3 := by rcases hp with rfl | rfl <;> omega
    rw [ffslFlux1D_def, ffslFlux1D_def, ffslIntFlux_def, ffslIntFlux_def,
      ffslFracFlux_def, ffslFracFlux_def]; dsimp only
    by_cases hFp : 0 ≤ F p
    · rw [ite_eq_left hFp, ite_eq_left hFp, ite_eq_left hFp, ite_eq_left hFp]
      have hcInt : (intCourant F S dt M p : ℤ) = ((intCourant F S dt M p).natAbs : ℤ) := by
        simp [intCourant_def, hFp]
      have hsum : ∑ j ∈ Finset.range (intCourant F S dt M p).natAbs,
          mCut (p - (j : ℤ)) * M (p - (j : ℤ)) =
          ∑ j ∈ Finset.range (intCourant F S dt M p).natAbs, m (p - (j : ℤ)) * M (p - (j : ℤ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj
        rw [hmCut_eq (p - (j : ℤ)) (by rcases hp with rfl | rfl <;> omega)
          (by rcases hp with rfl | rfl <;> omega)]
      have hdep_sub : ppmLimitedSubgrid mCut (p - intCourant F S dt M p) =
          ppmLimitedSubgrid m (p - intCourant F S dt M p) := by
        apply hsub_eq <;> rcases hp with rfl | rfl <;> omega
      rw [hsum, hdep_sub]
    · rw [ite_eq_right hFp, ite_eq_right hFp, ite_eq_right hFp, ite_eq_right hFp]
      have hcInt : (intCourant F S dt M p : ℤ) = -((intCourant F S dt M p).natAbs : ℤ) := by
        simp [intCourant_def, hFp]
      have hsum : ∑ j ∈ Finset.range (intCourant F S dt M p).natAbs,
          mCut (p + 1 + (j : ℤ)) * M (p + 1 + (j : ℤ)) =
          ∑ j ∈ Finset.range (intCourant F S dt M p).natAbs,
            m (p + 1 + (j : ℤ)) * M (p + 1 + (j : ℤ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj
        rw [hmCut_eq (p + 1 + (j : ℤ)) (by rcases hp with rfl | rfl <;> omega)
          (by rcases hp with rfl | rfl <;> omega)]
      have hdep_sub : ppmLimitedSubgrid mCut (p + 1 - intCourant F S dt M p) =
          ppmLimitedSubgrid m (p + 1 - intCourant F S dt M p) := by
        apply hsub_eq <;> rcases hp with rfl | rfl <;> omega
      rw [hsum, hdep_sub]
  have hmix_eq : tracerMixStep1D ppmLimitedSubgrid ρ mCut F S dt V i =
      tracerMixStep1D ppmLimitedSubgrid ρ m F S dt V i := by
    rw [tracerMixStep1D_def, tracerMixStep1D_def, tracerMassStep1D_def, tracerMassStep1D_def,
      hmCut_eq i (by omega) (by omega), div1D_congr
        (hflux_eq_at (Or.inl rfl)) (hflux_eq_at (Or.inr rfl)) rfl rfl rfl]
  rw [← hmix_eq]
  exact (tracerMixStep1D_ppmLimited_mem_Icc hM hVi hS hdt hmCut hρNext).1

end OneDSchemes

end Papers.arxiv_2405_20006
