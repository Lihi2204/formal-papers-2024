module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.MonodromyPropagator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal Monodromy Trace Asymptotics, Near-Zero Bounds, and Resonant Integrals

Exact `sl(2, ℝ)` autonomous propagator `\widehat{\Psi}_0`, interaction-picture Dyson expansion
(`\widehat{N}_1`), universal master trace formula (`monodromyNormal_trace_master`), repaired
near-zero trace bound (`lem_trace_fondamental_matrix_near_zero`), exact `k = 1, 2` resonant
integrals (`hatN1_limit_one`, `hatN1_limit_two`), and tight numerical determinant enclosures
(`hatN1ResCoeff1_sq_bounds`, `hatN1ResCoeff2_sq_bounds`) for `arXiv:2405.14593v1` (compiled
`Averaged.tex`, Section 5.2.3).

## Main declarations

* `hatPsi0`, `hatN1`, `offDiagScale`: autonomous `sl(2, ℝ)` propagator, first-order interaction
  Dyson integral, and trace-offset scale `\mathbf{L}`.
* `hatPsi0_eq_of_pos`, `hatPsi0_eq_of_neg`, `hatPsi0_eq_of_zero`, `hatPsi0_trace_of_pos`,
  `hatPsi0_trace_of_neg`, `hatPsi0_trace_of_zero`: closed-form hyperbolic/elliptic/parabolic
  solutions and traces.
* `interaction_monodromy_approx`, `monodromyNormal_trace_master`,
  `monodromyNormal_trace_global_bound`, `lem_trace_fondamental_matrix_near_zero`: interaction
  expansion, universal `O(\mathrm{offDiagScale}\,\delta^2 + \delta^3)` trace formula, and
  near-`k = 0` trace estimate.
* `hatN1ResCoeff1`, `hatN1ResCoeff2`, `hatN1Limit`, `hatN1_limit_one`, `hatN1_limit_two`,
  `hatN1ResCoeff1_sq_bounds`, `hatN1ResCoeff2_sq_bounds`: resonant Dyson integrals and exact
  determinant enclosures at `k = 1, 2`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 5.2.3
  (`lem:trace_fondamental_matrix`).

## Formalization notes

- Lemma `\ref{lem:trace_fondamental_matrix}` claims
  `|\mathrm{tr}(\Psi(\mathcal{T})) - \mathrm{tr}(\widehat{\Psi}_0(\widehat{\mathcal{T}}))| \le`
  `C (\mathbf{L} \delta^2 + \delta^3)` globally, omitting the second-order `O(\delta^2)`
  diagonal term `-(1/2)\,\mathrm{tr}(\widehat{\Psi}_0)\,\delta^2 \det(\widehat{N}_1)`. Near
  `k = 0`, the bound holds (`lem_trace_fondamental_matrix_near_zero`); the `k = 1, 2` resonant
  splitting counterexamples are proved in `MonodromyResonantSplitting`.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Section 3: Exact `sl(2, ℝ)` Propagator `hatPsi0` and Master Trace Formula -/

/-- Exact fundamental matrix `\widehat{\Psi}_0(s; \sigma, \delta)` of the autonomous linear
system `\zeta' = \mathbf{X}(\sigma; \delta)\zeta` with `\widehat{\Psi}_0(0) = I`. -/
noncomputable def hatPsi0 (σ d s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ hatX0 σ d) s

/-- First-order interaction-picture Dyson integral `\widehat{N}_1(s_0, \delta, T)`. -/
noncomputable def hatN1 (s0 d T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ u in (0 : ℝ)..T,
    (hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ * hatBFull s0 d u * hatPsi0 (sigma0OfInit s0 d) d u

/-- Distance of `\widehat{\Psi}_0(\sigma, \delta, T)` from its scalar part
`(\mathrm{tr}\,\widehat{\Psi}_0 / 2) I`. -/
noncomputable def offDiagScale (σ d T : ℝ) : ℝ :=
  ‖hatPsi0 σ d T - ((hatPsi0 σ d T).trace / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖

lemma hatPsi0_def (σ d s : ℝ) :
    hatPsi0 σ d s = TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ hatX0 σ d) s := by rfl

lemma hatN1_def (s0 d T : ℝ) :
    hatN1 s0 d T = ∫ u in (0 : ℝ)..T,
      (hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ * hatBFull s0 d u *
        hatPsi0 (sigma0OfInit s0 d) d u := by rfl

lemma offDiagScale_def (σ d T : ℝ) :
    offDiagScale σ d T =
      ‖hatPsi0 σ d T - ((hatPsi0 σ d T).trace / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  rfl

lemma hatPsi0_zero (σ d : ℝ) : hatPsi0 σ d 0 = 1 := by
  rw [hatPsi0_def, TauCeti.dysonSeriesLeft_zero]

lemma hatPsi0_det (σ d s : ℝ) : (hatPsi0 σ d s).det = 1 := by
  rw [hatPsi0_def]
  exact TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero continuous_const
    (by simp [hatX0_trace])

lemma hatPsi0_mul_add (σ d u v : ℝ) :
    hatPsi0 σ d u * hatPsi0 σ d v = hatPsi0 σ d (u + v) := by
  rw [hatPsi0_def, hatPsi0_def, hatPsi0_def, TauCeti.dysonSeriesLeft_const,
    TauCeti.dysonSeriesLeft_const, TauCeti.dysonSeriesLeft_const,
    ← NormedSpace.exp_add_of_commute ((Commute.refl (hatX0 σ d)).smul_left u |>.smul_right v),
    ← add_smul]

lemma hatPsi0_comm (σ d u v : ℝ) :
    hatPsi0 σ d u * hatPsi0 σ d v = hatPsi0 σ d v * hatPsi0 σ d u := by
  rw [hatPsi0_mul_add, hatPsi0_mul_add, add_comm]

lemma hatPsi0_inv (σ d s : ℝ) : (hatPsi0 σ d s)⁻¹ = hatPsi0 σ d (-s) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hatPsi0_mul_add, add_neg_cancel, hatPsi0_zero]

/-- Exact closed form of `hatPsi0` in the hyperbolic regime `0 < hatMcal σ d`. -/
theorem hatPsi0_eq_of_pos {σ d : ℝ} (hm : 0 < hatMcal σ d) (s : ℝ) :
    let w := Real.sqrt (hatMcal σ d)
    hatPsi0 σ d s = Real.cosh (w * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (Real.sinh (w * s) / w) • hatX0 σ d := by
  intro w; have hw : 0 < w := Real.sqrt_pos.mpr hm
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Real.cosh (w * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh (w * t) / w) • hatX0 σ d
  have hYd (t : ℝ) : HasDerivAt Y (hatX0 σ d * Y t) t := by
    have hl : HasDerivAt (fun x : ℝ ↦ w * x) w t := by simpa using (hasDerivAt_id' t).const_mul w
    refine (((((Real.hasDerivAt_cosh _).comp t hl).smul_const 1).add
      ((((Real.hasDerivAt_sinh _).comp t hl).div_const w).smul_const (hatX0 σ d)))).congr_deriv ?_
    dsimp [Y]; rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, ← sq, hatX0_sq, smul_smul,
      ← Real.sq_sqrt hm.le, show Real.sinh (w * t) / w * w ^ 2 = Real.sinh (w * t) * w by
        field_simp [hw.ne'], show Real.cosh (w * t) * w / w = Real.cosh (w * t) by
        field_simp [hw.ne'], add_comm]
  have hu := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ hatX0 σ d) continuous_const hYd s
  rw [show Y 0 = 1 by simp [Y], mul_one] at hu; rw [hatPsi0_def]; exact hu.symm

/-- Exact closed form of `hatPsi0` in the elliptic regime `hatMcal σ d < 0`. -/
theorem hatPsi0_eq_of_neg {σ d : ℝ} (hm : hatMcal σ d < 0) (s : ℝ) :
    let w := Real.sqrt (-hatMcal σ d)
    hatPsi0 σ d s = Real.cos (w * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (Real.sin (w * s) / w) • hatX0 σ d := by
  intro w; have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Real.cos (w * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sin (w * t) / w) • hatX0 σ d
  have hYd (t : ℝ) : HasDerivAt Y (hatX0 σ d * Y t) t := by
    have hl : HasDerivAt (fun x : ℝ ↦ w * x) w t := by simpa using (hasDerivAt_id' t).const_mul w
    refine (((((Real.hasDerivAt_cos _).comp t hl).smul_const 1).add
      ((((Real.hasDerivAt_sin _).comp t hl).div_const w).smul_const (hatX0 σ d)))).congr_deriv ?_
    dsimp [Y]; rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, ← sq, hatX0_sq, smul_smul,
      show hatMcal σ d = -(w ^ 2) by linarith [Real.sq_sqrt (by linarith : 0 ≤ -hatMcal σ d)],
      show Real.sin (w * t) / w * -(w ^ 2) = -Real.sin (w * t) * w by field_simp [hw.ne'],
      show Real.cos (w * t) * w / w = Real.cos (w * t) by field_simp [hw.ne'], add_comm]
  have hu := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ hatX0 σ d) continuous_const hYd s
  rw [show Y 0 = 1 by simp [Y], mul_one] at hu; rw [hatPsi0_def]; exact hu.symm

/-- Exact closed form of `hatPsi0` in the parabolic regime `hatMcal σ d = 0`. -/
theorem hatPsi0_eq_of_zero {σ d : ℝ} (hm : hatMcal σ d = 0) (s : ℝ) :
    hatPsi0 σ d s = (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • hatX0 σ d := by
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ 1 + t • hatX0 σ d
  have hYd (t : ℝ) : HasDerivAt Y (hatX0 σ d * Y t) t := by
    refine ((hasDerivAt_const t _).add ((hasDerivAt_id' t).smul_const (hatX0 σ d))).congr_deriv ?_
    dsimp [Y]; rw [mul_add, mul_one, Matrix.mul_smul, ← sq, hatX0_sq, hm]; simp
  have hu := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ hatX0 σ d) continuous_const hYd s
  rw [show Y 0 = 1 by simp [Y], mul_one] at hu; rw [hatPsi0_def]; exact hu.symm

/-- Trace formula for `hatPsi0` in the hyperbolic regime. -/
theorem hatPsi0_trace_of_pos {σ d : ℝ} (hm : 0 < hatMcal σ d) (s : ℝ) :
    (hatPsi0 σ d s).trace = 2 * Real.cosh (Real.sqrt (hatMcal σ d) * s) := by
  rw [hatPsi0_eq_of_pos hm s, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    hatX0_trace, smul_zero, add_zero, Matrix.trace_one, Fintype.card_fin]; simp [mul_comm]

/-- Trace formula for `hatPsi0` in the elliptic regime. -/
theorem hatPsi0_trace_of_neg {σ d : ℝ} (hm : hatMcal σ d < 0) (s : ℝ) :
    (hatPsi0 σ d s).trace = 2 * Real.cos (Real.sqrt (-hatMcal σ d) * s) := by
  rw [hatPsi0_eq_of_neg hm s, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    hatX0_trace, smul_zero, add_zero, Matrix.trace_one, Fintype.card_fin]; simp [mul_comm]

/-- Trace formula for `hatPsi0` in the parabolic regime. -/
theorem hatPsi0_trace_of_zero {σ d : ℝ} (hm : hatMcal σ d = 0) (s : ℝ) :
    (hatPsi0 σ d s).trace = 2 := by
  rw [hatPsi0_eq_of_zero hm s, Matrix.trace_add, Matrix.trace_smul, hatX0_trace, smul_zero,
    add_zero, Matrix.trace_one, Fintype.card_fin]; norm_num

lemma continuous_hatPsi0 (σ d : ℝ) : Continuous (hatPsi0 σ d) :=
  TauCeti.continuous_dysonSeriesLeft continuous_const

lemma continuous_hatPsi0_inv (σ d : ℝ) : Continuous (fun u ↦ (hatPsi0 σ d u)⁻¹) := by
  simp_rw [hatPsi0_inv]; exact (continuous_hatPsi0 σ d).comp continuous_neg

/-- The first-order interaction-picture Dyson integral `hatN1` is identically traceless. -/
theorem hatN1_trace (s0 d T : ℝ) : (hatN1 s0 d T).trace = 0 := by
  rw [hatN1_def]
  have hc : Continuous fun u ↦ (hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ * hatBFull s0 d u *
      hatPsi0 (sigma0OfInit s0 d) d u :=
    ((continuous_hatPsi0_inv _ _).mul (continuous_hatBFull s0 d)).mul (continuous_hatPsi0 _ _)
  rw [integral_finTwo_trace hc.continuousOn]
  have htr (u : ℝ) : ((hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ * hatBFull s0 d u *
      hatPsi0 (sigma0OfInit s0 d) d u).trace = 0 := by
    rw [Matrix.trace_mul_cycle,
      Matrix.mul_nonsing_inv _ (by rw [hatPsi0_det]; exact isUnit_one), one_mul, hatBFull_trace]
  simp [htr]

/-- Trace identity relating `hatPsi0 * hatN1` to the plain integral of `hatBFull`. -/
theorem trace_hatPsi0_mul_hatN1 (s0 d T : ℝ) :
    let σ0 := sigma0OfInit s0 d
    (hatPsi0 σ0 d T * hatN1 s0 d T).trace =
      ((hatPsi0 σ0 d T - ((hatPsi0 σ0 d T).trace / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ∫ u in (0 : ℝ)..T, hatBFull s0 d u).trace := by
  intro σ0; set Pa := hatPsi0 σ0 d T
  have hcN : Continuous fun u ↦ (hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u :=
    ((continuous_hatPsi0_inv σ0 d).mul (continuous_hatBFull s0 d)).mul (continuous_hatPsi0 σ0 d)
  let Lm := ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) Pa
  have hPa : Pa * hatN1 s0 d T =
      ∫ u in (0 : ℝ)..T, Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) := by
    rw [hatN1_def]; exact (Lm.intervalIntegral_comp_comm (hcN.intervalIntegrable 0 T)).symm
  have hB : Pa * ∫ u in (0 : ℝ)..T, hatBFull s0 d u = ∫ u in (0 : ℝ)..T, Pa * hatBFull s0 d u :=
    (Lm.intervalIntegral_comp_comm ((continuous_hatBFull s0 d).intervalIntegrable 0 T)).symm
  have hcPN : Continuous fun u ↦ Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) :=
    continuous_const.mul hcN
  have hcPB : Continuous fun u ↦ Pa * hatBFull s0 d u :=
    continuous_const.mul (continuous_hatBFull s0 d)
  rw [hPa, integral_finTwo_trace hcPN.continuousOn]
  have hpt (u : ℝ) : (Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u)).trace =
      (Pa * hatBFull s0 d u).trace := by
    have hu : IsUnit (hatPsi0 σ0 d u).det := by rw [hatPsi0_det]; exact isUnit_one
    rw [show Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) =
      (Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u)) * hatPsi0 σ0 d u by noncomm_ring,
      Matrix.trace_mul_comm,
      show hatPsi0 σ0 d u * (Pa * ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u)) =
        (Pa * hatPsi0 σ0 d u) * (hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u by
          dsimp [Pa]; rw [← mul_assoc (hatPsi0 σ0 d u), hatPsi0_comm σ0 d u T]; noncomm_ring,
      mul_assoc Pa, Matrix.mul_nonsing_inv _ hu, mul_one]
  simp_rw [hpt]; rw [← integral_finTwo_trace hcPB.continuousOn, ← hB]
  have htrB : (∫ u in (0 : ℝ)..T, hatBFull s0 d u).trace = 0 := by
    rw [integral_finTwo_trace (continuous_hatBFull s0 d).continuousOn]; simp [hatBFull_trace]
  rw [sub_mul, Matrix.trace_sub, Matrix.smul_mul, one_mul, Matrix.trace_smul, htrB, smul_zero,
    sub_zero]

lemma norm_hatPsi0_le {σ d s : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) (hs : |s| ≤ 16) : ‖hatPsi0 σ d s‖ ≤ Real.exp 64 := by
  have hX := norm_hatX0_le hσ hd
  rcases le_total 0 s with h0 | h0
  · rw [hatPsi0_def]; refine (norm_dysonSeriesLeft_le continuous_const (fun _ _ ↦ hX)
      ⟨h0, le_rfl⟩).trans (Real.exp_le_exp.mpr ?_); rw [abs_of_nonneg h0] at hs; linarith
  · have hneg : hatPsi0 σ d s = TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ -hatX0 σ d) (-s) := by
      rw [hatPsi0_def, TauCeti.dysonSeriesLeft_const, TauCeti.dysonSeriesLeft_const, neg_smul,
        smul_neg, neg_neg]
    rw [hneg]; refine (norm_dysonSeriesLeft_le continuous_const
      (fun _ _ ↦ (norm_neg _).trans_le hX) ⟨neg_nonneg.mpr h0, le_rfl⟩).trans
      (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonpos h0] at hs; nlinarith [norm_nonneg (hatX0 σ d)]

lemma hatN1_norm_le {s0 d T : ℝ} (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) (hT0 : 0 ≤ T) (hT_le : T ≤ 16) :
    ‖hatN1 s0 d T‖ ≤ 16 * Real.exp 64 ^ 2 * 24 := by
  have ⟨_, _, _, _, hσ0⟩ := hatC_bounds hs0 hd; rw [hatN1_def]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 64 ^ 2 * 24)
    (a := (0 : ℝ)) (b := T) fun u hu ↦ by
      rw [Set.uIoc_of_le hT0] at hu
      have h1 := norm_hatPsi0_le hσ0 hd (by rw [abs_of_nonneg hu.1.le]; exact hu.2.trans hT_le)
      have h2 : ‖(hatPsi0 (sigma0OfInit s0 d) d u)⁻¹‖ ≤ Real.exp 64 := by
        rw [hatPsi0_inv]; exact norm_hatPsi0_le hσ0 hd
          (by rw [abs_neg, abs_of_nonneg hu.1.le]; exact hu.2.trans hT_le)
      exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul h2 (norm_hatBFull_le hs0 hd u) (norm_nonneg _) (by positivity)))
        h1 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [sub_zero, abs_of_nonneg hT0] at hint; nlinarith [Real.exp_pos 64]

/-- Interaction-picture Dyson approximation:
`(hatPsi0 σ0 d hatT)⁻¹ * monodromyNormal L Γ0 = 1 + d • hatN1 s0 d hatT + W` with
`‖W‖ ≤ M * d^2` uniformly. -/
theorem interaction_monodromy_approx :
    ∃ M > 0, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      ‖(hatPsi0 σ0 d hatT)⁻¹ * monodromyNormal L Γ0 - (1 + d • hatN1 s0 d hatT)‖ ≤ M * d ^ 2 := by
  obtain ⟨M52, hM52_pos, h52⟩ := lem_scaled_eigenvalues
  let E64 := Real.exp 64; let C_K := E64 ^ 2 * (24 + M52 * deltaMax)
  let C_U := Real.exp (C_K * deltaMax * 16)
  let M := 16 * (E64 ^ 2 * M52 * C_U + 384 * E64 ^ 2 * C_K * C_U) + 1
  have hE64_pos : 0 < E64 := Real.exp_pos 64; have hdmax : 0 < deltaMax := deltaMax_pos
  have hCK_pos : 0 < C_K := by dsimp [C_K]; positivity
  have hCU_pos : 0 < C_U := Real.exp_pos _
  refine ⟨M, by dsimp [M]; positivity, fun L hL Γ0 hΓ0 hE ↦ ?_⟩; intro d s0 σ0 hatT
  obtain ⟨hd, hs0, _, hσ0, hT_pos, _, hT_16⟩ := monodromy_setup hL hΓ0 hE
  obtain ⟨_, _, _, hPsiT, hRem, _⟩ := h52 L hL Γ0 hΓ0 hE
  set E := calHCP L 0 Γ0 0 0; have hA_cont := continuous_hatVarMat hL hE
  have hP0_inv_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) : ‖(hatPsi0 σ0 d u)⁻¹‖ ≤ E64 := by
    rw [hatPsi0_inv]; exact norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩
      (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2.trans hT_16)
  have hP0_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) : ‖hatPsi0 σ0 d u‖ ≤ E64 :=
    norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩ (by rw [abs_of_nonneg hu.1]; exact hu.2.trans hT_16)
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (hatPsi0 σ0 d s)⁻¹ * hatPsi L E s
  let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    (hatPsi0 σ0 d s)⁻¹ * (hatVarMat L E s - hatX0 σ0 d) * hatPsi0 σ0 d s
  have hK_cont : Continuous K :=
    ((continuous_hatPsi0_inv σ0 d).mul (hA_cont.sub continuous_const)).mul (continuous_hatPsi0 σ0 d)
  have hU_cont : Continuous U := (continuous_hatPsi0_inv σ0 d).mul (by
    rw [show hatPsi L E = TauCeti.dysonSeriesLeft (hatVarMat L E) from funext (hatPsi_def L E)]
    exact TauCeti.continuous_dysonSeriesLeft hA_cont)
  have hU_deriv (s : ℝ) : HasDerivAt U (K s * U s) s := by
    have hinv_d : HasDerivAt (fun t ↦ (hatPsi0 σ0 d t)⁻¹) (-(hatPsi0 σ0 d s)⁻¹ * hatX0 σ0 d) s := by
      rw [show (fun t ↦ (hatPsi0 σ0 d t)⁻¹) = fun t ↦ hatPsi0 σ0 d (-t) from
        funext (hatPsi0_inv σ0 d)]
      have hd0 : HasDerivAt (hatPsi0 σ0 d) (hatX0 σ0 d * hatPsi0 σ0 d (-s)) (-s) := by
        rw [show hatPsi0 σ0 d = TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ hatX0 σ0 d) from
          funext (hatPsi0_def σ0 d)]
        exact TauCeti.hasDerivAt_dysonSeriesLeft continuous_const (-s)
      refine (hd0.scomp s (hasDerivAt_neg s)).congr_deriv ?_
      have hcomm : hatX0 σ0 d * hatPsi0 σ0 d (-s) = hatPsi0 σ0 d (-s) * hatX0 σ0 d := by
        rw [hatPsi0_def, TauCeti.dysonSeriesLeft_const]
        exact ((Commute.refl (hatX0 σ0 d)).smul_right (-s)).exp_right
      rw [hatPsi0_inv, hcomm, neg_one_smul, neg_mul]
    have hpsi_d : HasDerivAt (hatPsi L E) (hatVarMat L E s * hatPsi L E s) s := by
      rw [show hatPsi L E = TauCeti.dysonSeriesLeft (hatVarMat L E) from funext (hatPsi_def L E)]
      exact TauCeti.hasDerivAt_dysonSeriesLeft hA_cont s
    refine (hinv_d.mul hpsi_d).congr_deriv ?_; dsimp [K, U]
    have hu : IsUnit (hatPsi0 σ0 d s).det := by rw [hatPsi0_det]; exact isUnit_one
    rw [show (hatPsi0 σ0 d s)⁻¹ * (hatVarMat L E s - hatX0 σ0 d) * hatPsi0 σ0 d s *
        ((hatPsi0 σ0 d s)⁻¹ * hatPsi L E s) = (hatPsi0 σ0 d s)⁻¹ * (hatVarMat L E s - hatX0 σ0 d) *
        (hatPsi0 σ0 d s * (hatPsi0 σ0 d s)⁻¹) * hatPsi L E s by noncomm_ring,
      Matrix.mul_nonsing_inv _ hu, mul_one]; noncomm_ring
  have hU0 : U 0 = 1 := by
    dsimp [U]; rw [hatPsi0_zero, inv_one, hatPsi_def, TauCeti.dysonSeriesLeft_zero, mul_one]
  have hU_eq (s : ℝ) : U s = TauCeti.dysonSeriesLeft K s := by
    have h0 := TauCeti.eq_dysonSeriesLeft_mul hK_cont hU_deriv s; rwa [hU0, mul_one] at h0
  have hdiff_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) :
      ‖hatVarMat L E u - hatX0 σ0 d‖ ≤ (24 + M52 * deltaMax) * d := by
    rw [show hatVarMat L E u - hatX0 σ0 d =
      (hatVarMat L E u - (hatX0 σ0 d + d • hatBFull s0 d u)) + d • hatBFull s0 d u by abel]
    have hb : ‖d • hatBFull s0 d u‖ ≤ 24 * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]
      nlinarith [norm_hatBFull_le hs0 ⟨hd.1.le, hd.2⟩ u, hd.1]
    have hr2 : M52 * d ^ 2 ≤ M52 * deltaMax * d := by
      have : d ^ 2 ≤ deltaMax * d := by nlinarith [hd.1, hd.2]
      exact (mul_le_mul_of_nonneg_left this hM52_pos.le).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith [hRem u hu])
  have hK_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) : ‖K u‖ ≤ C_K * d :=
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (hP0_inv_le u hu) (hdiff_bd u hu) (norm_nonneg _) hE64_pos.le))
      (hP0_le u hu) (norm_nonneg _) (by positivity [hd.1]))).trans_eq (by dsimp [C_K]; ring)
  have hU_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) : ‖U u‖ ≤ C_U := by
    rw [hU_eq u]
    exact (norm_dysonSeriesLeft_le hK_cont (fun v hv ↦ (hK_bd v hv).trans
      (mul_le_mul_of_nonneg_left hd.2 hCK_pos.le)) hu).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hu.2.trans hT_16) (mul_nonneg hCK_pos.le hdmax.le)))
  have hKU_cont : Continuous (fun v ↦ K v * U v) := hK_cont.mul hU_cont
  have hU_ftc (u : ℝ) : U u - 1 = ∫ v in (0 : ℝ)..u, K v * U v := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := U) (f' := fun v ↦ K v * U v)
      (fun v _ ↦ hU_deriv v) (hKU_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    rw [hU0] at h0; exact h0.symm
  have hU_sub (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) hatT) : ‖U u - 1‖ ≤ 16 * C_K * C_U * d := by
    rw [hU_ftc u]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (C := C_K * C_U * d) fun v hv ↦ by
        rw [Set.uIoc_of_le hu.1] at hv
        have hv' : v ∈ Set.Icc (0 : ℝ) hatT := ⟨hv.1.le, hv.2.trans hu.2⟩
        exact ((norm_mul_le _ _).trans (mul_le_mul (hK_bd v hv') (hU_bd v hv') (norm_nonneg _)
          (mul_nonneg hCK_pos.le hd.1.le))).trans_eq (by ring)
    rw [sub_zero, abs_of_nonneg hu.1] at hint
    exact (hint.trans (mul_le_mul_of_nonneg_left (hu.2.trans hT_16)
      (mul_nonneg (mul_nonneg hCK_pos.le hCU_pos.le) hd.1.le))).trans_eq (by ring)
  have hB_int : Continuous (fun u ↦ d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u)) :=
    (continuous_const : Continuous fun _ : ℝ ↦ d).smul
      (((continuous_hatPsi0_inv σ0 d).mul (continuous_hatBFull s0 d)).mul (continuous_hatPsi0 σ0 d))
  rw [show (hatPsi0 σ0 d hatT)⁻¹ * monodromyNormal L Γ0 - (1 + d • hatN1 s0 d hatT) =
      (U hatT - 1) - d • hatN1 s0 d hatT by dsimp [U]; rw [hPsiT]; abel, hU_ftc hatT, hatN1_def,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub
      (hKU_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 hatT)
      (hB_int.intervalIntegrable (μ := MeasureTheory.volume) 0 hatT)]
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := hatT)
    (C := (E64 ^ 2 * M52 * C_U + 384 * E64 ^ 2 * C_K * C_U) * d ^ 2) fun u hu ↦ by
      rw [Set.uIoc_of_le hT_pos.le] at hu; have hu' : u ∈ Set.Icc (0 : ℝ) hatT := ⟨hu.1.le, hu.2⟩
      change ‖K u * U u - d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u)‖ ≤ _
      rw [show K u * U u - d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) =
          ((hatPsi0 σ0 d u)⁻¹ * (hatVarMat L E u - (hatX0 σ0 d + d • hatBFull s0 d u)) *
            hatPsi0 σ0 d u) * U u +
          d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) * (U u - 1) by
        dsimp [K]; simp only [sub_mul, add_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          mul_one]; abel]
      have hrem_u : ‖(hatPsi0 σ0 d u)⁻¹ * (hatVarMat L E u - (hatX0 σ0 d + d • hatBFull s0 d u)) *
          hatPsi0 σ0 d u‖ ≤ E64 ^ 2 * M52 * d ^ 2 :=
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hP0_inv_le u hu')
          (hRem u hu') (norm_nonneg _) hE64_pos.le)) (hP0_le u hu') (norm_nonneg _)
          (mul_nonneg hE64_pos.le (mul_nonneg hM52_pos.le (sq_nonneg d))))).trans_eq (by ring)
      have b1 : ‖(hatPsi0 σ0 d u)⁻¹ * (hatVarMat L E u - (hatX0 σ0 d + d • hatBFull s0 d u)) *
          hatPsi0 σ0 d u * U u‖ ≤ E64 ^ 2 * M52 * C_U * d ^ 2 :=
        ((norm_mul_le _ _).trans (mul_le_mul hrem_u (hU_bd u hu') (norm_nonneg _)
          (by positivity [hM52_pos]))).trans_eq (by ring)
      have hnb := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        (hP0_inv_le u hu') (norm_hatBFull_le hs0 ⟨hd.1.le, hd.2⟩ u) (norm_nonneg _) hE64_pos.le))
        (hP0_le u hu') (norm_nonneg _) (mul_nonneg hE64_pos.le (by norm_num)))
      have hdb : ‖d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u)‖ ≤
          24 * E64 ^ 2 * d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]
        exact (mul_le_mul_of_nonneg_left hnb hd.1.le).trans_eq (by ring)
      have b2 : ‖d • ((hatPsi0 σ0 d u)⁻¹ * hatBFull s0 d u * hatPsi0 σ0 d u) * (U u - 1)‖ ≤
          384 * E64 ^ 2 * C_K * C_U * d ^ 2 :=
        ((norm_mul_le _ _).trans (mul_le_mul hdb (hU_sub u hu') (norm_nonneg _)
          (by positivity [hd.1]))).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith [b1, b2])
  rw [sub_zero, abs_of_nonneg hT_pos.le] at hint_bd
  have h16 : (E64 ^ 2 * M52 * C_U + 384 * E64 ^ 2 * C_K * C_U) * d ^ 2 * hatT ≤ M * d ^ 2 := by
    have hnn : 0 ≤ (E64 ^ 2 * M52 * C_U + 384 * E64 ^ 2 * C_K * C_U) * d ^ 2 := by
      positivity [hd.1, hM52_pos]
    dsimp [M]; nlinarith [hT_16, hnn, sq_nonneg d]
  exact hint_bd.trans h16

/-- Universal Master Trace Formula: uniformly on `L ∈ (0, L_{\max}]`, `\Gamma_0 ∈ [0, 0.49 L]`
with admissible energy,
`\mathrm{tr}(\Psi(\mathcal{T})) = \mathrm{tr}(\widehat{\Psi}_0(\widehat{\mathcal{T}})) -
\frac{1}{2}\mathrm{tr}(\widehat{\Psi}_0(\widehat{\mathcal{T}})) \delta^2 \det(\widehat{N}_1) +
O(\mathrm{offDiagScale}\,\delta^2 + \delta^3)`. -/
theorem monodromyNormal_trace_master :
    ∃ M > 0, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace -
          (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det)| ≤
        M * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) := by
  obtain ⟨M52, hM52_pos, h52⟩ := lem_scaled_eigenvalues
  obtain ⟨MW, hMW_pos, hW⟩ := interaction_monodromy_approx
  let E64 := Real.exp 64; let CN1 : ℝ := 16 * E64 ^ 2 * 24
  let M1 : ℝ := 4 * CN1 * MW + 2 * MW ^ 2 * deltaMax
  let M : ℝ := 2 * M52 + 2 * MW + E64 * M1 + 1
  have hE64_pos : 0 < E64 := Real.exp_pos 64; have hdmax : 0 < deltaMax := deltaMax_pos
  refine ⟨M, by dsimp [M, M1, CN1]; positivity, fun L hL Γ0 hΓ0 hE ↦ ?_⟩; intro d s0 σ0 hatT
  obtain ⟨hd, hs0, _, hσ0, hT_pos, _, hT_16⟩ := monodromy_setup hL hΓ0 hE
  obtain ⟨_, _, _, _, _, hBint⟩ := h52 L hL Γ0 hΓ0 hE
  set Pa := hatPsi0 σ0 d hatT; set N := hatN1 s0 d hatT
  set W := Pa⁻¹ * monodromyNormal L Γ0 - (1 + d • N)
  have hW_bd : ‖W‖ ≤ MW * d ^ 2 := hW L hL Γ0 hΓ0 hE
  have hP_bd : ‖Pa‖ ≤ E64 :=
    norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩ (by rw [abs_of_nonneg hT_pos.le]; exact hT_16)
  have hN_bd : ‖N‖ ≤ CN1 := hatN1_norm_le hs0 ⟨hd.1.le, hd.2⟩ hT_pos.le hT_16
  have hM_det : (1 + (d • N + W)).det = 1 := by
    rw [show 1 + (d • N + W) = Pa⁻¹ * monodromyNormal L Γ0 by dsimp [W]; abel, Matrix.det_mul,
      Matrix.det_nonsing_inv, hatPsi0_det, Ring.inverse_one, monodromyNormal_det hL hE, one_mul]
  have hW_tr_eq : W.trace + (d • N + W).det = 0 := by
    have h1 := finTwo_det_one_add (d • N + W)
    rw [hM_det, Matrix.trace_add, Matrix.trace_smul, hatN1_trace, smul_zero, zero_add] at h1
    linarith
  have hdet_diff : |(d • N + W).det - d ^ 2 * N.det| ≤ M1 * d ^ 3 := by
    rw [show d ^ 2 * N.det = (d • N).det by rw [Matrix.det_smul, Fintype.card_fin]]
    refine (det_add_sub_det (d • N) W).trans ?_
    have hdN : ‖d • N‖ ≤ CN1 * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]; nlinarith [hd.1]
    have h1 := (mul_le_mul hdN hW_bd (norm_nonneg _)
      (mul_nonneg (by dsimp [CN1]; positivity) hd.1.le)).trans_eq
      (by ring : CN1 * d * (MW * d ^ 2) = CN1 * MW * d ^ 3)
    have h2 : 2 * ‖W‖ ^ 2 ≤ 2 * MW ^ 2 * deltaMax * d ^ 3 := by
      have hwsq := pow_le_pow_left₀ (norm_nonneg _) hW_bd 2
      have hd4 : d ^ 4 ≤ deltaMax * d ^ 3 := by nlinarith [pow_nonneg hd.1.le 3, hd.2]
      have : (MW * d ^ 2) ^ 2 = MW ^ 2 * d ^ 4 := by ring
      nlinarith [sq_nonneg MW]
    dsimp [M1]; linarith
  have hW_tr : |W.trace + d ^ 2 * N.det| ≤ M1 * d ^ 3 := by
    rw [show W.trace + d ^ 2 * N.det = -((d • N + W).det - d ^ 2 * N.det) by linarith [hW_tr_eq],
      abs_neg]; exact hdet_diff
  have hmono_eq : monodromyNormal L Γ0 = Pa + d • (Pa * N) + Pa * W := by
    have h1 : Pa * (1 + d • N + W) = monodromyNormal L Γ0 := by
      rw [show 1 + d • N + W = Pa⁻¹ * monodromyNormal L Γ0 by dsimp [W]; abel, ← mul_assoc,
        Matrix.mul_nonsing_inv _ (by rw [hatPsi0_det]; exact isUnit_one), one_mul]
    rw [← h1, mul_add, mul_add, mul_one, Matrix.mul_smul]
  set P_tl := Pa - (Pa.trace / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hPW : (Pa * W).trace = (Pa.trace / 2) * W.trace + (P_tl * W).trace := by
    conv_lhs => rw [show Pa = (Pa.trace / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + P_tl by
      dsimp [P_tl]; abel]
    rw [add_mul, Matrix.trace_add, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [show (monodromyNormal L Γ0).trace - Pa.trace - (-(1 / 2 : ℝ) * Pa.trace * d ^ 2 * N.det) =
      d * (P_tl * ∫ u in (0 : ℝ)..hatT, hatBFull s0 d u).trace +
        (P_tl * W).trace + (Pa.trace / 2) * (W.trace + d ^ 2 * N.det) by
    rw [hmono_eq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_hatPsi0_mul_hatN1, hPW]; ring]
  have ht1 : |d * (P_tl * ∫ u in (0 : ℝ)..hatT, hatBFull s0 d u).trace| ≤
      2 * M52 * (offDiagScale σ0 d hatT * d ^ 2) := by
    rw [abs_mul, abs_of_pos hd.1]
    have htr := (abs_trace_le_two_norm (P_tl * ∫ u in (0 : ℝ)..hatT, hatBFull s0 d u)).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le P_tl _) (by norm_num))
    have hprod : ‖P_tl‖ * ‖∫ u in (0 : ℝ)..hatT, hatBFull s0 d u‖ ≤
        offDiagScale σ0 d hatT * (M52 * d) := by
      simpa only [offDiagScale_def] using mul_le_mul_of_nonneg_left hBint (norm_nonneg P_tl)
    nlinarith [hd.1]
  have ht2 : |(P_tl * W).trace| ≤ 2 * MW * (offDiagScale σ0 d hatT * d ^ 2) := by
    have htr := (abs_trace_le_two_norm (P_tl * W)).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le P_tl W) (by norm_num))
    have hprod : ‖P_tl‖ * ‖W‖ ≤ offDiagScale σ0 d hatT * (MW * d ^ 2) := by
      simpa only [offDiagScale_def] using mul_le_mul_of_nonneg_left hW_bd (norm_nonneg P_tl)
    linarith
  have ht3 : |(Pa.trace / 2) * (W.trace + d ^ 2 * N.det)| ≤ E64 * M1 * d ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hPtr : |Pa.trace| / 2 ≤ E64 := by linarith [abs_trace_le_two_norm Pa, hP_bd]
    exact (mul_le_mul hPtr hW_tr (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hnn1 : 0 ≤ offDiagScale σ0 d hatT * d ^ 2 := by rw [offDiagScale_def]; positivity
  have hnn2 : 0 ≤ d ^ 3 := pow_nonneg hd.1.le 3
  have htri : |(d * (P_tl * ∫ u in (0 : ℝ)..hatT, hatBFull s0 d u).trace + (P_tl * W).trace) +
        (Pa.trace / 2) * (W.trace + d ^ 2 * N.det)| ≤
      (2 * M52 + 2 * MW) * (offDiagScale σ0 d hatT * d ^ 2) + E64 * M1 * d ^ 3 :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have ha : 0 ≤ (2 * M52 + 2 * MW) * d ^ 3 := mul_nonneg (by linarith [hM52_pos, hMW_pos]) hnn2
  have hb : 0 ≤ (E64 * M1) * (offDiagScale σ0 d hatT * d ^ 2) := mul_nonneg (by positivity) hnn1
  exact htri.trans (by dsimp [M]; nlinarith [hM52_pos, hMW_pos, hE64_pos, hnn1, hnn2, ha, hb])

/-- Global `O(\delta^2)` trace bound for `monodromyNormal`. -/
theorem monodromyNormal_trace_global_bound :
    ∃ M > 0, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤ M * d ^ 2 := by
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  let E64 := Real.exp 64; let CN1 : ℝ := 16 * E64 ^ 2 * 24
  let M := 2 * E64 * CN1 ^ 2 + MM * (2 * E64 + deltaMax) + 1
  have hE64_pos : 0 < E64 := Real.exp_pos 64; have hdmax : 0 < deltaMax := deltaMax_pos
  refine ⟨M, by dsimp [M, CN1]; positivity, fun L hL Γ0 hΓ0 hE ↦ ?_⟩; intro d s0 σ0 hatT
  obtain ⟨hd, hs0, _, hσ0, hT_pos, _, hT_16⟩ := monodromy_setup hL hΓ0 hE
  have hP_bd : ‖hatPsi0 σ0 d hatT‖ ≤ E64 :=
    norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩ (by rw [abs_of_nonneg hT_pos.le]; exact hT_16)
  have hoff_bd : offDiagScale σ0 d hatT ≤ 2 * E64 := by
    rw [offDiagScale_def]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_trace_le_two_norm (hatPsi0 σ0 d hatT)]
  have hN_bd : ‖hatN1 s0 d hatT‖ ≤ CN1 := hatN1_norm_le hs0 ⟨hd.1.le, hd.2⟩ hT_pos.le hT_16
  have hm := hMaster L hL Γ0 hΓ0 hE; dsimp only at hm
  have hshift : |-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det| ≤
      2 * E64 * CN1 ^ 2 * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
    have htr := (abs_trace_le_two_norm (hatPsi0 σ0 d hatT)).trans
      (mul_le_mul_of_nonneg_left hP_bd (by norm_num))
    have hdet := (abs_det_le_two_norm_sq (hatN1 s0 d hatT)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN_bd 2) (by norm_num))
    exact (mul_le_mul (by nlinarith [sq_nonneg d] :
      (1 / 2 : ℝ) * |(hatPsi0 σ0 d hatT).trace| * d ^ 2 ≤ E64 * d ^ 2)
      hdet (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd3 : d ^ 3 ≤ deltaMax * d ^ 2 := by nlinarith [sq_nonneg d, hd.2]
  have hmm : MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) ≤ MM * (2 * E64 + deltaMax) * d ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hoff_bd (sq_nonneg d); nlinarith [hMM_pos, sq_nonneg d]
  rw [show (monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace =
      ((monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace -
        (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det)) +
      (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hm hshift)).trans
    (by dsimp [M]; nlinarith [sq_nonneg d])

lemma norm_hatLambdaAV_eq (σ d : ℝ) : ‖hatLambdaAV σ d‖ = Real.sqrt |hatMcal σ d| := by
  rw [hatLambdaAV_def]; split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (lt_of_not_ge h)]

private lemma norm_hatX0_le_lambdaAV {σ d : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.12)
    (hd : d ∈ Set.Icc 0 deltaMax) : ‖hatX0 σ d‖ ≤ 4 * ‖hatLambdaAV σ d‖ + 6 * d := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hb := bCirc_abs_le ⟨hσ.1, by linarith [hσ.2]⟩
  have hdiff : |aDeltaPlus σ d - aDeltaMinus σ d| ≤ 16 * d := by
    rw [aDeltaPlus_def, aDeltaMinus_def, show aCirc σ * (1 + U2_00 / 2 * d) +
        5 * U2_10 / 3 * d * bCirc σ - (aCirc σ * (1 + U2_00 / 2 * d) -
        5 * U2_10 / 3 * d * bCirc σ) = (10 * U2_10 / 3) * d * bCirc σ by ring,
      abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity : 0 < 10 * U2_10 / 3),
      abs_of_nonneg hd.1, U2_10_def]; nlinarith [abs_le.mp hb, hd.1]
  have hmin_le : min |aDeltaPlus σ d| |aDeltaMinus σ d| ≤ 4 * ‖hatLambdaAV σ d‖ := by
    rw [norm_hatLambdaAV_eq, hatMcal_def, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    have hm_sq : (min |aDeltaPlus σ d| |aDeltaMinus σ d|) ^ 2 ≤
        |aDeltaPlus σ d| * |aDeltaMinus σ d| := by
      rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    linarith [Real.le_sqrt_of_sq_le (by
      nlinarith : (min |aDeltaPlus σ d| |aDeltaMinus σ d| / 4) ^ 2 ≤
        1 / 16 * |aDeltaPlus σ d| * |aDeltaMinus σ d|)]
  have hplus : |aDeltaPlus σ d| ≤ 4 * ‖hatLambdaAV σ d‖ + 16 * d := by
    rcases le_total |aDeltaPlus σ d| |aDeltaMinus σ d| with hle | hle
    · rw [min_eq_left hle] at hmin_le; linarith [hd.1]
    · rw [min_eq_right hle] at hmin_le
      linarith [abs_sub_abs_le_abs_sub (aDeltaPlus σ d) (aDeltaMinus σ d), hdiff]
  have hminus : |aDeltaMinus σ d| ≤ 4 * ‖hatLambdaAV σ d‖ + 16 * d := by
    rcases le_total |aDeltaPlus σ d| |aDeltaMinus σ d| with hle | hle
    · rw [min_eq_left hle] at hmin_le
      linarith [abs_sub_abs_le_abs_sub (aDeltaMinus σ d) (aDeltaPlus σ d),
        abs_sub_comm (aDeltaMinus σ d) (aDeltaPlus σ d), hdiff]
    · rw [min_eq_right hle] at hmin_le; linarith [hd.1]
  refine norm_matrix_le_of_row_sum (by positivity [hd.1]) ?_ ?_ <;>
    simp only [hatX0_apply, ↓reduceIte, one_ne_zero, mul_zero, abs_zero, zero_add, add_zero,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] <;>
    linarith [hd.1, norm_nonneg (hatLambdaAV σ d)]

private lemma norm_hatPsi0_sub_one_near_zero {σ d : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.12)
    (hd : d ∈ Set.Icc 0 deltaMax) {u : ℝ} (hu : |u| ≤ 16) :
    ‖hatPsi0 σ d u - 1‖ ≤ Real.exp 64 * (4 * ‖hatLambdaAV σ d‖ * |u| + 96 * d) := by
  have hX_le := norm_hatX0_le_lambdaAV hσ hd
  have hftc : hatPsi0 σ d u - 1 = ∫ t in (0 : ℝ)..u, hatX0 σ d * hatPsi0 σ d t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := hatPsi0 σ d) (f' := fun t ↦ hatX0 σ d * hatPsi0 σ d t)
      (fun t _ ↦ by
        rw [show hatPsi0 σ d = TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ hatX0 σ d) from
          funext (hatPsi0_def σ d)]
        exact TauCeti.hasDerivAt_dysonSeriesLeft continuous_const t)
      ((continuous_const.mul (continuous_hatPsi0 σ d)).intervalIntegrable 0 u)
    rw [hatPsi0_zero] at this; exact this.symm
  rw [hftc]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖hatX0 σ d‖ * Real.exp 64)
    (a := (0 : ℝ)) (b := u) fun t ht ↦ by
      have ht_le : |t| ≤ 16 := by
        rcases le_total 0 u with h0 | h0
        · rw [Set.uIoc_of_le h0] at ht; rw [abs_of_nonneg ht.1.le]
          exact ht.2.trans (by rwa [abs_of_nonneg h0] at hu)
        · rw [Set.uIoc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]
          linarith [ht.1, abs_of_nonpos h0 ▸ hu]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_hatPsi0_le ⟨hσ.1, by linarith [hσ.2]⟩ hd ht_le) (norm_nonneg _))
  rw [sub_zero] at hint
  have hmul : ‖hatX0 σ d‖ * |u| ≤ 4 * ‖hatLambdaAV σ d‖ * |u| + 96 * d := by
    have := mul_le_mul_of_nonneg_right hX_le (abs_nonneg u); nlinarith [hd.1]
  exact hint.trans (by nlinarith [Real.exp_pos 64])

private lemma offDiagScale_near_zero_le {σ d hatT : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.12)
    (hd : d ∈ Set.Icc 0 deltaMax) (hT : hatT ∈ Set.Icc (0 : ℝ) 16) :
    offDiagScale σ d hatT ≤ Real.exp 64 * (4 * (‖hatLambdaAV σ d‖ * hatT) + 96 * d) := by
  have hT_le : hatT * ‖hatX0 σ d‖ ≤ 4 * (‖hatLambdaAV σ d‖ * hatT) + 96 * d := by
    have := mul_le_mul_of_nonneg_left (norm_hatX0_le_lambdaAV hσ hd) hT.1
    nlinarith [hT.1, hT.2, hd.1]
  have hexp1 : 1 ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
  have hnn : 0 ≤ 4 * (‖hatLambdaAV σ d‖ * hatT) + 96 * d := by positivity [hd.1, hT.1]
  rcases lt_trichotomy (hatMcal σ d) 0 with hneg | hzero | hpos
  · rw [offDiagScale_def, hatPsi0_trace_of_neg hneg hatT, hatPsi0_eq_of_neg hneg hatT]
    set w := Real.sqrt (-hatMcal σ d); have hw : 0 < w := Real.sqrt_pos.mpr (by linarith)
    rw [show (2 * Real.cos (w * hatT)) / 2 = Real.cos (w * hatT) by ring,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hw]
    have hq : |Real.sin (w * hatT)| / w ≤ hatT := by
      rw [div_le_iff₀ hw]
      exact (Real.abs_sin_le_abs).trans_eq (by rw [abs_of_nonneg (mul_nonneg hw.le hT.1), mul_comm])
    exact ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans hT_le).trans
      (le_mul_of_one_le_left hnn hexp1)
  · rw [offDiagScale_def, hatPsi0_trace_of_zero hzero hatT, hatPsi0_eq_of_zero hzero hatT,
      show (2 : ℝ) / 2 = 1 by norm_num, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hT.1]
    exact hT_le.trans (le_mul_of_one_le_left hnn hexp1)
  · rw [offDiagScale_def, hatPsi0_trace_of_pos hpos hatT, hatPsi0_eq_of_pos hpos hatT]
    set w := Real.sqrt (hatMcal σ d); have hw : 0 < w := Real.sqrt_pos.mpr hpos
    have hm_le : hatMcal σ d ≤ 16 := by
      have hX_bd := norm_hatX0_le ⟨hσ.1, by linarith [hσ.2]⟩ hd
      have hsq_bd : ‖hatX0 σ d ^ 2‖ ≤ 16 := by
        rw [sq]; exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (hatX0 σ d)])
      rw [hatX0_sq, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at hsq_bd
      exact (le_abs_self _).trans hsq_bd
    have hw4 : w ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have hwt64 : w * hatT ≤ 64 := by nlinarith [hw.le, hT.1, hT.2]
    have hsinh_le : |Real.sinh (w * hatT)| ≤ Real.exp 64 * (w * hatT) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh)
        (f' := Real.cosh) (C := Real.exp 64) (fun x _ ↦ (Real.hasDerivAt_sinh x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
          have he1 : Real.exp x ≤ Real.exp 64 := Real.exp_le_exp.mpr (hx.2.trans hwt64)
          have he2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
          linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)])
        (convex_Icc 0 (w * hatT)) (Set.left_mem_Icc.mpr (mul_nonneg hw.le hT.1))
        (Set.right_mem_Icc.mpr (mul_nonneg hw.le hT.1))
      rwa [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hw.le hT.1)] at hmvt
    rw [show (2 * Real.cosh (w * hatT)) / 2 = Real.cosh (w * hatT) by ring,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hw]
    have hq : |Real.sinh (w * hatT)| / w ≤ Real.exp 64 * hatT := by rw [div_le_iff₀ hw]; linarith
    exact ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hT_le (Real.exp_pos 64).le)

/-- Near-`k = 0` (`\sigma_0 \in [0, 0.12]`) repaired trace bound matching Lemma
`\ref{lem:trace_fondamental_matrix}`:
`|\mathrm{tr}(\Psi(\mathcal{T})) - \mathrm{tr}(\widehat{\Psi}_0(\widehat{\mathcal{T}}))| \le`
`M (\|\hat{\lambda}_{\AV}(\sigma_0; \delta)\| \widehat{\mathcal{T}} \delta^2 + \delta^3)`. -/
theorem lem_trace_fondamental_matrix_near_zero :
    ∃ M > 0, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      σ0 ∈ Set.Icc (0 : ℝ) 0.12 →
      |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ≤
        M * ((‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 + d ^ 3) := by
  obtain ⟨M52, hM52_pos, h52⟩ := lem_scaled_eigenvalues
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  let E64 := Real.exp 64; let CN : ℝ := M52 + 768 * E64 ^ 3 * 96
  let CDet : ℝ := 130 * CN ^ 2; let M : ℝ := MM * (96 * E64 + 1) + E64 * CDet + 1
  have hE64_pos : 0 < E64 := Real.exp_pos 64; have hE1 : 1 ≤ E64 := Real.one_le_exp (by norm_num)
  refine ⟨M, by dsimp [M, CDet, CN]; positivity, fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d s0 σ0 hatT hσ0_12
  obtain ⟨hd, hs0, _, hσ0, hT_pos, _, hT_16⟩ := monodromy_setup hL hΓ0 hE
  obtain ⟨_, _, _, _, _, hBint⟩ := h52 L hL Γ0 hΓ0 hE
  have hoff := offDiagScale_near_zero_le hσ0_12 ⟨hd.1.le, hd.2⟩ ⟨hT_pos.le, hT_16⟩
  have hN_le : ‖hatN1 s0 d hatT‖ ≤ CN * (‖hatLambdaAV σ0 d‖ * hatT + d) := by
    have hsplit : hatN1 s0 d hatT = (∫ u in (0 : ℝ)..hatT, hatBFull s0 d u) +
        (∫ u in (0 : ℝ)..hatT, ((hatPsi0 σ0 d u)⁻¹ - 1) * hatBFull s0 d u * hatPsi0 σ0 d u +
          hatBFull s0 d u * (hatPsi0 σ0 d u - 1)) := by
      have hc1 := continuous_hatBFull s0 d
      have hc2 : Continuous fun u ↦ ((hatPsi0 σ0 d u)⁻¹ - 1) * hatBFull s0 d u * hatPsi0 σ0 d u +
          hatBFull s0 d u * (hatPsi0 σ0 d u - 1) :=
        ((((continuous_hatPsi0_inv σ0 d).sub continuous_const).mul hc1).mul
          (continuous_hatPsi0 σ0 d)).add (hc1.mul ((continuous_hatPsi0 σ0 d).sub continuous_const))
      rw [hatN1_def, ← intervalIntegral.integral_add
        (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 hatT)
        (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 hatT)]
      exact intervalIntegral.integral_congr fun u _ ↦ by noncomm_ring
    rw [hsplit]
    have hrem_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := hatT)
      (C := 48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d)) fun u hu ↦ by
        rw [Set.uIoc_of_le hT_pos.le] at hu
        have hu16 : |u| ≤ 16 := by rw [abs_of_nonneg hu.1.le]; exact hu.2.trans hT_16
        have hP_bd : ‖hatPsi0 σ0 d u‖ ≤ E64 := norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩ hu16
        have hm : ‖hatLambdaAV σ0 d‖ * u ≤ ‖hatLambdaAV σ0 d‖ * hatT :=
          mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)
        have hPu_sub : ‖hatPsi0 σ0 d u - 1‖ ≤ E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) := by
          have h0 := norm_hatPsi0_sub_one_near_zero hσ0_12 ⟨hd.1.le, hd.2⟩ hu16
          rw [abs_of_nonneg hu.1.le] at h0; nlinarith [hE64_pos]
        have hPi_sub :
            ‖(hatPsi0 σ0 d u)⁻¹ - 1‖ ≤ E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) := by
          rw [hatPsi0_inv]
          have h0 := norm_hatPsi0_sub_one_near_zero hσ0_12 ⟨hd.1.le, hd.2⟩ (by rwa [abs_neg])
          rw [abs_neg, abs_of_nonneg hu.1.le] at h0; nlinarith [hE64_pos]
        have hB := norm_hatBFull_le hs0 ⟨hd.1.le, hd.2⟩ u
        have hnn : 0 ≤ 4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d := by positivity [hd.1]
        have hE2 : E64 ^ 2 ≤ E64 ^ 3 := by nlinarith [sq_nonneg E64]
        have hE13 : E64 ≤ E64 ^ 3 := by nlinarith [sq_nonneg E64]
        have t1 : ‖((hatPsi0 σ0 d u)⁻¹ - 1) * hatBFull s0 d u * hatPsi0 σ0 d u‖ ≤
            24 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) :=
          ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hPi_sub hB
            (norm_nonneg _) (mul_nonneg hE64_pos.le hnn))) hP_bd (norm_nonneg _)
            (by positivity))).trans (by
            rw [show E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * 24 * E64 =
              24 * E64 ^ 2 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) by ring]
            exact mul_le_mul_of_nonneg_right (by nlinarith) hnn)
        have t2 : ‖hatBFull s0 d u * (hatPsi0 σ0 d u - 1)‖ ≤
            24 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) :=
          ((norm_mul_le _ _).trans (mul_le_mul hB hPu_sub (norm_nonneg _) (by positivity))).trans
            (by
              rw [show 24 * (E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d)) =
                24 * E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) by ring]
              exact mul_le_mul_of_nonneg_right (by nlinarith) hnn)
        exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans (by ring_nf; rfl))
    rw [sub_zero, abs_of_nonneg hT_pos.le] at hrem_bd
    have hlamT : 0 ≤ ‖hatLambdaAV σ0 d‖ * hatT := mul_nonneg (norm_nonneg _) hT_pos.le
    have h48 : 48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * hatT ≤
        768 * E64 ^ 3 * 96 * (‖hatLambdaAV σ0 d‖ * hatT + d) := by
      have h1 : 48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * hatT ≤
          48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * 16 :=
        mul_le_mul_of_nonneg_left hT_16 (by positivity [hd.1])
      have h2 : 48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * 16 ≤
          768 * E64 ^ 3 * 96 * (‖hatLambdaAV σ0 d‖ * hatT + d) := by
        rw [show 48 * E64 ^ 3 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * 16 =
            E64 ^ 3 * (768 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d)) by ring,
          show 768 * E64 ^ 3 * 96 * (‖hatLambdaAV σ0 d‖ * hatT + d) =
            E64 ^ 3 * (768 * 96 * (‖hatLambdaAV σ0 d‖ * hatT + d)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hlamT, hd.1]) (pow_nonneg hE64_pos.le 3)
      exact h1.trans h2
    have hB_nn : M52 * d ≤ M52 * (‖hatLambdaAV σ0 d‖ * hatT + d) := by nlinarith [hM52_pos]
    exact (norm_add_le _ _).trans (by dsimp [CN]; linarith)
  have hlam_bd : ‖hatLambdaAV σ0 d‖ ≤ 4 := by
    have hX := norm_hatX0_le hσ0 ⟨hd.1.le, hd.2⟩
    have hsq : ‖hatX0 σ0 d ^ 2‖ ≤ 16 := by
      rw [sq]; exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (hatX0 σ0 d)])
    rw [hatX0_sq, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at hsq
    rw [norm_hatLambdaAV_eq]; exact (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hlin_bd : ‖hatLambdaAV σ0 d‖ * hatT + d ≤ 65 := by
    have := mul_le_mul hlam_bd hT_16 hT_pos.le (by norm_num); linarith
  have hdet_bd : |(hatN1 s0 d hatT).det| ≤ CDet * (‖hatLambdaAV σ0 d‖ * hatT + d) := by
    have h1 := abs_det_le_two_norm_sq (hatN1 s0 d hatT)
    have h2 : ‖hatN1 s0 d hatT‖ ^ 2 ≤ CN ^ 2 * (‖hatLambdaAV σ0 d‖ * hatT + d) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hN_le 2
    have h3 : (‖hatLambdaAV σ0 d‖ * hatT + d) ^ 2 ≤ 65 * (‖hatLambdaAV σ0 d‖ * hatT + d) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hlin_bd (by positivity [hd.1])
    dsimp [CDet]; nlinarith [sq_nonneg CN]
  have hP_bd : ‖hatPsi0 σ0 d hatT‖ ≤ E64 :=
    norm_hatPsi0_le hσ0 ⟨hd.1.le, hd.2⟩ (by rw [abs_of_nonneg hT_pos.le]; exact hT_16)
  have hshift : |-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det| ≤
      E64 * CDet * ((‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 + d ^ 3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
    have htr : (1 / 2 : ℝ) * |(hatPsi0 σ0 d hatT).trace| * d ^ 2 ≤ E64 * d ^ 2 := by
      have := (abs_trace_le_two_norm (hatPsi0 σ0 d hatT)).trans
        (mul_le_mul_of_nonneg_left hP_bd (by norm_num)); nlinarith [sq_nonneg d]
    exact (mul_le_mul htr hdet_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hm := hMaster L hL Γ0 hΓ0 hE; dsimp only at hm
  have hoff_mul : offDiagScale σ0 d hatT * d ^ 2 + d ^ 3 ≤
      (96 * E64 + 1) * ((‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 + d ^ 3) := by
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have h1 := mul_le_mul_of_nonneg_right hoff hd2
    have h1' : E64 * (4 * (‖hatLambdaAV σ0 d‖ * hatT) + 96 * d) * d ^ 2 ≤
        (96 * E64) * ((‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 + d ^ 3) := by
      have hla : 0 ≤ E64 * (‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 :=
        mul_nonneg (mul_nonneg hE64_pos.le (mul_nonneg (norm_nonneg _) hT_pos.le)) hd2
      nlinarith
    have hd3 : d ^ 3 = d * d ^ 2 := by ring
    nlinarith [hd.1, hE64_pos, h1, h1']
  have hnn : 0 ≤ (‖hatLambdaAV σ0 d‖ * hatT) * d ^ 2 + d ^ 3 := by positivity [hd.1, hT_pos]
  rw [show (monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace =
      ((monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace -
        (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det)) +
      (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hm hshift)).trans (by
    have := mul_le_mul_of_nonneg_left hoff_mul hMM_pos.le; dsimp [M]; nlinarith [hMM_pos, hE64_pos])

/-! ### Section 4: Exact Resonant Integrals at `k = 1, 2` and Resonance Erratum -/

/-- Exact unperturbed resonant Dyson coefficient at `k = 1` (`\hat{\Gamma}_0^{(1)}`). -/
noncomputable def hatN1ResCoeff1 : ℝ :=
  (4 * Real.pi / (3 * (1 + 2 * hatGamma0_1))) * (tildeBAlpha1 hatGamma0_1 + tildeBBeta1 hatGamma0_1)

/-- Exact unperturbed resonant Dyson coefficient at `k = 2` (`\hat{\Gamma}_0^{(2)}`). -/
noncomputable def hatN1ResCoeff2 : ℝ :=
  (4 * Real.pi / (3 * (1 + 2 * hatGamma0_2))) * (2 * tildeBAlpha2 hatGamma0_2)

/-- Limiting unperturbed (`\delta = 0`) resonant Dyson matrix `\widehat{N}_1^{(k)}`. -/
noncomputable def hatN1Limit (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 1 then Matrix.of fun i j ↦ if i = j then 0 else hatN1ResCoeff1
  else if k = 2 then Matrix.of fun i j ↦ if i = j then 0 else hatN1ResCoeff2
  else 0

lemma hatN1ResCoeff1_def :
    hatN1ResCoeff1 = (4 * Real.pi / (3 * (1 + 2 * hatGamma0_1))) *
      (tildeBAlpha1 hatGamma0_1 + tildeBBeta1 hatGamma0_1) := by rfl

lemma hatN1ResCoeff2_def :
    hatN1ResCoeff2 = (4 * Real.pi / (3 * (1 + 2 * hatGamma0_2))) *
      (2 * tildeBAlpha2 hatGamma0_2) := by rfl

lemma hatN1Limit_def (k : ℕ) :
    hatN1Limit k =
      if k = 1 then Matrix.of fun i j ↦ if i = j then 0 else hatN1ResCoeff1
      else if k = 2 then Matrix.of fun i j ↦ if i = j then 0 else hatN1ResCoeff2
      else 0 := by rfl

@[simp] lemma hatN1Limit_det_one : (hatN1Limit 1).det = -(hatN1ResCoeff1 ^ 2) := by
  rw [hatN1Limit_def]; simp [Matrix.det_fin_two, sq]

@[simp] lemma hatN1Limit_det_two : (hatN1Limit 2).det = -(hatN1ResCoeff2 ^ 2) := by
  rw [hatN1Limit_def]; simp [Matrix.det_fin_two, sq]

private def Jmat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)

private def K1mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)

private def K2mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)

private lemma conj_basis (θ : ℝ) :
    ((Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin θ • Jmat) * Jmat *
      (Real.cos θ • 1 + Real.sin θ • Jmat) = Jmat) ∧
    ((Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin θ • Jmat) * K1mat *
      (Real.cos θ • 1 + Real.sin θ • Jmat) =
      Real.cos (2 * θ) • K1mat + Real.sin (2 * θ) • K2mat) ∧
    ((Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin θ • Jmat) * K2mat *
      (Real.cos θ • 1 + Real.sin θ • Jmat) =
      -(Real.sin (2 * θ)) • K1mat + Real.cos (2 * θ) • K2mat) := by
  have hcs := Real.cos_sq_add_sin_sq θ; have hc := Real.cos_two_mul' θ
  have hs := Real.sin_two_mul θ
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Jmat, K1mat, K2mat, Matrix.mul_apply, Fin.sum_univ_two])
  · ring
  · linear_combination hcs
  · linear_combination -hcs
  · ring
  · linear_combination -hc
  · linear_combination -hs
  · linear_combination -hs
  · linear_combination hc
  · linear_combination hs
  · linear_combination -hc
  · linear_combination -hc
  · linear_combination -hs

private lemma int_sin_z (k : ℤ) : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * θ) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd (θ : ℝ) : HasDerivAt (fun t ↦ -(Real.cos ((k : ℝ) * t)) / (k : ℝ))
        (Real.sin ((k : ℝ) * θ)) θ :=
      (((Real.hasDerivAt_cos _).comp θ (by simpa using (hasDerivAt_id' θ).const_mul (k : ℝ))
        ).neg.div_const (k : ℝ)).congr_deriv (by field_simp [hk'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]; simp

private lemma int_cos_z {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd (θ : ℝ) : HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ))
      (Real.cos ((k : ℝ) * θ)) θ :=
    (((Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id' θ).const_mul (k : ℝ))
      ).div_const (k : ℝ)).congr_deriv (by field_simp [hk'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero]; simp

private lemma int_sin_cos_z (j k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) = 0 := by
  rw [show (fun θ : ℝ ↦ Real.sin ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℤ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.sin (((j - k : ℤ) : ℝ) * θ) from funext fun θ ↦ by
    have h1 := Real.sin_add ((j : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.sin_sub ((j : ℝ) * θ) ((k : ℝ) * θ)
    rw [show (j : ℝ) * θ + (k : ℝ) * θ = ((j + k : ℤ) : ℝ) * θ by push_cast; ring] at h1
    rw [show (j : ℝ) * θ - (k : ℝ) * θ = ((j - k : ℤ) : ℝ) * θ by push_cast; ring] at h2
    linarith,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_sin_z, int_sin_z]
  ring

private lemma int_cos_combo {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (sgn : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) +
        sgn * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * θ))) =
      if j = k then Real.pi else 0 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cos_z (by omega : (j : ℤ) + k ≠ 0)]
  split_ifs with hjk
  · subst hjk; simp [sub_self]
  · rw [int_cos_z (by omega : (j : ℤ) - k ≠ 0)]; ring

private lemma int_sin_sin {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ) =
      if j = k then Real.pi else 0 := by
  rw [show (fun θ : ℝ ↦ Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) +
        (-1 : ℝ) * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * θ)) from funext fun θ ↦ by
    have h1 := Real.cos_sub ((j : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.cos_add ((j : ℝ) * θ) ((k : ℝ) * θ)
    rw [show (j : ℝ) * θ - (k : ℝ) * θ = (((j : ℤ) - k : ℤ) : ℝ) * θ by push_cast; ring] at h1
    rw [show (j : ℝ) * θ + (k : ℝ) * θ = (((j : ℤ) + k : ℤ) : ℝ) * θ by push_cast; ring] at h2
    linarith]
  exact int_cos_combo hj hk (-1)

private lemma int_cos_cos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if j = k then Real.pi else 0 := by
  rw [show (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) +
        (1 : ℝ) * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * θ)) from funext fun θ ↦ by
    have h1 := Real.cos_sub ((j : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.cos_add ((j : ℝ) * θ) ((k : ℝ) * θ)
    rw [show (j : ℝ) * θ - (k : ℝ) * θ = (((j : ℤ) - k : ℤ) : ℝ) * θ by push_cast; ring] at h1
    rw [show (j : ℝ) * θ + (k : ℝ) * θ = (((j : ℤ) + k : ℤ) : ℝ) * θ by push_cast; ring] at h2
    linarith]
  exact int_cos_combo hj hk 1

private lemma int_lin3_zero {a b c : ℝ} {f1 f2 f3 : ℝ → ℝ}
    (hc1 : Continuous f1) (hc2 : Continuous f2) (hc3 : Continuous f3)
    (h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, f1 θ = 0)
    (h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, f2 θ = 0)
    (h3 : ∫ θ in (0 : ℝ)..2 * Real.pi, f3 θ = 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (a * f1 θ + b * f2 θ + c * f3 θ) = 0 := by
  let g1 : ℝ → ℝ := fun θ ↦ a * f1 θ
  let g2 : ℝ → ℝ := fun θ ↦ b * f2 θ
  let g3 : ℝ → ℝ := fun θ ↦ c * f3 θ
  have i1 : IntervalIntegrable g1 MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable g2 MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hc2).intervalIntegrable _ _
  have i3 : IntervalIntegrable g3 MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hc3).intervalIntegrable _ _
  rw [show (fun θ ↦ a * f1 θ + b * f2 θ + c * f3 θ) = fun θ ↦ (g1 θ + g2 θ) + g3 θ from rfl,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  change (∫ θ in (0 : ℝ)..2 * Real.pi, a * f1 θ) + (∫ θ in (0 : ℝ)..2 * Real.pi, b * f2 θ) +
    (∫ θ in (0 : ℝ)..2 * Real.pi, c * f3 θ) = 0
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, h2, h3]; ring

private lemma hatN1_at_res {s0 : ℝ} {k : ℕ} (hs0_pos : 0 < s0)
    (hk : k = 1 ∨ k = 2) (haCirc : aCirc s0 = -2 * (k : ℝ) * (1 + 2 * s0)) :
    hatN1 s0 0 (2 * Real.pi / (1 + 2 * s0)) =
      ((4 * Real.pi / (3 * (1 + 2 * s0))) *
        (if k = 1 then tildeBAlpha1 s0 + tildeBBeta1 s0 else 2 * tildeBAlpha2 s0)) • K2mat := by
  have hk_pos : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have h12_pos : 0 < 1 + 2 * s0 := by linarith
  have hsig : sigma0OfInit s0 0 = s0 := by rw [sigma0OfInit_def, zero_mul, add_zero]
  have ha0 : hatA0 s0 0 = -(1 + 2 * s0) := by rw [hatA0_def, zero_mul, zero_div, add_zero, mul_one]
  set w := ((k : ℝ) / 2) * (1 + 2 * s0); have hw_pos : 0 < w := by positivity
  have hm_eq : hatMcal s0 0 = -(w ^ 2) := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
    simp only [mul_zero, add_zero, zero_mul, sub_zero, mul_one, haCirc]; dsimp [w]; ring
  have hm_neg : hatMcal s0 0 < 0 := by rw [hm_eq]; exact neg_lt_zero.mpr (sq_pos_of_pos hw_pos)
  have hX0_eq : hatX0 s0 0 = w • Jmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hatX0_apply, Jmat, aDeltaPlus_def, aDeltaMinus_def, haCirc, w] <;> ring
  have hPsi_eq (u : ℝ) : hatPsi0 s0 0 u =
      Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (w * u) • Jmat := by
    rw [hatPsi0_eq_of_neg hm_neg u, show Real.sqrt (-hatMcal s0 0) = w by
      rw [hm_eq, neg_neg, Real.sqrt_sq hw_pos.le], hX0_eq, smul_smul, div_mul_cancel₀ _ hw_pos.ne']
  have hPsi_inv_eq (u : ℝ) : (hatPsi0 s0 0 u)⁻¹ =
      Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin (w * u) • Jmat := by
    rw [hatPsi0_inv, hPsi_eq (-u), mul_neg, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  let fJ : ℝ → ℝ := fun θ ↦
    (4 / 3 : ℝ) * (-2 * tildeBGamma1 s0 * Real.cos θ - 2 * tildeBGamma2 s0 * Real.cos (2 * θ)) +
      (hatC1 s0 0 * Real.cos θ + hatC2 s0 0 * Real.cos (2 * θ)) * (4 + 10 * s0)
  let fK1 : ℝ → ℝ := fun θ ↦ (4 / 3 : ℝ) * (tildeBBeta1 s0 * Real.sin θ +
    tildeBAlpha2 s0 * Real.sin (2 * θ) + tildeBAlpha3 s0 * Real.sin (3 * θ))
  let fK2 : ℝ → ℝ := fun θ ↦ (4 / 3 : ℝ) * (tildeBAlpha1 s0 * Real.cos θ +
    tildeBAlpha2 s0 * Real.cos (2 * θ) + tildeBAlpha3 s0 * Real.cos (3 * θ))
  have hB_eq (u : ℝ) : hatBFull s0 0 u =
      fJ ((1 + 2 * s0) * u) • Jmat + fK1 ((1 + 2 * s0) * u) • K1mat +
        fK2 ((1 + 2 * s0) * u) • K2mat := by
    have hXD : hatX0Deriv s0 0 = (4 + 10 * s0) • Jmat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hatX0Deriv_apply, Jmat] <;> ring
    rw [hatBFull_def, hsig, hXD, hatBMat_def, ha0]
    have hs_arg (n : ℝ) :
        Real.sin (n * (-(1 + 2 * s0) * u)) = -Real.sin (n * ((1 + 2 * s0) * u)) := by
      rw [show n * (-(1 + 2 * s0) * u) = -(n * ((1 + 2 * s0) * u)) by ring, Real.sin_neg]
    have hc_arg (n : ℝ) :
        Real.cos (n * (-(1 + 2 * s0) * u)) = Real.cos (n * ((1 + 2 * s0) * u)) := by
      rw [show n * (-(1 + 2 * s0) * u) = -(n * ((1 + 2 * s0) * u)) by ring, Real.cos_neg]
    have h1s := hs_arg 1; have h1c := hc_arg 1; rw [one_mul, one_mul] at h1s h1c
    have h2s := hs_arg 2; have h2c := hc_arg 2; have h3s := hs_arg 3; have h3c := hc_arg 3
    have h2c' : Real.cos (2 * -(1 + 2 * s0) * u) = Real.cos (2 * ((1 + 2 * s0) * u)) := by
      simpa only [mul_assoc] using h2c
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, tildeBHat_apply, Jmat, K1mat, K2mat, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, mul_zero, add_zero, zero_add, h1s, h1c, h2s, h2c, h3s, h3c,
        h2c'] <;> simp only [fJ, fK1, fK2] <;> ring
  let c1 (u : ℝ) : ℝ := fJ ((1 + 2 * s0) * u)
  let c2 (u : ℝ) : ℝ := fK1 ((1 + 2 * s0) * u) * Real.cos ((k : ℝ) * ((1 + 2 * s0) * u)) -
    fK2 ((1 + 2 * s0) * u) * Real.sin ((k : ℝ) * ((1 + 2 * s0) * u))
  let c3 (u : ℝ) : ℝ := fK1 ((1 + 2 * s0) * u) * Real.sin ((k : ℝ) * ((1 + 2 * s0) * u)) +
    fK2 ((1 + 2 * s0) * u) * Real.cos ((k : ℝ) * ((1 + 2 * s0) * u))
  have hint_eq (u : ℝ) : (hatPsi0 s0 0 u)⁻¹ * hatBFull s0 0 u * hatPsi0 s0 0 u =
      c1 u • Jmat + c2 u • K1mat + c3 u • K2mat := by
    rw [hPsi_inv_eq u, hPsi_eq u, hB_eq u]
    have ⟨hcJ, hcK1, hcK2⟩ := conj_basis (w * u)
    have hlin :
        (Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin (w * u) • Jmat) *
            (fJ ((1 + 2 * s0) * u) • Jmat + fK1 ((1 + 2 * s0) * u) • K1mat +
              fK2 ((1 + 2 * s0) * u) • K2mat) *
            (Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (w * u) • Jmat) =
          fJ ((1 + 2 * s0) * u) •
              ((Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin (w * u) • Jmat) *
                Jmat * (Real.cos (w * u) • 1 + Real.sin (w * u) • Jmat)) +
            fK1 ((1 + 2 * s0) * u) •
              ((Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin (w * u) • Jmat) *
                K1mat * (Real.cos (w * u) • 1 + Real.sin (w * u) • Jmat)) +
            fK2 ((1 + 2 * s0) * u) •
              ((Real.cos (w * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Real.sin (w * u) • Jmat) *
                K2mat * (Real.cos (w * u) • 1 + Real.sin (w * u) • Jmat)) := by
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hlin, hcJ, hcK1, hcK2, show 2 * (w * u) = (k : ℝ) * ((1 + 2 * s0) * u) by
      dsimp [w]; ring]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Jmat, K1mat, K2mat, Matrix.of_apply, ↓reduceIte, one_ne_zero, mul_zero,
        add_zero, zero_add, c1, c2, c3] <;> ring
  rw [hatN1_def, hsig]; simp_rw [hint_eq]
  have hc1 : Continuous c1 := by dsimp [c1, fJ]; fun_prop
  have hc2 : Continuous c2 := by dsimp [c2, fK1, fK2]; fun_prop
  have hc3 : Continuous c3 := by dsimp [c3, fK1, fK2]; fun_prop
  let _ : ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℝ) := NormedAddGroup.toENormedAddMonoid
  let F_J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ c1 u • Jmat
  let F_K1 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ c2 u • K1mat
  let F_K2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ c3 u • K2mat
  have hi1 : Continuous F_J := hc1.smul continuous_const
  have hi2 : Continuous F_K1 := hc2.smul continuous_const
  have hi3 : Continuous F_K2 := hc3.smul continuous_const
  rw [show (fun u ↦ c1 u • Jmat + c2 u • K1mat + c3 u • K2mat) =
      fun u ↦ (F_J u + F_K1 u) + F_K2 u from rfl,
    intervalIntegral.integral_add (f := fun u ↦ F_J u + F_K1 u) (g := F_K2)
      ((hi1.add hi2).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi / (1 + 2 * s0)))
      (hi3.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi / (1 + 2 * s0))),
    intervalIntegral.integral_add (f := F_J) (g := F_K1)
      (hi1.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi / (1 + 2 * s0)))
      (hi2.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi / (1 + 2 * s0)))]
  change (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c1 u • Jmat) +
      (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c2 u • K1mat) +
      (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c3 u • K2mat) = _
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  have chg (g : ℝ → ℝ) : (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), g ((1 + 2 * s0) * u)) =
      (1 + 2 * s0)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [intervalIntegral.integral_comp_mul_left g h12_pos.ne', mul_zero,
      mul_div_cancel₀ _ h12_pos.ne', smul_eq_mul]
  have ii (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := hg.intervalIntegrable _ _
  have hJ0 : ∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c1 u = 0 := by
    change (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), fJ ((1 + 2 * s0) * u)) = 0
    rw [chg fJ]; dsimp [fJ]
    have hc1' := int_cos_z (k := 1) (by decide); have hc2' := int_cos_z (k := 2) (by decide)
    simp only [Int.cast_one, one_mul, Int.cast_ofNat] at hc1' hc2'
    rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc1', hc2']; ring
  have hK10 : ∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c2 u = 0 := by
    change (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)),
      (fK1 ((1 + 2 * s0) * u) * Real.cos ((k : ℝ) * ((1 + 2 * s0) * u)) -
        fK2 ((1 + 2 * s0) * u) * Real.sin ((k : ℝ) * ((1 + 2 * s0) * u)))) = 0
    rw [chg (fun θ ↦ fK1 θ * Real.cos ((k : ℝ) * θ) - fK2 θ * Real.sin ((k : ℝ) * θ)),
      show (fun θ ↦ fK1 θ * Real.cos ((k : ℝ) * θ) - fK2 θ * Real.sin ((k : ℝ) * θ)) =
        fun θ ↦ (4 / 3 : ℝ) * ((tildeBBeta1 s0 * (Real.sin θ * Real.cos ((k : ℝ) * θ)) +
          tildeBAlpha2 s0 * (Real.sin (2 * θ) * Real.cos ((k : ℝ) * θ)) +
          tildeBAlpha3 s0 * (Real.sin (3 * θ) * Real.cos ((k : ℝ) * θ))) -
          (tildeBAlpha1 s0 * (Real.cos θ * Real.sin ((k : ℝ) * θ)) +
          tildeBAlpha2 s0 * (Real.cos (2 * θ) * Real.sin ((k : ℝ) * θ)) +
          tildeBAlpha3 s0 * (Real.cos (3 * θ) * Real.sin ((k : ℝ) * θ)))) from funext fun θ ↦ by
        dsimp [fK1, fK2]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      int_lin3_zero (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa using int_sin_cos_z 1 k) (by simpa using int_sin_cos_z 2 k)
        (by simpa using int_sin_cos_z 3 k),
      int_lin3_zero (by fun_prop) (by fun_prop) (by fun_prop)
        (by simpa [mul_comm] using int_sin_cos_z k 1)
        (by simpa [mul_comm] using int_sin_cos_z k 2)
        (by simpa [mul_comm] using int_sin_cos_z k 3)]; ring
  have hK2 : ∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)), c3 u =
      (4 * Real.pi / (3 * (1 + 2 * s0))) *
        (if k = 1 then tildeBAlpha1 s0 + tildeBBeta1 s0 else 2 * tildeBAlpha2 s0) := by
    change (∫ u in (0 : ℝ)..(2 * Real.pi / (1 + 2 * s0)),
      (fK1 ((1 + 2 * s0) * u) * Real.sin ((k : ℝ) * ((1 + 2 * s0) * u)) +
        fK2 ((1 + 2 * s0) * u) * Real.cos ((k : ℝ) * ((1 + 2 * s0) * u)))) = _
    rw [chg (fun θ ↦ fK1 θ * Real.sin ((k : ℝ) * θ) + fK2 θ * Real.cos ((k : ℝ) * θ))]
    have hss1 := int_sin_sin (j := 1) (k := k) le_rfl (by omega)
    have hss2 := int_sin_sin (j := 2) (k := k) (by decide) (by omega)
    have hss3 := int_sin_sin (j := 3) (k := k) (by decide) (by omega)
    have hcc1 := int_cos_cos (j := 1) (k := k) le_rfl (by omega)
    have hcc2 := int_cos_cos (j := 2) (k := k) (by decide) (by omega)
    have hcc3 := int_cos_cos (j := 3) (k := k) (by decide) (by omega)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hss1 hss2 hss3 hcc1 hcc2 hcc3
    rw [show (fun θ ↦ fK1 θ * Real.sin ((k : ℝ) * θ) + fK2 θ * Real.cos ((k : ℝ) * θ)) =
        fun θ ↦ (4 / 3 : ℝ) * ((tildeBBeta1 s0 * (Real.sin θ * Real.sin ((k : ℝ) * θ)) +
          tildeBAlpha2 s0 * (Real.sin (2 * θ) * Real.sin ((k : ℝ) * θ)) +
          tildeBAlpha3 s0 * (Real.sin (3 * θ) * Real.sin ((k : ℝ) * θ))) +
          (tildeBAlpha1 s0 * (Real.cos θ * Real.cos ((k : ℝ) * θ)) +
          tildeBAlpha2 s0 * (Real.cos (2 * θ) * Real.cos ((k : ℝ) * θ)) +
          tildeBAlpha3 s0 * (Real.cos (3 * θ) * Real.cos ((k : ℝ) * θ)))) from funext fun θ ↦ by
        dsimp [fK1, fK2]; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul, hss1, hss2, hss3, hcc1, hcc2, hcc3]
    rcases hk with rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [h12_pos.ne']; ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [h12_pos.ne']; ring
  rw [hJ0, hK10, hK2, zero_smul, zero_smul, add_zero, zero_add]

/-- Exact resonant integral identity at `k = 1`. -/
theorem hatN1_limit_one :
    hatN1 hatGamma0_1 0 (2 * Real.pi / (1 + 2 * hatGamma0_1)) = hatN1Limit 1 := by
  have ha1 : aCirc hatGamma0_1 = -2 * (1 : ℕ) * (1 + 2 * hatGamma0_1) := by
    rw [aCirc_def]; norm_num; linear_combination -hatGamma0_1_eq
  have h1 := hatN1_at_res (by linarith [hatGamma0_1_bounds.1]) (Or.inl rfl) ha1
  simp only [↓reduceIte] at h1
  rw [h1, ← hatN1ResCoeff1_def, hatN1Limit_def]
  simp only [↓reduceIte]; ext i j; fin_cases i <;> fin_cases j <;> simp [K2mat]

/-- Exact resonant integral identity at `k = 2`. -/
theorem hatN1_limit_two :
    hatN1 hatGamma0_2 0 (2 * Real.pi / (1 + 2 * hatGamma0_2)) = hatN1Limit 2 := by
  have ha2 : aCirc hatGamma0_2 = -2 * (2 : ℕ) * (1 + 2 * hatGamma0_2) := by
    rw [aCirc_def]; norm_num; linear_combination -hatGamma0_2_eq
  have h2 := hatN1_at_res (by linarith [hatGamma0_2_bounds.1]) (Or.inr rfl) ha2
  simp only [Nat.reduceEqDiff, ↓reduceIte] at h2
  rw [h2, ← hatN1ResCoeff2_def, hatN1Limit_def]
  simp only [Nat.reduceEqDiff, ↓reduceIte]; ext i j; fin_cases i <;> fin_cases j <;> simp [K2mat]

/-- Tight numerical enclosure `20.70 < hatN1ResCoeff1 ^ 2 < 20.71` (hence
`(hatN1Limit 1).det < -20.70`). -/
theorem hatN1ResCoeff1_sq_bounds : 20.70 < hatN1ResCoeff1 ^ 2 ∧ hatN1ResCoeff1 ^ 2 < 20.71 := by
  have ⟨hs1, hs2⟩ := hatGamma0_1_bounds; have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have hden_pos : 0 < 1 + 2 * hatGamma0_1 := by linarith
  have heq : (1 - 2 * hatGamma0_1) * (3 + 2 * hatGamma0_1) = 2.4 - 1.6 * hatGamma0_1 := by
    linear_combination -(1 / 5 : ℝ) * hatGamma0_1_eq
  have hsimpl : hatN1ResCoeff1 =
      -(5 / 4 : ℝ) * Real.pi * U2_00 * (2.4 - 1.6 * hatGamma0_1) / (1 + 2 * hatGamma0_1) := by
    rw [hatN1ResCoeff1_def, tildeBAlpha1_def, tildeBBeta1_def, heq]
    field_simp [hden_pos.ne']; ring
  rw [hsimpl, U2_00_def]
  have hf_lo : (2.994903 : ℝ) < (5 / 4 : ℝ) * Real.pi * 0.762646 := by linarith
  have hf_hi : (5 / 4 : ℝ) * Real.pi * 0.762646 < (2.994905 : ℝ) := by linarith
  have hr_lo : (2.096163 : ℝ) < 2.4 - 1.6 * hatGamma0_1 := by linarith
  have hr_hi : 2.4 - 1.6 * hatGamma0_1 < (2.096165 : ℝ) := by linarith
  have hnum_lo : (6.277805 : ℝ) < (5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) := by
    nlinarith
  have hnum_hi : (5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) < (6.277815 : ℝ) := by
    nlinarith
  have hc_lo : (4.54980 : ℝ) <
      (5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) / (1 + 2 * hatGamma0_1) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hc_hi :
      (5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) / (1 + 2 * hatGamma0_1) <
        (4.54982 : ℝ) := by rw [div_lt_iff₀ hden_pos]; nlinarith
  rw [show (-(5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) /
      (1 + 2 * hatGamma0_1)) ^ 2 =
      ((5 / 4 : ℝ) * Real.pi * 0.762646 * (2.4 - 1.6 * hatGamma0_1) /
        (1 + 2 * hatGamma0_1)) ^ 2 by ring]
  constructor <;> nlinarith

/-- Tight numerical enclosure `0.090 < hatN1ResCoeff2 ^ 2 < 0.091` (hence
`(hatN1Limit 2).det < -0.090`). -/
theorem hatN1ResCoeff2_sq_bounds : 0.090 < hatN1ResCoeff2 ^ 2 ∧ hatN1ResCoeff2 ^ 2 < 0.091 := by
  have ⟨hs1, hs2⟩ := hatGamma0_2_bounds; have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have hden_pos : 0 < 1 + 2 * hatGamma0_2 := by linarith
  have hsimpl : hatN1ResCoeff2 =
      -(5 / 6 : ℝ) * Real.pi * U2_10 * (1 - 2 * hatGamma0_2) *
        Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) / (1 + 2 * hatGamma0_2) := by
    rw [hatN1ResCoeff2_def, tildeBAlpha2_def]; field_simp [hden_pos.ne']; ring
  rw [hsimpl, U2_10_def]
  have hrad_eq : (1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2) = 2 - 2.4 * hatGamma0_2 := by
    linear_combination -(1 / 5 : ℝ) * hatGamma0_2_eq
  have hsq_lo : (1.08975 : ℝ) < Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) :=
    Real.lt_sqrt_of_sq_lt (by rw [hrad_eq]; norm_num at *; linarith)
  have hsq_hi : Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) < (1.08976 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [hrad_eq]; norm_num at *; linarith)
  have h1_lo : (0.46287 : ℝ) < (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) := by
    have : (1.433199 : ℝ) < (5 / 6 : ℝ) * Real.pi * 0.547442 := by linarith
    nlinarith
  have h1_hi : (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) < (0.46288 : ℝ) := by
    have : (5 / 6 : ℝ) * Real.pi * 0.547442 < (1.433200 : ℝ) := by linarith
    nlinarith
  have hnum_lo : (0.50441 : ℝ) < (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
      Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) := by nlinarith
  have hnum_hi : (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
      Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) < (0.50443 : ℝ) := by nlinarith
  have hc_lo : (0.30077 : ℝ) < (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
      Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) / (1 + 2 * hatGamma0_2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hc_hi : (5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
      Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) / (1 + 2 * hatGamma0_2) <
      (0.30079 : ℝ) := by rw [div_lt_iff₀ hden_pos]; nlinarith
  rw [show (-(5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
      Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) / (1 + 2 * hatGamma0_2)) ^ 2 =
      ((5 / 6 : ℝ) * Real.pi * 0.547442 * (1 - 2 * hatGamma0_2) *
        Real.sqrt ((1 - 2 * hatGamma0_2) * (3 + 2 * hatGamma0_2)) /
        (1 + 2 * hatGamma0_2)) ^ 2 by ring]
  constructor <;> nlinarith


end Papers.arxiv_2405_14593

end
