module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Compressible Euler Equations, Entropy Bijection, and Ismail–Roe Flux

Formalization of the one-dimensional compressible Euler equations, ideal-gas equation of state,
physical entropy pair, entropy-variable bijection, Ismail–Roe entropy-conservative two-point
numerical flux, and periodic Sod shock-tube initial condition from R. Klein, B. Sanderse,
P. Costa, R. Pecnik, and R. Henkes, *Entropy-Stable Model Reduction of One-Dimensional Hyperbolic
Systems using Rational Quadratic Manifolds*, `arXiv:2407.12627v1`. All results are proved under
standard Lean axioms.

## Main declarations

* **EOS, physical domain, flux, and entropy pair** (bridged to
  `PaperLib.Analysis.CompressibleEuler.{Entropy,EntropyPair}`): `eulerPressure`, `eulerDomain`,
  `eulerFlux`, `eulerSpecificEntropy`, `eulerEntropy`, `eulerEntropyFlux`, `eulerEntropyVar`,
  `thermoEntropy_one_one_eq`, `finToCons_mem_eulerAdmissibleSet_iff`,
  `eulerEntropy_eq_tadmorEntropy`, `eulerEntropyFlux_eq_tadmorEntropyFlux`,
  `eulerEntropyVar_eq_consToFin_tadmorEntropyVar`, `euler_entropyVar_last_neg`,
  `strictConvexOn_eulerEntropy`, `hasFDerivAt_eulerEntropy`, `differentiableAt_eulerEntropy`,
  `fderiv_eulerEntropy_apply`, `euler_entropy_compatibility`, `fluxPotential_euler`.
* **Repaired inverse entropy-variable map and bijection**: `eulerInverse`,
  `eulerInverse_mem_domain`, `eulerInverse_eulerEntropyVar`, `eulerEntropyVar_eulerInverse`,
  `injOn_eulerEntropyVar`.
* **Ismail–Roe parameter vector and EC flux**: `ismailRoeParam`, `ismailRoeECFlux`,
  `ismailRoeParam_pos_zero`, `ismailRoeParam_pos_two`, `isConsistentFlux_ismailRoeECFlux`,
  `isSymmetricFlux_ismailRoeECFlux`, `isEntropyConservativeFlux_ismailRoeECFlux`.
* **Periodic Sod shock-tube initial condition**: `sodInitialDensity`, `sodInitialVelocity`,
  `sodInitialPressure`, `sodInitialState`, `sodInitialState_mem_domain`.

## Source correspondence & errata

Corresponds to `sections/Experiments.tex` (`\label{sec:euler}`, lines 310–378). In lines
344–346, the displayed inverse
formula `u(η)` has two sign typos (`- [η₁ - (1/2) η₂² / η₃]` in the exponential and `-η₂` in the
momentum entry); `eulerInverse` incorporates both sign corrections and is proved to be the
two-sided inverse of `eulerEntropyVar` between `eulerDomain γ` and `{η | η 2 < 0}` for `1 < γ`.
-/

public section

open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2407_12627

/-! ### Compressible Euler Equations, Equation of State, and Entropy Pair -/

private theorem finToCons_one_norm_sq (u : Fin 3 → ℝ) :
    ‖(CompressibleEuler.finToCons u (d := 1)).2.1‖ ^ 2 = (u 1) ^ 2 := by
  have h1 : (CompressibleEuler.finToCons u (d := 1)).2.1 0 = u 1 :=
    CompressibleEuler.finToCons_momentum_apply u 0
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1,
    Real.norm_eq_abs, sq_abs]

private theorem finToCons_one_energy (u : Fin 3 → ℝ) :
    (CompressibleEuler.finToCons u (d := 1)).2.2 = u 2 :=
  CompressibleEuler.finToCons_energy u

private theorem finToCons_one_fst (u : Fin 3 → ℝ) :
    (CompressibleEuler.finToCons u (d := 1)).1 = u 0 := rfl

private theorem finToCons_one_velocity (u : Fin 3 → ℝ) :
    CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons u (d := 1)) 0 = u 1 / u 0 := by
  rw [CompressibleEuler.velocityOfCons_apply, CompressibleEuler.finToCons_momentum_apply]
  rfl

private theorem finToCons_one_velocity_norm_sq (u : Fin 3 → ℝ) :
    ‖CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons u (d := 1))‖ ^ 2 =
      (u 1 / u 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    finToCons_one_velocity, Real.norm_eq_abs, sq_abs]

/-- Ideal-gas pressure `p(u) = (u₂ - (1/2) u₁² / u₀) (γ - 1)`, defined via
`CompressibleEuler.eulerPressureOfCons`. -/
noncomputable def eulerPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons u)

theorem eulerPressure_def (γ : ℝ) :
    eulerPressure γ =
      fun u ↦ CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons u) := by
  rfl

@[simp] theorem eulerPressure_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (u 2 - (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0) * (γ - 1) := by
  rw [eulerPressure, CompressibleEuler.eulerPressureOfCons_def, finToCons_one_energy,
    finToCons_one_norm_sq, finToCons_one_fst]
  ring

/-- Admissible physical states with `0 < u₀` and `0 < p(u)` (`1 < γ`), bridged directly from
`CompressibleEuler.eulerAdmissibleSet 1`. -/
def eulerDomain (γ : ℝ) : Set (Fin 3 → ℝ) :=
  {u | 1 < γ → CompressibleEuler.finToCons u (d := 1) ∈ CompressibleEuler.eulerAdmissibleSet 1} ∩
    {u | 0 < u 0 ∧ 0 < eulerPressure γ u}

theorem eulerDomain_def (γ : ℝ) :
    eulerDomain γ = {u | 0 < u 0 ∧ 0 < eulerPressure γ u} := by
  ext u
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hγ ↦ ?_, h⟩⟩
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, finToCons_one_fst, finToCons_one_energy,
    finToCons_one_norm_sq]
  have hp := h.2
  rw [eulerPressure_apply] at hp
  have hdiff : 0 < u 2 - (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr hγ)).mp hp
  refine ⟨h.1, ?_⟩
  linarith [show (u 1) ^ 2 / (2 * u 0) = (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 by ring]

@[simp] theorem mem_eulerDomain_iff (γ : ℝ) (u : Fin 3 → ℝ) :
    u ∈ eulerDomain γ ↔ 0 < u 0 ∧ 0 < eulerPressure γ u := by
  rw [eulerDomain_def, Set.mem_ofPred_eq]

/-- Bridge between `eulerDomain γ` (`1 < γ`) and `CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem finToCons_mem_eulerAdmissibleSet_iff {γ : ℝ} (hγ : 1 < γ) (u : Fin 3 → ℝ) :
    CompressibleEuler.finToCons u (d := 1) ∈ CompressibleEuler.eulerAdmissibleSet 1 ↔
      u ∈ eulerDomain γ := by
  rw [mem_eulerDomain_iff, CompressibleEuler.mem_eulerAdmissibleSet_iff, eulerPressure_apply,
    finToCons_one_fst, finToCons_one_energy, finToCons_one_norm_sq]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  constructor
  · rintro ⟨hu0, hinter⟩
    refine ⟨hu0, mul_pos ?_ hγ1⟩
    linarith [show (u 1) ^ 2 / (2 * u 0) = (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 by ring]
  · rintro ⟨hu0, hp⟩
    refine ⟨hu0, ?_⟩
    have hinter := (mul_pos_iff_of_pos_right hγ1).mp hp
    linarith [show (u 1) ^ 2 / (2 * u 0) = (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 by ring]

/-- Physical flux vector `f(u) = [u₁, u₁² / u₀ + p(u), (u₂ + p(u)) (u₁ / u₀)]ᵀ`, bridged to
`CompressibleEuler.eulerFlux γ 0`. -/
noncomputable def eulerFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  CompressibleEuler.consToFin
    (CompressibleEuler.eulerFlux γ (0 : Fin 1) (CompressibleEuler.finToCons u))

theorem eulerFlux_def (γ : ℝ) :
    eulerFlux γ = fun u ↦ CompressibleEuler.consToFin
      (CompressibleEuler.eulerFlux γ (0 : Fin 1) (CompressibleEuler.finToCons u)) := by
  rfl

@[simp] theorem eulerFlux_apply_zero (γ : ℝ) (u : Fin 3 → ℝ) : eulerFlux γ u 0 = u 1 := by
  rw [eulerFlux, CompressibleEuler.consToFin_zero_idx, CompressibleEuler.eulerFlux_fst,
    CompressibleEuler.finToCons_momentum_apply]
  rfl

@[simp] theorem eulerFlux_apply_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 1 = (u 1) ^ 2 / u 0 + eulerPressure γ u := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  rw [eulerFlux, h1, CompressibleEuler.consToFin_momentum_idx,
    CompressibleEuler.eulerFlux_momentum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    CompressibleEuler.finToCons_momentum_apply, finToCons_one_fst]
  have hsing : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  change (u 1 / u 0) * u 1 +
      eulerPressure γ u * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
    (u 1) ^ 2 / u 0 + eulerPressure γ u
  rw [hsing, mul_one]; ring

@[simp] theorem eulerFlux_apply_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 2 = (u 2 + eulerPressure γ u) * (u 1 / u 0) := by
  have h2 : (2 : Fin 3) = Fin.last (1 + 1) := rfl
  rw [eulerFlux, h2, CompressibleEuler.consToFin_last_idx, CompressibleEuler.eulerFlux_energy]
  rfl

/-- Specific thermodynamic entropy `σ(u) = ln(p(u) / u₀^γ)`, bridged to
`CompressibleEuler.idealGasSpecificEntropy`. -/
noncomputable def eulerSpecificEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  if eulerPressure γ u = 0 ∨ (u 0) ^ γ = 0 then Real.log (eulerPressure γ u / (u 0) ^ γ)
  else -CompressibleEuler.idealGasSpecificEntropy γ (u 0) (eulerPressure γ u) +
    Real.log (γ - 1)

theorem eulerSpecificEntropy_def (γ : ℝ) :
    eulerSpecificEntropy γ = fun u ↦ Real.log (eulerPressure γ u / (u 0) ^ γ) := by
  ext u
  rw [eulerSpecificEntropy]
  split_ifs with h
  · rfl
  · push Not at h
    rcases h with ⟨hp, h0⟩
    have hγ : γ - 1 ≠ 0 := fun h1 ↦ hp (by rw [eulerPressure_apply, h1, mul_zero])
    rw [CompressibleEuler.idealGasSpecificEntropy_def, neg_neg,
      Real.log_div hp (mul_ne_zero hγ h0), Real.log_mul hγ h0, Real.log_div hp h0]
    ring

@[simp] theorem eulerSpecificEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerSpecificEntropy γ u = Real.log (eulerPressure γ u / (u 0) ^ γ) := by
  rw [eulerSpecificEntropy_def]

/-- Exact bridge between `CompressibleEuler.thermoEntropy γ 1 1` and `eulerSpecificEntropy γ` on
`eulerDomain γ`. -/
theorem thermoEntropy_one_one_eq {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    CompressibleEuler.thermoEntropy γ 1 1 (u 0) (eulerPressure γ u) =
      eulerSpecificEntropy γ u := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρg : 0 < (u 0) ^ γ := Real.rpow_pos_of_pos hu0 γ
  rw [CompressibleEuler.thermoEntropy_def, div_one, div_one, eulerSpecificEntropy_apply,
    Real.log_div hp.ne' hρg.ne', Real.log_rpow hu0]

/-- Mathematical entropy density `s(u) = -(u₀ σ(u)) / (γ - 1)`, bridged to
`CompressibleEuler.tadmorEntropy γ 1 1`. -/
noncomputable def eulerEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 0 * eulerSpecificEntropy γ u) / (γ - 1)

theorem eulerEntropy_def (γ : ℝ) :
    eulerEntropy γ = fun u ↦ -(u 0 * eulerSpecificEntropy γ u) / (γ - 1) := by rfl

@[simp] theorem eulerEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropy γ u = -(u 0 * eulerSpecificEntropy γ u) / (γ - 1) := by rfl

/-- Exact bridge from `CompressibleEuler.tadmorEntropy γ 1 1` to `eulerEntropy γ` on
`eulerDomain γ` (`1 < γ`). -/
theorem eulerEntropy_eq_tadmorEntropy {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerDomain γ) :
    eulerEntropy γ u =
      CompressibleEuler.tadmorEntropy γ 1 1 (CompressibleEuler.finToCons u) := by
  rw [CompressibleEuler.tadmorEntropy_def, show CompressibleEuler.eulerPressureOfCons γ
      (CompressibleEuler.finToCons u) = eulerPressure γ u from rfl,
    finToCons_one_fst, thermoEntropy_one_one_eq hγ hu, eulerEntropy_apply]
  ring

/-- Strict convexity of `eulerEntropy γ` on `eulerDomain γ` for `1 < γ`, derived directly from
`CompressibleEuler.strictConvexOn_tadmorEntropy`. -/
theorem strictConvexOn_eulerEntropy {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (eulerDomain γ) (eulerEntropy γ) := by
  refine ⟨?_, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  · intro u hu v hv a b ha hb hab
    rw [← finToCons_mem_eulerAdmissibleSet_iff hγ] at hu hv ⊢
    rw [map_add, map_smul, map_smul]
    exact CompressibleEuler.convex_eulerAdmissibleSet 1 hu hv ha hb hab
  · have hu' : CompressibleEuler.finToCons u (d := 1) ∈ CompressibleEuler.eulerAdmissibleSet 1 :=
      (finToCons_mem_eulerAdmissibleSet_iff hγ u).mpr hu
    have hv' : CompressibleEuler.finToCons v (d := 1) ∈ CompressibleEuler.eulerAdmissibleSet 1 :=
      (finToCons_mem_eulerAdmissibleSet_iff hγ v).mpr hv
    have huv' : CompressibleEuler.finToCons u (d := 1) ≠ CompressibleEuler.finToCons v (d := 1) :=
      fun h ↦ huv (CompressibleEuler.finToCons.injective h)
    have hcv : a • u + b • v ∈ eulerDomain γ := by
      rw [← finToCons_mem_eulerAdmissibleSet_iff hγ, map_add, map_smul, map_smul]
      exact CompressibleEuler.convex_eulerAdmissibleSet 1 hu' hv' ha.le hb.le hab
    have hstrict := (CompressibleEuler.strictConvexOn_tadmorEntropy (d := 1) hγ one_pos
      one_pos).2 hu' hv' huv' ha hb hab
    rw [eulerEntropy_eq_tadmorEntropy hγ hcv, eulerEntropy_eq_tadmorEntropy hγ hu,
      eulerEntropy_eq_tadmorEntropy hγ hv, map_add, map_smul, map_smul]
    simpa only [smul_eq_mul] using hstrict

/-- Mathematical entropy flux `F(u) = (u₁ / u₀) s(u)` associated with `eulerEntropy`, bridged to
`CompressibleEuler.tadmorEntropyFlux`. -/
noncomputable def eulerEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (u 1 / u 0) * eulerEntropy γ u

theorem eulerEntropyFlux_def (γ : ℝ) :
    eulerEntropyFlux γ = fun u ↦ (u 1 / u 0) * eulerEntropy γ u := by rfl

@[simp] theorem eulerEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyFlux γ u = (u 1 / u 0) * eulerEntropy γ u := by rfl

/-- Exact bridge from `CompressibleEuler.tadmorEntropyFlux γ 1 1` to `eulerEntropyFlux` on
`eulerDomain γ`. -/
theorem eulerEntropyFlux_eq_tadmorEntropyFlux {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerDomain γ) :
    eulerEntropyFlux γ u =
      CompressibleEuler.tadmorEntropyFlux γ 1 1 (0 : Fin 1) (CompressibleEuler.finToCons u) := by
  rw [eulerEntropyFlux_apply, eulerEntropy_eq_tadmorEntropy hγ hu,
    CompressibleEuler.tadmorEntropyFlux_def, finToCons_one_velocity, mul_comm]

/-- Entropy variables
`η(u) = [(γ - σ(u)) / (γ - 1) - u₁² / (2 u₀ p(u)), u₁ / p(u), -u₀ / p(u)]ᵀ`, bridged to
`CompressibleEuler.tadmorEntropyVar`. -/
noncomputable def eulerEntropyVar (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(γ - eulerSpecificEntropy γ u) / (γ - 1) - (u 1) ^ 2 / (2 * u 0 * eulerPressure γ u),
    u 1 / eulerPressure γ u, -u 0 / eulerPressure γ u]

theorem eulerEntropyVar_def (γ : ℝ) :
    eulerEntropyVar γ = fun u ↦
      ![(γ - eulerSpecificEntropy γ u) / (γ - 1) - (u 1) ^ 2 / (2 * u 0 * eulerPressure γ u),
        u 1 / eulerPressure γ u, -u 0 / eulerPressure γ u] := by rfl

@[simp] theorem eulerEntropyVar_apply_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVar γ u 0 =
      (γ - eulerSpecificEntropy γ u) / (γ - 1) -
        (u 1) ^ 2 / (2 * u 0 * eulerPressure γ u) := by rfl

@[simp] theorem eulerEntropyVar_apply_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVar γ u 1 = u 1 / eulerPressure γ u := by rfl

@[simp] theorem eulerEntropyVar_apply_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVar γ u 2 = -u 0 / eulerPressure γ u := by rfl

/-- Exact bridge between `CompressibleEuler.tadmorEntropyVar γ 1 1` and `eulerEntropyVar γ` on
`eulerDomain γ` (`1 < γ`). -/
theorem eulerEntropyVar_eq_consToFin_tadmorEntropyVar {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerDomain γ) :
    eulerEntropyVar γ u =
      CompressibleEuler.consToFin
        (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons u)) := by
  have hu0 : u 0 ≠ 0 := ((mem_eulerDomain_iff γ u).mp hu).1.ne'
  have hp : eulerPressure γ u ≠ 0 := ((mem_eulerDomain_iff γ u).mp hu).2.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  ext i; fin_cases i
  · rw [Fin.zero_eta, CompressibleEuler.consToFin_zero_idx, CompressibleEuler.tadmorEntropyVar_fst,
      eulerEntropyVar_apply_zero, finToCons_one_fst, finToCons_one_velocity_norm_sq,
      show CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons u) =
        eulerPressure γ u from rfl,
      thermoEntropy_one_one_eq hγ hu]
    field_simp
  · change eulerEntropyVar γ u 1 =
      CompressibleEuler.consToFin
        (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons u))
        (0 : Fin 1).castSucc.succ
    rw [CompressibleEuler.consToFin_momentum_idx, CompressibleEuler.tadmorEntropyVar_momentum,
      PiLp.smul_apply, smul_eq_mul, finToCons_one_fst, finToCons_one_velocity,
      show CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons u) =
        eulerPressure γ u from rfl,
      eulerEntropyVar_apply_one]
    field_simp
  · change eulerEntropyVar γ u 2 =
      CompressibleEuler.consToFin
        (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons u))
        (Fin.last (1 + 1))
    rw [CompressibleEuler.consToFin_last_idx, CompressibleEuler.tadmorEntropyVar_energy,
      finToCons_one_fst,
      show CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons u) =
        eulerPressure γ u from rfl,
      eulerEntropyVar_apply_two]
    ring

/-- On `eulerDomain γ`, the third entropy variable `-u₀ / p(u)` is strictly negative. -/
theorem euler_entropyVar_last_neg {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    eulerEntropyVar γ u 2 < 0 := by
  rw [mem_eulerDomain_iff] at hu; rw [eulerEntropyVar_apply_two, neg_div]
  exact neg_lt_zero.mpr (div_pos hu.1 hu.2)

private theorem euler_energy_eq {γ : ℝ} (hγ : 1 < γ) (u : Fin 3 → ℝ) :
    u 2 = eulerPressure γ u / (γ - 1) + (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [eulerPressure_apply]; field_simp; ring

private noncomputable def coordCLM (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private theorem coordCLM_apply (w v : Fin 3 → ℝ) : coordCLM w v = w ⬝ᵥ v := by
  simp [coordCLM, dotProduct]

private theorem hasFDerivAt_div_aux {f g : (Fin 3 → ℝ) → ℝ} {f' g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {u : Fin 3 → ℝ} (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hg0 : g u ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w) ((f u * -(g u ^ 2)⁻¹) • g' + (g u)⁻¹ • f') u := by
  have hmul := hf.mul ((hasDerivAt_inv hg0).comp_hasFDerivAt u hg)
  rw [smul_smul] at hmul
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ div_eq_mul_inv (f w) (g w))

private theorem hasFDerivAt_eulerPressure {γ : ℝ} {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (eulerPressure γ)
      (coordCLM ![(γ - 1) * ((u 1) ^ 2 / (2 * (u 0) ^ 2)), -(γ - 1) * (u 1 / u 0), γ - 1]) u := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have h0 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1) p1 u := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2) p2 u := p2.hasFDerivAt
  have hp_eq : eulerPressure γ =ᶠ[nhds u]
      fun w : Fin 3 → ℝ ↦ (w 2 - 2⁻¹ * (w 1 * w 1) / w 0) * (γ - 1) :=
    Filter.Eventually.of_forall fun w ↦ by rw [eulerPressure_apply]; simp [sq]
  have hp_raw := (((h2.sub (hasFDerivAt_div_aux ((h1.mul h1).const_mul (2⁻¹ : ℝ)) h0 hu0)).mul_const
    (γ - 1)).congr_of_eventuallyEq hp_eq)
  convert hp_raw using 1
  ext v; rw [coordCLM_apply]
  simp only [dotProduct, Fin.isValue, neg_sub, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.mul_apply, mul_neg, neg_smul, smul_add, smul_apply,
    sub_apply, ContinuousLinearMap.proj_apply, add_apply, neg_apply, smul_eq_mul, p2, p0, p1]
  simp_rw [inv_eq_one_div]; field_simp; ring

/-- Fréchet derivative of `eulerEntropy γ` at `u ∈ eulerDomain γ` (`1 < γ`): derived directly from
`CompressibleEuler.hasFDerivAt_tadmorEntropy`. -/
theorem hasFDerivAt_eulerEntropy {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ) (hu : u ∈ eulerDomain γ) :
    HasFDerivAt (eulerEntropy γ)
      (∑ i : Fin 3,
        eulerEntropyVar γ u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
      u := by
  have hu' : CompressibleEuler.finToCons u (d := 1) ∈ CompressibleEuler.eulerAdmissibleSet 1 :=
    (finToCons_mem_eulerAdmissibleSet_iff hγ u).mpr hu
  have hlin : HasFDerivAt (fun w : Fin 3 → ℝ ↦ CompressibleEuler.finToCons w (d := 1))
      (CompressibleEuler.finToCons (d := 1)).toContinuousLinearMap u :=
    (CompressibleEuler.finToCons (d := 1)).toContinuousLinearMap.hasFDerivAt
  have hTad := (CompressibleEuler.hasFDerivAt_tadmorEntropy (d := 1) hγ one_pos one_pos hu').comp
    u hlin
  have hopen : IsOpen (eulerDomain γ) := by
    have heq : eulerDomain γ =
        (fun w : Fin 3 → ℝ ↦ CompressibleEuler.finToCons w (d := 1)) ⁻¹'
          CompressibleEuler.eulerAdmissibleSet 1 :=
      Set.ext fun w ↦ (finToCons_mem_eulerAdmissibleSet_iff hγ w).symm
    rw [heq]
    exact (CompressibleEuler.isOpen_eulerAdmissibleSet 1).preimage
      (CompressibleEuler.finToCons (d := 1)).toContinuousLinearMap.continuous
  have hev : eulerEntropy γ =ᶠ[nhds u]
      fun w ↦ CompressibleEuler.tadmorEntropy γ 1 1 (CompressibleEuler.finToCons w) := by
    filter_upwards [hopen.mem_nhds hu] with w hw
    exact eulerEntropy_eq_tadmorEntropy hγ hw
  refine (hTad.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply]
  change CompressibleEuler.consInnerCLM
      (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons u))
      (CompressibleEuler.finToCons v) =
    (∑ i : Fin 3,
      eulerEntropyVar γ u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) v
  rw [CompressibleEuler.consInnerCLM_apply, ← CompressibleEuler.consToFin_dotProduct,
    CompressibleEuler.consToFin_finToCons, eulerEntropyVar_eq_consToFin_tadmorEntropyVar hγ hu]
  simp [dotProduct, Fin.sum_univ_three]

/-- Differentiability of `eulerEntropy γ` on `eulerDomain γ` for `1 < γ`. -/
theorem differentiableAt_eulerEntropy {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ)
    (hu : u ∈ eulerDomain γ) : DifferentiableAt ℝ (eulerEntropy γ) u :=
  (hasFDerivAt_eulerEntropy hγ hu).differentiableAt

/-- Directional derivative identity `fderiv ℝ (eulerEntropy γ) u v = eulerEntropyVar γ u ⬝ᵥ v`. -/
theorem fderiv_eulerEntropy_apply {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ)
    (hu : u ∈ eulerDomain γ) (v : Fin 3 → ℝ) :
    fderiv ℝ (eulerEntropy γ) u v = eulerEntropyVar γ u ⬝ᵥ v := by
  rw [(hasFDerivAt_eulerEntropy hγ hu).fderiv]; simp [dotProduct]

/-- Continuous entropy compatibility `η(u) ⬝ᵥ Df(u)(v) = DF(u)(v)` on `eulerDomain γ` (`1 < γ`). -/
theorem euler_entropy_compatibility {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ)
    (hu : u ∈ eulerDomain γ) (v : Fin 3 → ℝ) :
    eulerEntropyVar γ u ⬝ᵥ fderiv ℝ (eulerFlux γ) u v =
      fderiv ℝ (eulerEntropyFlux γ) u v := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hp_ne : eulerPressure γ u ≠ 0 := hp.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have h0 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1) p1 u := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2) p2 u := p2.hasFDerivAt
  have hp_deriv := hasFDerivAt_eulerPressure (γ := γ) hu0_ne
  have hvel := hasFDerivAt_div_aux h1 h0 hu0_ne
  have hmom := (hasFDerivAt_div_aux (h1.mul h1) h0 hu0_ne).add hp_deriv
  have hene := (h2.add hp_deriv).mul hvel
  let L1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (u 1 * u 1 * -(u 0 ^ 2)⁻¹) • p0 + (u 0)⁻¹ • (u 1 • p1 + u 1 • p1) +
      coordCLM ![(γ - 1) * ((u 1) ^ 2 / (2 * (u 0) ^ 2)), -(γ - 1) * (u 1 / u 0), γ - 1]
  let L2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (u 2 + eulerPressure γ u) • ((u 1 * -(u 0 ^ 2)⁻¹) • p0 + (u 0)⁻¹ • p1) +
      (u 1 / u 0) • (p2 +
        coordCLM ![(γ - 1) * ((u 1) ^ 2 / (2 * (u 0) ^ 2)), -(γ - 1) * (u 1 / u 0), γ - 1])
  have hflux : HasFDerivAt (eulerFlux γ) (ContinuousLinearMap.pi ![p1, L1, L2]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ eulerFlux_apply_zero γ w)
    · exact hmom.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [eulerFlux_apply_one, sq])
    · exact hene.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [eulerFlux_apply_two])
  have hF : HasFDerivAt (eulerEntropyFlux γ)
      ((u 1 / u 0) •
          (∑ i : Fin 3,
            eulerEntropyVar γ u i •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) +
        eulerEntropy γ u • ((u 1 * -(u 0 ^ 2)⁻¹) • p0 + (u 0)⁻¹ • p1)) u :=
    (hvel.mul (hasFDerivAt_eulerEntropy hγ hu)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ eulerEntropyFlux_apply γ w)
  rw [hflux.fderiv, hF.fderiv]
  simp only [dotProduct, Fin.isValue, mul_neg, neg_smul, smul_add, neg_sub, smul_neg,
    ContinuousLinearMap.coe_pi', Fin.sum_univ_three, eulerEntropyVar_apply_zero,
    eulerSpecificEntropy_apply, Matrix.cons_val_zero, ContinuousLinearMap.proj_apply,
    eulerEntropyVar_apply_one, Matrix.cons_val_one, add_apply, neg_apply, smul_apply, smul_eq_mul,
    coordCLM_apply, Matrix.cons_val, eulerEntropyVar_apply_two, eulerEntropy_apply, p1, L1, p0,
    L2, p2]
  rw [euler_energy_eq hγ u]; simp_rw [inv_eq_one_div]; field_simp; ring

/-- Closed-form Tadmor flux potential `ψ(u) = u₁` on `eulerDomain γ` (`1 < γ`), derived via
`CompressibleEuler.consInner_tadmorEntropyVar_eulerFlux_sub`. -/
theorem fluxPotential_euler {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ) (hu : u ∈ eulerDomain γ) :
    fluxPotential (eulerFlux γ) (eulerEntropyFlux γ) (eulerEntropyVar γ) u = u 1 := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hTad := CompressibleEuler.consInner_tadmorEntropyVar_eulerFlux_sub (d := 1) hγ.ne'
    (0 : Fin 1) (ρRef := 1) (pRef := 1) (U := CompressibleEuler.finToCons u)
    (by simpa [finToCons_one_fst] using hu0.ne')
    (by change eulerPressure γ u ≠ 0; exact hp.ne')
  rw [fluxPotential_apply, eulerFlux_def,
    eulerEntropyVar_eq_consToFin_tadmorEntropyVar hγ hu,
    eulerEntropyFlux_eq_tadmorEntropyFlux hγ hu,
    CompressibleEuler.consToFin_dotProduct]
  simpa only [CompressibleEuler.tadmorEntropyPotential_def,
    CompressibleEuler.finToCons_momentum_apply, show (0 : Fin 1).castSucc.succ = 1 from rfl] using
      hTad

/-! ### Repaired Inverse Entropy-Variable Map and Bijection -/

/-- Inverse mapping `u(η)` from entropy variables `η` (`η₂ < 0`) to conserved variables
(incorporating both sign corrections to the source formula). -/
noncomputable def eulerInverse (γ : ℝ) (η : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) •
    ![(-η 2) ^ (1 / (1 - γ)),
      η 1 * (-η 2) ^ (γ / (1 - γ)),
      ((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))]

theorem eulerInverse_def (γ : ℝ) :
    eulerInverse γ = fun η ↦
      Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) •
        ![(-η 2) ^ (1 / (1 - γ)),
          η 1 * (-η 2) ^ (γ / (1 - γ)),
          ((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))] := by rfl
@[simp] theorem eulerInverse_apply_zero (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverse γ η 0 =
      Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (-η 2) ^ (1 / (1 - γ)) := by rfl
@[simp] theorem eulerInverse_apply_one (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverse γ η 1 =
      Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (η 1 * (-η 2) ^ (γ / (1 - γ))) := by rfl
@[simp] theorem eulerInverse_apply_two (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverse γ η 2 =
      Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))) := by rfl

private theorem eulerPressure_eulerInverse {γ : ℝ} {η : Fin 3 → ℝ} (hγ : 1 < γ) (hη : η 2 < 0) :
    eulerPressure γ (eulerInverse γ η) =
      Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (-η 2) ^ (γ / (1 - γ)) := by
  set E := Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)); set a := -η 2
  have ha : 0 < a := neg_pos.mpr hη; have hE_ne : E ≠ 0 := (Real.exp_pos _).ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'; have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.ne
  have hsq : (a ^ (γ / (1 - γ))) ^ 2 = a ^ ((2 * γ) / (1 - γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
  have hdiv : a ^ ((2 * γ) / (1 - γ)) / a ^ (1 / (1 - γ)) = a ^ ((2 * γ - 1) / (1 - γ)) := by
    rw [← Real.rpow_sub ha]; congr 1; ring
  have hmul : a * a ^ ((2 * γ - 1) / (1 - γ)) = a ^ (γ / (1 - γ)) := by
    calc
      a * a ^ ((2 * γ - 1) / (1 - γ))
          = a ^ (1 : ℝ) * a ^ ((2 * γ - 1) / (1 - γ)) := by rw [Real.rpow_one]
      _ = a ^ (1 + (2 * γ - 1) / (1 - γ)) := (Real.rpow_add ha 1 _).symm
      _ = a ^ (γ / (1 - γ)) := by congr 1; field_simp; ring
  rw [eulerPressure_apply, eulerInverse_apply_zero, eulerInverse_apply_one, eulerInverse_apply_two]
  change (E * (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * a ^ ((2 * γ - 1) / (1 - γ))) -
      (2⁻¹ : ℝ) * (E * (η 1 * a ^ (γ / (1 - γ)))) ^ 2 / (E * a ^ (1 / (1 - γ)))) * (γ - 1) =
    E * a ^ (γ / (1 - γ))
  have hkin : (E * (η 1 * a ^ (γ / (1 - γ)))) ^ 2 / (E * a ^ (1 / (1 - γ))) =
      E * (η 1) ^ 2 * a ^ ((2 * γ - 1) / (1 - γ)) := by
    calc
      (E * (η 1 * a ^ (γ / (1 - γ)))) ^ 2 / (E * a ^ (1 / (1 - γ)))
          = (E ^ 2 * (η 1) ^ 2 / E) * ((a ^ (γ / (1 - γ))) ^ 2 / a ^ (1 / (1 - γ))) := by ring
      _ = E * (η 1) ^ 2 * (a ^ ((2 * γ) / (1 - γ)) / a ^ (1 / (1 - γ))) := by
        rw [hsq]; congr 1; field_simp
      _ = E * (η 1) ^ 2 * a ^ ((2 * γ - 1) / (1 - γ)) := by rw [hdiv]
  rw [mul_div_assoc, hkin, show (E * (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) *
      a ^ ((2 * γ - 1) / (1 - γ))) - (2⁻¹ : ℝ) * (E * (η 1) ^ 2 * a ^ ((2 * γ - 1) / (1 - γ)))) *
      (γ - 1) = E * (a * a ^ ((2 * γ - 1) / (1 - γ))) by
    change _ = E * ((-η 2) * a ^ ((2 * γ - 1) / (1 - γ))); field_simp; ring, hmul]

/-- Whenever `1 < γ` and `η 2 < 0`, `eulerInverse γ η ∈ eulerDomain γ`. -/
theorem eulerInverse_mem_domain {γ : ℝ} {η : Fin 3 → ℝ} (hγ : 1 < γ) (hη : η 2 < 0) :
    eulerInverse γ η ∈ eulerDomain γ := by
  rw [mem_eulerDomain_iff, eulerInverse_apply_zero, eulerPressure_eulerInverse hγ hη]
  have ha : 0 < -η 2 := neg_pos.mpr hη
  exact ⟨mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ha _),
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ha _)⟩

/-- Left-inverse identity `eulerInverse γ (eulerEntropyVar γ u) = u` on `eulerDomain γ`
(`1 < γ`). -/
theorem eulerInverse_eulerEntropyVar {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ)
    (hu : u ∈ eulerDomain γ) : eulerInverse γ (eulerEntropyVar γ u) = u := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  set p := eulerPressure γ u with hp_def; set η := eulerEntropyVar γ u with hη_def
  set E := Real.exp (γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) with hE_def
  set a := -η 2 with ha_def
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hp_ne : p ≠ 0 := hp.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'; have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.ne
  have ha_eq : a = u 0 / p := by rw [ha_def, hη_def, eulerEntropyVar_apply_two, ← hp_def]; ring
  have ha_pos : 0 < a := ha_eq ▸ div_pos hu0 hp
  have hexp_arg : γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2) =
      eulerSpecificEntropy γ u / (1 - γ) := by
    rw [hη_def, eulerEntropyVar_apply_zero, eulerEntropyVar_apply_one, eulerEntropyVar_apply_two,
      ← hp_def]; field_simp; ring
  have hq_pos : 0 < p / (u 0) ^ γ := div_pos hp (Real.rpow_pos_of_pos hu0 γ)
  have hE_eq : E = (p / (u 0) ^ γ) ^ (1 / (1 - γ)) := by
    rw [hE_def, hexp_arg, eulerSpecificEntropy_apply, ← hp_def, Real.rpow_def_of_pos hq_pos]
    congr 1; ring
  have hEa : E * a ^ (1 / (1 - γ)) = u 0 := by
    rw [hE_eq, ha_eq, ← Real.mul_rpow hq_pos.le (div_pos hu0 hp).le]
    have hprod : p / (u 0) ^ γ * (u 0 / p) = (u 0) ^ (1 - γ) := by
      calc
        p / (u 0) ^ γ * (u 0 / p) = u 0 / (u 0) ^ γ := by field_simp
        _ = (u 0) ^ (1 : ℝ) / (u 0) ^ γ := by rw [Real.rpow_one]
        _ = (u 0) ^ (1 - γ) := (Real.rpow_sub hu0 1 γ).symm
    rw [hprod, ← Real.rpow_mul hu0.le, show (1 - γ) * (1 / (1 - γ)) = 1 by field_simp,
      Real.rpow_one]
  ext i; fin_cases i
  · simpa only [Fin.zero_eta, eulerInverse_apply_zero, ← hE_def, ← ha_def] using hEa
  · simp only [Fin.mk_one, eulerInverse_apply_one, ← hE_def, ← ha_def]
    have ha_pow1 : a ^ (γ / (1 - γ)) = a ^ (1 / (1 - γ)) / a := by
      calc
        a ^ (γ / (1 - γ)) = a ^ (1 / (1 - γ) - 1) := by congr 1; field_simp; ring
        _ = a ^ (1 / (1 - γ)) / a ^ (1 : ℝ) := Real.rpow_sub ha_pos _ 1
        _ = a ^ (1 / (1 - γ)) / a := by rw [Real.rpow_one]
    rw [ha_pow1, show E * (η 1 * (a ^ (1 / (1 - γ)) / a)) =
      (E * a ^ (1 / (1 - γ))) * (η 1 / a) by ring,
      hEa, ha_eq, hη_def, eulerEntropyVar_apply_one, ← hp_def]; field_simp
  · simp only [Fin.reduceFinMk, eulerInverse_apply_two, ← hE_def, ← ha_def]
    have ha_pow2 : a ^ ((2 * γ - 1) / (1 - γ)) = a ^ (1 / (1 - γ)) / a ^ 2 := by
      rw [show a ^ 2 = a ^ (2 : ℝ) from (Real.rpow_two a).symm, ← Real.rpow_sub ha_pos]
      congr 1; field_simp; ring
    rw [ha_pow2, show E * (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (a ^ (1 / (1 - γ)) / a ^ 2)) =
      (E * a ^ (1 / (1 - γ))) * (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) / a ^ 2) by ring,
      hEa, ha_eq, hη_def, eulerEntropyVar_apply_one, eulerEntropyVar_apply_two, ← hp_def]
    rw [show u 0 * (((2⁻¹ : ℝ) * (u 1 / p) ^ 2 - (-u 0 / p) / (γ - 1)) / (u 0 / p) ^ 2) =
      (2⁻¹ : ℝ) * (u 1) ^ 2 / u 0 + p / (γ - 1) by field_simp; ring, hp_def, eulerPressure_apply]
    field_simp; ring

/-- Right-inverse identity `eulerEntropyVar γ (eulerInverse γ η) = η` for `1 < γ` and `η 2 < 0`. -/
theorem eulerEntropyVar_eulerInverse {γ : ℝ} {η : Fin 3 → ℝ} (hγ : 1 < γ) (hη : η 2 < 0) :
    eulerEntropyVar γ (eulerInverse γ η) = η := by
  set X := γ / (1 - γ) + (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2) with hX_def
  set E := Real.exp X with hE_def; set a := -η 2 with ha_def
  set u := eulerInverse γ η with hu_def
  have ha : 0 < a := neg_pos.mpr hη; have hE : 0 < E := Real.exp_pos X
  have hE_ne : E ≠ 0 := hE.ne'; have hη2_ne : η 2 ≠ 0 := hη.ne
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'; have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.ne
  have hp_eq : eulerPressure γ u = E * a ^ (γ / (1 - γ)) := by
    simpa only [← hu_def, ← hE_def, ← hX_def, ← ha_def] using eulerPressure_eulerInverse hγ hη
  have hp_ne : eulerPressure γ u ≠ 0 := (hp_eq ▸ mul_pos hE (Real.rpow_pos_of_pos ha _)).ne'
  have hu0_ne : u 0 ≠ 0 := ((mem_eulerDomain_iff γ u |>.mp (eulerInverse_mem_domain hγ hη)).1).ne'
  have ha_pow_ne : a ^ (γ / (1 - γ)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hcomp1 : u 1 / eulerPressure γ u = η 1 := by
    rw [hp_eq, hu_def, eulerInverse_apply_one, ← hX_def, ← hE_def, ← ha_def]; field_simp
  have hcomp2 : -u 0 / eulerPressure γ u = η 2 := by
    rw [hp_eq, hu_def, eulerInverse_apply_zero, ← hX_def, ← hE_def, ← ha_def,
      show -(E * a ^ (1 / (1 - γ))) / (E * a ^ (γ / (1 - γ))) =
        -(a ^ (1 / (1 - γ)) / a ^ (γ / (1 - γ))) by field_simp,
      ← Real.rpow_sub ha, show 1 / (1 - γ) - γ / (1 - γ) = 1 by field_simp,
      Real.rpow_one, ha_def, neg_neg]
  have hspec : eulerSpecificEntropy γ u = (1 - γ) * X := by
    have hEg_ne : E ^ γ ≠ 0 := (Real.rpow_pos_of_pos hE γ).ne'
    rw [eulerSpecificEntropy_apply, hp_eq, hu_def, eulerInverse_apply_zero, ← hX_def, ← hE_def,
      ← ha_def, Real.mul_rpow hE.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      one_div_mul_eq_div (1 - γ) γ,
      show (E * a ^ (γ / (1 - γ))) / (E ^ γ * a ^ (γ / (1 - γ))) = E / E ^ γ by field_simp,
      hE_def, ← Real.exp_mul, ← Real.exp_sub, show X - X * γ = (1 - γ) * X by ring, Real.log_exp]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, eulerEntropyVar_apply_zero]
    rw [hspec, show (u 1) ^ 2 / (2 * u 0 * eulerPressure γ u) = -(2⁻¹ : ℝ) * (η 1) ^ 2 / η 2 by
      rw [← hcomp1, ← hcomp2]; field_simp, hX_def]; field_simp; ring
  · simpa only [Fin.mk_one, eulerEntropyVar_apply_one] using hcomp1
  · simpa only [Fin.reduceFinMk, eulerEntropyVar_apply_two] using hcomp2

/-- Injectivity of `eulerEntropyVar γ` on `eulerDomain γ` for `1 < γ`. -/
theorem injOn_eulerEntropyVar {γ : ℝ} (hγ : 1 < γ) :
    Set.InjOn (eulerEntropyVar γ) (eulerDomain γ) := by
  intro u₁ hu₁ u₂ hu₂ hEq
  rw [← eulerInverse_eulerEntropyVar hγ hu₁, hEq, eulerInverse_eulerEntropyVar hγ hu₂]

/-! ### Ismail–Roe Entropy-Conservative Numerical Flux -/

/-- Ismail–Roe parameter vector `z(u) = √(u₀ / p(u)) [1, u₁ / u₀, p(u)]ᵀ`. -/
noncomputable def ismailRoeParam (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.sqrt (u 0 / eulerPressure γ u) • ![1, u 1 / u 0, eulerPressure γ u]

theorem ismailRoeParam_def (γ : ℝ) :
    ismailRoeParam γ = fun u ↦
      Real.sqrt (u 0 / eulerPressure γ u) • ![1, u 1 / u 0, eulerPressure γ u] := by rfl
@[simp] theorem ismailRoeParam_apply_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParam γ u 0 = Real.sqrt (u 0 / eulerPressure γ u) * 1 := by rfl
@[simp] theorem ismailRoeParam_apply_one (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParam γ u 1 = Real.sqrt (u 0 / eulerPressure γ u) * (u 1 / u 0) := by rfl
@[simp] theorem ismailRoeParam_apply_two (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParam γ u 2 = Real.sqrt (u 0 / eulerPressure γ u) * eulerPressure γ u := by rfl

/-- On `eulerDomain γ`, `0 < ismailRoeParam γ u 0`. -/
theorem ismailRoeParam_pos_zero {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    0 < ismailRoeParam γ u 0 := by
  rw [mem_eulerDomain_iff] at hu; rw [ismailRoeParam_apply_zero, mul_one]
  exact Real.sqrt_pos.mpr (div_pos hu.1 hu.2)

/-- On `eulerDomain γ`, `0 < ismailRoeParam γ u 2`. -/
theorem ismailRoeParam_pos_two {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    0 < ismailRoeParam γ u 2 := by
  rw [mem_eulerDomain_iff] at hu; rw [ismailRoeParam_apply_two]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hu.1 hu.2)) hu.2

/-- Ismail–Roe two-point entropy-conservative numerical flux for the compressible Euler system. -/
noncomputable def ismailRoeECFlux (γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
  let z1Bar := (zL 0 + zR 0) / 2; let z2Bar := (zL 1 + zR 1) / 2; let z3Bar := (zL 2 + zR 2) / 2
  let z1Ln := Real.logMean (zL 0) (zR 0); let z3Ln := Real.logMean (zL 2) (zR 2)
  let F1 := z2Bar * z3Ln
  let F2 := z3Bar / z1Bar + (z2Bar / z1Bar) * F1
  let F3 := (2⁻¹ : ℝ) * (z2Bar / z1Bar) * (((γ + 1) / (γ - 1)) * (z3Ln / z1Ln) + F2)
  ![F1, F2, F3]

theorem ismailRoeECFlux_def (γ : ℝ) :
    ismailRoeECFlux γ = fun uL uR ↦
      let zL := ismailRoeParam γ uL; let zR := ismailRoeParam γ uR
      let z1Bar := (zL 0 + zR 0) / 2; let z2Bar := (zL 1 + zR 1) / 2
      let z3Bar := (zL 2 + zR 2) / 2
      let z1Ln := Real.logMean (zL 0) (zR 0); let z3Ln := Real.logMean (zL 2) (zR 2)
      let F1 := z2Bar * z3Ln; let F2 := z3Bar / z1Bar + (z2Bar / z1Bar) * F1
      let F3 := (2⁻¹ : ℝ) * (z2Bar / z1Bar) * (((γ + 1) / (γ - 1)) * (z3Ln / z1Ln) + F2)
      ![F1, F2, F3] := by rfl
@[simp] theorem ismailRoeECFlux_apply_zero (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ismailRoeECFlux γ uL uR 0 =
      ((ismailRoeParam γ uL 1 + ismailRoeParam γ uR 1) / 2) *
        Real.logMean (ismailRoeParam γ uL 2) (ismailRoeParam γ uR 2) := by rfl
@[simp] theorem ismailRoeECFlux_apply_one (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ismailRoeECFlux γ uL uR 1 =
      ((ismailRoeParam γ uL 2 + ismailRoeParam γ uR 2) / 2) /
          ((ismailRoeParam γ uL 0 + ismailRoeParam γ uR 0) / 2) +
        (((ismailRoeParam γ uL 1 + ismailRoeParam γ uR 1) / 2) /
            ((ismailRoeParam γ uL 0 + ismailRoeParam γ uR 0) / 2)) *
          ismailRoeECFlux γ uL uR 0 := by rfl
@[simp] theorem ismailRoeECFlux_apply_two (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ismailRoeECFlux γ uL uR 2 =
      (2⁻¹ : ℝ) *
        (((ismailRoeParam γ uL 1 + ismailRoeParam γ uR 1) / 2) /
          ((ismailRoeParam γ uL 0 + ismailRoeParam γ uR 0) / 2)) *
        (((γ + 1) / (γ - 1)) *
            (Real.logMean (ismailRoeParam γ uL 2) (ismailRoeParam γ uR 2) /
              Real.logMean (ismailRoeParam γ uL 0) (ismailRoeParam γ uR 0)) +
          ismailRoeECFlux γ uL uR 1) := by rfl

private theorem ismailRoeParam_sq_zero {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    (ismailRoeParam γ u 0) ^ 2 = u 0 / eulerPressure γ u := by
  rw [mem_eulerDomain_iff] at hu; rw [ismailRoeParam_apply_zero, mul_one]
  exact Real.sq_sqrt (div_pos hu.1 hu.2).le

private theorem ismailRoeParam_mul_zero_two {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    ismailRoeParam γ u 0 * ismailRoeParam γ u 2 = u 0 := by
  have hp_ne : eulerPressure γ u ≠ 0 := ((mem_eulerDomain_iff γ u).mp hu).2.ne'
  rw [show ismailRoeParam γ u 0 * ismailRoeParam γ u 2 =
    (ismailRoeParam γ u 0) ^ 2 * eulerPressure γ u by
      rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_two]; ring,
    ismailRoeParam_sq_zero hu]; field_simp

private theorem ismailRoeParam_mul_one_two {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    ismailRoeParam γ u 1 * ismailRoeParam γ u 2 = u 1 := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hp_ne : eulerPressure γ u ≠ 0 := hp.ne'
  rw [show ismailRoeParam γ u 1 * ismailRoeParam γ u 2 =
    (ismailRoeParam γ u 0) ^ 2 * ((u 1 / u 0) * eulerPressure γ u) by
      rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_one, ismailRoeParam_apply_two]; ring,
    ismailRoeParam_sq_zero hu]; field_simp

private theorem ismailRoeParam_div_two_zero {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    ismailRoeParam γ u 2 / ismailRoeParam γ u 0 = eulerPressure γ u := by
  rw [show ismailRoeParam γ u 2 = ismailRoeParam γ u 0 * eulerPressure γ u by
    rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_two, mul_one]]
  exact mul_div_cancel_left₀ _ (ismailRoeParam_pos_zero hu).ne'

private theorem ismailRoeParam_div_one_zero {γ : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ eulerDomain γ) :
    ismailRoeParam γ u 1 / ismailRoeParam γ u 0 = u 1 / u 0 := by
  rw [show ismailRoeParam γ u 1 = ismailRoeParam γ u 0 * (u 1 / u 0) by
    rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_one, mul_one]]
  exact mul_div_cancel_left₀ _ (ismailRoeParam_pos_zero hu).ne'

private theorem eulerEntropyVar_zero_eq_ismailRoeParam {γ : ℝ} {u : Fin 3 → ℝ} (hγ : 1 < γ)
    (hu : u ∈ eulerDomain γ) :
    eulerEntropyVar γ u 0 =
      γ / (γ - 1) + Real.log (ismailRoeParam γ u 2) +
        ((γ + 1) / (γ - 1)) * Real.log (ismailRoeParam γ u 0) -
        (2⁻¹ : ℝ) * (ismailRoeParam γ u 1) ^ 2 := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hp_ne : eulerPressure γ u ≠ 0 := hp.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hz0 : 0 < ismailRoeParam γ u 0 := ismailRoeParam_pos_zero hu
  have hz2 : 0 < ismailRoeParam γ u 2 := ismailRoeParam_pos_two hu
  have hspec : eulerSpecificEntropy γ u =
      (1 - γ) * Real.log (ismailRoeParam γ u 2) - (γ + 1) * Real.log (ismailRoeParam γ u 0) := by
    rw [eulerSpecificEntropy_apply, Real.log_div hp_ne (Real.rpow_pos_of_pos hu0 γ).ne',
      Real.log_rpow hu0, ← ismailRoeParam_div_two_zero hu, ← ismailRoeParam_mul_zero_two hu,
      Real.log_div hz2.ne' hz0.ne', Real.log_mul hz0.ne' hz2.ne']; ring
  have hkin :
      (u 1) ^ 2 / (2 * u 0 * eulerPressure γ u) = (2⁻¹ : ℝ) * (ismailRoeParam γ u 1) ^ 2 := by
    rw [show (ismailRoeParam γ u 1) ^ 2 = (ismailRoeParam γ u 0) ^ 2 * (u 1 / u 0) ^ 2 by
      rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_one]; ring,
      ismailRoeParam_sq_zero hu]; field_simp
  rw [eulerEntropyVar_apply_zero, hspec, hkin]; field_simp; ring

private theorem eulerEntropyVar_one_eq_ismailRoeParam {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : u ∈ eulerDomain γ) :
    eulerEntropyVar γ u 1 = ismailRoeParam γ u 0 * ismailRoeParam γ u 1 := by
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, hp⟩
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hp_ne : eulerPressure γ u ≠ 0 := hp.ne'
  rw [eulerEntropyVar_apply_one, show ismailRoeParam γ u 0 * ismailRoeParam γ u 1 =
    (ismailRoeParam γ u 0) ^ 2 * (u 1 / u 0) by
      rw [ismailRoeParam_apply_zero, ismailRoeParam_apply_one]; ring,
    ismailRoeParam_sq_zero hu]; field_simp

private theorem eulerEntropyVar_two_eq_ismailRoeParam {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : u ∈ eulerDomain γ) :
    eulerEntropyVar γ u 2 = -(ismailRoeParam γ u 0) ^ 2 := by
  rw [eulerEntropyVar_apply_two, ismailRoeParam_sq_zero hu, neg_div]

/-- Consistency of `ismailRoeECFlux γ` with `eulerFlux γ` on `eulerDomain γ` (`1 < γ`). -/
theorem isConsistentFlux_ismailRoeECFlux {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux (eulerDomain γ) (eulerFlux γ) (ismailRoeECFlux γ) := by
  intro u hu
  rcases (mem_eulerDomain_iff γ u).mp hu with ⟨hu0, _⟩
  have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hF0 : ismailRoeECFlux γ u u 0 = u 1 := by
    rw [ismailRoeECFlux_apply_zero, add_self_div_two, Real.logMean_self,
      ismailRoeParam_mul_one_two hu]
  have hF1 : ismailRoeECFlux γ u u 1 = (u 1) ^ 2 / u 0 + eulerPressure γ u := by
    rw [ismailRoeECFlux_apply_one, hF0, add_self_div_two, add_self_div_two, add_self_div_two,
      ismailRoeParam_div_two_zero hu, ismailRoeParam_div_one_zero hu]; ring
  ext i; fin_cases i
  · simpa only [Fin.zero_eta, eulerFlux_apply_zero] using hF0
  · simpa only [Fin.mk_one, eulerFlux_apply_one] using hF1
  · simp only [Fin.reduceFinMk, eulerFlux_apply_two, ismailRoeECFlux_apply_two, hF1,
      add_self_div_two, Real.logMean_self, ismailRoeParam_div_one_zero hu,
      ismailRoeParam_div_two_zero hu]
    rw [euler_energy_eq hγ u]; field_simp; ring

/-- Symmetry of `ismailRoeECFlux γ` on `eulerDomain γ`. -/
theorem isSymmetricFlux_ismailRoeECFlux (γ : ℝ) :
    IsSymmetricFlux (eulerDomain γ) (ismailRoeECFlux γ) := by
  intro uL _ uR _
  have h0 : ismailRoeECFlux γ uL uR 0 = ismailRoeECFlux γ uR uL 0 := by
    rw [ismailRoeECFlux_apply_zero, ismailRoeECFlux_apply_zero,
      add_comm (ismailRoeParam γ uL 1), Real.logMean_comm]
  have h1 : ismailRoeECFlux γ uL uR 1 = ismailRoeECFlux γ uR uL 1 := by
    rw [ismailRoeECFlux_apply_one, ismailRoeECFlux_apply_one, h0,
      add_comm (ismailRoeParam γ uL 0), add_comm (ismailRoeParam γ uL 1),
      add_comm (ismailRoeParam γ uL 2)]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk, ismailRoeECFlux_apply_two, h1,
      add_comm (ismailRoeParam γ uL 0), add_comm (ismailRoeParam γ uL 1),
      Real.logMean_comm (ismailRoeParam γ uL 0), Real.logMean_comm (ismailRoeParam γ uL 2)]

/-- Tadmor entropy conservation of `ismailRoeECFlux γ` on `eulerDomain γ` for `1 < γ`. -/
theorem isEntropyConservativeFlux_ismailRoeECFlux {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeFlux (eulerDomain γ) (eulerFlux γ) (eulerEntropyFlux γ)
      (eulerEntropyVar γ) (ismailRoeECFlux γ) := by
  refine ⟨isConsistentFlux_ismailRoeECFlux hγ, isSymmetricFlux_ismailRoeECFlux γ, ?_⟩
  intro uL huL uR huR
  rw [fluxPotential_euler hγ huL, fluxPotential_euler hγ huR,
    ← ismailRoeParam_mul_one_two huL, ← ismailRoeParam_mul_one_two huR]
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  rw [eulerEntropyVar_zero_eq_ismailRoeParam hγ huL, eulerEntropyVar_zero_eq_ismailRoeParam hγ huR,
    eulerEntropyVar_one_eq_ismailRoeParam huL, eulerEntropyVar_one_eq_ismailRoeParam huR,
    eulerEntropyVar_two_eq_ismailRoeParam huL, eulerEntropyVar_two_eq_ismailRoeParam huR,
    ismailRoeECFlux_apply_two, ismailRoeECFlux_apply_one, ismailRoeECFlux_apply_zero]
  set a1 := ismailRoeParam γ uL 0; set a2 := ismailRoeParam γ uL 1; set a3 := ismailRoeParam γ uL 2
  set b1 := ismailRoeParam γ uR 0; set b2 := ismailRoeParam γ uR 1; set b3 := ismailRoeParam γ uR 2
  set L1 := Real.logMean a1 b1; set L3 := Real.logMean a3 b3
  have ha1 : 0 < a1 := ismailRoeParam_pos_zero huL; have hb1 : 0 < b1 := ismailRoeParam_pos_zero huR
  have ha3 : 0 < a3 := ismailRoeParam_pos_two huL; have hb3 : 0 < b3 := ismailRoeParam_pos_two huR
  have hL1_ne : L1 ≠ 0 := (Real.logMean_pos ha1 hb1).ne'
  have hL3_ne : L3 ≠ 0 := (Real.logMean_pos ha3 hb3).ne'
  have hM1_ne : a1 + b1 ≠ 0 := (add_pos ha1 hb1).ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hdlog1 : Real.log a1 - Real.log b1 = (a1 - b1) / L1 :=
    (eq_div_iff hL1_ne).mpr (Real.sub_log_mul_logMean ha1 hb1)
  have hdlog3 : Real.log a3 - Real.log b3 = (a3 - b3) / L3 :=
    (eq_div_iff hL3_ne).mpr (Real.sub_log_mul_logMean ha3 hb3)
  rw [show γ / (γ - 1) + Real.log a3 + (γ + 1) / (γ - 1) * Real.log a1 - 2⁻¹ * a2 ^ 2 -
      (γ / (γ - 1) + Real.log b3 + (γ + 1) / (γ - 1) * Real.log b1 - 2⁻¹ * b2 ^ 2) =
    (Real.log a3 - Real.log b3) + (γ + 1) / (γ - 1) * (Real.log a1 - Real.log b1) -
      2⁻¹ * (a2 ^ 2 - b2 ^ 2) by ring, hdlog1, hdlog3]
  field_simp; ring

/-! ### Periodic Sod Shock-Tube Initial Condition -/

/-- Periodic Sod shock-tube initial density `ρ₀(x)`: `1` for `0.25 < x < 0.75`, `0.125`
elsewhere (`Experiments.tex`, lines 370–373). -/
noncomputable def sodInitialDensity (x : ℝ) : ℝ :=
  if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 8 : ℝ)

theorem sodInitialDensity_def :
    sodInitialDensity = fun x ↦ if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 8 : ℝ) := by
  rfl

@[simp] theorem sodInitialDensity_apply (x : ℝ) :
    sodInitialDensity x = if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 8 : ℝ) := by rfl

/-- Periodic Sod shock-tube initial velocity `u₀(x) = 0` (`Experiments.tex`, line 373). -/
def sodInitialVelocity (_x : ℝ) : ℝ := 0

theorem sodInitialVelocity_def : sodInitialVelocity = fun _ ↦ (0 : ℝ) := by rfl

@[simp] theorem sodInitialVelocity_apply (x : ℝ) : sodInitialVelocity x = 0 := by rfl

/-- Periodic Sod shock-tube initial pressure `p₀(x)`: `1` for `0.25 < x < 0.75`, `0.1`
elsewhere (`Experiments.tex`, lines 373–376). -/
noncomputable def sodInitialPressure (x : ℝ) : ℝ :=
  if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 10 : ℝ)

theorem sodInitialPressure_def :
    sodInitialPressure =
      fun x ↦ if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 10 : ℝ) := by
  rfl

@[simp] theorem sodInitialPressure_apply (x : ℝ) :
    sodInitialPressure x = if (1 / 4 : ℝ) < x ∧ x < (3 / 4 : ℝ) then 1 else (1 / 10 : ℝ) := by
  rfl

/-- Conserved initial state `[ρ₀(x), ρ₀(x) u₀(x), p₀(x)/(γ - 1) + (1/2) ρ₀(x) u₀(x)²]ᵀ` for
the periodic Sod shock-tube problem (`Experiments.tex`, lines 369–378). -/
noncomputable def sodInitialState (γ x : ℝ) : Fin 3 → ℝ :=
  ![sodInitialDensity x, sodInitialDensity x * sodInitialVelocity x,
    sodInitialPressure x / (γ - 1) + (2⁻¹ : ℝ) * sodInitialDensity x * (sodInitialVelocity x) ^ 2]

theorem sodInitialState_def (γ : ℝ) :
    sodInitialState γ = fun x ↦
      ![sodInitialDensity x, sodInitialDensity x * sodInitialVelocity x,
        sodInitialPressure x / (γ - 1) +
          (2⁻¹ : ℝ) * sodInitialDensity x * (sodInitialVelocity x) ^ 2] := by
  rfl

@[simp] theorem sodInitialState_apply_zero (γ x : ℝ) :
    sodInitialState γ x 0 = sodInitialDensity x := by rfl

@[simp] theorem sodInitialState_apply_one (γ x : ℝ) :
    sodInitialState γ x 1 = 0 := by
  change sodInitialDensity x * sodInitialVelocity x = 0
  simp

@[simp] theorem sodInitialState_apply_two (γ x : ℝ) :
    sodInitialState γ x 2 = sodInitialPressure x / (γ - 1) := by
  change sodInitialPressure x / (γ - 1) +
    (2⁻¹ : ℝ) * sodInitialDensity x * (sodInitialVelocity x) ^ 2 = sodInitialPressure x / (γ - 1)
  simp

/-- Exact pressure evaluation `eulerPressure γ (sodInitialState γ x) = sodInitialPressure x`
for `1 < γ`. -/
theorem eulerPressure_sodInitialState {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    eulerPressure γ (sodInitialState γ x) = sodInitialPressure x := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hρ : sodInitialDensity x ≠ 0 := by rw [sodInitialDensity_apply]; split_ifs <;> norm_num
  rw [eulerPressure_apply, sodInitialState_apply_zero, sodInitialState_apply_one,
    sodInitialState_apply_two]
  field_simp; ring

/-- The periodic Sod shock-tube initial state lies in `eulerDomain γ` everywhere for `1 < γ`. -/
theorem sodInitialState_mem_domain {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    sodInitialState γ x ∈ eulerDomain γ := by
  rw [mem_eulerDomain_iff, sodInitialState_apply_zero, eulerPressure_sodInitialState hγ,
    sodInitialDensity_apply, sodInitialPressure_apply]
  split_ifs <;> norm_num

end Papers.arxiv_2407_12627
