module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Papers.arxiv_2407_09901.PeriodicCovariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Stochastic Generalized Kolmogorov Systems and Standing Assumptions

This module formalizes the system carriers, differential-geometric linearizations, and standing
assumptions of Sections 1, 2, 3, and 4 of `arXiv:2407.09901`:

- Positive orthant `posOrthant` (`\mathbb{R}_+^n`), coordinatewise exponential and logarithm maps
  `vecExp` (`e^{\boldsymbol{\Psi}}`) and `vecLog` (`\ln \mathbf{X}`), deterministic Kolmogorov
  drift `kolmogorovDrift` (`(1.1)`), Kolmogorov noise matrix `kolmogorovNoiseMatrix`
  (`G_c = (x_i g_{ij})` in `(1.2)`), and periodicity in distribution `IsPeriodicInDist` (SPSD).
- Spatial partial-derivative Jacobian `spatialJacobian`, Fréchet-derivative bridge
  `spatialJacobian_mulVec_eq_fderiv`, periodic deterministic ODE orbit predicate
  `IsPeriodicODESolOn`, autonomous equilibrium reduction `autonomous_periodic_orbit_eq_const`, and
  localized multi-Brownian SDE solution predicate `IsWienerSDESol` (`(1.2)`).
- Assumption 2.1 (`PNOAAssumptionOn`, `PNOAAssumption`, ) together with linearized
  PNOA coefficients `pnoaDriftJacobian` (`C^\star(t)`) and `pnoaNoiseMatrix` (`\Gamma^\star(t)`).
- Logarithmic drift `logKolmogorovDrift` (`F_i(t, \mathbf{x})`), deterministic log-mean ODE field
  `logMeanODEField` (`(2.4)`), Assumption 2.2 (`PLNAAssumption`, ) together with
  linearized PLNA coefficients `plnaLogJacobian` (`D^\star(t)`) and `plnaLogNoiseMatrix`
  (`\Lambda^\star(t)`).

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Eqs. `(1.1)`--`(1.2)` and SPSD definition (`L60`--`L91`): `kolmogorovDrift`,
    `kolmogorovNoiseMatrix`, `IsWienerSDESol`, `IsPeriodicInDist`.
  - Table 1: `posOrthant`, `vecExp`, `vecLog`.
  - Assumption 2.1: `IsPeriodicODESolOn`, `PNOAAssumptionOn`, `PNOAAssumption`,
    `pnoaDriftJacobian`, `pnoaNoiseMatrix`.
  - Assumption 2.2 (, Eq. `(2.4)`): `logKolmogorovDrift`, `logMeanODEField`,
    `PLNAAssumption`, `plnaLogJacobian`, `plnaLogNoiseMatrix`.
  - Section 3 (`L699`) and Section 4 (`L1069`): `autonomous_periodic_orbit_eq_const`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Positive Orthant, Coordinatewise Exp/Log, and Kolmogorov Carriers (`(1.1)`--`(1.2)`) -/

section Carriers

/-- Strictly positive orthant `\mathbb{R}_+^n = \{x \in \mathbb{R}^n \mid \forall i, 0 < x_i\}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, 0 < x i}

theorem posOrthant_def (n : ℕ) :
    posOrthant n = {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOrthant n ↔ ∀ i : Fin n, 0 < x i := by rfl

/-- Coordinatewise exponential `e^{\boldsymbol{\psi}} : Fin n → ℝ`. -/
def vecExp {n : ℕ} (ψ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (ψ i)

theorem vecExp_def {n : ℕ} (ψ : Fin n → ℝ) :
    vecExp ψ = fun i : Fin n ↦ Real.exp (ψ i) := by rfl

@[simp, grind =]
theorem vecExp_apply {n : ℕ} (ψ : Fin n → ℝ) (i : Fin n) :
    vecExp ψ i = Real.exp (ψ i) := by rfl

theorem vecExp_mem_posOrthant {n : ℕ} (ψ : Fin n → ℝ) :
    vecExp ψ ∈ posOrthant n :=
  fun i ↦ Real.exp_pos (ψ i)

/-- Coordinatewise natural logarithm `\ln \mathbf{x} : Fin n → ℝ` (Table 1). -/
def vecLog {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.log (x i)

theorem vecLog_def {n : ℕ} (x : Fin n → ℝ) :
    vecLog x = fun i : Fin n ↦ Real.log (x i) := by rfl

@[simp, grind =]
theorem vecLog_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecLog x i = Real.log (x i) := by rfl

@[simp]
theorem vecLog_vecExp {n : ℕ} (ψ : Fin n → ℝ) :
    vecLog (vecExp ψ) = ψ := by
  ext i; simp [Real.log_exp]

theorem vecExp_vecLog {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    vecExp (vecLog x) = x := by
  ext i; exact Real.exp_log (hx i)

/-- Deterministic Kolmogorov vector field `(x_i b_i(t, x))_{1 \le i \le n}` from Eq. `(1.1)`. -/
def kolmogorovDrift {n : ℕ} (b : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i * b t x i

theorem kolmogorovDrift_def {n : ℕ} (b : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) :
    kolmogorovDrift b t x = fun i : Fin n ↦ x i * b t x i := by rfl

@[simp, grind =]
theorem kolmogorovDrift_apply {n : ℕ} (b : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    kolmogorovDrift b t x i = x i * b t x i := by rfl

/-- Kolmogorov noise matrix `G_c(t, x) = (x_i g_{ij}(t, x))_{n \times N}` from Eq. `(1.2)`. -/
def kolmogorovNoiseMatrix {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j ↦ x i * g t x i j

theorem kolmogorovNoiseMatrix_def {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    kolmogorovNoiseMatrix g t x = Matrix.of fun i j ↦ x i * g t x i j := by rfl

@[simp, grind =]
theorem kolmogorovNoiseMatrix_apply {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (j : Fin N) :
    kolmogorovNoiseMatrix g t x i j = x i * g t x i j := by rfl

/-- Stochastic periodicity in distribution (SPSD): `X (t + θ)` and `X t` have identical law under
`P` for every `t ≥ 0`. -/
def IsPeriodicInDist {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : ℝ → Ω → E) (θ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → P.map (X (t + θ)) = P.map (X t)

theorem isPeriodicInDist_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : ℝ → Ω → E) (θ : ℝ) :
    IsPeriodicInDist P X θ = (∀ t : ℝ, 0 ≤ t → P.map (X (t + θ)) = P.map (X t)) := by rfl

@[simp, grind =]
theorem isPeriodicInDist_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : ℝ → Ω → E} {θ : ℝ} :
    IsPeriodicInDist P X θ ↔ ∀ t : ℝ, 0 ≤ t → P.map (X (t + θ)) = P.map (X t) := by rfl

end Carriers

/-! ### 2. Spatial Jacobians, Periodic ODE Orbits, and Localized Wiener SDE Solutions -/

section CalculusAndDynamics

/-- Spatial partial-derivative Jacobian matrix `(\partial h_i / \partial x_j)_{n \times n}` at
`x : Fin n → ℝ`. -/
def spatialJacobian {n : ℕ} (h : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ h (Function.update x j s) i) (x j)

theorem spatialJacobian_def {n : ℕ} (h : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) :
    spatialJacobian h x =
      Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ h (Function.update x j s) i) (x j) := by rfl

@[simp, grind =]
theorem spatialJacobian_apply {n : ℕ} (h : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i j : Fin n) :
    spatialJacobian h x i j = deriv (fun s : ℝ ↦ h (Function.update x j s) i) (x j) := by rfl

private lemma update_eq_add_sub_smul_single {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    Function.update x j s = x + (s - x j) • Pi.single j (1 : ℝ) := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]

private lemma hasDerivAt_update_coord {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j (1 : ℝ)) (x j) := by
  have hfn : (fun s : ℝ ↦ Function.update x j s) =
      fun s : ℝ ↦ x + (s - x j) • Pi.single j (1 : ℝ) :=
    funext (update_eq_add_sub_smul_single x j)
  rw [hfn]
  simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (Pi.single j (1 : ℝ))).const_add x

/-- When `h : (Fin n → ℝ) → (Fin n → ℝ)` is Fréchet-differentiable at `x`, multiplying by
`spatialJacobian h x` agrees with the Fréchet derivative `fderiv ℝ h x`. -/
theorem spatialJacobian_mulVec_eq_fderiv {n : ℕ} {h : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hh : DifferentiableAt ℝ h x) (v : Fin n → ℝ) :
    spatialJacobian h x *ᵥ v = fderiv ℝ h x v := by
  ext i
  let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ h y i) (πi.comp (fderiv ℝ h x)) x :=
    πi.hasFDerivAt.comp x hh.hasFDerivAt
  have hentry : ∀ j : Fin n, spatialJacobian h x i j = fderiv ℝ h x (Pi.single j 1) i := by
    intro j
    rw [spatialJacobian_apply]
    have hproj_j : HasFDerivAt (fun y : Fin n → ℝ ↦ h y i) (πi.comp (fderiv ℝ h x))
        (Function.update x j (x j)) := by
      rwa [Function.update_eq_self]
    exact (hproj_j.comp_hasDerivAt (x j) (hasDerivAt_update_coord x j)).deriv
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, hentry, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- A `θ`-periodic deterministic ODE trajectory `X : ℝ → (Fin n → ℝ)` taking values in `U` and
solving `X'(t) = f(t, X(t))` on `[0, ∞)`. -/
structure IsPeriodicODESolOn {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (θ : ℝ) (X : ℝ → (Fin n → ℝ)) : Prop where
  /-- The trajectory remains in the state domain `U` at all times. -/
  mem_domain : ∀ t : ℝ, X t ∈ U
  /-- The trajectory is `θ`-periodic in time. -/
  periodic : Function.Periodic X θ
  /-- The trajectory solves `X'(t) = f(t, X(t))` on `[0, ∞)`. -/
  hasDerivWithinAt : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt X (f t (X t)) (Set.Ici 0) t

@[simp, grind =]
theorem isPeriodicODESolOn_iff {n : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin n → ℝ)} {θ : ℝ} {X : ℝ → (Fin n → ℝ)} :
    IsPeriodicODESolOn f U θ X ↔
      (∀ t : ℝ, X t ∈ U) ∧ Function.Periodic X θ ∧
        ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt X (f t (X t)) (Set.Ici 0) t :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma periodic_eq_of_nonneg_eq {α : Type*} {X Y : ℝ → α} {θ : ℝ} (hθ : 0 < θ)
    (hX : Function.Periodic X θ) (hY : Function.Periodic Y θ)
    (heq : ∀ t : ℝ, 0 ≤ t → X t = Y t) (t : ℝ) : X t = Y t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-t / θ)
  have hnonneg : 0 ≤ t + (k : ℝ) * θ := by
    have h1 : -t < (k : ℝ) * θ := (div_lt_iff₀ hθ).mp hk
    linarith
  have hXk : X (t + (k : ℝ) * θ) = X t := by
    simpa using hX.nat_mul k t
  have hYk : Y (t + (k : ℝ) * θ) = Y t := by
    simpa using hY.nat_mul k t
  rw [← hXk, ← hYk, heq _ hnonneg]

/-- **Autonomous periodic-orbit equilibrium reduction**: if an autonomous ODE `X' = f₀(X)` has a
unique `θ`-periodic solution `XStar` in `U` (`θ > 0`), then `XStar` is constant (`XStar t = XStar 0`
for all `t`) and `XStar 0` is the unique equilibrium of `f₀` in `U`. -/
theorem autonomous_periodic_orbit_eq_const {n : ℕ} {f₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin n → ℝ)} {θ : ℝ} (hθ : 0 < θ) {XStar : ℝ → (Fin n → ℝ)}
    (hsol : IsPeriodicODESolOn (fun _ ↦ f₀) U θ XStar)
    (huniq : ∀ Y, IsPeriodicODESolOn (fun _ ↦ f₀) U θ Y → ∀ t : ℝ, 0 ≤ t → Y t = XStar t) :
    (∀ t : ℝ, XStar t = XStar 0) ∧ f₀ (XStar 0) = 0 ∧
      ∀ x_eq ∈ U, f₀ x_eq = 0 → x_eq = XStar 0 := by
  have hpos_const : ∀ s : ℝ, 0 < s → XStar s = XStar 0 := by
    intro s hs
    let Y : ℝ → (Fin n → ℝ) := fun t ↦ XStar (t + s)
    have hY : IsPeriodicODESolOn (fun _ ↦ f₀) U θ Y := by
      refine ⟨fun t ↦ hsol.mem_domain (t + s), fun t ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [Y]
        rw [show t + θ + s = (t + s) + θ by ring, hsol.periodic (t + s)]
      · have hts_pos : 0 < t + s := by linarith
        have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (t + s) := Ici_mem_nhds hts_pos
        have hderiv : HasDerivAt XStar (f₀ (XStar (t + s))) (t + s) :=
          (hsol.hasDerivWithinAt (t + s) hts_pos.le).hasDerivAt hnhds
        have hshift : HasDerivAt (fun u : ℝ ↦ u + s) 1 t := by
          simpa using (hasDerivAt_id t).add_const s
        have hcomp : HasDerivAt Y (f₀ (Y t)) t := by
          convert hderiv.scomp t hshift <;> simp [Y, Function.comp_def]
        exact hcomp.hasDerivWithinAt
    have h0 := huniq Y hY 0 le_rfl
    simpa [Y] using h0
  have hconst_nonneg : ∀ t : ℝ, 0 ≤ t → XStar t = XStar 0 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | hpos
    · rfl
    · exact hpos_const t hpos
  have hconst : ∀ t : ℝ, XStar t = XStar 0 :=
    periodic_eq_of_nonneg_eq hθ hsol.periodic (fun _ ↦ rfl) hconst_nonneg
  have hf₀_zero : f₀ (XStar 0) = 0 := by
    have hd1 : HasDerivWithinAt XStar (f₀ (XStar 0)) (Set.Ici 0) 0 :=
      hsol.hasDerivWithinAt 0 le_rfl
    have hd0 : HasDerivWithinAt XStar 0 (Set.Ici 0) 0 := by
      rw [show XStar = fun _ : ℝ ↦ XStar 0 from funext hconst]
      exact hasDerivWithinAt_const 0 (Set.Ici 0) (XStar 0)
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
    exact (hd1.derivWithin hu).symm.trans (hd0.derivWithin hu)
  refine ⟨hconst, hf₀_zero, fun x_eq hx_mem hx_zero ↦ ?_⟩
  have heq_sol : IsPeriodicODESolOn (fun _ ↦ f₀) U θ (fun _ ↦ x_eq) :=
    ⟨fun _ ↦ hx_mem, fun _ ↦ rfl, fun t _ ↦ by
      rw [hx_zero]; exact hasDerivWithinAt_const t (Set.Ici 0) x_eq⟩
  exact huniq (fun _ ↦ x_eq) heq_sol 0 le_rfl

/-- Localized multi-Brownian SDE solution on `MultiWienerSpace (Fin N)` for
`dX_i(t) = f_i(t, X(t))\,dt + \sqrt{\epsilon} \sum_{j=1}^N G_c(t, X(t))_{ij}\,dW_j(t)` with
deterministic initial state `x₀ : Fin n → ℝ`. -/
def IsWienerSDESol {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ)) : Prop :=
  ∀ i : Fin n, IsMultiLocalItoProcess
    (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i)
    (fun t ω ↦ f (t : ℝ) (X t ω) i)
    (fun j t ω ↦ Real.sqrt ε * Gc (t : ℝ) (X t ω) i j)

theorem isWienerSDESol_def {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε : ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ)) :
    IsWienerSDESol f Gc ε x₀ X =
      ∀ i : Fin n, IsMultiLocalItoProcess
        (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i)
        (fun t ω ↦ f (t : ℝ) (X t ω) i)
        (fun j t ω ↦ Real.sqrt ε * Gc (t : ℝ) (X t ω) i j) := by rfl

@[simp, grind =]
theorem isWienerSDESol_iff {n N : ℕ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    {ε : ℝ} {x₀ : Fin n → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ)} :
    IsWienerSDESol f Gc ε x₀ X ↔
      ∀ i : Fin n, IsMultiLocalItoProcess
        (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i)
        (fun t ω ↦ f (t : ℝ) (X t ω) i)
        (fun j t ω ↦ Real.sqrt ε * Gc (t : ℝ) (X t ω) i j) := by rfl

end CalculusAndDynamics

/-! ### 3. Standing Assumptions for PNOA (`Assumption 2.1`) and PLNA (`Assumption 2.2`) -/

section Assumptions

/-- Linearized PNOA drift Jacobian `C^\star(t) = (\partial f_i(t, X^\star(t)) / \partial x_j)`. -/
def pnoaDriftJacobian {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  spatialJacobian (f t) (XStar t)

theorem pnoaDriftJacobian_def {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) :
    pnoaDriftJacobian f XStar t = spatialJacobian (f t) (XStar t) := by rfl

@[simp, grind =]
theorem pnoaDriftJacobian_apply {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) (i j : Fin n) :
    pnoaDriftJacobian f XStar t i j = spatialJacobian (f t) (XStar t) i j := by rfl

/-- Linearized PNOA diffusion matrix `\Gamma^\star(t) = G_c(t, X^\star(t))`. -/
def pnoaNoiseMatrix {n N : ℕ} (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Gc t (XStar t)

theorem pnoaNoiseMatrix_def {n N : ℕ} (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) :
    pnoaNoiseMatrix Gc XStar t = Gc t (XStar t) := by rfl

@[simp, grind =]
theorem pnoaNoiseMatrix_apply {n N : ℕ} (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (XStar : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) (j : Fin N) :
    pnoaNoiseMatrix Gc XStar t i j = Gc t (XStar t) i j := by rfl

/-- **Assumption 2.1** on an invariant state domain `U ⊆ ℝ^n`:
- `(a)` `XStar` is the unique `θ`-periodic solution of `X' = f(t, X)` in `U`;
- `(b)` for every `ε > 0` and `x₀ ∈ U`, the stochastic system admits a unique global solution in
  `U` almost surely up to indistinguishability;
- `(c)` the monodromy matrix `\Phi_{C^\star}(\theta)` lies in `\overline{\mathbf{CM}}(n)`. -/
structure PNOAAssumptionOn {n N : ℕ} (U : Set (Fin n → ℝ))
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (θ : ℝ) (XStar : ℝ → (Fin n → ℝ)) : Prop where
  /-- Positivity of the period `θ > 0`. -/
  period_pos : 0 < θ
  /-- `θ`-periodicity of the drift vector field `f(t, ·)`. -/
  drift_periodic : ∀ (t : ℝ) (x : Fin n → ℝ), f (t + θ) x = f t x
  /-- `θ`-periodicity of the noise matrix `G_c(t, ·)`. -/
  noise_periodic : ∀ (t : ℝ) (x : Fin n → ℝ), Gc (t + θ) x = Gc t x
  /-- Condition `(a)` existence: `XStar` is a `θ`-periodic deterministic trajectory in `U`. -/
  orbit_sol : IsPeriodicODESolOn f U θ XStar
  /-- Condition `(a)` uniqueness: any `θ`-periodic deterministic trajectory in `U` agrees with
  `XStar` on `[0, ∞)`. -/
  orbit_unique : ∀ Y, IsPeriodicODESolOn f U θ Y → ∀ t : ℝ, 0 ≤ t → Y t = XStar t
  /-- Condition `(b)`: for all `ε > 0` and `x₀ ∈ U`, there exists a unique global Wiener SDE
  solution remaining almost surely in `U`. -/
  global_sde_sol : ∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ U,
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ),
      IsWienerSDESol f Gc ε x₀ X ∧
        (∀ᵐ ω ∂multiWienerMeasure (Fin N), ∀ t : ℝ≥0, X t ω ∈ U) ∧
        ∀ Y : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ),
          IsWienerSDESol f Gc ε x₀ Y →
          (∀ᵐ ω ∂multiWienerMeasure (Fin N), ∀ t : ℝ≥0, Y t ω ∈ U) →
          ∀ i : Fin n, (fun t ω ↦ Y t ω i) ≡ᵐ[multiWienerMeasure (Fin N)] (fun t ω ↦ X t ω i)
  /-- Continuity of the linearized Jacobian `t ↦ C^\star(t)` along `XStar`. -/
  continuous_jacobian : Continuous (pnoaDriftJacobian f XStar)
  /-- Continuity of the linearized diffusion matrix `t ↦ \Gamma^\star(t)` along `XStar`. -/
  continuous_noise : Continuous (pnoaNoiseMatrix Gc XStar)
  /-- Condition `(c)`: `\Phi_{C^\star}(\theta) \in \overline{\mathbf{CM}}(n)`. -/
  monodromy_contracting :
    IsContractingInvertible (fundamentalMatrix (pnoaDriftJacobian f XStar) θ)

/-- Global `ℝ^n` specialization of Assumption 2.1 for system `(1.2)` with
`G_c = kolmogorovNoiseMatrix g`. -/
abbrev PNOAAssumption {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (θ : ℝ) (XStar : ℝ → (Fin n → ℝ)) : Prop :=
  PNOAAssumptionOn Set.univ f (kolmogorovNoiseMatrix g) θ XStar

theorem PNOAAssumptionOn.periodic_jacobian {n N : ℕ} {U : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)} (hA : PNOAAssumptionOn U f Gc θ XStar) :
    Function.Periodic (pnoaDriftJacobian f XStar) θ := by
  intro t
  ext i j
  simp only [pnoaDriftJacobian_apply, spatialJacobian_apply, hA.orbit_sol.periodic t,
    hA.drift_periodic t]

theorem PNOAAssumptionOn.periodic_noise {n N : ℕ} {U : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {Gc : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    {θ : ℝ} {XStar : ℝ → (Fin n → ℝ)} (hA : PNOAAssumptionOn U f Gc θ XStar) :
    Function.Periodic (pnoaNoiseMatrix Gc XStar) θ := by
  intro t
  simp only [pnoaNoiseMatrix_def, hA.orbit_sol.periodic t, hA.noise_periodic t]

/-- Logarithmic Itô-corrected drift
`F_i(t, x) = f_i(t, x) / x_i - (\epsilon / 2) \sum_{j=1}^N g_{ij}^2(t, x)` from Assumption 2.2(3).
-/
def logKolmogorovDrift {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ f t x i / x i - (ε / 2) * ∑ j : Fin N, (g t x i j) ^ 2

theorem logKolmogorovDrift_def {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (x : Fin n → ℝ) :
    logKolmogorovDrift f g ε t x =
      fun i : Fin n ↦ f t x i / x i - (ε / 2) * ∑ j : Fin N, (g t x i j) ^ 2 := by rfl

@[simp, grind =]
theorem logKolmogorovDrift_apply {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    logKolmogorovDrift f g ε t x i = f t x i / x i - (ε / 2) * ∑ j : Fin N, (g t x i j) ^ 2 := by
  rfl

/-- Deterministic log-mean ODE vector field
`e^{-\Psi_i} f_i(t, e^{\boldsymbol{\Psi}}) - (\epsilon / 2) \sum_{j=1}^N g_{ij}^2(t, e^{\Psi})`
from Eq. `(2.4)`. -/
def logMeanODEField {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (ψ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (-ψ i) * f t (vecExp ψ) i -
    (ε / 2) * ∑ j : Fin N, (g t (vecExp ψ) i j) ^ 2

theorem logMeanODEField_def {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (ψ : Fin n → ℝ) :
    logMeanODEField f g ε t ψ =
      fun i : Fin n ↦ Real.exp (-ψ i) * f t (vecExp ψ) i -
        (ε / 2) * ∑ j : Fin N, (g t (vecExp ψ) i j) ^ 2 := by rfl

@[simp, grind =]
theorem logMeanODEField_apply {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (ψ : Fin n → ℝ) (i : Fin n) :
    logMeanODEField f g ε t ψ i =
      Real.exp (-ψ i) * f t (vecExp ψ) i -
        (ε / 2) * ∑ j : Fin N, (g t (vecExp ψ) i j) ^ 2 := by rfl

theorem logMeanODEField_eq_logKolmogorovDrift {n N : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε t : ℝ) (ψ : Fin n → ℝ) :
    logMeanODEField f g ε t ψ = logKolmogorovDrift f g ε t (vecExp ψ) := by
  ext i
  simp only [logMeanODEField_apply, logKolmogorovDrift_apply, vecExp_apply, Real.exp_neg,
    div_eq_inv_mul]

/-- Linearized PLNA log-Jacobian `D^\star(t) = (\partial F_i(t, x) / \partial (\ln x_j))|_{x =
e^{\Psi_\epsilon^\star(t)}}` from Assumption 2.2(3) and Eq. `(4.2)`. -/
def plnaLogJacobian {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε : ℝ) (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  spatialJacobian (logMeanODEField f g ε t) (Ψ t)

theorem plnaLogJacobian_def {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε : ℝ) (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    plnaLogJacobian f g ε Ψ t = spatialJacobian (logMeanODEField f g ε t) (Ψ t) := by rfl

@[simp, grind =]
theorem plnaLogJacobian_apply {n N : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (ε : ℝ) (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) (i j : Fin n) :
    plnaLogJacobian f g ε Ψ t i j = spatialJacobian (logMeanODEField f g ε t) (Ψ t) i j := by rfl

/-- Linearized PLNA log-diffusion matrix
`\Lambda^\star(t) = (g_{ij}(t, e^{\Psi_\epsilon^\star(t)}))` from Eq. `(4.2)`. -/
def plnaLogNoiseMatrix {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  g t (vecExp (Ψ t))

theorem plnaLogNoiseMatrix_def {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) :
    plnaLogNoiseMatrix g Ψ t = g t (vecExp (Ψ t)) := by rfl

@[simp, grind =]
theorem plnaLogNoiseMatrix_apply {n N : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (Ψ : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) (j : Fin N) :
    plnaLogNoiseMatrix g Ψ t i j = g t (vecExp (Ψ t)) i j := by rfl

/-- **Assumption 2.2** for PLNA on the positive orthant `\mathbb{R}_+^n`:
- `(1)` for `ε ∈ [0, ε₀)` (`ε₀ ∈ (0, ∞]`, allowing `ε₀ = ∞`), Eq. `(2.4)` admits the unique
  `θ`-periodic solution `ΨStar ε`;
- `(2)` for every `x₀ ∈ \mathbb{R}_+^n` and `ε > 0`, system `(1.2)` admits a unique global solution
  remaining in `\mathbb{R}_+^n` almost surely;
- `(3)` for `ε ∈ (0, ε₁)` (with `ENNReal.ofReal ε < ε₀`), `\Phi_{D^\star}(\theta) \in
  \overline{\mathbf{CM}}(n)`. -/
structure PLNAAssumption {n N : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ)
    (θ : ℝ) (ε₀ : ℝ≥0∞) (ε₁ : ℝ)
    (ΨStar : ℝ → ℝ → (Fin n → ℝ)) : Prop where
  /-- Positivity of the period `θ > 0`. -/
  period_pos : 0 < θ
  /-- Positivity of the threshold `ε₀ > 0` (including `ε₀ = ⊤`). -/
  eps0_pos : 0 < ε₀
  /-- Positivity of the contraction threshold `ε₁ > 0`. -/
  eps1_pos : 0 < ε₁
  /-- `θ`-periodicity of the drift vector field `f(t, ·)`. -/
  drift_periodic : ∀ (t : ℝ) (x : Fin n → ℝ), f (t + θ) x = f t x
  /-- `θ`-periodicity of the relative noise matrix `g(t, ·)`. -/
  noise_periodic : ∀ (t : ℝ) (x : Fin n → ℝ), g (t + θ) x = g t x
  /-- Condition `(1)` existence: for `0 ≤ ε` with `ENNReal.ofReal ε < ε₀`, `ΨStar ε` is a
  `θ`-periodic solution of Eq. `(2.4)`. -/
  log_orbit_sol : ∀ ε : ℝ, 0 ≤ ε → ENNReal.ofReal ε < ε₀ →
    IsPeriodicODESolOn (logMeanODEField f g ε) Set.univ θ (ΨStar ε)
  /-- Condition `(1)` uniqueness: any `θ`-periodic solution of Eq. `(2.4)` agrees with `ΨStar ε` on
  `[0, ∞)`. -/
  log_orbit_unique : ∀ ε : ℝ, 0 ≤ ε → ENNReal.ofReal ε < ε₀ →
    ∀ Y, IsPeriodicODESolOn (logMeanODEField f g ε) Set.univ θ Y →
      ∀ t : ℝ, 0 ≤ t → Y t = ΨStar ε t
  /-- Condition `(2)`: for every `x₀ ∈ \mathbb{R}_+^n` and `ε > 0`, system `(1.2)` admits a unique
  global Wiener SDE solution remaining in `\mathbb{R}_+^n` almost surely. -/
  global_pos_sde_sol : ∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ posOrthant n,
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ),
      IsWienerSDESol f (kolmogorovNoiseMatrix g) ε x₀ X ∧
        (∀ᵐ ω ∂multiWienerMeasure (Fin N), ∀ t : ℝ≥0, X t ω ∈ posOrthant n) ∧
        ∀ Y : ℝ≥0 → MultiWienerSpace (Fin N) → (Fin n → ℝ),
          IsWienerSDESol f (kolmogorovNoiseMatrix g) ε x₀ Y →
          (∀ᵐ ω ∂multiWienerMeasure (Fin N), ∀ t : ℝ≥0, Y t ω ∈ posOrthant n) →
          ∀ i : Fin n, (fun t ω ↦ Y t ω i) ≡ᵐ[multiWienerMeasure (Fin N)] (fun t ω ↦ X t ω i)
  /-- Continuity of the linearized log-Jacobian `t ↦ D^\star(t)` in the active `ε` regime. -/
  continuous_logJacobian : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ENNReal.ofReal ε < ε₀ →
    Continuous (plnaLogJacobian f g ε (ΨStar ε))
  /-- Continuity of the linearized log-noise matrix `t ↦ \Lambda^\star(t)` in the active `ε` regime.
  -/
  continuous_logNoise : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ENNReal.ofReal ε < ε₀ →
    Continuous (plnaLogNoiseMatrix g (ΨStar ε))
  /-- Condition `(3)`: `\Phi_{D^\star}(\theta) \in \overline{\mathbf{CM}}(n)` for `ε ∈ (0, ε₁)`
  with `ENNReal.ofReal ε < ε₀`. -/
  monodromy_contracting : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ENNReal.ofReal ε < ε₀ →
    IsContractingInvertible (fundamentalMatrix (plnaLogJacobian f g ε (ΨStar ε)) θ)

theorem PLNAAssumption.periodic_logJacobian {n N : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}
    (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε_lt : ENNReal.ofReal ε < ε₀) :
    Function.Periodic (plnaLogJacobian f g ε (ΨStar ε)) θ := by
  intro t
  ext i j
  have hper := (hA.log_orbit_sol ε hε₀ hε_lt).periodic t
  have hfield : logMeanODEField f g ε (t + θ) = logMeanODEField f g ε t := by
    ext ψ k
    simp only [logMeanODEField_apply, hA.drift_periodic t, hA.noise_periodic t]
  simp only [plnaLogJacobian_apply, spatialJacobian_apply, hper, hfield]

theorem PLNAAssumption.periodic_logNoise {n N : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin N) ℝ}
    {θ : ℝ} {ε₀ : ℝ≥0∞} {ε₁ : ℝ} {ΨStar : ℝ → ℝ → (Fin n → ℝ)}
    (hA : PLNAAssumption f g θ ε₀ ε₁ ΨStar)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε_lt : ENNReal.ofReal ε < ε₀) :
    Function.Periodic (plnaLogNoiseMatrix g (ΨStar ε)) θ := by
  intro t
  have hper := (hA.log_orbit_sol ε hε₀ hε_lt).periodic t
  simp only [plnaLogNoiseMatrix_def, hper, hA.noise_periodic t]

end Assumptions

end Papers.arxiv_2407_09901
