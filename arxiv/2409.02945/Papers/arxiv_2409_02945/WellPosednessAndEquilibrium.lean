module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abednego Orobosa Isere, "A Mathematical
   Model of The Effects of Strike On Nigerian Universities", arXiv:2409.02945 (v1),
   https://arxiv.org/abs/2409.02945v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2409_02945.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Three-Compartment University Strike Model: Well-Posedness and Equilibrium Analysis

Malthusian growth baseline, global existence and uniqueness on compact intervals, forward
invariance of the nonnegative orthant, total student population dynamics, algebraic
characterization of the equilibrium state, Hurwitz stability of the exact Jacobian via column
Gershgorin sums, global exponential convergence, and nonnegativity of the unique equilibrium for
the three-compartment Nigerian university strike ODE model (`arXiv:2409.02945v1`).

## Main declarations

* `Papers.arxiv_2409_02945.malthusianSol`,
  `Papers.arxiv_2409_02945.malthusianSol_def`,
  `Papers.arxiv_2409_02945.malthusianSol_zero`,
  `Papers.arxiv_2409_02945.malthusianSol_hasDerivAt`,
  `Papers.arxiv_2409_02945.malthusianSol_unique`: closed-form solution, derivative identity, and
  global uniqueness for the Section 1 Malthusian growth baseline `dP / dt = r * P`, `P(0) = P₀`.
* `Papers.arxiv_2409_02945.totalPopulation`,
  `Papers.arxiv_2409_02945.totalPopulation_def`,
  `Papers.arxiv_2409_02945.totalPopulation_apply`,
  `Papers.arxiv_2409_02945.CompartmentRates.totalPopulation_vectorField_eq`,
  `Papers.arxiv_2409_02945.CompartmentRates.totalPopulation_hasDerivAt`,
  `Papers.arxiv_2409_02945.CompartmentRates.totalPopulation_deriv_le`: total student population
  `U_f + U_s + U_p`, exact derivative identity along ODE trajectories, and differential upper
  bound in the nonnegative orthant.
* `Papers.arxiv_2409_02945.CompartmentRates.lipschitzWith_vectorField`,
  `Papers.arxiv_2409_02945.CompartmentRates.existsUnique_sol_on_Icc`,
  `Papers.arxiv_2409_02945.CompartmentRates.existsUnique_sol_on_Icc_initialState`,
  `Papers.arxiv_2409_02945.CompartmentRates.initialState_mem_nonnegOrthant`,
  `Papers.arxiv_2409_02945.CompartmentRates.nonnegOrthant_invariant`,
  `Papers.arxiv_2409_02945.CompartmentRates.nonnegOrthant_invariant_initialState`: global
  Lipschitz continuity, well-posedness on `[a, b]`, and forward invariance of the nonnegative
  orthant.
* `Papers.arxiv_2409_02945.CompartmentRates.equilibrium_iff_equations_four_five_six`,
  `Papers.arxiv_2409_02945.CompartmentRates.equilibrium_iff_equations_four_five_six_of_pos`,
  `Papers.arxiv_2409_02945.CompartmentRates.isHurwitzStable_jacobianMatrix`,
  `Papers.arxiv_2409_02945.CompartmentRates.isHurwitzStable_jacobianCLM`,
  `Papers.arxiv_2409_02945.CompartmentRates.equilibriumPoint`,
  `Papers.arxiv_2409_02945.CompartmentRates.equilibriumPoint_def`,
  `Papers.arxiv_2409_02945.CompartmentRates.vectorField_equilibriumPoint`,
  `Papers.arxiv_2409_02945.CompartmentRates.existsUnique_equilibrium`,
  `Papers.arxiv_2409_02945.CompartmentRates.eq_equilibriumPoint_of_vectorField_eq_zero`,
  `Papers.arxiv_2409_02945.CompartmentRates.equilibriumPoint_equations_four_five_six`,
  `Papers.arxiv_2409_02945.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable`,
  `Papers.arxiv_2409_02945.CompartmentRates.globalExpConvergence_of_isHurwitzStable`,
  `Papers.arxiv_2409_02945.CompartmentRates.isGloballyAsymptoticallyStable_equilibrium`,
  `Papers.arxiv_2409_02945.CompartmentRates.equilibriumPoint_mem_nonnegOrthant`: equilibrium
  equations, Hurwitz stability, existence and uniqueness, global exponential convergence, and
  orthant membership of the equilibrium state.

## Source correspondence

* Section 1 (`arXiv:2409.02945v1`, Malthusian growth baseline): `malthusianSol`,
  `malthusianSol_hasDerivAt`, `malthusianSol_unique`.
* Section 2 (Equations (1)--(3) and initial conditions `(N, 0, 0)`):
  `CompartmentRates.lipschitzWith_vectorField`, `CompartmentRates.existsUnique_sol_on_Icc`,
  `CompartmentRates.existsUnique_sol_on_Icc_initialState`,
  `CompartmentRates.nonnegOrthant_invariant`,
  `CompartmentRates.nonnegOrthant_invariant_initialState`,
  `totalPopulation`, `CompartmentRates.totalPopulation_hasDerivAt`,
  `CompartmentRates.totalPopulation_deriv_le`.
* Subsection 2.1 (Equations (4)--(6), equilibrium analysis):
  `CompartmentRates.equilibrium_iff_equations_four_five_six`,
  `CompartmentRates.isHurwitzStable_jacobianMatrix`,
  `CompartmentRates.isHurwitzStable_jacobianCLM`, `CompartmentRates.existsUnique_equilibrium`,
  `CompartmentRates.equilibriumPoint`, `CompartmentRates.equilibriumPoint_equations_four_five_six`,
  `CompartmentRates.globalExpConvergence_of_isHurwitzStable`,
  `CompartmentRates.isGloballyAsymptoticallyStable_equilibrium`,
  `CompartmentRates.equilibriumPoint_mem_nonnegOrthant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2409_02945

/-! ## Section 1: Malthusian Growth Baseline -/

section MalthusianBaseline

/-- Solution `P(t) = P₀ * exp (r * t)` of the Malthusian exponential growth equation
`dP / dt = r * P` with initial population `P(0) = P₀`. -/
noncomputable def malthusianSol (P₀ r t : ℝ) : ℝ :=
  P₀ * Real.exp (r * t)

/-- Defining equality for `malthusianSol`. -/
theorem malthusianSol_def (P₀ r t : ℝ) :
    malthusianSol P₀ r t = P₀ * Real.exp (r * t) := rfl

/-- Initial-value evaluation `malthusianSol P₀ r 0 = P₀`. -/
@[simp, grind =]
theorem malthusianSol_zero (P₀ r : ℝ) : malthusianSol P₀ r 0 = P₀ := by
  simp [malthusianSol_def]

/-- The Malthusian curve `malthusianSol P₀ r` solves `dP / dt = r * P` everywhere on `ℝ`. -/
theorem malthusianSol_hasDerivAt (P₀ r t : ℝ) :
    HasDerivAt (malthusianSol P₀ r) (r * malthusianSol P₀ r t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ P₀ * Real.exp (r * s))
      (P₀ * (Real.exp (r * t) * (r * 1))) t :=
    ((hasDerivAt_id' t).const_mul r).exp.const_mul P₀
  change HasDerivAt (fun s : ℝ ↦ P₀ * Real.exp (r * s)) (r * malthusianSol P₀ r t) t
  exact hexp.congr_deriv (by rw [malthusianSol_def]; ring)

/-- Global uniqueness for the Malthusian initial-value problem `dP / dt = r * P`, `P(0) = P₀`. -/
theorem malthusianSol_unique {P : ℝ → ℝ} {P₀ r : ℝ} (h0 : P 0 = P₀)
    (hderiv : ∀ t : ℝ, HasDerivAt P (r * P t) t) (t : ℝ) :
    P t = malthusianSol P₀ r t := by
  let g : ℝ → ℝ := fun s ↦ P s * Real.exp (-r * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-r * τ))
        (Real.exp (-r * s) * (-r * 1)) s :=
      ((hasDerivAt_id' s).const_mul (-r)).exp
    refine ((hderiv s).mul hexp).congr_deriv ?_
    ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = P₀ := by simp [g, h0]
  have hgt : P t * Real.exp (-r * t) = P₀ := hg_const.trans hg0
  calc P t = (P t * Real.exp (-r * t)) * Real.exp (r * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ = P₀ * Real.exp (r * t) := by rw [hgt]
    _ = malthusianSol P₀ r t := (malthusianSol_def P₀ r t).symm

end MalthusianBaseline

/-! ## Section 2: Global Well-Posedness, Orthant Invariance, and Total Population -/

/-- Total student population `U_f + U_s + U_p` across the Federal (`0`), State (`1`), and Private
(`2`) university compartments. -/
def totalPopulation (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 + u 1 + u 2

/-- Defining equality for `totalPopulation`. -/
theorem totalPopulation_def (u : EuclideanSpace ℝ (Fin 3)) :
    totalPopulation u = u 0 + u 1 + u 2 := rfl

/-- Coordinate evaluation formula for `totalPopulation`. -/
@[simp, grind =]
theorem totalPopulation_apply (u : EuclideanSpace ℝ (Fin 3)) :
    totalPopulation u = u 0 + u 1 + u 2 := rfl

/-- **Poincaré–Lyapunov local asymptotic stability bridge**: if `f : E → E` on a
finite-dimensional real normed space vanishes at `x₀` (`f x₀ = 0`) and has Hurwitz-stable
Fréchet derivative `A` at `x₀`, then `x₀` is locally asymptotically stable for `x' = f(x)`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, _, _, _, _, hball⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hε hf0 hfderiv hA
    exact ⟨δ, hδ.1, fun x hx_cont hx_deriv hx0 t ht ↦
      (hball x hx_cont hx_deriv hx0 t ht).1⟩
  · obtain ⟨δ₀, hδ₀, K, _, α, hα, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable zero_lt_one hf0 hfderiv hA
    refine ⟨δ₀, hδ₀.1, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hdec x hx_cont hx_deriv hx0 t ht).2
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

namespace CompartmentRates

/-- Global Lipschitz continuity of the three-compartment vector field `r.vectorField` with
Lipschitz constant `‖r.jacobianCLM‖₊`. -/
theorem lipschitzWith_vectorField (r : CompartmentRates) :
    LipschitzWith ‖r.jacobianCLM‖₊ r.vectorField := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, r.vectorField_eq_jacobianCLM_add u,
    r.vectorField_eq_jacobianCLM_add v, add_sub_add_right_eq_sub, ← map_sub]
  exact r.jacobianCLM.le_opNorm (u - v)

/-- **Global well-posedness on compact intervals `[a, b]`**: for arbitrary rate parameters `r`,
initial state `u₀`, and `a ≤ b`, the three-compartment ODE `u' = r.vectorField (u t)` admits a
unique continuous solution on `[a, b]` with `u a = u₀`. -/
theorem existsUnique_sol_on_Icc (r : CompartmentRates) (u₀ : EuclideanSpace ℝ (Fin 3))
    {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn u (Set.Icc a b) ∧
      u a = u₀ ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (r.vectorField (u t)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt u (r.vectorField (u t)) t) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn v (Set.Icc a b) → v a = u₀ →
        (∀ t ∈ Set.Ioo a b, HasDerivAt v (r.vectorField (v t)) t) → Set.EqOn v u (Set.Icc a b) := by
  obtain ⟨u, hcont, ha, hdIcc, hdIoo, -, huniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ r.vectorField) hab
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ r.lipschitzWith_vectorField) u₀
  exact ⟨u, hcont, ha, hdIcc, hdIoo, huniq⟩

/-- Specialization of `CompartmentRates.existsUnique_sol_on_Icc` to the initial state
`initialState N = (N, 0, 0)`. -/
theorem existsUnique_sol_on_Icc_initialState (r : CompartmentRates) (N : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn u (Set.Icc a b) ∧
      u a = initialState N ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (r.vectorField (u t)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt u (r.vectorField (u t)) t) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn v (Set.Icc a b) →
        v a = initialState N →
        (∀ t ∈ Set.Ioo a b, HasDerivAt v (r.vectorField (v t)) t) → Set.EqOn v u (Set.Icc a b) :=
  r.existsUnique_sol_on_Icc (initialState N) hab

/-- When `0 ≤ N`, the initial state `initialState N = (N, 0, 0)` belongs to
`ODE.nonnegOrthant (Fin 3)`. -/
theorem initialState_mem_nonnegOrthant {N : ℝ} (hN : 0 ≤ N) :
    initialState N ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro i
  fin_cases i
  · simpa using hN
  · simp
  · simp

private lemma vectorField_inward_nonnegOrthant {r : CompartmentRates}
    (hr : r.PosDeathNonnegRates) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ ODE.nonnegOrthant (Fin 3)) {i : Fin 3} (hyi : y i = 0) :
    0 ≤ r.vectorField y i := by
  rcases hr with ⟨hΛf, hΛs, hΛp, hαsf, hαpf, hαfs, hαfp, hαps, hαsp, _, _, _, _⟩
  have hy' := ODE.mem_nonnegOrthant_iff.mp hy
  have hy0 : 0 ≤ y 0 := hy' 0
  have hy1 : 0 ≤ y 1 := hy' 1
  have hy2 : 0 ≤ y 2 := hy' 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · simp only [vectorField_apply, coordVectorField_zero, hyi]
    nlinarith [mul_nonneg hαsf hy1, mul_nonneg hαpf hy2]
  · simp only [vectorField_apply, coordVectorField_one, hyi]
    nlinarith [mul_nonneg hαps hy2, mul_nonneg hαfs hy0]
  · simp only [vectorField_apply, coordVectorField_two, hyi]
    nlinarith [mul_nonneg hαsp hy1, mul_nonneg hαfp hy0]

/-- **Forward invariance of the nonnegative orthant**: under `r.PosDeathNonnegRates`, every
continuous solution on `[a, b]` starting in `ODE.nonnegOrthant (Fin 3)` remains nonnegative in
all three compartments throughout `[a, b]`. -/
theorem nonnegOrthant_invariant (r : CompartmentRates) (hr : r.PosDeathNonnegRates)
    {a b : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hua : u a ∈ ODE.nonnegOrthant (Fin 3))
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (r.vectorField (u t)) t) :
    ∀ t ∈ Set.Icc a b, u t ∈ ODE.nonnegOrthant (Fin 3) :=
  ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ r.vectorField) (L := ‖r.jacobianCLM‖)
    hu_cont hu_deriv hua
    (fun _ _ y z ↦ r.lipschitzWith_vectorField.norm_sub_le y z)
    (fun _ _ _ hy _ hyi ↦ vectorField_inward_nonnegOrthant hr hy hyi)

/-- Specialization of `CompartmentRates.nonnegOrthant_invariant` to trajectories starting from
`initialState N = (N, 0, 0)` with `0 ≤ N`. -/
theorem nonnegOrthant_invariant_initialState (r : CompartmentRates) (hr : r.PosDeathNonnegRates)
    {N a b : ℝ} (hN : 0 ≤ N) {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hua : u a = initialState N)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (r.vectorField (u t)) t) :
    ∀ t ∈ Set.Icc a b, u t ∈ ODE.nonnegOrthant (Fin 3) :=
  r.nonnegOrthant_invariant hr (hua ▸ initialState_mem_nonnegOrthant hN) hu_cont hu_deriv

/-- Coordinate sum of the compartmental vector field: all inter-compartment transfer terms cancel,
leaving total admissions minus natural death and graduation outflows. -/
theorem totalPopulation_vectorField_eq (r : CompartmentRates) (x : EuclideanSpace ℝ (Fin 3)) :
    totalPopulation (r.vectorField x) =
      (r.admissionFederal + r.admissionState + r.admissionPrivate) -
        r.deathRate * totalPopulation x -
        (r.graduationFederal * x 0 + r.graduationState * x 1 + r.graduationPrivate * x 2) := by
  simp only [totalPopulation_apply, vectorField_apply, coordVectorField_zero,
    coordVectorField_one, coordVectorField_two]
  ring

/-- Time derivative of the total student population `totalPopulation (u t)` along any
differentiable solution of the three-compartment ODE. -/
theorem totalPopulation_hasDerivAt (r : CompartmentRates)
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u (r.vectorField (u t)) t) :
    HasDerivAt (fun s ↦ totalPopulation (u s))
      ((r.admissionFederal + r.admissionState + r.admissionPrivate) -
        r.deathRate * totalPopulation (u t) -
        (r.graduationFederal * u t 0 + r.graduationState * u t 1 +
          r.graduationPrivate * u t 2)) t := by
  have hcoord (k : Fin 3) : HasDerivAt (fun s ↦ u s k) (r.vectorField (u t) k) t := by
    change HasDerivAt (EuclideanSpace.proj k ∘ u) (EuclideanSpace.proj k (r.vectorField (u t))) t
    exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hu
  have hsum : HasDerivAt (fun s ↦ u s 0 + u s 1 + u s 2)
      (r.vectorField (u t) 0 + r.vectorField (u t) 1 + r.vectorField (u t) 2) t :=
    ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have heq : (fun s ↦ u s 0 + u s 1 + u s 2) = (fun s ↦ totalPopulation (u s)) := rfl
  rw [heq] at hsum
  exact hsum.congr_deriv (by
    simpa only [totalPopulation_apply] using r.totalPopulation_vectorField_eq (u t))

/-- Differential inequality for the total student population in the nonnegative orthant:
`d/dt (U_f + U_s + U_p) ≤ Λ_f + Λ_s + Λ_p - d * (U_f + U_s + U_p)`. -/
theorem totalPopulation_deriv_le (r : CompartmentRates) (hr : r.PosDeathNonnegRates)
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u (r.vectorField (u t)) t)
    (hnn : u t ∈ ODE.nonnegOrthant (Fin 3)) :
    deriv (fun s ↦ totalPopulation (u s)) t ≤
      (r.admissionFederal + r.admissionState + r.admissionPrivate) -
        r.deathRate * totalPopulation (u t) := by
  rw [(r.totalPopulation_hasDerivAt hu).deriv]
  rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, hgradf, hgrads, hgradp⟩
  have hnn' := ODE.mem_nonnegOrthant_iff.mp hnn
  have hgrad : 0 ≤ r.graduationFederal * u t 0 + r.graduationState * u t 1 +
      r.graduationPrivate * u t 2 :=
    add_nonneg (add_nonneg (mul_nonneg hgradf (hnn' 0)) (mul_nonneg hgrads (hnn' 1)))
      (mul_nonneg hgradp (hnn' 2))
  linarith

/-! ## Subsection 2.1: Equilibrium State, Hurwitz Stability, and Global Convergence -/

/-- **Equilibrium algebraic characterization**: assuming nonzero compartment outflow denominators,
`uStar` is an equilibrium (`r.vectorField uStar = 0`) if and only if its three coordinates satisfy
the rational equilibrium system of Subsection 2.1. -/
theorem equilibrium_iff_equations_four_five_six (r : CompartmentRates)
    (uStar : EuclideanSpace ℝ (Fin 3))
    (hd₀ : r.deathRate + r.transferFederalToState + r.transferFederalToPrivate +
      r.graduationFederal ≠ 0)
    (hd₁ : r.deathRate + r.transferStateToFederal + r.transferStateToPrivate +
      r.graduationState ≠ 0)
    (hd₂ : r.deathRate + r.transferPrivateToFederal + r.transferPrivateToState +
      r.graduationPrivate ≠ 0) :
    r.vectorField uStar = 0 ↔
      uStar 0 = (r.admissionFederal + r.transferStateToFederal * uStar 1 +
        r.transferPrivateToFederal * uStar 2) /
        (r.deathRate + r.transferFederalToState + r.transferFederalToPrivate +
          r.graduationFederal) ∧
      uStar 1 = (r.admissionState + r.transferFederalToState * uStar 0 +
        r.transferPrivateToState * uStar 2) /
        (r.deathRate + r.transferStateToFederal + r.transferStateToPrivate +
          r.graduationState) ∧
      uStar 2 = (r.admissionPrivate + r.transferFederalToPrivate * uStar 0 +
        r.transferStateToPrivate * uStar 1) /
        (r.deathRate + r.transferPrivateToFederal + r.transferPrivateToState +
          r.graduationPrivate) := by
  have hvec : r.vectorField uStar = 0 ↔
      r.vectorField uStar 0 = 0 ∧ r.vectorField uStar 1 = 0 ∧ r.vectorField uStar 2 = 0 := by
    rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [PiLp.zero_apply, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hvec]
  simp only [vectorField_apply, coordVectorField_zero, coordVectorField_one,
    coordVectorField_two]
  have h0 :
      (r.admissionFederal + r.transferStateToFederal * uStar 1 +
        r.transferPrivateToFederal * uStar 2 - r.deathRate * uStar 0 -
        r.transferFederalToState * uStar 0 - r.transferFederalToPrivate * uStar 0 -
        r.graduationFederal * uStar 0 = 0) ↔
      uStar 0 = (r.admissionFederal + r.transferStateToFederal * uStar 1 +
        r.transferPrivateToFederal * uStar 2) /
        (r.deathRate + r.transferFederalToState + r.transferFederalToPrivate +
          r.graduationFederal) := by
    rw [eq_comm, eq_div_iff hd₀]
    constructor <;> intro h <;> linarith
  have h1 :
      (r.admissionState + r.transferPrivateToState * uStar 2 +
        r.transferFederalToState * uStar 0 - r.deathRate * uStar 1 -
        r.transferStateToFederal * uStar 1 - r.transferStateToPrivate * uStar 1 -
        r.graduationState * uStar 1 = 0) ↔
      uStar 1 = (r.admissionState + r.transferFederalToState * uStar 0 +
        r.transferPrivateToState * uStar 2) /
        (r.deathRate + r.transferStateToFederal + r.transferStateToPrivate +
          r.graduationState) := by
    rw [eq_comm, eq_div_iff hd₁]
    constructor <;> intro h <;> linarith
  have h2 :
      (r.admissionPrivate + r.transferStateToPrivate * uStar 1 +
        r.transferFederalToPrivate * uStar 0 - r.deathRate * uStar 2 -
        r.transferPrivateToState * uStar 2 - r.transferPrivateToFederal * uStar 2 -
        r.graduationPrivate * uStar 2 = 0) ↔
      uStar 2 = (r.admissionPrivate + r.transferFederalToPrivate * uStar 0 +
        r.transferStateToPrivate * uStar 1) /
        (r.deathRate + r.transferPrivateToFederal + r.transferPrivateToState +
          r.graduationPrivate) := by
    rw [eq_comm, eq_div_iff hd₂]
    constructor <;> intro h <;> linarith
  exact and_congr h0 (and_congr h1 h2)

/-- Corollary of `CompartmentRates.equilibrium_iff_equations_four_five_six` under
`r.PosDeathNonnegRates`, where all three compartment outflow denominators are strictly positive. -/
theorem equilibrium_iff_equations_four_five_six_of_pos (r : CompartmentRates)
    (hr : r.PosDeathNonnegRates) (uStar : EuclideanSpace ℝ (Fin 3)) :
    r.vectorField uStar = 0 ↔
      uStar 0 = (r.admissionFederal + r.transferStateToFederal * uStar 1 +
        r.transferPrivateToFederal * uStar 2) /
        (r.deathRate + r.transferFederalToState + r.transferFederalToPrivate +
          r.graduationFederal) ∧
      uStar 1 = (r.admissionState + r.transferFederalToState * uStar 0 +
        r.transferPrivateToState * uStar 2) /
        (r.deathRate + r.transferStateToFederal + r.transferStateToPrivate +
          r.graduationState) ∧
      uStar 2 = (r.admissionPrivate + r.transferFederalToPrivate * uStar 0 +
        r.transferStateToPrivate * uStar 1) /
        (r.deathRate + r.transferPrivateToFederal + r.transferPrivateToState +
          r.graduationPrivate) := by
  rcases hr with ⟨_, _, _, hαsf, hαpf, hαfs, hαfp, hαps, hαsp, hd, hgradf, hgrads, hgradp⟩
  exact r.equilibrium_iff_equations_four_five_six uStar
    (by linarith) (by linarith) (by linarith)

/-- **Hurwitz stability of the exact Jacobian matrix**: under `r.PosDeathNonnegRates`, every
column of `r.jacobianMatrix` has strictly negative Gershgorin sum `-d - λ_j < 0`, so
`r.jacobianMatrix` is Hurwitz stable. -/
theorem isHurwitzStable_jacobianMatrix (r : CompartmentRates) (hr : r.PosDeathNonnegRates) :
    r.jacobianMatrix.IsHurwitzStable := by
  rw [← Matrix.isHurwitzStable_transpose_iff]
  refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  rcases hr with ⟨_, _, _, hαsf, hαpf, hαfs, hαfp, hαps, hαsp, hd, hgradf, hgrads, hgradp⟩
  rw [Matrix.transpose_apply, Matrix.offDiagRowSum_def]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide)]
    simp only [Matrix.transpose_apply, jacobianMatrix_00, jacobianMatrix_10,
      jacobianMatrix_20, Real.norm_eq_abs, abs_of_nonneg hαfs, abs_of_nonneg hαfp]
    linarith
  · have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [herase, Finset.sum_pair (by decide)]
    simp only [Matrix.transpose_apply, jacobianMatrix_11, jacobianMatrix_01,
      jacobianMatrix_21, Real.norm_eq_abs, abs_of_nonneg hαsf, abs_of_nonneg hαsp]
    linarith
  · have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [herase, Finset.sum_pair (by decide)]
    simp only [Matrix.transpose_apply, jacobianMatrix_22, jacobianMatrix_02,
      jacobianMatrix_12, Real.norm_eq_abs, abs_of_nonneg hαpf, abs_of_nonneg hαps]
    linarith

/-- **Hurwitz stability of the Jacobian continuous linear operator** `r.jacobianCLM` under
`r.PosDeathNonnegRates`. -/
theorem isHurwitzStable_jacobianCLM (r : CompartmentRates) (hr : r.PosDeathNonnegRates) :
    r.jacobianCLM.IsHurwitzStable := by
  rw [r.jacobianCLM_def, ContinuousLinearMap.isHurwitzStable_conj_iff,
    Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]
  exact r.isHurwitzStable_jacobianMatrix hr

/-- Unique equilibrium state `U^* = -J⁻¹ Λ` of the three-compartment ODE under
`r.PosDeathNonnegRates`. -/
noncomputable def equilibriumPoint (r : CompartmentRates) (_hr : r.PosDeathNonnegRates) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    (r.jacobianMatrix⁻¹ *ᵥ (-![r.admissionFederal, r.admissionState, r.admissionPrivate]))

/-- Defining equality for `CompartmentRates.equilibriumPoint`. -/
theorem equilibriumPoint_def (r : CompartmentRates) (hr : r.PosDeathNonnegRates) :
    r.equilibriumPoint hr =
      WithLp.toLp 2
        (r.jacobianMatrix⁻¹ *ᵥ
          (-![r.admissionFederal, r.admissionState, r.admissionPrivate])) := rfl

/-- The compartmental vector field vanishes at `r.equilibriumPoint hr`. -/
theorem vectorField_equilibriumPoint (r : CompartmentRates) (hr : r.PosDeathNonnegRates) :
    r.vectorField (r.equilibriumPoint hr) = 0 := by
  rw [r.vectorField_eq_jacobianCLM_add, r.equilibriumPoint_def, r.jacobianCLM_apply]
  have hmul :
      r.jacobianMatrix *ᵥ
        (r.jacobianMatrix⁻¹ *ᵥ
          (-![r.admissionFederal, r.admissionState, r.admissionPrivate])) =
        -![r.admissionFederal, r.admissionState, r.admissionPrivate] := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv r.jacobianMatrix (r.isHurwitzStable_jacobianMatrix hr).isUnit_det,
      Matrix.one_mulVec]
  rw [hmul]
  ext i
  fin_cases i <;> simp

/-- **Existence and uniqueness of the equilibrium state** under `r.PosDeathNonnegRates`. -/
theorem existsUnique_equilibrium (r : CompartmentRates) (hr : r.PosDeathNonnegRates) :
    ∃! uStar : EuclideanSpace ℝ (Fin 3), r.vectorField uStar = 0 := by
  refine ⟨r.equilibriumPoint hr, r.vectorField_equilibriumPoint hr, fun u hu ↦ ?_⟩
  have hclm : r.jacobianCLM u = r.jacobianCLM (r.equilibriumPoint hr) := by
    have h1 := hu.trans (r.vectorField_equilibriumPoint hr).symm
    rw [r.vectorField_eq_jacobianCLM_add u,
      r.vectorField_eq_jacobianCLM_add (r.equilibriumPoint hr)] at h1
    exact add_right_cancel h1
  have hmul : r.jacobianMatrix *ᵥ u.ofLp =
      r.jacobianMatrix *ᵥ (r.equilibriumPoint hr).ofLp := by
    have h2 := congrArg WithLp.ofLp hclm
    simpa only [r.jacobianCLM_apply] using h2
  have hof : u.ofLp = (r.equilibriumPoint hr).ofLp :=
    (r.isHurwitzStable_jacobianMatrix hr).mulVec_bijective.injective hmul
  ext i
  exact congrFun hof i

/-- Any rest point of `r.vectorField` under `r.PosDeathNonnegRates` coincides with
`r.equilibriumPoint hr`. -/
theorem eq_equilibriumPoint_of_vectorField_eq_zero (r : CompartmentRates)
    (hr : r.PosDeathNonnegRates) {u : EuclideanSpace ℝ (Fin 3)} (hu : r.vectorField u = 0) :
    u = r.equilibriumPoint hr :=
  (r.existsUnique_equilibrium hr).unique hu (r.vectorField_equilibriumPoint hr)

/-- The unique equilibrium `r.equilibriumPoint hr` satisfies the three rational equilibrium
equations of Subsection 2.1. -/
theorem equilibriumPoint_equations_four_five_six (r : CompartmentRates)
    (hr : r.PosDeathNonnegRates) :
    (r.equilibriumPoint hr) 0 =
      (r.admissionFederal + r.transferStateToFederal * (r.equilibriumPoint hr) 1 +
        r.transferPrivateToFederal * (r.equilibriumPoint hr) 2) /
        (r.deathRate + r.transferFederalToState + r.transferFederalToPrivate +
          r.graduationFederal) ∧
    (r.equilibriumPoint hr) 1 =
      (r.admissionState + r.transferFederalToState * (r.equilibriumPoint hr) 0 +
        r.transferPrivateToState * (r.equilibriumPoint hr) 2) /
        (r.deathRate + r.transferStateToFederal + r.transferStateToPrivate +
          r.graduationState) ∧
    (r.equilibriumPoint hr) 2 =
      (r.admissionPrivate + r.transferFederalToPrivate * (r.equilibriumPoint hr) 0 +
        r.transferStateToPrivate * (r.equilibriumPoint hr) 1) /
        (r.deathRate + r.transferPrivateToFederal + r.transferPrivateToState +
          r.graduationPrivate) :=
  (r.equilibrium_iff_equations_four_five_six_of_pos hr (r.equilibriumPoint hr)).mp
    (r.vectorField_equilibriumPoint hr)

/-- **Global exponential convergence for the affine compartmental ODE**: if `uStar` is an
equilibrium of `r.vectorField` and `r.jacobianCLM` is Hurwitz stable, then there exist uniform
constants `K ≥ 1` and `α > 0` such that every forward solution `u` on `[0, ∞)` satisfies
`‖u t - uStar‖ ≤ K * Real.exp (-α * t) * ‖u 0 - uStar‖` for all `t ≥ 0` and converges to
`uStar` as `t → ∞`. -/
theorem globalExpConvergence_of_isHurwitzStable (r : CompartmentRates)
    {uStar : EuclideanSpace ℝ (Fin 3)} (huStar : r.vectorField uStar = 0)
    (hJ : r.jacobianCLM.IsHurwitzStable) :
    ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ u : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn u (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (r.vectorField (u t)) (Set.Ici 0) t) →
        (∀ t ≥ (0 : ℝ), ‖u t - uStar‖ ≤ K * Real.exp (-α * t) * ‖u 0 - uStar‖) ∧
          Tendsto u atTop (𝓝 uStar) := by
  obtain ⟨K₀, α, _, hα, hdecay⟩ := hJ.exists_exp_decay
  refine ⟨max 1 K₀, le_max_left _ _, α, hα, fun u hu_cont hu_deriv ↦ ?_⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ u s - uStar
  let w : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ NormedSpace.exp (s • r.jacobianCLM) (u 0 - uStar)
  have he_eq_w : ∀ t ≥ (0 : ℝ), e t = w t := fun t ht ↦ by
    obtain ⟨z, _, _, _, _, -, hz_uniq⟩ :=
      ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ x ↦ r.jacobianCLM x) ht
        (fun _ ↦ continuousOn_const) (fun _ _ ↦ r.jacobianCLM.lipschitzWith) (u 0 - uStar)
    have he_cont : ContinuousOn e (Set.Icc 0 t) :=
      (hu_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const
    have he_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt e (r.jacobianCLM (e s)) s := fun s hs ↦ by
      have hs_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 s := Ici_mem_nhds hs.1
      have hus : HasDerivAt u (r.vectorField (u s)) s :=
        (hu_deriv s hs.1.le).hasDerivAt hs_nhds
      have hvf : r.vectorField (u s) = r.jacobianCLM (e s) := by
        rw [← sub_zero (r.vectorField (u s)), ← huStar, r.vectorField_eq_jacobianCLM_add (u s),
          r.vectorField_eq_jacobianCLM_add uStar, add_sub_add_right_eq_sub, ← map_sub]
      exact hvf ▸ hus.sub_const uStar
    have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
      ((differentiable_exp_smul_const ℝ r.jacobianCLM).continuous.clm_apply
        continuous_const).continuousOn
    have hw_0 : w 0 = u 0 - uStar := by simp [w]
    have hw_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w (r.jacobianCLM (w s)) s := fun s _ ↦ by
      simpa [w, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        (hasDerivAt_exp_smul_const' r.jacobianCLM s).clm_apply
          (hasDerivAt_const s (u 0 - uStar))
    exact (hz_uniq e he_cont rfl he_deriv ⟨ht, le_rfl⟩).trans
      (hz_uniq w hw_cont hw_0 hw_deriv ⟨ht, le_rfl⟩).symm
  have hbound : ∀ t ≥ (0 : ℝ),
      ‖u t - uStar‖ ≤ max 1 K₀ * Real.exp (-α * t) * ‖u 0 - uStar‖ := fun t ht ↦ by
    change ‖e t‖ ≤ _
    rw [he_eq_w t ht]
    calc ‖NormedSpace.exp (t • r.jacobianCLM) (u 0 - uStar)‖
        ≤ ‖NormedSpace.exp (t • r.jacobianCLM)‖ * ‖u 0 - uStar‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K₀ * Real.exp (-α * t)) * ‖u 0 - uStar‖ :=
          mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)
      _ ≤ max 1 K₀ * Real.exp (-α * t) * ‖u 0 - uStar‖ := by
          gcongr; exact le_max_right _ _
  refine ⟨hbound, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun t : ℝ ↦ max 1 K₀ * Real.exp (-α * t) * ‖u 0 - uStar‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul (max 1 K₀)).mul_const ‖u 0 - uStar‖

/-- **Global asymptotic stability of the unique equilibrium** `r.equilibriumPoint hr` under
`r.PosDeathNonnegRates`. -/
theorem isGloballyAsymptoticallyStable_equilibrium (r : CompartmentRates)
    (hr : r.PosDeathNonnegRates) :
    IsGloballyAsymptoticallyStable r.vectorField (r.equilibriumPoint hr) := by
  refine ⟨isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    (r.vectorField_equilibriumPoint hr) (r.hasFDerivAt_vectorField (r.equilibriumPoint hr))
    (r.isHurwitzStable_jacobianCLM hr), fun u hu_cont hu_deriv ↦ ?_⟩
  obtain ⟨_, _, _, _, hconv⟩ :=
    r.globalExpConvergence_of_isHurwitzStable (r.vectorField_equilibriumPoint hr)
      (r.isHurwitzStable_jacobianCLM hr)
  exact (hconv u hu_cont hu_deriv).2

/-- **Nonnegativity of the unique equilibrium state** `r.equilibriumPoint hr` under
`r.PosDeathNonnegRates`, proved via forward invariance and closedness of
`ODE.nonnegOrthant (Fin 3)` along the forward trajectory starting at the origin. -/
theorem equilibriumPoint_mem_nonnegOrthant (r : CompartmentRates)
    (hr : r.PosDeathNonnegRates) :
    r.equilibriumPoint hr ∈ ODE.nonnegOrthant (Fin 3) := by
  obtain ⟨u, ⟨hu0, hu_lin⟩, -⟩ :=
    ODE.existsUnique_isLinearSol_at r.jacobianCLM (g := fun _ ↦ r.admissionVec)
      continuous_const 0 0
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (r.vectorField (u t)) t := fun t ↦ by
    rw [r.vectorField_eq_jacobianCLM_add]
    exact (ODE.isLinearSol_iff.mp hu_lin) t
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hu_nonneg : ∀ᶠ t in atTop, u t ∈ ODE.nonnegOrthant (Fin 3) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact r.nonnegOrthant_invariant hr (hu0 ▸ ODE.zero_mem_nonnegOrthant (Fin 3))
      hu_cont.continuousOn (fun s _ ↦ hu_deriv s) t ⟨ht, le_rfl⟩
  have hu_tendsto : Tendsto u atTop (𝓝 (r.equilibriumPoint hr)) :=
    (r.isGloballyAsymptoticallyStable_equilibrium hr).2 u hu_cont.continuousOn
      (fun t _ ↦ (hu_deriv t).hasDerivWithinAt)
  exact (ODE.isClosed_nonnegOrthant (Fin 3)).mem_of_tendsto hu_tendsto hu_nonneg

end CompartmentRates

end Papers.arxiv_2409_02945
