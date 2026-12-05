module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.Compressors
public import Papers.arxiv_2402_06412.FunctionalInequality
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# `M3` Potentials, One-Step Recurrences, and Nonconvex Convergence (Theorem E.1)

This module formalizes the canonical initialization, step-size variance factor, nonconvex and
Polyak–Łojasiewicz Lyapunov potentials, one-step primal, dual, momentum, and objective-descent
recurrences (Lemmas E.4, E.5, and E.6), and the general nonconvex convergence theorem for `M3`
on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.m3InitState`, `Papers.arxiv_2402_06412.m3StepVarTerm`,
  `Papers.arxiv_2402_06412.m3Lyapunov`, `Papers.arxiv_2402_06412.m3PLLyapunov` — canonical
  initialization, bidirectional step-size variance factor, and Lyapunov potentials.
* `Papers.arxiv_2402_06412.m3Run_integrable_potential_terms`,
  `Papers.arxiv_2402_06412.m3Lyapunov_integrable_and_integral_eq`,
  `Papers.arxiv_2402_06412.m3PLLyapunov_integrable_and_integral_eq` — `L^1` regularity and
  expectation decompositions along `m3Run`.
* `Papers.arxiv_2402_06412.m3_w_step_unbiased`,
  `Papers.arxiv_2402_06412.m3_w_step_correlated`,
  `Papers.arxiv_2402_06412.lemma_pDguBXTkQyk`,
  `Papers.arxiv_2402_06412.lemma_pDguBXTkQyk_expectation`,
  `Papers.arxiv_2402_06412.lemma_m3_g_t`,
  `Papers.arxiv_2402_06412.lemma_m3_z_t`, `Papers.arxiv_2402_06412.m3_delta_one_step` —
  one-step variance, dual-error, momentum, and PAGE descent recurrences (Lemmas E.4–E.6).
* `Papers.arxiv_2402_06412.theorem_mthree_of_mul_le`,
  `Papers.arxiv_2402_06412.theorem_mthree` — general nonconvex convergence rate of `M3`.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:m3_convergence_theory}`, `\label{thm:m3_pl}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### 1. Canonical Initialization, Step-Size Variance Factor, and Lyapunov Potentials -/

/-- Canonical initialization `(x^0, w^0, z^0, g^0)` of `M3`: `w_i^0 = z_i^0 = x^0` and
`g_i^0 = ∇f_i(x^0)` for all `i ∈ Fin n`. -/
noncomputable def m3InitState {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : M3State n d :=
  { x := x0, w := fun _ ↦ x0, z := fun _ ↦ x0, g := fun i ↦ gradient (f i) x0 }

/-- Defining equation for `m3InitState`. -/
theorem m3InitState_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : m3InitState f x0 =
      { x := x0, w := fun _ ↦ x0, z := fun _ ↦ x0, g := fun i ↦ gradient (f i) x0 } := by
  unfold m3InitState; rfl

@[simp] theorem m3InitState_x {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : (m3InitState f x0).x = x0 := by unfold m3InitState; rfl
@[simp] theorem m3InitState_w {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (i : Fin n) : (m3InitState f x0).w i = x0 := by
  unfold m3InitState; rfl
@[simp] theorem m3InitState_z {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (i : Fin n) : (m3InitState f x0).z i = x0 := by
  unfold m3InitState; rfl
@[simp] theorem m3InitState_g {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (m3InitState f x0).g i = gradient (f i) x0 := by unfold m3InitState; rfl

/-- Step-size variance factor inside the step-size conditions of `M3` (`\label{theorem:mthree}`
and `\label{thm:m3_pl}`). -/
noncomputable def m3StepVarTerm (n : ℕ) (β pP pD ω_P ω_D θ LA LB Lmax : ℝ) : ℝ :=
  (θ / pP + (1 + θ * pP) / β ^ 2) * LB ^ 2 + (ω_P / pP + (1 + ω_P * pP) / β ^ 2) * LA ^ 2 +
    (ω_D * ω_P * β / ((n : ℝ) * pD) + ω_D * (1 + ω_P * pP) / ((n : ℝ) * pD)) * Lmax ^ 2

/-- Unapplied defining equation for `m3StepVarTerm`. -/
theorem m3StepVarTerm_def : m3StepVarTerm = fun (n : ℕ) (β pP pD ω_P ω_D θ LA LB Lmax : ℝ) ↦
    (θ / pP + (1 + θ * pP) / β ^ 2) * LB ^ 2 + (ω_P / pP + (1 + ω_P * pP) / β ^ 2) * LA ^ 2 +
      (ω_D * ω_P * β / ((n : ℝ) * pD) + ω_D * (1 + ω_P * pP) / ((n : ℝ) * pD)) * Lmax ^ 2 := by
  unfold m3StepVarTerm; rfl

@[simp] theorem m3StepVarTerm_apply (n : ℕ) (β pP pD ω_P ω_D θ LA LB Lmax : ℝ) :
    m3StepVarTerm n β pP pD ω_P ω_D θ LA LB Lmax = (θ / pP + (1 + θ * pP) / β ^ 2) * LB ^ 2 +
      (ω_P / pP + (1 + ω_P * pP) / β ^ 2) * LA ^ 2 + (ω_D * ω_P * β / ((n : ℝ) * pD) +
        ω_D * (1 + ω_P * pP) / ((n : ℝ) * pD)) * Lmax ^ 2 := by unfold m3StepVarTerm; rfl

/-- Nonnegativity of `m3StepVarTerm` when probability, momentum, and variance parameters are ≥ 0. -/
theorem m3StepVarTerm_nonneg {n : ℕ} {β pP pD ω_P ω_D θ LA LB Lmax : ℝ}
    (hβ : 0 ≤ β) (hpP : 0 ≤ pP) (hpD : 0 ≤ pD) (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) (hθ : 0 ≤ θ) :
    0 ≤ m3StepVarTerm n β pP pD ω_P ω_D θ LA LB Lmax := by rw [m3StepVarTerm_apply]; positivity

private noncomputable def m3WeightedPotential {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar κ η ν ρ τ : ℝ) (st : M3State n d) : ℝ :=
  avgObj f st.x - fStar +
    κ * ‖avgVec st.g - avgVec (fun i ↦ gradient (f i) (st.z i))‖ ^ 2 +
    η * ‖avgVec st.z - avgVec st.w‖ ^ 2 + ν * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i - st.w i‖ ^ 2) +
    ρ * ‖avgVec st.w - st.x‖ ^ 2 + τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2)

private lemma m3WeightedPotential_initState {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar κ η ν ρ τ : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    m3WeightedPotential f fStar κ η ν ρ τ (m3InitState f x0) = initGap (avgObj f) fStar x0 := by
  simp only [m3WeightedPotential, initGap_apply, m3InitState_x,
    (funext (m3InitState_w f x0) : (m3InitState f x0).w = fun _ ↦ x0),
    (funext (m3InitState_z f x0) : (m3InitState f x0).z = fun _ ↦ x0),
    (funext (m3InitState_g f x0) : (m3InitState f x0).g = fun i ↦ gradient (f i) x0),
    avgVec_const hn, sub_self, norm_zero, sq, mul_zero, Finset.sum_const_zero, add_zero]

private lemma sub_le_m3WeightedPotential {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar κ η ν ρ τ : ℝ} (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (st : M3State n d) : avgObj f st.x - fStar ≤ m3WeightedPotential f fStar κ η ν ρ τ st := by
  dsimp only [m3WeightedPotential]; simp only [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- Nonconvex Lyapunov potential `\Psi^t` of `M3`. -/
noncomputable def m3Lyapunov {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) : ℝ :=
  avgObj f st.x - fStar + (γ / pD) * ‖avgVec st.g - avgVec (fun i ↦ gradient (f i)
      (st.z i))‖ ^ 2 + (4 * γ * LB ^ 2 / β) * ‖avgVec st.z - avgVec st.w‖ ^ 2 +
    (4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i - st.w i‖ ^ 2) + (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) *
    ‖avgVec st.w - st.x‖ ^ 2 + (32 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) + 48 * γ * ω_D * Lmax ^ 2 /
      ((n : ℝ) * pD) * (β + pP)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2)

/-- Unapplied defining equation for `m3Lyapunov`. -/
theorem m3Lyapunov_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) : m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax =
      fun st ↦ avgObj f st.x - fStar + (γ / pD) * ‖avgVec st.g - avgVec (fun i ↦ gradient (f i)
        (st.z i))‖ ^ 2 + (4 * γ * LB ^ 2 / β) * ‖avgVec st.z - avgVec st.w‖ ^ 2 + (4 * γ * LA ^ 2 /
        β + 6 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i -
        st.w i‖ ^ 2) + (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * ‖avgVec st.w - st.x‖ ^ 2 + (32 *
        γ * LA ^ 2 * (1 / pP + pP / β ^ 2) + 48 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) := by unfold m3Lyapunov; rfl

@[simp] theorem m3Lyapunov_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) :
    m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax st = avgObj f st.x - fStar + (γ / pD) *
      ‖avgVec st.g - avgVec (fun i ↦ gradient (f i) (st.z i))‖ ^ 2 + (4 * γ * LB ^ 2 / β) *
      ‖avgVec st.z - avgVec st.w‖ ^ 2 + (4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 /
      ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i - st.w i‖ ^ 2) + (32 * γ * LB ^ 2 * (1 /
      pP + pP / β ^ 2)) * ‖avgVec st.w - st.x‖ ^ 2 + (32 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) +
      48 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖st.w i - st.x‖ ^ 2) := by unfold m3Lyapunov; rfl

private lemma m3Lyapunov_eq_weighted {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) :
    m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax st = m3WeightedPotential f fStar (γ / pD)
      (4 * γ * LB ^ 2 / β) (4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD))
      (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) (32 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) +
        48 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) st := rfl

/-- At canonical initialization `m3InitState f x0` (`0 < n`), `m3Lyapunov` reduces to
`initGap (avgObj f) fStar x0`. -/
theorem m3Lyapunov_initState {n d : ℕ} (hn : 0 < n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax (m3InitState f x0) =
      initGap (avgObj f) fStar x0 :=
  (m3Lyapunov_eq_weighted ..).symm ▸ m3WeightedPotential_initState hn ..

/-- Objective optimality gap `avgObj f st.x - fStar` is bounded above by `m3Lyapunov`. -/
theorem sub_le_m3Lyapunov {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ β pP pD ω_D LA LB Lmax : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hpP : 0 ≤ pP) (hpD : 0 ≤ pD) (hωD : 0 ≤ ω_D) (st : M3State n d) :
    avgObj f st.x - fStar ≤ m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax st :=
  (m3Lyapunov_eq_weighted ..).symm ▸ sub_le_m3WeightedPotential (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) st

/-- Nonnegativity of `m3Lyapunov` when `avgObj f` is bounded below by `fStar`. -/
theorem m3Lyapunov_nonneg {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ β pP pD ω_D LA LB Lmax : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f))
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hpP : 0 ≤ pP) (hpD : 0 ≤ pD) (hωD : 0 ≤ ω_D) (st : M3State n d) :
    0 ≤ m3Lyapunov f fStar γ β pP pD ω_D LA LB Lmax st :=
  (sub_nonneg.mpr (hb.le st.x)).trans (sub_le_m3Lyapunov hγ hβ hpP hpD hωD st)

/-- Polyak–Łojasiewicz Lyapunov potential `\Psi_{PL}^t` of `M3`. -/
noncomputable def m3PLLyapunov {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) : ℝ :=
  avgObj f st.x - fStar + (2 * γ / pD) * ‖avgVec st.g - avgVec (fun i ↦ gradient (f i)
      (st.z i))‖ ^ 2 + (8 * γ * LB ^ 2 / β) * ‖avgVec st.z - avgVec st.w‖ ^ 2 +
    (8 * γ * LA ^ 2 / β + 24 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i - st.w i‖ ^ 2) + (128 * γ * LB ^ 2 * (1 / pP +
      pP / β ^ 2)) * ‖avgVec st.w - st.x‖ ^ 2 + (128 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) +
        384 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2)

/-- Unapplied defining equation for `m3PLLyapunov`. -/
theorem m3PLLyapunov_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) : m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax =
      fun st ↦ avgObj f st.x - fStar + (2 * γ / pD) * ‖avgVec st.g - avgVec (fun i ↦ gradient (f i)
        (st.z i))‖ ^ 2 + (8 * γ * LB ^ 2 / β) * ‖avgVec st.z - avgVec st.w‖ ^ 2 + (8 * γ * LA ^ 2 /
        β + 24 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i -
        st.w i‖ ^ 2) + (128 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * ‖avgVec st.w - st.x‖ ^ 2 +
        (128 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) + 384 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) *
        (β + pP)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) := by unfold m3PLLyapunov; rfl

@[simp] theorem m3PLLyapunov_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) :
    m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax st = avgObj f st.x - fStar + (2 * γ / pD) *
      ‖avgVec st.g - avgVec (fun i ↦ gradient (f i) (st.z i))‖ ^ 2 + (8 * γ * LB ^ 2 / β) *
      ‖avgVec st.z - avgVec st.w‖ ^ 2 + (8 * γ * LA ^ 2 / β + 24 * γ * ω_D * β * Lmax ^ 2 /
      ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.z i - st.w i‖ ^ 2) + (128 * γ * LB ^ 2 *
      (1 / pP + pP / β ^ 2)) * ‖avgVec st.w - st.x‖ ^ 2 + (128 * γ * LA ^ 2 * (1 / pP + pP /
      β ^ 2) + 384 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖st.w i - st.x‖ ^ 2) := by unfold m3PLLyapunov; rfl

private lemma m3PLLyapunov_eq_weighted {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (st : M3State n d) :
    m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax st = m3WeightedPotential f fStar (2 * γ / pD)
      (8 * γ * LB ^ 2 / β) (8 * γ * LA ^ 2 / β + 24 * γ * ω_D * β * Lmax ^ 2 / ((n : ℝ) * pD))
      (128 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) (128 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) +
        384 * γ * ω_D * Lmax ^ 2 / ((n : ℝ) * pD) * (β + pP)) st := rfl

/-- At canonical initialization `m3InitState f x0` (`0 < n`), `m3PLLyapunov` reduces to
`initGap (avgObj f) fStar x0`. -/
theorem m3PLLyapunov_initState {n d : ℕ} (hn : 0 < n) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ β pP pD ω_D LA LB Lmax : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax (m3InitState f x0) =
      initGap (avgObj f) fStar x0 :=
  (m3PLLyapunov_eq_weighted ..).symm ▸ m3WeightedPotential_initState hn ..

/-- Objective optimality gap `avgObj f st.x - fStar` is bounded above by `m3PLLyapunov`. -/
theorem sub_le_m3PLLyapunov {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ β pP pD ω_D LA LB Lmax : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hpP : 0 ≤ pP) (hpD : 0 ≤ pD) (hωD : 0 ≤ ω_D) (st : M3State n d) :
    avgObj f st.x - fStar ≤ m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax st :=
  (m3PLLyapunov_eq_weighted ..).symm ▸ sub_le_m3WeightedPotential (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) st

/-- Nonnegativity of `m3PLLyapunov` when `avgObj f` is bounded below by `fStar`. -/
theorem m3PLLyapunov_nonneg {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ β pP pD ω_D LA LB Lmax : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f))
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hpP : 0 ≤ pP) (hpD : 0 ≤ pD) (hωD : 0 ≤ ω_D) (st : M3State n d) :
    0 ≤ m3PLLyapunov f fStar γ β pP pD ω_D LA LB Lmax st :=
  (sub_nonneg.mpr (hb.le st.x)).trans (sub_le_m3PLLyapunov hγ hβ hpP hpD hωD st)

/-! ### 2. Trajectory Regularity, Integrability, and Sub-σ-Algebra Helpers -/

private lemma m3Run_iIndep_primal3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {ℱ mCP mC mCD : MeasurableSpace Ω} {mQ : Fin n → MeasurableSpace Ω}
    (hind : ProbabilityTheory.iIndep (Sum.elim ![ℱ, mCP, mC, mCD] mQ) P) :
    ProbabilityTheory.iIndep (![ℱ, mCP, mC]) P := by
  convert hind.precomp (g := fun a : Fin 3 ↦ (Sum.inl a.castSucc : Fin 4 ⊕ Fin n))
    fun _ _ h ↦ Fin.castSucc_inj.mp (Sum.inl.inj h) using 1
  ext a; fin_cases a <;> rfl

private lemma m3Run_hle_all {Ω : Type*} {ℱ mCP mC mCD mΩ : MeasurableSpace Ω} {n : ℕ}
    {mQ : Fin n → MeasurableSpace Ω}
    (hle : ℱ ≤ mΩ ∧ mCP ≤ mΩ ∧ mC ≤ mΩ ∧ mCD ≤ mΩ ∧ ∀ i, mQ i ≤ mΩ) :
    ∀ u, Sum.elim ![ℱ, mCP, mC, mCD] mQ u ≤ mΩ
  | Sum.inl ⟨0, _⟩ => hle.1 | Sum.inl ⟨1, _⟩ => hle.2.1 | Sum.inl ⟨2, _⟩ => hle.2.2.1
  | Sum.inl ⟨3, _⟩ => hle.2.2.2.1 | Sum.inr j => hle.2.2.2.2 j

private lemma m3Run_iIndep_option_mQ {Ω : Type*} {ℱ mCP mC mCD : MeasurableSpace Ω} {n : ℕ}
    {mQ : Fin n → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hle : ℱ ≤ mΩ ∧ mCP ≤ mΩ ∧ mC ≤ mΩ ∧ mCD ≤ mΩ ∧ ∀ i, mQ i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (Sum.elim ![ℱ, mCP, mC, mCD] mQ) P) :
    ProbabilityTheory.iIndep (fun k : Option (Fin n) ↦ Option.elim k (ℱ ⊔ mCP ⊔ mC) mQ) P := by
  classical
  let mAll := Sum.elim ![ℱ, mCP, mC, mCD] mQ
  let blk : Option (Fin n) → Set (Fin 4 ⊕ Fin n)
    | none => {Sum.inl 0, Sum.inl 1, Sum.inl 2} | some i => {Sum.inr i}
  have hblk : Pairwise (Function.onFun Disjoint blk) := by
    rintro (_ | i) (_ | j) h <;> dsimp only [Function.onFun, blk]
    · exact (h rfl).elim
    · rw [Set.disjoint_left]; rintro _ (rfl | rfl | rfl) hx <;> cases hx
    · rw [Set.disjoint_left]; rintro _ hx (rfl | rfl | rfl) <;> cases hx
    · exact Set.disjoint_singleton.mpr fun hij ↦ h (congrArg some (Sum.inr.inj hij))
  have hmOpt : ∀ k, Option.elim k (ℱ ⊔ mCP ⊔ mC) mQ ≤ ⨆ u ∈ blk k, mAll u := by
    rintro (_ | i)
    · exact sup_le (sup_le (le_iSup₂ (f := fun u _ ↦ mAll u) (Sum.inl 0) (by simp [blk]))
        (le_iSup₂ (f := fun u _ ↦ mAll u) (Sum.inl 1) (by simp [blk])))
        (le_iSup₂ (f := fun u _ ↦ mAll u) (Sum.inl 2) (by simp [blk]))
    · exact le_iSup₂ (f := fun u _ ↦ mAll u) (Sum.inr i) (by simp [blk])
  rw [iIndep_iff]; intro S s hs; induction S using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hmul := (Indep_iff _ _ _).mp (indep_iSup_of_disjoint (m3Run_hle_all hle) hind
        (Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hblk (ne_of_mem_of_not_mem hk ha).symm))
      (s a) (⋂ k ∈ J, s k) (hmOpt a _ (hs a (Finset.mem_insert_self a J)))
      (MeasurableSet.biInter J.countable_toSet fun k hk ↦ (hmOpt k).trans (iSup₂_le fun u hu ↦
        le_iSup₂ (f := fun u _ ↦ mAll u) u (Set.mem_biUnion hk hu)) _
        (hs k (Finset.mem_insert_of_mem hk)))
    rw [show (⋂ k ∈ insert a J, s k) = s a ∩ ⋂ k ∈ J, s k by ext ω; simp [Finset.mem_insert],
      hmul, Finset.prod_insert ha, ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]

private lemma m3Run_indep_mCD {Ω : Type*} {ℱ mCP mC mCD : MeasurableSpace Ω} {n : ℕ}
    {mQ : Fin n → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hle : ℱ ≤ mΩ ∧ mCP ≤ mΩ ∧ mC ≤ mΩ ∧ mCD ≤ mΩ ∧ ∀ i, mQ i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (Sum.elim ![ℱ, mCP, mC, mCD] mQ) P) :
    ProbabilityTheory.Indep ((ℱ ⊔ mCP ⊔ mC) ⊔ ⨆ i : Fin n, mQ i) mCD P :=
  let mAll := Sum.elim ![ℱ, mCP, mC, mCD] mQ
  indep_of_indep_of_le (indep_iSup_of_disjoint (m3Run_hle_all hle) hind
      (disjoint_compl_left : Disjoint ({Sum.inl 3}ᶜ : Set (Fin 4 ⊕ Fin n)) {Sum.inl 3}))
    (sup_le (sup_le (sup_le (le_iSup₂ (f := fun v _ ↦ mAll v) (Sum.inl 0) (by simp))
      (le_iSup₂ (f := fun v _ ↦ mAll v) (Sum.inl 1) (by simp))) (le_iSup₂ (f := fun v _ ↦ mAll v)
      (Sum.inl 2) (by simp))) (iSup_le fun i ↦ le_iSup₂ (f := fun v _ ↦ mAll v) (Sum.inr i)
      (by simp))) (le_iSup₂ (f := fun v _ ↦ mAll v) (Sum.inl 3) (Set.mem_singleton _))

private lemma m3Run_p_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {pP pD : ℝ} {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) : (0 < pP ∧ pP ≤ 1) ∧ (0 < pD ∧ pD ≤ 1) := by
  rcases isM3Randomness_iff.mp hRand with ⟨_, _, _, _, _, _, _, _, _, hcoin, _, _⟩
  exact ⟨⟨(hcoin 0).1.pos, (hcoin 0).1.le_one⟩, ⟨(hcoin 0).2.pos, (hcoin 0).2.le_one⟩⟩

private lemma memLp_avgVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {v : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, MemLp (v i) 2 P) :
    MemLp (fun s ↦ avgVec (fun i ↦ v i s)) 2 P := by
  simp only [avgVec_apply]; exact (memLp_finsetSum Finset.univ fun i _ ↦ hv i).const_smul (n : ℝ)⁻¹

private lemma measurable_avgVec {Ω : Type*} (m : MeasurableSpace Ω) {n d : ℕ}
    {v : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, @Measurable Ω _ m _ (v i)) :
    @Measurable Ω _ m _ (fun s ↦ avgVec (fun i ↦ v i s)) := by
  let _ : MeasurableSpace Ω := m; simp only [avgVec_apply]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ hv i).const_smul (n : ℝ)⁻¹

private lemma measurable_compressor_apply_sup {Ω E F : Type*} {mF mC m : MeasurableSpace Ω}
    [mE : MeasurableSpace E] [MeasurableSpace F] (hmF : mF ≤ m) (hmC : mC ≤ m) {K : Ω → E → F}
    (hKm : @Measurable (Ω × E) F (@Prod.instMeasurableSpace Ω E mC mE) _ (Function.uncurry K))
    {U : Ω → E} (hUm : @Measurable Ω E mF _ U) : @Measurable Ω F m _ (fun s ↦ K s (U s)) := by
  have hK' := hKm.mono (prod_measurableSpace_mono hmC le_rfl) le_rfl
  let _ : MeasurableSpace Ω := m; exact hK'.comp (measurable_id.prodMk (hUm.mono hmF le_rfl))

private lemma measurable_compressor_sub_sup {Ω E : Type*} {mF mC m : MeasurableSpace Ω}
    [mE : MeasurableSpace E] [Sub E] [MeasurableSub₂ E] (hmF : mF ≤ m) (hmC : mC ≤ m)
    {K : Ω → E → E}
    (hKm : @Measurable (Ω × E) E (@Prod.instMeasurableSpace Ω E mC mE) _ (Function.uncurry K))
    {U : Ω → E} (hUm : @Measurable Ω E mF _ U) : @Measurable Ω E m _ (fun s ↦ K s (U s) - U s) :=
  let hK := measurable_compressor_apply_sup hmF hmC hKm hUm
  let hU := hUm.mono hmF le_rfl; let _ : MeasurableSpace Ω := m; hK.sub hU

private lemma integrable_add_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun s ↦ f s + g s) P := hf.add hg
private lemma integrable_sub_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun s ↦ f s - g s) P := hf.sub hg
private lemma integral_add_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    ∫ s, (f s + g s) ∂P = ∫ s, f s ∂P + ∫ s, g s ∂P := integral_add hf hg
private lemma integral_sub_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    ∫ s, (f s - g s) ∂P = ∫ s, f s ∂P - ∫ s, g s ∂P := integral_sub hf hg

private lemma condExp_le_of_setIntegral_le {Ω : Type*} {m₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ)
    {f g : Ω → ℝ} (hf_int : Integrable f P) (hg_m : @Measurable Ω ℝ m₁ _ g)
    (hg_int : Integrable g P)
    (hset : ∀ A : Set Ω, @MeasurableSet Ω m₁ A → ∫ s in A, f s ∂P ≤ ∫ s in A, g s ∂P) :
    P[f | m₁] ≤ᵐ[P] g := by
  have hsm_ce : StronglyMeasurable[m₁] (P[f | m₁]) := stronglyMeasurable_condExp
  have hsm_g : StronglyMeasurable[m₁] g := let _ : MeasurableSpace Ω := m₁; hg_m.stronglyMeasurable
  have hint_ce_trim : Integrable (P[f | m₁]) (P.trim hm₁) := by
    rw [← memLp_one_iff_integrable, memLp_iff, eLpNorm_trim hm₁ hsm_ce]
    exact memLp_iff.mp (memLp_one_iff_integrable.mpr integrable_condExp)
  have hint_g_trim : Integrable g (P.trim hm₁) := by
    rw [← memLp_one_iff_integrable, memLp_iff, eLpNorm_trim hm₁ hsm_g]
    exact memLp_iff.mp (memLp_one_iff_integrable.mpr hg_int)
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le hint_ce_trim hint_g_trim
    fun A hA _ ↦ ?_)
  rw [← setIntegral_trim hm₁ hsm_ce hA, ← setIntegral_trim hm₁ hsm_g hA,
    setIntegral_condExp hm₁ hf_int hA]
  exact hset A hA

private structure M3StepData {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (pP pD : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (st : ℕ → Ω → M3State n d) (t : ℕ) where
  (ℱ mCP mC mCD : MeasurableSpace Ω) (mQ : Fin n → MeasurableSpace Ω)
  hle : ℱ ≤ mΩ ∧ mCP ≤ mΩ ∧ mC ≤ mΩ ∧ mCD ≤ mΩ ∧ ∀ i, mQ i ≤ mΩ
  hind : ProbabilityTheory.iIndep (Sum.elim ![ℱ, mCP, mC, mCD] mQ) P
  (hcoinP : @IsBernoulliCoin Ω mCP mΩ P pP (cP t)) (hcoinD : @IsBernoulliCoin Ω mCD mΩ P pD (cD t))
  hCm : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
    (@Prod.instMeasurableSpace Ω _ mC _) _ (Function.uncurry (C t i))
  hQm : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
    (@Prod.instMeasurableSpace Ω _ (mQ i) _) _ (Function.uncurry (Q t i))
  (hx_m : @Measurable Ω _ ℱ _ (fun s ↦ (st t s).x))
  (hx1_m : @Measurable Ω _ ℱ _ (fun s ↦ (st (t + 1) s).x))
  (hx10_m : @Measurable Ω _ ℱ _ (fun s ↦ (st (t + 1) s).x - (st t s).x))
  (hw_m : ∀ i, @Measurable Ω _ ℱ _ (fun s ↦ (st t s).w i))
  (hz_m : ∀ i, @Measurable Ω _ ℱ _ (fun s ↦ (st t s).z i))
  (hg_m : ∀ i, @Measurable Ω _ ℱ _ (fun s ↦ (st t s).g i))
  (hz1_mZ : ∀ i, @Measurable Ω _ (ℱ ⊔ mCP ⊔ mC) _ (fun s ↦ (st (t + 1) s).z i))
  (hx_L2 : MemLp (fun s ↦ (st t s).x) 2 P) (hx1_L2 : MemLp (fun s ↦ (st (t + 1) s).x) 2 P)
  (hw_L2 : ∀ i, MemLp (fun s ↦ (st t s).w i) 2 P) (hz_L2 : ∀ i, MemLp (fun s ↦ (st t s).z i) 2 P)
  (hg_L2 : ∀ i, MemLp (fun s ↦ (st t s).g i) 2 P)
  (hw1_L2 : ∀ i, MemLp (fun s ↦ (st (t + 1) s).w i) 2 P)
  (hz1_L2 : ∀ i, MemLp (fun s ↦ (st (t + 1) s).z i) 2 P)

private noncomputable def getM3StepDataOfFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω}
    {mQ : ℕ → Fin n → MeasurableSpace Ω} (hLi : IsLocalSmooth Li f)
    (hFilt : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (st0 : M3State n d) (t : ℕ) :
    M3StepData P pP pD cP cD C Q (m3Run f γ β cP cD C Q st0) t :=
  let h5 := isM3Filtration_iff.mp hFilt
  let st := m3Run f γ β cP cD C Q st0
  let runM := m3Run_measurable_and_memLp (γ := γ) (β := β) h5.2.1 h5.2.2.1 h5.2.2.2.1
    h5.2.2.2.2.1 h5.2.2.2.2.2.1 h5.2.2.2.2.2.2 hLi hC hQ st0
  let ht := runM t; let ht1 := runM (t + 1)
  have hx1_m : @Measurable Ω _ (ℱ t) _ (fun s ↦ (st (t + 1) s).x) := by
    rw [show (fun s ↦ (st (t + 1) s).x) = fun s ↦ (st t s).x - γ • avgVec (st t s).g from
      funext fun s ↦ by simp only [st, m3Run_succ, m3Step_x]]
    let _ : MeasurableSpace Ω := ℱ t
    exact ht.1.sub ((measurable_avgVec (ℱ t) ht.2.2.2.1).const_smul γ)
  have hx10_m : @Measurable Ω _ (ℱ t) _ (fun s ↦ (st (t + 1) s).x - (st t s).x) :=
    let _ : MeasurableSpace Ω := ℱ t; hx1_m.sub ht.1
  have hF_mZ : ℱ t ≤ ℱ t ⊔ mCP t ⊔ mC t := (le_sup_left : ℱ t ≤ ℱ t ⊔ mCP t).trans le_sup_left
  have hz1_mZ : ∀ i, @Measurable Ω _ (ℱ t ⊔ mCP t ⊔ mC t) _ (fun s ↦ (st (t + 1) s).z i) :=
    fun i ↦ by
      simp only [st, m3Run_succ, m3Step_z, m3Step_w, m3Step_x]
      have hct : @Measurable Ω _ (ℱ t ⊔ mCP t ⊔ mC t) _ (cP t) :=
        (h5.2.2.2.2.1 t).1.measurable.mono (le_sup_right.trans le_sup_left) le_rfl
      have hCu := measurable_compressor_apply_sup hF_mZ le_sup_right (h5.2.2.2.2.2.1 t i)
        (by simpa only [st, m3Run_succ, m3Step_x] using hx10_m)
      have hx1'' : @Measurable Ω _ (ℱ t ⊔ mCP t ⊔ mC t) _
          (fun s ↦ (st t s).x - γ • avgVec (st t s).g) := by
        simpa only [st, m3Run_succ, m3Step_x] using (hx1_m.mono hF_mZ le_rfl)
      have hw0' := (ht.2.1 i).mono hF_mZ le_rfl
      have hz0' := (ht.2.2.1 i).mono hF_mZ le_rfl
      let _ : MeasurableSpace Ω := ℱ t ⊔ mCP t ⊔ mC t
      exact ((Measurable.ite (hct (measurableSet_singleton true)) hx1''
        (hw0'.add hCu)).const_smul β).add (hz0'.const_smul (1 - β))
  { ℱ := ℱ t, mCP := mCP t, mC := mC t, mCD := mCD t, mQ := mQ t, hle := h5.2.1 t,
    hind := h5.2.2.2.1 t, hcoinP := (h5.2.2.2.2.1 t).1, hcoinD := (h5.2.2.2.2.1 t).2,
    hCm := h5.2.2.2.2.2.1 t, hQm := h5.2.2.2.2.2.2 t, hx_m := ht.1, hx1_m := hx1_m,
    hx10_m := hx10_m, hw_m := ht.2.1, hz_m := ht.2.2.1, hg_m := ht.2.2.2.1, hz1_mZ := hz1_mZ,
    hx_L2 := ht.2.2.2.2.1, hx1_L2 := ht1.2.2.2.2.1, hw_L2 := ht.2.2.2.2.2.1,
    hz_L2 := ht.2.2.2.2.2.2.1, hg_L2 := ht.2.2.2.2.2.2.2, hw1_L2 := ht1.2.2.2.2.2.1,
    hz1_L2 := ht1.2.2.2.2.2.2.1 }

private noncomputable def getM3StepData {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (st0 : M3State n d) (t : ℕ) :
    M3StepData P pP pD cP cD C Q (m3Run f γ β cP cD C Q st0) t :=
  let hEx := isM3Randomness_iff.mp hRand; let s1 := hEx.choose_spec; let s2 := s1.choose_spec
  let s3 := s2.choose_spec; let s4 := s3.choose_spec
  getM3StepDataOfFiltration hLi (isM3Filtration_iff.mpr s4.choose_spec) hC hQ st0 t


private lemma integrable_sub_and_grad_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {L fStar : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hSmooth : IsSmooth L F)
    (hBound : IsBoundedBelowBy fStar F) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_m : Measurable X) (hX_L2 : MemLp X 2 P) :
    Integrable (fun s ↦ F (X s) - fStar) P ∧ Integrable (fun s ↦ ‖gradient F (X s)‖ ^ 2) P := by
  let c0 : ℝ := F 0 - fStar + (1 / 2 : ℝ) * ‖gradient F 0‖ ^ 2
  have hF_int : Integrable (fun s ↦ F (X s) - fStar) P := ((integrable_const c0).add
      ((hX_L2.integrable_norm_pow (by norm_num)).const_mul ((1 + L) / 2))).mono'
    ((hSmooth.differentiable.continuous.measurable.comp hX_m).sub
      measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hBound.le (X s)))]
      have hup := hSmooth.apply_le_add_inner_add_half_mul_norm_sq 0 (X s); rw [sub_zero] at hup
      change F (X s) - fStar ≤ c0 + (1 + L) / 2 * ‖X s‖ ^ 2; dsimp only [c0]
      nlinarith [real_inner_le_norm (gradient F 0) (X s), sq_nonneg (‖gradient F 0‖ - ‖X s‖)])
  exact ⟨hF_int, (hF_int.const_mul (2 * L)).mono'
    ((((TauCeti.measurable_gradient F).comp hX_m).norm).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
      hSmooth.norm_gradient_sq_le_two_mul_sub hBound (X s))⟩

private lemma memLp_gradient_of_isLocalSmooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsSmooth L g) {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hUm : Measurable U) (hUL2 : MemLp U 2 P) : MemLp (fun s ↦ gradient g (U s)) 2 P := by
  refine (memLp_two_iff_integrable_sq_norm
    ((TauCeti.measurable_gradient g).comp hUm).aestronglyMeasurable).mpr
    (((integrable_const (2 * ‖gradient g 0‖ ^ 2)).add ((hUL2.integrable_norm_pow
      (by norm_num)).const_mul (2 * L ^ 2))).mono' ((((TauCeti.measurable_gradient g).comp
        hUm).norm).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri := (norm_le_norm_add_norm_sub' (gradient g (U s)) (gradient g 0)).trans
    (add_le_add le_rfl (by simpa using hg.norm_gradient_sub_le (U s) 0))
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖gradient g 0‖ - L * ‖U s‖)])

/-- Measurability, `L^2` regularity of `x_t`, and `L^1` integrability of all squared-norm
potential terms (as well as `avgObj f x_t - fStar` and `‖∇(avgObj f)(x_t)‖^2`) along `m3Run`. -/
theorem m3Run_integrable_potential_terms {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {L fStar pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) ∧
      MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) 2 P ∧
      Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ ‖avgVec (m3Run f γ β cP cD C Q st0 t s).g - avgVec (fun i ↦ gradient
        (f i) ((m3Run f γ β cP cD C Q st0 t s).z i))‖ ^ 2) P ∧ Integrable (fun s ↦ ‖avgVec
        (m3Run f γ β cP cD C Q st0 t s).z - avgVec (m3Run f γ β cP cD C Q st0 t s).w‖ ^ 2) P ∧
      (∀ i, Integrable (fun s ↦ ‖(m3Run f γ β cP cD C Q st0 t s).z i -
        (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2) P) ∧ Integrable (fun s ↦ ‖avgVec (m3Run f γ β
        cP cD C Q st0 t s).w - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2) P ∧ (∀ i, Integrable
        (fun s ↦ ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2)
        P) ∧ Integrable (fun s ↦ ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x -
        (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2) P := by
  let sd := getM3StepData (γ := γ) (β := β) hLi hRand hC hQ st0 t
  have hx_mΩ := sd.hx_m.mono sd.hle.1 le_rfl
  obtain ⟨hδ_int, hgrad_int⟩ := integrable_sub_and_grad_sq_of_memLp hSmooth hBound hx_mΩ sd.hx_L2
  have hgzBar_L2 := memLp_avgVec fun i ↦ memLp_gradient_of_isLocalSmooth
    (isLocalSmooth_iff.mp hLi i) ((sd.hz_m i).mono sd.hle.1 le_rfl) (sd.hz_L2 i)
  exact ⟨hx_mΩ, sd.hx_L2, hδ_int, hgrad_int,
    ((memLp_avgVec sd.hg_L2).sub hgzBar_L2).integrable_norm_pow (by norm_num),
    ((memLp_avgVec sd.hz_L2).sub (memLp_avgVec sd.hw_L2)).integrable_norm_pow (by norm_num),
    fun i ↦ ((sd.hz_L2 i).sub (sd.hw_L2 i)).integrable_norm_pow (by norm_num),
    ((memLp_avgVec sd.hw_L2).sub sd.hx_L2).integrable_norm_pow (by norm_num),
    fun i ↦ ((sd.hw_L2 i).sub sd.hx_L2).integrable_norm_pow (by norm_num),
    (sd.hx1_L2.sub sd.hx_L2).integrable_norm_pow (by norm_num)⟩

private lemma m3WeightedPotential_integrable_and_integral_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {L fStar pP pD ω_P ω_D γ β : ℝ}
    (κ η ν ρ τ : ℝ) {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hLi : IsLocalSmooth Li f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    let st := m3Run f γ β cP cD C Q st0
    Integrable (fun s ↦ m3WeightedPotential f fStar κ η ν ρ τ (st t s)) P ∧
      ∫ s, m3WeightedPotential f fStar κ η ν ρ τ (st t s) ∂P =
        ∫ s, (avgObj f ((st t s).x) - fStar) ∂P +
          κ * ∫ s, ‖avgVec (st t s).g - avgVec (fun i ↦ gradient (f i) ((st t s).z i))‖ ^ 2 ∂P +
          η * ∫ s, ‖avgVec (st t s).z - avgVec (st t s).w‖ ^ 2 ∂P +
          ν * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).z i - (st t s).w i‖ ^ 2 ∂P) +
          ρ * ∫ s, ‖avgVec (st t s).w - (st t s).x‖ ^ 2 ∂P +
          τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P) := by
  dsimp only
  obtain ⟨_, _, hδ, _, hg, hzwBar, hzw, hwxBar, hwx, _⟩ :=
    m3Run_integrable_potential_terms (γ := γ) (β := β) hSmooth hBound hLi hRand hC hQ st0 t
  have t1 := hg.const_mul κ; have t2 := hzwBar.const_mul η; have t4 := hwxBar.const_mul ρ
  have t3 := ((integrable_sum_finset Finset.univ fun i _ ↦ hzw i).const_mul (n : ℝ)⁻¹).const_mul ν
  have t5 := ((integrable_sum_finset Finset.univ fun i _ ↦ hwx i).const_mul (n : ℝ)⁻¹).const_mul τ
  have s1 := integrable_add_fn hδ t1; have s2 := integrable_add_fn s1 t2
  have s3 := integrable_add_fn s2 t3; have s4 := integrable_add_fn s3 t4
  refine ⟨integrable_add_fn s4 t5, ?_⟩; dsimp only [m3WeightedPotential]
  rw [integral_add_apply s4 t5, integral_add_apply s3 t4, integral_add_apply s2 t3,
    integral_add_apply s1 t2, integral_add_apply hδ t1]
  iterate 7 rw [integral_const_mul]
  rw [integral_sum_finset Finset.univ fun i _ ↦ hzw i,
    integral_sum_finset Finset.univ fun i _ ↦ hwx i]

/-- Integrability and linear expectation decomposition of `m3Lyapunov` along `m3Run`. -/
theorem m3Lyapunov_integrable_and_integral_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {L fStar pP pD ω_P ω_D γ β LA LB : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    Integrable (fun s ↦ m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P ∧
      ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) (m3Run f γ β cP cD C Q st0 t s)
          ∂P = ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) ∂P + (γ / pD) * ∫ s,
          ‖avgVec (m3Run f γ β cP cD C Q st0 t s).g - avgVec (fun i ↦ gradient (f i) ((m3Run f γ β
          cP cD C Q st0 t s).z i))‖ ^ 2 ∂P + (4 * γ * LB ^ 2 / β) * ∫ s, ‖avgVec (m3Run f γ β cP
          cD C Q st0 t s).z - avgVec (m3Run f γ β cP cD C Q st0 t s).w‖ ^ 2 ∂P + (4 * γ * LA ^ 2 /
          β + 6 * γ * ω_D * β * maxSmooth Li ^ 2 / ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).z i - (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2 ∂P)
          + (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t
          s).w - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + (32 * γ * LA ^ 2 * (1 / pP + pP /
          β ^ 2) + 48 * γ * ω_D * maxSmooth Li ^ 2 / ((n : ℝ) * pD) * (β + pP)) * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t
          s).x‖ ^ 2 ∂P) :=
  m3WeightedPotential_integrable_and_integral_eq _ _ _ _ _ hSmooth hBound hLi hRand hC hQ st0 t

/-- Integrability and linear expectation decomposition of `m3PLLyapunov` along `m3Run`. -/
theorem m3PLLyapunov_integrable_and_integral_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {L fStar pP pD ω_P ω_D γ β LA LB : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    Integrable (fun s ↦ m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P ∧
      ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) (m3Run f γ β cP cD C Q st0 t s)
          ∂P = ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) ∂P + (2 * γ / pD) *
          ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).g - avgVec (fun i ↦ gradient (f i) ((m3Run f
          γ β cP cD C Q st0 t s).z i))‖ ^ 2 ∂P + (8 * γ * LB ^ 2 / β) * ∫ s, ‖avgVec (m3Run f γ β
          cP cD C Q st0 t s).z - avgVec (m3Run f γ β cP cD C Q st0 t s).w‖ ^ 2 ∂P + (8 * γ * LA ^ 2
          / β + 24 * γ * ω_D * β * maxSmooth Li ^ 2 / ((n : ℝ) * pD)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).z i - (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2 ∂P)
          + (128 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t
          s).w - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + (128 * γ * LA ^ 2 * (1 / pP + pP /
          β ^ 2) + 384 * γ * ω_D * maxSmooth Li ^ 2 / ((n : ℝ) * pD) * (β + pP)) * ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t
          s).x‖ ^ 2 ∂P) :=
  m3WeightedPotential_integrable_and_integral_eq _ _ _ _ _ hSmooth hBound hLi hRand hC hQ st0 t

/-! ### 3. One-Step Primal, Dual, Momentum, and Objective Recurrences (Lemmas E.4–E.6) -/

private lemma m3Run_indep_mCP_of_primal3 {Ω : Type*} {ℱ mCP mC : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hF : ℱ ≤ mΩ) (hmCP : mCP ≤ mΩ) (hmC : mC ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![ℱ, mCP, mC]) P) : ProbabilityTheory.Indep (ℱ ⊔ mC) mCP P :=
  indep_of_indep_of_le (indep_iSup_of_disjoint (fun k ↦ by fin_cases k <;> assumption) hind
    (by rw [Set.disjoint_singleton_right]; rintro (h | h) <;> revert h <;> decide :
      Disjoint ({0, 2} : Set (Fin 3)) {1}))
    (sup_le (le_iSup₂ (f := fun k _ ↦ ![ℱ, mCP, mC] k) 0 (by simp))
      (le_iSup₂ (f := fun k _ ↦ ![ℱ, mCP, mC] k) 2 (by simp)))
    (le_iSup₂ (f := fun k _ ↦ ![ℱ, mCP, mC] k) 1 (by simp))

/-- Worker-averaged primal `w`-step contraction bound along `m3Run` for `C t i ∈ 𝕌(ω_P)`. -/
theorem m3_w_step_unbiased {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).w i -
        (m3Run f γ β cP cD C Q st0 (t + 1) s).x‖ ^ 2 ∂P ≤
      (1 - pP) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).w i -
        (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) + (1 - pP) * ω_P * ∫ s,
        ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P := by
  let sd := getM3StepData (γ := γ) (β := β) hLi hRand hC hQ st0 t
  have hw1 : ∀ i s, (if cP t s then (m3Run f γ β cP cD C Q st0 (t + 1) s).x else
      (m3Run f γ β cP cD C Q st0 t s).w i + C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
        (m3Run f γ β cP cD C Q st0 t s).x)) = (m3Run f γ β cP cD C Q st0 (t + 1) s).w i :=
    fun _ _ ↦ by simp only [m3Run_succ, m3Step_w]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (by
    simpa only [hw1] using primal_w_step_unbiased sd.hle.1 sd.hle.2.2.1
      (m3Run_iIndep_primal3 sd.hind) sd.hcoinP (sd.hCm i) (hC t i) sd.hx_m sd.hx1_m
      (sd.hw_m i) sd.hx_L2 sd.hx1_L2 (sd.hw_L2 i)))
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Mean primal `w`-step contraction bound along `m3Run` for `{C t i}_{i=1}^n ∈ ℙ(θ)`. -/
theorem m3_w_step_correlated {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {pP pD ω_P ω_D θ γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (st0 : M3State n d) :
    ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).w -
        (m3Run f γ β cP cD C Q st0 (t + 1) s).x‖ ^ 2 ∂P ≤
      (1 - pP) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).w -
        (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + (1 - pP) * θ * ∫ s,
        ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P := by
  let sd := getM3StepData (γ := γ) (β := β) hLi hRand hC hQ st0 t
  have hw1 : ∀ s, (fun i ↦ if cP t s then (m3Run f γ β cP cD C Q st0 (t + 1) s).x else
      (m3Run f γ β cP cD C Q st0 t s).w i + C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
        (m3Run f γ β cP cD C Q st0 t s).x)) = (m3Run f γ β cP cD C Q st0 (t + 1) s).w :=
    fun _ ↦ funext fun _ ↦ by simp only [m3Run_succ, m3Step_w]
  simpa only [hw1] using primal_w_step_correlated hn sd.hle.1 sd.hle.2.2.1
    (m3Run_iIndep_primal3 sd.hind) sd.hcoinP sd.hCm hCorr sd.hx_m sd.hx1_m sd.hw_m
    sd.hx_L2 sd.hx1_L2 sd.hw_L2

private lemma bernoulli_primal_w_sub_z_step {Ω : Type*} {mF mC mCP : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hmF : mF ≤ mΩ) (hmC : mC ≤ mΩ) (hind_coin : ProbabilityTheory.Indep (mF ⊔ mC) mCP P)
    {pP ω : ℝ} {cP : Ω → Bool} (hcoinP : IsBernoulliCoin mCP P pP cP)
    {X0 X1 W0 Z0 W1 Δ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX0_m : @Measurable Ω _ mF _ X0) (hX1_m : @Measurable Ω _ mF _ X1)
    (hW0_m : @Measurable Ω _ mF _ W0) (hZ0_m : @Measurable Ω _ mF _ Z0)
    (hΔ_m : @Measurable Ω _ (mF ⊔ mC) _ Δ) (hX0_L2 : MemLp X0 2 P) (hX1_L2 : MemLp X1 2 P)
    (hW0_L2 : MemLp W0 2 P) (hZ0_L2 : MemLp Z0 2 P) (hΔ_L2 : MemLp Δ 2 P)
    (hW1_eq : ∀ s, W1 s = if cP s then X1 s else W0 s + (X1 s - X0 s) + Δ s)
    {A : Set Ω} (hA : @MeasurableSet Ω mF A)
    (hset_orth : ∫ s in A, ⟪Δ s, W0 s + (X1 s - X0 s) - Z0 s⟫_ℝ ∂P = 0)
    (hΔ_var : ∫ s in A, ‖Δ s‖ ^ 2 ∂P ≤ ω * ∫ s in A, ‖X1 s - X0 s‖ ^ 2 ∂P) :
    ∫ s in A, ‖W1 s - Z0 s‖ ^ 2 ∂P ≤
      ∫ s in A, ‖(X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 ∂P +
        pP * ∫ s in A, ‖W0 s - X0 s‖ ^ 2 ∂P + ω * ∫ s in A, ‖X1 s - X0 s‖ ^ 2 ∂P := by
  let a := fun s ↦ X1 s - Z0 s; let b := fun s ↦ W0 s + (X1 s - X0 s) - Z0 s
  have hb_L2 : MemLp b 2 P := (hW0_L2.add (hX1_L2.sub hX0_L2)).sub hZ0_L2
  have hm_a : @Measurable Ω ℝ (mF ⊔ mC) _ (fun s ↦ ‖a s‖ ^ 2) :=
    let h' : @Measurable Ω _ (mF ⊔ mC) _ a := (hX1_m.sub hZ0_m).mono le_sup_left le_rfl
    let _ : MeasurableSpace Ω := mF ⊔ mC; h'.norm.pow_const 2
  have hm_bΔ : @Measurable Ω ℝ (mF ⊔ mC) _ (fun s ↦ ‖b s + Δ s‖ ^ 2) :=
    let h' : @Measurable Ω _ (mF ⊔ mC) _ b :=
      ((hW0_m.add (hX1_m.sub hX0_m)).sub hZ0_m).mono le_sup_left le_rfl
    let _ : MeasurableSpace Ω := mF ⊔ mC; (h'.add hΔ_m).norm.pow_const 2
  have ha2 : Integrable (fun s ↦ ‖a s‖ ^ 2) P :=
    (hX1_L2.sub hZ0_L2).integrable_norm_pow (by norm_num)
  have hb2 : Integrable (fun s ↦ ‖b s‖ ^ 2) P := hb_L2.integrable_norm_pow (by norm_num)
  have hΔ2 : Integrable (fun s ↦ ‖Δ s‖ ^ 2) P := hΔ_L2.integrable_norm_pow (by norm_num)
  have hbΔ2 : Integrable (fun s ↦ ‖b s + Δ s‖ ^ 2) P :=
    (hb_L2.add hΔ_L2).integrable_norm_pow (by norm_num)
  have hcross : Integrable (fun s ↦ 2 * ⟪Δ s, b s⟫_ℝ) P :=
    (hΔ_L2.integrable_inner hb_L2).const_mul 2
  have hr1 : Integrable (fun s ↦ ‖(X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2) P :=
    (((hX1_L2.sub hX0_L2).sub ((hW0_L2.sub hX0_L2).const_smul pP)).add
      (hW0_L2.sub hZ0_L2)).integrable_norm_pow (by norm_num)
  have hr2 : Integrable (fun s ↦ pP * ‖W0 s - X0 s‖ ^ 2) P :=
    ((hW0_L2.sub hX0_L2).integrable_norm_pow (by norm_num)).const_mul pP
  have hpyth : ∫ s in A, ‖b s + Δ s‖ ^ 2 ∂P =
      ∫ s in A, ‖b s‖ ^ 2 ∂P + ∫ s in A, ‖Δ s‖ ^ 2 ∂P := by
    have hexp : ∀ s, ‖b s + Δ s‖ ^ 2 = (‖b s‖ ^ 2 + ‖Δ s‖ ^ 2) + 2 * ⟪Δ s, b s⟫_ℝ := fun s ↦ by
      rw [norm_add_sq_real, real_inner_comm]; ring
    simp_rw [hexp]
    rw [integral_add_apply (integrable_add_fn hb2 hΔ2).integrableOn hcross.integrableOn,
      integral_add_apply hb2.integrableOn hΔ2.integrableOn, integral_const_mul, hset_orth,
      mul_zero, add_zero]
  rw [show (fun s ↦ ‖W1 s - Z0 s‖ ^ 2) = fun s ↦ if cP s then ‖a s‖ ^ 2 else ‖b s + Δ s‖ ^ 2 from
      funext fun s ↦ by rw [hW1_eq s]; cases cP s <;> simp [a, b, add_sub_right_comm],
    hcoinP.setIntegral_ite_indep (sup_le hmF hmC) hind_coin hm_a hm_bΔ ha2 hbΔ2
      ((le_sup_left : mF ≤ mF ⊔ mC) A hA), hpyth]
  have hcomb : pP * ∫ s in A, ‖a s‖ ^ 2 ∂P + (1 - pP) * ∫ s in A, ‖b s‖ ^ 2 ∂P ≤
      ∫ s in A, ‖(X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 ∂P +
        pP * ∫ s in A, ‖W0 s - X0 s‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add_apply (ha2.const_mul pP).integrableOn (hb2.const_mul (1 - pP)).integrableOn,
      ← integral_const_mul (μ := P.restrict A) pP,
      ← integral_add_apply hr1.integrableOn hr2.integrableOn]
    refine setIntegral_mono_on₀ ((ha2.const_mul pP).add (hb2.const_mul (1 - pP))).integrableOn
      (hr1.add hr2).integrableOn (hmF A hA).nullMeasurableSet fun s _ ↦ ?_
    rw [convex_comb_norm_sq_eq pP (a s) (b s),
      show pP • a s + (1 - pP) • b s = (X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s) by
        dsimp only [a, b]; module,
      show a s - b s = -(W0 s - X0 s) by dsimp only [a, b]; module, norm_neg]
    linarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hcoinP.pos.le
      (sub_le_self 1 hcoinP.pos.le)) (sq_nonneg ‖W0 s - X0 s‖)]
  linarith only [hcomb, (mul_le_mul_of_nonneg_right (sub_le_self 1 hcoinP.pos.le)
    (integral_nonneg (μ := P.restrict A) fun s ↦ sq_nonneg ‖Δ s‖)).trans
    (by simpa only [one_mul] using hΔ_var)]

private lemma m3_w_sub_z_rhs_meas_int {Ω : Type*} {mF : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} (p u : ℝ)
    {X0 X1 W0 Z0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hX0_m : @Measurable Ω _ mF _ X0) (hX1_m : @Measurable Ω _ mF _ X1)
    (hW0_m : @Measurable Ω _ mF _ W0) (hZ0_m : @Measurable Ω _ mF _ Z0)
    (hX0_L2 : MemLp X0 2 P) (hX1_L2 : MemLp X1 2 P)
    (hW0_L2 : MemLp W0 2 P) (hZ0_L2 : MemLp Z0 2 P) :
    @Measurable Ω ℝ mF _ (fun s ↦ ‖(X1 s - X0 s) - p • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 +
        p * ‖W0 s - X0 s‖ ^ 2 + u * ‖X1 s - X0 s‖ ^ 2) ∧
      Integrable (fun s ↦ ‖(X1 s - X0 s) - p • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 +
        p * ‖W0 s - X0 s‖ ^ 2 + u * ‖X1 s - X0 s‖ ^ 2) P ∧
      (∀ (A : Set Ω), ∫ s in A, (‖(X1 s - X0 s) - p • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 +
          p * ‖W0 s - X0 s‖ ^ 2 + u * ‖X1 s - X0 s‖ ^ 2) ∂P =
        ∫ s in A, ‖(X1 s - X0 s) - p • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 ∂P +
          p * ∫ s in A, ‖W0 s - X0 s‖ ^ 2 ∂P + u * ∫ s in A, ‖X1 s - X0 s‖ ^ 2 ∂P) := by
  have hm : @Measurable Ω ℝ mF _ (fun s ↦ ‖(X1 s - X0 s) - p • (W0 s - X0 s) +
      (W0 s - Z0 s)‖ ^ 2 + p * ‖W0 s - X0 s‖ ^ 2 + u * ‖X1 s - X0 s‖ ^ 2) := by
    let _ : MeasurableSpace Ω := mF
    exact (((((hX1_m.sub hX0_m).sub ((hW0_m.sub hX0_m).const_smul p)).add
      (hW0_m.sub hZ0_m)).norm.pow_const 2).add
      (((hW0_m.sub hX0_m).norm.pow_const 2).const_mul p)).add
      (((hX1_m.sub hX0_m).norm.pow_const 2).const_mul u)
  have h1 : Integrable (fun s ↦ ‖(X1 s - X0 s) - p • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2) P :=
    (((hX1_L2.sub hX0_L2).sub ((hW0_L2.sub hX0_L2).const_smul p)).add
      (hW0_L2.sub hZ0_L2)).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun s ↦ p * ‖W0 s - X0 s‖ ^ 2) P :=
    ((hW0_L2.sub hX0_L2).integrable_norm_pow (by norm_num)).const_mul p
  have h3 : Integrable (fun s ↦ u * ‖X1 s - X0 s‖ ^ 2) P :=
    ((hX1_L2.sub hX0_L2).integrable_norm_pow (by norm_num)).const_mul u
  have h12 := integrable_add_fn h1 h2
  refine ⟨hm, integrable_add_fn h12 h3, fun A ↦ ?_⟩
  rw [integral_add_apply h12.integrableOn h3.integrableOn,
    integral_add_apply h1.integrableOn h2.integrableOn, integral_const_mul, integral_const_mul]

private lemma lemma_pDguBXTkQyk_worker_setIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω}
    {mQ : ℕ → Fin n → MeasurableSpace Ω} (hLi : IsLocalSmooth Li f)
    (hFilt : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) (i : Fin n)
    {A : Set Ω} (hA : @MeasurableSet Ω (ℱ t) A) :
    ∫ s in A, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i‖ ^ 2 ∂P ≤
      ∫ s in A, ‖((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x) - pP • ((m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).x) + ((m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i)‖ ^ 2 ∂P +
        pP * ∫ s in A, ‖(m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P +
        ω_P * ∫ s in A, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P := by
  let sd := getM3StepDataOfFiltration (γ := γ) (β := β) hLi hFilt hC hQ st0 t
  have hind3 := m3Run_iIndep_primal3 sd.hind
  obtain ⟨hΔ_L2, _, _, _, _, hΔ_set_var, hΔ_set_orth, _⟩ := unbiasedCompressor_indep_apply sd.hle.1
    sd.hle.2.2.1 (hind3.indep (by decide : (0 : Fin 3) ≠ 2)) sd.hx10_m (sd.hx1_L2.sub sd.hx_L2)
    (((sd.hw_m i).add sd.hx10_m).sub (sd.hz_m i))
    (((sd.hw_L2 i).add (sd.hx1_L2.sub sd.hx_L2)).sub (sd.hz_L2 i)) (sd.hCm i) (hC t i)
  refine bernoulli_primal_w_sub_z_step sd.hle.1 sd.hle.2.2.1
    (m3Run_indep_mCP_of_primal3 sd.hle.1 sd.hle.2.1 sd.hle.2.2.1 hind3) sd.hcoinP
    sd.hx_m sd.hx1_m (sd.hw_m i) (sd.hz_m i) (measurable_compressor_sub_sup le_sup_left
      le_sup_right (sd.hCm i) sd.hx10_m) sd.hx_L2 sd.hx1_L2 (sd.hw_L2 i) (sd.hz_L2 i)
    hΔ_L2 (fun s ↦ ?_) hA (hΔ_set_orth A hA) (hΔ_set_var A hA)
  rw [m3Run_succ, m3Step_w, ← m3Run_succ]; cases cP t s <;> simp [Bool.false_eq_true]; abel

/-- Lemma E.4: conditional-expectation (`ℱ t`) worker-wise (`ω_P`)
and worker-averaged (`θ`) one-step bounds on `P[‖w^{t+1} - z^t‖^2 | ℱ t]` along `m3Run`. -/
theorem lemma_pDguBXTkQyk {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {pP pD ω_P ω_D θ γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω}
    {mQ : ℕ → Fin n → MeasurableSpace Ω} (hLi : IsLocalSmooth Li f)
    (hFilt : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (st0 : M3State n d) :
    (∀ i : Fin n, P[fun s ↦ ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun s ↦ ‖((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x) - pP • ((m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).x) + ((m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i)‖ ^ 2 +
          pP * ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 +
          ω_P * ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2) ∧
    (P[fun s ↦ ‖avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).w -
          avgVec (m3Run f γ β cP cD C Q st0 t s).z‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun s ↦ ‖((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x) - pP • (avgVec (m3Run f γ β cP cD C Q st0 t s).w -
          (m3Run f γ β cP cD C Q st0 t s).x) + (avgVec (m3Run f γ β cP cD C Q st0 t s).w -
          avgVec (m3Run f γ β cP cD C Q st0 t s).z)‖ ^ 2 +
          pP * ‖avgVec (m3Run f γ β cP cD C Q st0 t s).w -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 +
          θ * ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2) := by
  let sd := getM3StepDataOfFiltration (γ := γ) (β := β) hLi hFilt hC hQ st0 t
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨hrhs_m, hrhs_int, hrhs_eq⟩ := m3_w_sub_z_rhs_meas_int pP ω_P sd.hx_m sd.hx1_m
      (sd.hw_m i) (sd.hz_m i) sd.hx_L2 sd.hx1_L2 (sd.hw_L2 i) (sd.hz_L2 i)
    refine condExp_le_of_setIntegral_le sd.hle.1
      (((sd.hw1_L2 i).sub (sd.hz_L2 i)).integrable_norm_pow (by norm_num)) hrhs_m hrhs_int
      fun A hA ↦ ?_
    rw [hrhs_eq]
    exact lemma_pDguBXTkQyk_worker_setIntegral hLi hFilt hC hQ st0 t i hA
  · have hind3 := m3Run_iIndep_primal3 sd.hind
    have hwBar_m := measurable_avgVec (ℱ t) sd.hw_m
    have hzBar_m := measurable_avgVec (ℱ t) sd.hz_m
    have hwBar_L2 := memLp_avgVec sd.hw_L2
    have hzBar_L2 := memLp_avgVec sd.hz_L2
    obtain ⟨hΔ_L2, _, _, _, hΔ_set_var, hΔ_set_orth, _⟩ := correlatedCompressor_indep_apply sd.hle.1
      sd.hle.2.2.1 (hind3.indep (by decide : (0 : Fin 3) ≠ 2)) hn sd.hx10_m
      (sd.hx1_L2.sub sd.hx_L2) ((hwBar_m.add sd.hx10_m).sub hzBar_m)
      ((hwBar_L2.add (sd.hx1_L2.sub sd.hx_L2)).sub hzBar_L2) sd.hCm hCorr
    have hΔ_m : @Measurable Ω _ (ℱ t ⊔ mC t) _ (fun s ↦ avgVec (fun i ↦ C t i s
        ((m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x)) -
        ((m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x)) :=
      let hCavg := measurable_avgVec (ℱ t ⊔ mC t) fun i ↦
        measurable_compressor_apply_sup le_sup_left le_sup_right (sd.hCm i) sd.hx10_m
      let hx10' : @Measurable Ω _ (ℱ t ⊔ mC t) _ _ := sd.hx10_m.mono le_sup_left le_rfl
      let _ : MeasurableSpace Ω := ℱ t ⊔ mC t; hCavg.sub hx10'
    have hW1_eq : ∀ s, avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).w =
        if cP t s then (m3Run f γ β cP cD C Q st0 (t + 1) s).x else
          avgVec (m3Run f γ β cP cD C Q st0 t s).w +
            ((m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x) +
            (avgVec (fun i ↦ C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
              (m3Run f γ β cP cD C Q st0 t s).x)) -
              ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
                (m3Run f γ β cP cD C Q st0 t s).x)) := fun s ↦ by
      rw [show (m3Run f γ β cP cD C Q st0 (t + 1) s).w = fun i ↦ if cP t s then
          (m3Run f γ β cP cD C Q st0 (t + 1) s).x else (m3Run f γ β cP cD C Q st0 t s).w i +
            C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
              (m3Run f γ β cP cD C Q st0 t s).x) from
        funext fun _ ↦ by rw [m3Run_succ, m3Step_w, ← m3Run_succ]]
      cases cP t s <;> simp only [Bool.false_eq_true, ↓reduceIte, avgVec_add, avgVec_const hn]
      abel
    obtain ⟨hrhs_m, hrhs_int, hrhs_eq⟩ := m3_w_sub_z_rhs_meas_int pP θ sd.hx_m sd.hx1_m
      hwBar_m hzBar_m sd.hx_L2 sd.hx1_L2 hwBar_L2 hzBar_L2
    refine condExp_le_of_setIntegral_le sd.hle.1
      (((memLp_avgVec sd.hw1_L2).sub hzBar_L2).integrable_norm_pow (by norm_num))
      hrhs_m hrhs_int fun A hA ↦ ?_
    rw [hrhs_eq]
    exact bernoulli_primal_w_sub_z_step sd.hle.1 sd.hle.2.2.1
      (m3Run_indep_mCP_of_primal3 sd.hle.1 sd.hle.2.1 sd.hle.2.2.1 hind3) sd.hcoinP
      sd.hx_m sd.hx1_m hwBar_m hzBar_m hΔ_m sd.hx_L2 sd.hx1_L2 hwBar_L2 hzBar_L2 hΔ_L2
      hW1_eq hA (hΔ_set_orth A hA) (hΔ_set_var A hA)

/-- Expectation form of Lemma E.4: worker-wise (`ω_P`) and
worker-averaged (`θ`) one-step bounds on `𝔼[‖w^{t+1} - z^t‖^2]` along `m3Run`. -/
theorem lemma_pDguBXTkQyk_expectation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {pP pD ω_P ω_D θ γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (st0 : M3State n d) :
    (∀ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i‖ ^ 2 ∂P ≤ ∫ s, ‖((m3Run f γ β cP cD C Q st0
          (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x) - pP • ((m3Run f γ β cP cD C Q st0
          t s).w i - (m3Run f γ β cP cD C Q st0 t s).x) + ((m3Run f γ β cP cD C Q st0 t s).w i -
          (m3Run f γ β cP cD C Q st0 t s).z i)‖ ^ 2 ∂P + pP * ∫ s, ‖(m3Run f γ β cP cD C Q st0 t
          s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + ω_P * ∫ s, ‖(m3Run f γ β cP cD C Q
          st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) ∧
    (∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).w - avgVec (m3Run f γ β cP cD C Q st0 t
          s).z‖ ^ 2 ∂P ≤ ∫ s, ‖((m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q
          st0 t s).x) - pP • (avgVec (m3Run f γ β cP cD C Q st0 t s).w - (m3Run f γ β cP cD C Q
          st0 t s).x) + (avgVec (m3Run f γ β cP cD C Q st0 t s).w - avgVec (m3Run f γ β cP cD C Q
          st0 t s).z)‖ ^ 2 ∂P + pP * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).w -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + θ * ∫ s, ‖(m3Run f γ β cP cD C Q st0
          (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) := by
  rcases isM3Randomness_iff.mp hRand with ⟨ℱ, mCP, mC, mCD, mQ, hFilt_raw⟩
  have hFilt : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ :=
    isM3Filtration_iff.mpr hFilt_raw
  let sd := getM3StepDataOfFiltration (γ := γ) (β := β) hLi hFilt hC hQ st0 t
  have hmF : ℱ t ≤ mΩ := sd.hle.1
  obtain ⟨hce_i, hce_avg⟩ := lemma_pDguBXTkQyk hn hLi hFilt hC hQ hCorr st0
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨_, hrhs_int, hrhs_eq⟩ := m3_w_sub_z_rhs_meas_int pP ω_P sd.hx_m sd.hx1_m
      (sd.hw_m i) (sd.hz_m i) sd.hx_L2 sd.hx1_L2 (sd.hw_L2 i) (sd.hz_L2 i)
    have hle := integral_mono_ae integrable_condExp hrhs_int (hce_i i)
    rw [integral_condExp hmF] at hle
    exact hle.trans_eq (by simpa only [setIntegral_univ] using hrhs_eq Set.univ)
  · obtain ⟨_, hrhs_int, hrhs_eq⟩ := m3_w_sub_z_rhs_meas_int pP θ sd.hx_m sd.hx1_m
      (measurable_avgVec (ℱ t) sd.hw_m) (measurable_avgVec (ℱ t) sd.hz_m)
      sd.hx_L2 sd.hx1_L2 (memLp_avgVec sd.hw_L2) (memLp_avgVec sd.hz_L2)
    have hle := integral_mono_ae integrable_condExp hrhs_int hce_avg
    rw [integral_condExp hmF] at hle
    exact hle.trans_eq (by simpa only [setIntegral_univ] using hrhs_eq Set.univ)

private lemma m3_young3_integral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (p : ℝ) {X0 X1 W Z : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : MemLp X0 2 P)
    (hX1 : MemLp X1 2 P) (hW : MemLp W 2 P) (hZ : MemLp Z 2 P) :
    ∫ s, ‖(X1 s - X0 s) - p • (W s - X0 s) + (W s - Z s)‖ ^ 2 ∂P ≤
      3 * ∫ s, ‖X1 s - X0 s‖ ^ 2 ∂P + 3 * p ^ 2 * ∫ s, ‖W s - X0 s‖ ^ 2 ∂P +
        3 * ∫ s, ‖Z s - W s‖ ^ 2 ∂P := by
  have h1 : Integrable (fun s ↦ 3 * ‖X1 s - X0 s‖ ^ 2) P :=
    ((hX1.sub hX0).integrable_norm_pow (by norm_num)).const_mul 3
  have h2 : Integrable (fun s ↦ 3 * p ^ 2 * ‖W s - X0 s‖ ^ 2) P :=
    ((hW.sub hX0).integrable_norm_pow (by norm_num)).const_mul _
  have h3 : Integrable (fun s ↦ 3 * ‖Z s - W s‖ ^ 2) P :=
    ((hZ.sub hW).integrable_norm_pow (by norm_num)).const_mul 3
  have h12 := integrable_add_fn h1 h2
  refine (integral_mono ((((hX1.sub hX0).sub ((hW.sub hX0).const_smul p)).add
    (hW.sub hZ)).integrable_norm_pow (by norm_num)) (integrable_add_fn h12 h3) fun s ↦ ?_).trans_eq
    (by rw [integral_add_apply h12 h3, integral_add_apply h1 h2]; iterate 3 rw [integral_const_mul])
  have htri := (norm_add_le ((X1 s - X0 s) - p • (W s - X0 s)) (W s - Z s)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_smul, Real.norm_eq_abs, norm_sub_rev (W s) (Z s)] at htri
  change ‖(X1 s - X0 s) - p • (W s - X0 s) + (W s - Z s)‖ ^ 2 ≤
    3 * ‖X1 s - X0 s‖ ^ 2 + 3 * p ^ 2 * ‖W s - X0 s‖ ^ 2 + 3 * ‖Z s - W s‖ ^ 2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_abs p, sq_nonneg (‖Z s - W s‖ -
    ‖X1 s - X0 s‖), sq_nonneg (‖X1 s - X0 s‖ - |p| * ‖W s - X0 s‖),
    sq_nonneg (|p| * ‖W s - X0 s‖ - ‖Z s - W s‖)]

/-- Lemma E.5: one-step dual gradient-estimator variance bound along
`m3Run`. -/
theorem lemma_m3_g_t {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (st0 : M3State n d) (t : ℕ) :
    ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).g -
        avgVec (fun i ↦ gradient (f i) ((m3Run f γ β cP cD C Q st0 (t + 1) s).z i))‖ ^ 2 ∂P ≤
      (ω_D * maxSmooth Li ^ 2 / (n : ℝ)) * (4 * pP * β ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s,
          ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) +
        3 * β ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).z i -
          (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2 ∂P) + 3 * (ω_P + 1) * β ^ 2 * ∫ s,
          ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) +
        (1 - pD) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).g -
          avgVec (fun i ↦ gradient (f i) ((m3Run f γ β cP cD C Q st0 t s).z i))‖ ^ 2 ∂P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [avgVec_apply]
  have hωD_nn : 0 ≤ ω_D := (hQ t ⟨0, hn⟩).nonneg; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases isM3Randomness_iff.mp hRand with ⟨ℱ, mCP, mC, mCD, mQ, hFilt_raw⟩
  have hFilt : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ :=
    isM3Filtration_iff.mpr hFilt_raw
  let sd := getM3StepDataOfFiltration (γ := γ) (β := β) hLi hFilt hC hQ st0 t
  let st := m3Run f γ β cP cD C Q st0
  have hmZ_le : sd.ℱ ⊔ sd.mCP ⊔ sd.mC ≤ mΩ := sup_le (sup_le sd.hle.1 sd.hle.2.1) sd.hle.2.2.1
  have hF_mZ : sd.ℱ ≤ sd.ℱ ⊔ sd.mCP ⊔ sd.mC := le_sup_left.trans le_sup_left
  let U : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i s ↦ gradient (f i) ((st (t + 1) s).z i) - gradient (f i) ((st t s).z i)
  let V := fun s ↦ avgVec (st t s).g - avgVec (fun i ↦ gradient (f i) ((st t s).z i))
  let Δ := fun s ↦ avgVec (fun i ↦ Q t i s (U i s) - U i s)
  have hU_m : ∀ i, @Measurable Ω _ (sd.ℱ ⊔ sd.mCP ⊔ sd.mC) _ (U i) := fun i ↦
    ((TauCeti.measurable_gradient (f i)).comp (sd.hz1_mZ i)).sub
      ((TauCeti.measurable_gradient (f i)).comp ((sd.hz_m i).mono hF_mZ le_rfl))
  have hgz_L2 : ∀ i, MemLp (fun s ↦ gradient (f i) ((st t s).z i)) 2 P := fun i ↦
    memLp_gradient_of_isLocalSmooth (isLocalSmooth_iff.mp hLi i)
      ((sd.hz_m i).mono sd.hle.1 le_rfl) (sd.hz_L2 i)
  have hU_L2 : ∀ i, MemLp (U i) 2 P := fun i ↦ (memLp_gradient_of_isLocalSmooth
    (isLocalSmooth_iff.mp hLi i) ((sd.hz1_mZ i).mono hmZ_le le_rfl) (sd.hz1_L2 i)).sub (hgz_L2 i)
  have hV_m : @Measurable Ω _ (sd.ℱ ⊔ sd.mCP ⊔ sd.mC) _ V := (measurable_avgVec _ fun i ↦
    (sd.hg_m i).mono hF_mZ le_rfl).sub (measurable_avgVec _ fun i ↦
    (TauCeti.measurable_gradient (f i)).comp ((sd.hz_m i).mono hF_mZ le_rfl))
  have hV_L2 : MemLp V 2 P := (memLp_avgVec sd.hg_L2).sub (memLp_avgVec hgz_L2)
  obtain ⟨hΔ_L2, hΔ_var, _, hpyth, _, _⟩ := indepCompressors_indep_apply hmZ_le sd.hle.2.2.2.2
    (m3Run_iIndep_option_mQ sd.hle sd.hind) hU_m hU_L2 hV_m hV_L2 sd.hQm (hQ t)
  have hm_VΔ : @Measurable Ω ℝ ((sd.ℱ ⊔ sd.mCP ⊔ sd.mC) ⊔ ⨆ i : Fin n, sd.mQ i) _
      (fun s ↦ ‖V s + Δ s‖ ^ 2) :=
    let hΔ' := measurable_avgVec ((sd.ℱ ⊔ sd.mCP ⊔ sd.mC) ⊔ ⨆ i : Fin n, sd.mQ i) fun i ↦
      measurable_compressor_sub_sup le_sup_left ((le_iSup sd.mQ i).trans le_sup_right)
        (sd.hQm i) (hU_m i)
    let hV' : @Measurable Ω _ ((sd.ℱ ⊔ sd.mCP ⊔ sd.mC) ⊔ ⨆ i : Fin n, sd.mQ i) _ V :=
      hV_m.mono le_sup_left le_rfl
    let _ : MeasurableSpace Ω := (sd.ℱ ⊔ sd.mCP ⊔ sd.mC) ⊔ ⨆ i : Fin n, sd.mQ i
    (hV'.add hΔ').norm.pow_const 2
  have hUi_le : ∀ i : Fin n, ∫ s, ‖U i s‖ ^ 2 ∂P ≤ maxSmooth Li ^ 2 * β ^ 2 * (4 * pP *
      ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P + 3 * ∫ s, ‖(st t s).z i - (st t s).w i‖ ^ 2 ∂P +
        3 * (ω_P + 1) * ∫ s, ‖(st (t + 1) s).x - (st t s).x‖ ^ 2 ∂P) := fun i ↦ by
    have h1 : ∫ s, ‖U i s‖ ^ 2 ∂P ≤
        maxSmooth Li ^ 2 * β ^ 2 * ∫ s, ‖(st (t + 1) s).w i - (st t s).z i‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((hU_L2 i).integrable_norm_pow (by norm_num))
        (((sd.hw1_L2 i |>.sub (sd.hz_L2 i)).integrable_norm_pow (by norm_num)).const_mul _)
        fun s ↦ (pow_le_pow_left₀ (norm_nonneg _) ((hLi.norm_gradient_sub_le i _ _).trans
          (mul_le_mul_of_nonneg_right (le_maxSmooth Li i) (norm_nonneg _))) 2).trans_eq (by
            rw [show (st (t + 1) s).z i - (st t s).z i = β • ((st (t + 1) s).w i - (st t s).z i)
              from by simp only [st, m3Run_succ, m3Step_z]; module, norm_smul, Real.norm_eq_abs,
              mul_pow, mul_pow, sq_abs]; ring)
    have hp : 3 * pP ^ 2 + pP ≤ 4 * pP := by nlinarith [sd.hcoinP.pos, sd.hcoinP.le_one]
    have hω : 3 + ω_P ≤ 3 * (ω_P + 1) := by linarith [(hC t ⟨0, hn⟩).nonneg]
    have hw1z : ∫ s, ‖(st (t + 1) s).w i - (st t s).z i‖ ^ 2 ∂P ≤
        ∫ s, ‖((st (t + 1) s).x - (st t s).x) - pP • ((st t s).w i - (st t s).x) +
          ((st t s).w i - (st t s).z i)‖ ^ 2 ∂P +
          pP * ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P +
          ω_P * ∫ s, ‖(st (t + 1) s).x - (st t s).x‖ ^ 2 ∂P := by
      simpa only [setIntegral_univ] using lemma_pDguBXTkQyk_worker_setIntegral (γ := γ) (β := β)
        hLi hFilt hC hQ st0 t i MeasurableSet.univ
    have hy3 := m3_young3_integral_bound pP sd.hx_L2 sd.hx1_L2 (sd.hw_L2 i) (sd.hz_L2 i)
    have hw_nn := integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖(st t s).w i - (st t s).x‖
    have hx_nn := integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖(st (t + 1) s).x - (st t s).x‖
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖U i s‖ ^ 2 ∂P ≤ maxSmooth Li ^ 2 *
      (4 * pP * β ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P) +
        3 * β ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).z i - (st t s).w i‖ ^ 2 ∂P) +
        3 * (ω_P + 1) * β ^ 2 * ∫ s, ‖(st (t + 1) s).x - (st t s).x‖ ^ 2 ∂P) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hUi_le i)
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne'])
  calc ∫ s, ‖avgVec (st (t + 1) s).g -
        avgVec (fun i ↦ gradient (f i) ((st (t + 1) s).z i))‖ ^ 2 ∂P
    _ = (1 - pD) * (∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖Δ s‖ ^ 2 ∂P) := by
        rw [show (fun s ↦ ‖avgVec (st (t + 1) s).g - avgVec (fun i ↦ gradient (f i)
              ((st (t + 1) s).z i))‖ ^ 2) = fun s ↦ if cD t s then (0 : ℝ) else ‖V s + Δ s‖ ^ 2
            from funext fun s ↦ by
          cases hcs : cD t s
          · have hg1 : (st (t + 1) s).g = fun i ↦ (st t s).g i + Q t i s (U i s) :=
              funext fun i ↦ by
                simp only [st, m3Run_succ, m3Step_g, hcs, Bool.false_eq_true, ↓reduceIte, U]
            simp only [hg1, Bool.false_eq_true, ↓reduceIte]; congr 2; dsimp only [V, Δ]
            rw [avgVec_add, avgVec_sub]; simp only [U, avgVec_sub]; abel
          · simp only [show (st (t + 1) s).g = fun i ↦ gradient (f i) ((st (t + 1) s).z i) from
              funext fun i ↦ by simp only [st, m3Run_succ, m3Step_g, hcs, ↓reduceIte], sub_self,
              norm_zero, zero_pow two_ne_zero, ↓reduceIte],
          sd.hcoinD.integral_ite_indep (sup_le hmZ_le (iSup_le sd.hle.2.2.2.2))
            (m3Run_indep_mCD sd.hle sd.hind) (@measurable_const ℝ Ω _ _ 0) hm_VΔ
            (integrable_const 0) ((hV_L2.add hΔ_L2).integrable_norm_pow (by norm_num))]
        simp only [integral_zero, mul_zero, zero_add]; dsimp only [Δ] at hpyth ⊢; rw [hpyth]
    _ ≤ (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖U i s‖ ^ 2 ∂P) +
          (1 - pD) * ∫ s, ‖V s‖ ^ 2 ∂P := by
        dsimp only [Δ] at hΔ_var ⊢
        linarith [mul_le_of_le_one_left (integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖Δ s‖)
          (by linarith [sd.hcoinD.pos] : 1 - pD ≤ 1)]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hsum (div_nonneg hωD_nn hn_pos.le))
        le_rfl).trans_eq (by dsimp only [V]; ring)

private lemma momentum_step_bound_from_w_z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {β pP ω : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hpP0 : 0 < pP)
    (hω : 0 ≤ ω) {X0 X1 W0 Z0 W1 Z1 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : MemLp X0 2 P)
    (hX1 : MemLp X1 2 P) (hW0 : MemLp W0 2 P) (hZ0 : MemLp Z0 2 P)
    (hz1 : ∀ s, Z1 s = β • W1 s + (1 - β) • Z0 s)
    (hw1z : ∫ s, ‖W1 s - Z0 s‖ ^ 2 ∂P ≤
      ∫ s, ‖(X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 ∂P +
        pP * ∫ s, ‖W0 s - X0 s‖ ^ 2 ∂P + ω * ∫ s, ‖X1 s - X0 s‖ ^ 2 ∂P) :
    ∫ s, ‖Z1 s - W1 s‖ ^ 2 ∂P ≤ (1 - β / 2) * ∫ s, ‖Z0 s - W0 s‖ ^ 2 ∂P +
      4 * (1 / β + ω) * ∫ s, ‖X1 s - X0 s‖ ^ 2 ∂P +
      4 * pP * (1 + pP / β) * ∫ s, ‖W0 s - X0 s‖ ^ 2 ∂P := by
  rw [show (fun s ↦ ‖Z1 s - W1 s‖ ^ 2) = fun s ↦ (1 - β) ^ 2 * ‖W1 s - Z0 s‖ ^ 2 from funext fun s ↦
      by rw [show Z1 s - W1 s = -((1 - β) • (W1 s - Z0 s)) by rw [hz1 s]; module,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]
  have h1 : Integrable (fun s ↦ (1 + β / 2) * ‖Z0 s - W0 s‖ ^ 2) P :=
    ((hZ0.sub hW0).integrable_norm_pow (by norm_num)).const_mul _
  have h2 : Integrable (fun s ↦ (1 + 2 / β) * (2 * ‖X1 s - X0 s‖ ^ 2)) P :=
    (((hX1.sub hX0).integrable_norm_pow (by norm_num)).const_mul 2).const_mul _
  have h3 : Integrable (fun s ↦ (1 + 2 / β) * (2 * pP ^ 2 * ‖W0 s - X0 s‖ ^ 2)) P :=
    (((hW0.sub hX0).integrable_norm_pow (by norm_num)).const_mul _).const_mul _
  have h23 := integrable_add_fn h2 h3
  have hyoung : ∫ s, ‖(X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s)‖ ^ 2 ∂P ≤
      (1 + β / 2) * ∫ s, ‖Z0 s - W0 s‖ ^ 2 ∂P + (1 + 2 / β) *
        (2 * ∫ s, ‖X1 s - X0 s‖ ^ 2 ∂P + 2 * pP ^ 2 * ∫ s, ‖W0 s - X0 s‖ ^ 2 ∂P) := by
    refine (integral_mono ((((hX1.sub hX0).sub ((hW0.sub hX0).const_smul pP)).add
      (hW0.sub hZ0)).integrable_norm_pow (by norm_num)) (integrable_add_fn h1 h23) fun s ↦
      ?_).trans_eq (by
        rw [integral_add_apply h1 h23, integral_add_apply h2 h3]; iterate 5 rw [integral_const_mul]
        ring)
    have ha := norm_add_sq_le_one_add_mul (half_pos hβ0) (W0 s - Z0 s)
      ((X1 s - X0 s) - pP • (W0 s - X0 s))
    have hb := norm_add_sq_le_one_add_mul zero_lt_one (X1 s - X0 s) (-(pP • (W0 s - X0 s)))
    rw [show (W0 s - Z0 s) + ((X1 s - X0 s) - pP • (W0 s - X0 s)) =
        (X1 s - X0 s) - pP • (W0 s - X0 s) + (W0 s - Z0 s) by abel,
      norm_sub_rev (W0 s) (Z0 s), show (β / 2)⁻¹ = 2 / β by rw [inv_div]] at ha
    rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb
    norm_num at hb
    exact (ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity)))).trans_eq
      (by ring)
  have h2c := one_sub_sq_mul_one_add_two_div_le hβ0 hβ1; have h3c : (1 - β) ^ 2 ≤ 1 := by nlinarith
  have hc2 : (1 - β) ^ 2 * (1 + 2 / β) * 2 + (1 - β) ^ 2 * ω ≤ 4 * (1 / β + ω) := by
    nlinarith [h2c, h3c, show 2 / β * 2 = 4 * (1 / β) by ring]
  have hc3 : (1 - β) ^ 2 * (1 + 2 / β) * (2 * pP ^ 2) + (1 - β) ^ 2 * pP ≤
      4 * pP * (1 + pP / β) := by
    nlinarith [h2c, h3c, show 2 / β * (2 * pP ^ 2) = 4 * pP * (pP / β) by ring]
  refine ((mul_le_mul_of_nonneg_left (hw1z.trans (add_le_add (add_le_add hyoung le_rfl) le_rfl))
    (sq_nonneg (1 - β))).trans_eq (by ring)).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (one_sub_sq_mul_one_add_half_le hβ0 hβ1)
        (integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖Z0 s - W0 s‖))
      (mul_le_mul_of_nonneg_right hc2 (integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖X1 s - X0 s‖)))
      (mul_le_mul_of_nonneg_right hc3 (integral_nonneg (μ := P) fun s ↦ sq_nonneg ‖W0 s - X0 s‖)))

/-- Lemma E.6: for `0 < β ≤ 1`, worker-wise (`ω_P`) and worker-averaged (`θ`)
one-step momentum bounds on `𝔼[‖z^{t+1} - w^{t+1}‖^2]` along `m3Run`. -/
theorem lemma_m3_z_t {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {pP pD ω_P ω_D θ γ β : ℝ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hLi : IsLocalSmooth Li f)
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (st0 : M3State n d) :
    (∀ i : Fin n, ∫ s, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).z i - (m3Run f γ β cP cD C Q st0
          (t + 1) s).w i‖ ^ 2 ∂P ≤ (1 - β / 2) * ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).z i -
          (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2 ∂P + 4 * (1 / β + ω_P) * ∫ s, ‖(m3Run f γ β cP
          cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + 4 * pP * (1 + pP /
          β) * ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2
          ∂P) ∧
    (∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 (t + 1) s).z - avgVec (m3Run f γ β cP cD C Q st0
          (t + 1) s).w‖ ^ 2 ∂P ≤ (1 - β / 2) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).z -
          avgVec (m3Run f γ β cP cD C Q st0 t s).w‖ ^ 2 ∂P + 4 * (1 / β + θ) * ∫ s, ‖(m3Run f γ β
          cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P + 4 * pP * (1 +
          pP / β) * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).w - (m3Run f γ β cP cD C Q st0 t
          s).x‖ ^ 2 ∂P) := by
  let sd := getM3StepData (γ := γ) (β := β) hLi hRand hC hQ st0 t
  obtain ⟨hpP0, _⟩ := (m3Run_p_bounds hRand).1
  obtain ⟨hw1z_i, hw1z_avg⟩ := lemma_pDguBXTkQyk_expectation hn hLi hRand hC hQ hCorr st0
  refine ⟨fun i ↦ momentum_step_bound_from_w_z hβ0 hβ1 hpP0 (hC t i).nonneg sd.hx_L2 sd.hx1_L2
      (sd.hw_L2 i) (sd.hz_L2 i) (fun s ↦ by simp only [m3Run_succ, m3Step_z]) (hw1z_i i),
    momentum_step_bound_from_w_z hβ0 hβ1 hpP0 hCorr.nonneg sd.hx_L2 sd.hx1_L2
      (memLp_avgVec sd.hw_L2) (memLp_avgVec sd.hz_L2) (fun s ↦ ?_) hw1z_avg⟩
  rw [show (m3Run f γ β cP cD C Q st0 (t + 1) s).z = fun i ↦ β • (m3Run f γ β cP cD C Q st0
      (t + 1) s).w i + (1 - β) • (m3Run f γ β cP cD C Q st0 t s).z i from
    funext fun _ ↦ by rw [m3Run_succ, m3Step_z], avgVec_add, avgVec_smul, avgVec_smul]

/-- One-step expected objective descent along `m3Run` combining `lemma_page` with
`FunctionalInequality LA LB f` (`\label{theorem:mthree}` proof, lines 1587–1601). -/
theorem m3_delta_one_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L fStar pP pD ω_P ω_D LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (hQ : ∀ k i, IsUnbiasedCompressor P ω_D (Q k i)) (hγ : 0 < γ) (st0 : M3State n d) (t : ℕ) :
    ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 (t + 1) s).x) - fStar) ∂P ≤
      ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) ∂P - (γ / 2) * ∫ s,
        ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P - (1 / (2 * γ) - L / 2) *
        ∫ s, ‖(m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2
        ∂P + γ * ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).g - avgVec (fun i ↦ gradient (f i)
        ((m3Run f γ β cP cD C Q st0 t s).z i))‖ ^ 2 ∂P + 2 * γ * LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).z i - (m3Run f γ β cP cD C Q st0 t s).w i‖ ^ 2 ∂P +
          ∫ s, ‖(m3Run f γ β cP cD C Q st0 t s).w i - (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P))
        + 2 * γ * LB ^ 2 * (∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).z - avgVec (m3Run f γ β cP
          cD C Q st0 t s).w‖ ^ 2 ∂P + ∫ s, ‖avgVec (m3Run f γ β cP cD C Q st0 t s).w -
          (m3Run f γ β cP cD C Q st0 t s).x‖ ^ 2 ∂P) := by
  let st := m3Run f γ β cP cD C Q st0
  obtain ⟨_, _, hδ, hgrad, hg, hzwBar, hzw, hwxBar, hwx, hdx⟩ :=
    m3Run_integrable_potential_terms (γ := γ) (β := β) hSmooth hBound hLi hRand hC hQ st0 t
  obtain ⟨_, _, hδ1, _, _, _, _, _, _, _⟩ :=
    m3Run_integrable_potential_terms (γ := γ) (β := β) hSmooth hBound hLi hRand hC hQ st0 (t + 1)
  have ht2 := hgrad.const_mul (γ / 2); have ht3 := hdx.const_mul (1 / (2 * γ) - L / 2)
  have ht4 := hg.const_mul γ
  have ht6 := (integrable_add_fn hzwBar hwxBar).const_mul (2 * γ * LB ^ 2)
  have ht5 := ((integrable_sum_finset Finset.univ fun i _ ↦
    integrable_add_fn (hzw i) (hwx i)).const_mul (n : ℝ)⁻¹).const_mul (2 * γ * LA ^ 2)
  have s2 := integrable_sub_fn hδ ht2; have s3 := integrable_sub_fn s2 ht3
  have s4 := integrable_add_fn s3 ht4; have s5 := integrable_add_fn s4 ht5
  refine (integral_mono hδ1 (integrable_add_fn s5 ht6) fun s ↦ ?_).trans_eq ?_
  · have hpage := lemma_page hSmooth hγ (show (st (t + 1) s).x = (st t s).x - γ • avgVec (st t s).g
      by simp only [st, m3Run_succ, m3Step_x])
    have h2 : ∀ u v w : EuclideanSpace ℝ (Fin d), ‖u - w‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v - w‖ ^ 2 :=
      fun u v w ↦ by
        have h := norm_add_sq_le_one_add_mul zero_lt_one (u - v) (v - w)
        rw [sub_add_sub_cancel] at h; linarith only [h]
    have hsum_i : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(st t s).z i - (st t s).x‖ ^ 2 ≤ 2 * ((n : ℝ)⁻¹ *
        ∑ i : Fin n, (‖(st t s).z i - (st t s).w i‖ ^ 2 + ‖(st t s).w i - (st t s).x‖ ^ 2)) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h2 ((st t s).z i) ((st t s).w i)
        (st t s).x) (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
        (by simp only [← mul_add, ← Finset.mul_sum]; ring)
    linarith only [hpage, mul_le_mul_of_nonneg_left hsum_i (by positivity : 0 ≤ γ * LA ^ 2),
      mul_le_mul_of_nonneg_left (h2 (avgVec (st t s).z) (avgVec (st t s).w) (st t s).x)
        (by positivity : 0 ≤ γ * LB ^ 2), mul_le_mul_of_nonneg_left (h2 (avgVec (st t s).g)
        (avgVec fun i ↦ gradient (f i) ((st t s).z i)) (gradient (avgObj f) (st t s).x))
        (by positivity : 0 ≤ γ / 2), mul_le_mul_of_nonneg_left
        (hF.norm_avgVec_gradient_sub_gradient_avgObj_sq_le hn (st t s).x (st t s).z)
        (by positivity : 0 ≤ γ)]
  · rw [integral_add_apply s5 ht6, integral_add_apply s4 ht5, integral_add_apply s3 ht4,
      integral_sub_apply s2 ht3, integral_sub_apply hδ ht2]
    iterate 6 rw [integral_const_mul]
    rw [(integral_sum_finset Finset.univ fun i _ ↦ integrable_add_fn (hzw i) (hwx i)).trans
      (Finset.sum_congr rfl fun i _ ↦ integral_add_apply (hzw i) (hwx i)),
      integral_add_apply hzwBar hwxBar]

/-! ### 4. General Nonconvex Convergence of `M3` (Theorem E.1) -/

private lemma m3_step_quad_nonneg {L A γ : ℝ} (hγ0 : 0 < γ) (hγ_mul : 288 * A * γ ^ 2 + L * γ ≤ 1) :
    0 ≤ 1 / (2 * γ) - L / 2 - 144 * γ * A :=
  (div_nonneg (sub_nonneg.mpr hγ_mul) (mul_pos two_pos hγ0).le).trans_eq
    (by field_simp [hγ0.ne']; ring)

private lemma m3_wx_coeff_le {β pP : ℝ} (hβ0 : 0 < β) (hpP0 : 0 < pP) (L : ℝ) :
    2 * L ^ 2 + (4 * L ^ 2 / β) * (4 * pP * (1 + pP / β)) +
        (32 * L ^ 2 * (1 / pP + pP / β ^ 2)) * (1 - pP) ≤ 32 * L ^ 2 * (1 / pP + pP / β ^ 2) := by
  rw [← sub_nonneg, show 32 * L ^ 2 * (1 / pP + pP / β ^ 2) - (2 * L ^ 2 + (4 * L ^ 2 / β) *
      (4 * pP * (1 + pP / β)) + (32 * L ^ 2 * (1 / pP + pP / β ^ 2)) * (1 - pP)) =
      L ^ 2 * (14 + 8 * (1 - pP / β) ^ 2 + 8 * (1 + (pP / β) ^ 2)) by
    field_simp [hβ0.ne', hpP0.ne']; ring]; positivity

private lemma m3_dx_coeff_le {β pP u : ℝ} (hβ0 : 0 < β) (hpP0 : 0 < pP) (hu : 0 ≤ u) (L : ℝ) :
    (4 * L ^ 2 / β) * (4 * (1 / β + u)) + (32 * L ^ 2 * (1 / pP + pP / β ^ 2)) * u ≤
      144 * (u / pP + (1 + u * pP) / β ^ 2) * L ^ 2 := by
  rw [← sub_nonneg, show 144 * (u / pP + (1 + u * pP) / β ^ 2) * L ^ 2 -
      ((4 * L ^ 2 / β) * (4 * (1 / β + u)) + (32 * L ^ 2 * (1 / pP + pP / β ^ 2)) * u) =
      L ^ 2 * (128 / β ^ 2 + 96 * (u / pP) + 96 * (u * pP / β ^ 2) +
        8 * (u / pP) * ((1 - pP / β) ^ 2 + 1 + (pP / β) ^ 2)) by
    field_simp [hβ0.ne', hpP0.ne']; ring]; positivity

private lemma m3_lmax_poly_bounds {β pP ω_P : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hpP0 : 0 < pP)
    (hωP : 0 ≤ ω_P) : 4 * pP * β ^ 2 + 24 * pP * β + 24 * pP ^ 2 ≤ 48 * pP * (β + pP) ∧
      3 * ω_P * β ^ 2 + 3 * β ^ 2 + 24 + 72 * ω_P * β + 48 * ω_P * pP ≤
        144 * (1 + ω_P * pP + ω_P * β) :=
  let h1b : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  ⟨le_of_sub_nonneg <| by rw [show 48 * pP * (β + pP) - (4 * pP * β ^ 2 + 24 * pP * β +
      24 * pP ^ 2) = 4 * pP * β * (1 - β) + 20 * pP * β + 24 * pP ^ 2 by ring]; positivity,
   le_of_sub_nonneg <| by rw [show 144 * (1 + ω_P * pP + ω_P * β) - (3 * ω_P * β ^ 2 +
      3 * β ^ 2 + 24 + 72 * ω_P * β + 48 * ω_P * pP) = 117 + 3 * (1 - β) * (1 + β) +
      96 * ω_P * pP + 69 * ω_P * β + 3 * ω_P * β * (1 - β) by ring]; positivity⟩

private lemma m3_lyapunov_combine_ineq {n : ℕ} (hn : (0 : ℝ) < n)
    {L γ β pP pD ω_P ω_D θ LA LB Lmax : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hpP0 : 0 < pP)
    (hpD0 : 0 < pD) (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) (hθ : 0 ≤ θ) (hγ0 : 0 < γ)
    (hγ_mul : 288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB Lmax * γ ^ 2 + L * γ ≤ 1)
    {D D1 GX DX G G1 ZW_avg ZW1_avg ZW_sum ZW1_sum WX_avg WX1_avg WX_sum WX1_sum : ℝ}
    (hDX : 0 ≤ DX) (hWX_avg : 0 ≤ WX_avg) (hWX_sum : 0 ≤ WX_sum)
    (hDelta : D1 ≤ D - (γ / 2) * GX - (1 / (2 * γ) - L / 2) * DX + γ * G +
      2 * γ * LA ^ 2 * (ZW_sum + WX_sum) + 2 * γ * LB ^ 2 * (ZW_avg + WX_avg))
    (hg : G1 ≤ (ω_D * Lmax ^ 2 / n) * (4 * pP * β ^ 2 * WX_sum + 3 * β ^ 2 * ZW_sum +
      3 * (ω_P + 1) * β ^ 2 * DX) + (1 - pD) * G)
    (hz_avg : ZW1_avg ≤ (1 - β / 2) * ZW_avg + 4 * (1 / β + θ) * DX +
      4 * pP * (1 + pP / β) * WX_avg)
    (hz_sum : ZW1_sum ≤ (1 - β / 2) * ZW_sum + 4 * (1 / β + ω_P) * DX +
      4 * pP * (1 + pP / β) * WX_sum)
    (hw_avg : WX1_avg ≤ (1 - pP) * WX_avg + (1 - pP) * θ * DX)
    (hw_sum : WX1_sum ≤ (1 - pP) * WX_sum + (1 - pP) * ω_P * DX) :
    D1 + (γ / pD) * G1 + (4 * γ * LB ^ 2 / β) * ZW1_avg +
        (4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 / (n * pD)) * ZW1_sum +
        (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * WX1_avg + (32 * γ * LA ^ 2 * (1 / pP +
          pP / β ^ 2) + 48 * γ * ω_D * Lmax ^ 2 / (n * pD) * (β + pP)) * WX1_sum ≤
      D + (γ / pD) * G + (4 * γ * LB ^ 2 / β) * ZW_avg +
        (4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 / (n * pD)) * ZW_sum +
        (32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)) * WX_avg + (32 * γ * LA ^ 2 * (1 / pP +
          pP / β ^ 2) + 48 * γ * ω_D * Lmax ^ 2 / (n * pD) * (β + pP)) * WX_sum - (γ / 2) * GX := by
  let κ := γ / pD; let η := 4 * γ * LB ^ 2 / β
  let ν := 4 * γ * LA ^ 2 / β + 6 * γ * ω_D * β * Lmax ^ 2 / (n * pD)
  let ρ := 32 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)
  let μ := 32 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) + 48 * γ * ω_D * Lmax ^ 2 / (n * pD) * (β + pP)
  let cWXa := ρ - (2 * γ * LB ^ 2 + η * (4 * pP * (1 + pP / β)) + ρ * (1 - pP))
  let cWXs := μ - (2 * γ * LA ^ 2 + κ * (ω_D * Lmax ^ 2 / n * (4 * pP * β ^ 2)) +
    ν * (4 * pP * (1 + pP / β)) + μ * (1 - pP))
  let cDX := (1 / (2 * γ) - L / 2) - (κ * (ω_D * Lmax ^ 2 / n * (3 * (ω_P + 1) * β ^ 2)) +
    η * (4 * (1 / β + θ)) + ν * (4 * (1 / β + ω_P)) + ρ * ((1 - pP) * θ) + μ * ((1 - pP) * ω_P))
  obtain ⟨hm_wx, hm_dx⟩ := m3_lmax_poly_bounds hβ0 hβ1 hpP0 hωP
  have hM0 : 0 ≤ γ * ω_D * Lmax ^ 2 / (n * pD) := by positivity
  have hcWXa : 0 ≤ cWXa := (mul_nonneg hγ0.le (sub_nonneg.mpr (m3_wx_coeff_le hβ0 hpP0
    LB))).trans_eq (by dsimp only [cWXa, η, ρ]; ring)
  have hcWXs : 0 ≤ cWXs := (add_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr
    (m3_wx_coeff_le hβ0 hpP0 LA))) (mul_nonneg hM0 (sub_nonneg.mpr hm_wx))).trans_eq
    (by dsimp only [cWXs, κ, ν, μ]; field_simp [hβ0.ne', hn.ne', hpD0.ne']; ring)
  have hcDX : 0 ≤ cDX := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (m3_step_quad_nonneg hγ0
    hγ_mul) (mul_nonneg hγ0.le (sub_nonneg.mpr (m3_dx_coeff_le hβ0 hpP0 hθ LB)))) (mul_nonneg hγ0.le
    (sub_nonneg.mpr (m3_dx_coeff_le hβ0 hpP0 hωP LA)))) (mul_nonneg hM0 (sub_nonneg.mpr hm_dx)))
    (by positivity : 0 ≤ ρ * pP * θ + μ * pP * ω_P)).trans_eq (by
      rw [m3StepVarTerm_apply]; dsimp only [cDX, κ, η, ν, ρ, μ]
      field_simp [hβ0.ne', hn.ne', hpD0.ne', hpP0.ne', hγ0.ne']; ring)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hDelta
    (mul_le_mul_of_nonneg_left hg (by positivity))) (mul_le_mul_of_nonneg_left hz_avg
    (by positivity))) (mul_le_mul_of_nonneg_left hz_sum (by positivity))) (mul_le_mul_of_nonneg_left
    hw_avg (by positivity))) (mul_le_mul_of_nonneg_left hw_sum (by positivity))).trans
    ((sub_le_self _ (add_nonneg (add_nonneg (mul_nonneg hcWXa hWX_avg) (mul_nonneg hcWXs hWX_sum))
      (mul_nonneg hcDX hDX))).trans_eq' ?_)
  dsimp only [cWXa, cWXs, cDX, κ, η, ν, ρ, μ]
  field_simp [hn.ne', hβ0.ne', hpD0.ne', hpP0.ne']; ring

private lemma m3_one_step_descent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L fStar pP pD ω_P ω_D θ LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ)
    (hγ₁ : 288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li) * γ ^ 2 + L * γ ≤ 1)
    (st0 : M3State n d) (t : ℕ) :
    ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 (t + 1) s) ∂P ≤
      ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) (m3Run f γ β cP cD C Q st0 t s) ∂P
        - (γ / 2) * ∫ s, ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨⟨hpP0, _⟩, ⟨hpD0, _⟩⟩ := m3Run_p_bounds hRand
  rw [(m3Lyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 (t + 1)).2,
    (m3Lyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 t).2]
  have hDelta := m3_delta_one_step (β := β) hn hSmooth hBound hLi hF hRand hC hQ hγ₀ st0 t
  rw [Finset.sum_add_distrib, mul_add (n : ℝ)⁻¹] at hDelta
  obtain ⟨hz_i, hz_avg⟩ := lemma_m3_z_t hn hLi hRand hC hQ (hCorr t) hβ₀ hβ₁ st0
  let st := m3Run f γ β cP cD C Q st0
  have hz_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st (t + 1) s).z i - (st (t + 1) s).w i‖ ^ 2 ∂P ≤
      (1 - β / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).z i - (st t s).w i‖ ^ 2 ∂P) +
        4 * (1 / β + ω_P) * ∫ s, ‖(st (t + 1) s).x - (st t s).x‖ ^ 2 ∂P + 4 * pP * (1 + pP / β) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hz_i i)
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    dsimp only [st]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  simpa only [mul_assoc, div_eq_mul_inv] using m3_lyapunov_combine_ineq hn_pos hβ₀ hβ₁ hpP0 hpD0
    (hC t ⟨0, hn⟩).nonneg (hQ t ⟨0, hn⟩).nonneg (hCorr t).nonneg hγ₀ hγ₁
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _)) hDelta (lemma_m3_g_t (γ := γ) (β := β) hLi hRand hC hQ st0 t) hz_avg hz_sum
    (m3_w_step_correlated hn hLi hRand hC hQ (hCorr t) st0)
    (m3_w_step_unbiased hn hLi hRand hC hQ st0 t)

private lemma m3_stationarity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d T : ℕ} {γ β ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d} (st0 : M3State n d) (hT : 1 ≤ T)
    (hx_m : ∀ k, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 k s).x))
    (hint : ∀ k, Integrable (fun s ↦
      ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 k s).x)‖ ^ 2) P)
    (havg : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
        ∫ s, ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P) ≤ ε) :
    (∃ tBest < T, IsEpsStationary P (avgObj f) ε (fun s ↦ (m3Run f γ β cP cD C Q st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f) ε
        (fun q ↦ (m3Run f γ β cP cD C Q st0 q.2.1 q.1).x) := by
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.one_pos hT; let st := m3Run f γ β cP cD C Q st0
  obtain ⟨tBest, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun k ↦ ∫ s, ‖gradient (avgObj f) ((st k s).x)‖ ^ 2 ∂P)
    (Finset.nonempty_range_iff.mpr hT_pos.ne')
  have hmin_le : (T : ℝ) * ∫ s, ‖gradient (avgObj f) ((st tBest s).x)‖ ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ s, ‖gradient (avgObj f) ((st k s).x)‖ ^ 2 ∂P := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum ht_min
  let _ : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT_pos
  let μT := uniformOn (Set.univ : Set (Fin T))
  let _ : IsProbabilityMeasure μT :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let gProd : Ω × Fin T → ℝ := fun q ↦ ‖gradient (avgObj f) ((st q.2.1 q.1).x)‖ ^ 2
  have hgProd_meas : Measurable gProd := by
    rw [show gProd = fun q : Ω × Fin T ↦ ∑ idx : Fin T,
        (Set.univ ×ˢ ({idx} : Set (Fin T))).indicator
          (fun r : Ω × Fin T ↦ ‖gradient (avgObj f) ((st idx.1 r.1).x)‖ ^ 2) q by
      ext ⟨s, idx₀⟩; rw [Finset.sum_eq_single idx₀] <;> simp +contextual [gProd, Ne.symm]]
    exact Finset.measurable_sum Finset.univ fun idx _ ↦ ((((TauCeti.measurable_gradient
      (avgObj f)).comp ((hx_m idx.1).comp measurable_fst)).norm).pow_const 2).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton idx))
  have hgProd_int : Integrable gProd (P.prod μT) := (integrable_prod_iff'
    hgProd_meas.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall fun idx ↦ hint idx.1, by
      dsimp only [μT]; rw [← Finset.coe_univ]; exact Finset.integrable_uniformOn_finset _ _⟩
  refine ⟨⟨tBest, Finset.mem_range.mp ht_mem, isEpsStationary_iff.mpr ⟨hint tBest,
    ((le_inv_mul_iff₀ (Nat.cast_pos.mpr hT_pos)).mpr hmin_le).trans havg⟩⟩,
    isEpsStationary_iff.mpr ⟨hgProd_int, ?_⟩⟩
  rw [integral_prod_symm _ hgProd_int]; dsimp only [μT, gProd]
  rwa [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s, ‖gradient (avgObj f) ((st k s).x)‖ ^ 2 ∂P)]

/-- General nonconvex convergence of `M3`, product step-size form
`288 * m3StepVarTerm ... * γ ^ 2 + L * γ ≤ 1` (valid including degenerate zero-variance cases). -/
theorem theorem_mthree_of_mul_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L fStar pP pD ω_P ω_D θ LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ)
    (hγ₁ : 288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li) * γ ^ 2 + L * γ ≤ 1)
    (st0 : M3State n d) :
    (∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P) ∧
    (∀ t, ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 (t + 1) s) ∂P ≤ ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB
        (maxSmooth Li) (m3Run f γ β cP cD C Q st0 t s) ∂P - (γ / 2) * ∫ s,
        ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P) ∧
    ∀ {T : ℕ}, 1 ≤ T → (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ∫ s, ‖gradient (avgObj f)
        ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P) ≤ 2 * m3Lyapunov f fStar γ β pP pD ω_D LA
        LB (maxSmooth Li) st0 / (γ * (T : ℝ)) ∧ (∀ {ε : ℝ}, 2 * m3Lyapunov f fStar γ β pP pD ω_D
        LA LB (maxSmooth Li) st0 / (γ * (T : ℝ)) ≤ ε → (∃ tBest < T, IsEpsStationary P (avgObj f)
        ε (fun s ↦ (m3Run f γ β cP cD C Q st0 tBest s).x)) ∧ IsEpsStationary (P.prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f) ε (fun q ↦
        (m3Run f γ β cP cD C Q st0 q.2.1 q.1).x)) := by
  obtain ⟨⟨hpP0, _⟩, ⟨hpD0, _⟩⟩ := m3Run_p_bounds hRand; let st := m3Run f γ β cP cD C Q st0
  let Ψ := m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
  have hint_all : ∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((st t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ Ψ (st t s)) P := fun t ↦
    ⟨(m3Run_integrable_potential_terms hSmooth hBound hLi hRand hC hQ st0 t).2.2.2.1,
      (m3Lyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 t).1⟩
  have hdesc := fun t ↦ m3_one_step_descent hn hSmooth hBound hLi hF hRand hC hCorr hQ
    hβ₀ hβ₁ hγ₀ hγ₁ st0 t
  refine ⟨hint_all, hdesc, fun {T} hT ↦ ?_⟩
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos hT)
  have hsum_le : (γ / 2) * ∑ t ∈ Finset.range T,
      ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P ≤ Ψ st0 := by
    rw [Finset.mul_sum]; have htel := Finset.sum_range_sub' (fun k ↦ ∫ s, Ψ (st k s) ∂P) T
    have hΨ0 : ∫ s, Ψ (st 0 s) ∂P = Ψ st0 := by simp [st, m3Run_zero]
    have hΨT : 0 ≤ ∫ s, Ψ (st T s) ∂P := integral_nonneg fun _ ↦
      m3Lyapunov_nonneg hBound hγ₀.le hβ₀.le hpP0.le hpD0.le (hQ 0 ⟨0, hn⟩).nonneg _
    linarith [Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ (by linarith [hdesc t] :
      (γ / 2) * ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P ≤
        ∫ s, Ψ (st t s) ∂P - ∫ s, Ψ (st (t + 1) s) ∂P)]
  have havg : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
      ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P) ≤ 2 * Ψ st0 / (γ * (T : ℝ)) :=
    (le_div_iff₀ (mul_pos hγ₀ hT_real)).mpr <| by
      linarith [(by field_simp [hT_real.ne'] : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
          ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P) * (γ * (T : ℝ)) =
        2 * ((γ / 2) * ∑ t ∈ Finset.range T, ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P))]
  exact ⟨havg, fun hε ↦ m3_stationarity st0 hT (fun k ↦
    (m3Run_integrable_potential_terms hSmooth hBound hLi hRand hC hQ st0 k).1)
    (fun k ↦ (hint_all k).1) (havg.trans hε)⟩

/-- Theorem E.1: general nonconvex convergence of `M3` for
`0 < γ ≤ 1 / (L + √(288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li)))`. -/
theorem theorem_mthree {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L fStar pP pD ω_P ω_D θ LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1 / (L + Real.sqrt (288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li))))
    (st0 : M3State n d) :
    (∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P) ∧
    (∀ t, ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 (t + 1) s) ∂P ≤ ∫ s, m3Lyapunov f fStar γ β pP pD ω_D LA LB
        (maxSmooth Li) (m3Run f γ β cP cD C Q st0 t s) ∂P - (γ / 2) * ∫ s,
        ‖gradient (avgObj f) ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P) ∧
    ∀ {T : ℕ}, 1 ≤ T → (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ∫ s, ‖gradient (avgObj f)
        ((m3Run f γ β cP cD C Q st0 t s).x)‖ ^ 2 ∂P) ≤ 2 * m3Lyapunov f fStar γ β pP pD ω_D LA
        LB (maxSmooth Li) st0 / (γ * (T : ℝ)) ∧ (∀ {ε : ℝ}, 2 * m3Lyapunov f fStar γ β pP pD ω_D
        LA LB (maxSmooth Li) st0 / (γ * (T : ℝ)) ≤ ε → (∃ tBest < T, IsEpsStationary P (avgObj f)
        ε (fun s ↦ (m3Run f γ β cP cD C Q st0 tBest s).x)) ∧ IsEpsStationary (P.prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f) ε (fun q ↦
        (m3Run f γ β cP cD C Q st0 q.2.1 q.1).x)) := by
  obtain ⟨⟨hpP0, _⟩, ⟨hpD0, _⟩⟩ := m3Run_p_bounds hRand
  have hvar_nn : 0 ≤ 288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li) :=
    mul_nonneg (by norm_num) (m3StepVarTerm_nonneg hβ₀.le hpP0.le hpD0.le
      (hC 0 ⟨0, hn⟩).nonneg (hQ 0 ⟨0, hn⟩).nonneg (hCorr 0).nonneg)
  have hden : 0 < L + Real.sqrt (288 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li)) := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (add_nonneg hSmooth.nonneg
      (Real.sqrt_nonneg _)), div_zero] at hγ₁; linarith
  exact theorem_mthree_of_mul_le hn hSmooth hBound hLi hF hRand hC hCorr hQ hβ₀ hβ₁ hγ₀
    (lemma_step_size hvar_nn hSmooth.nonneg (by simpa only [add_comm L _] using hden) hγ₀.le
      (by simpa only [add_comm L _] using hγ₁)) st0

end Papers.arxiv_2402_06412
