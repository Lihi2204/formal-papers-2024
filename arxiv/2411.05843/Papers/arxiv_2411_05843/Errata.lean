module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2411_05843.Defs
public import Papers.arxiv_2411_05843.Existence
public import Papers.arxiv_2411_05843.Pontryagin

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_05843.Hamiltonian
import Papers.arxiv_2411_05843.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Brazil Case Study Synthesis and Printed-Formula Discrepancy Analysis

This module combines the optimal control existence theorem (`Existence.lean`) with the repaired
Pontryagin Maximum Principle and interior regularity theory (`Pontryagin.lean`) on the Section 4 /
Table 2 Brazil case study parameters of `arXiv:2411.05843v1`, and documents the typographical sign,
derivative-prime, index, and factor-of-two statement discrepancies between the printed formulas in
Section 3 (`\label{eq4}`, `\label{eq6}`, `\label{eq8}`, `\label{eq9}`) and the underlying
uncontrolled model (`\label{zikamodel2}`) and Hamiltonian optimality relations
(`\label{eq11}`–`\label{eq12}`).

## Main declarations

- `brazil_optimal_control_and_optimality_system`: end-to-end existence, positive-invariance,
  classical interior differentiability, terminal transversality, and pointwise feedback
  characterization for the Section 4 Brazil optimal control problem (`w₁ = w₂ = 10`,
  `w₃ = w₄ = 100`, `tf = 160`, `uMax = 1 / 2`).
- `brazilRates_βmh_eq_βhm`: verifies the standing transmission symmetry `\beta_{mh} = \beta_{hm}`
  (Section 2, line 282 of `axioms-3048241.tex`) for `brazilRates`.
- `printedControlledField5`, `printedControlledField5_zero_ne_uncontrolledField_brazil`: printed
  `+\mu_m S_m` sign in Equation (3) (`\label{eq4}`, line 335) and Equation (9) (`\label{eq9}`,
  line 505) vs. `-\mu_m S_m` in Equation (2) (`\label{zikamodel2}`, line 206).
- `totalWomen_controlledField_eq_zero_at_equilibrium`, `printed_lambda1_prime_discrepancy_brazil`:
  spurious derivative primes in the printed equation for `\lambda_1'` in Equation (6)
  (`\label{eq6}`, lines 411–415).
- `printedAdjointField4`, `printedAdjointField6`,
  `printedAdjointField4_ne_neg_partial_Am_brazil`,
  `printedAdjointField6_ne_neg_partial_Em_brazil`: sign and index differences in `\lambda_5'`
  (line 439) and `\lambda_7'` (line 448) relative to `-\nabla_x \mathcal{H}` (Equation (11),
  `\label{eq11}`).
- `printedOptimalControl₁`, `printedOptimalControl₁_def`, `printedOptimalControl₂`,
  `printedOptimalControl₂_def`, `printedOptimalControl_not_isMinOn_hamiltonian_brazil`,
  `printed_theorem1_refuted_on_brazil_optimal_control`: sign, factor-of-two, and compartment-order
  differences in Equation (8) (`\label{eq8}`, lines 465–474), together with a dynamical
  incompatibility proof on every optimal trajectory of the Brazil case study (`tf = 160`).
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_2411_05843

/-! ### Part A: End-to-End Intended-Domain Brazil Case Study Optimality System -/

private lemma intervalIntegral_congr_of_ae_Icc_brazil {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {tf a b : ℝ} (ha : a ∈ Icc 0 tf) (hb : b ∈ Icc 0 tf)
    {f g : ℝ → E} (h : ∀ᵐ s ∂volume.restrict (Icc 0 tf), f s = g s) :
    (∫ s in a..b, f s) = ∫ s in a..b, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc a b ⊆ Icc 0 tf := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with s hs hsu
  exact hs (hsub hsu)

/-- **End-to-end existence and Pontryagin optimality system for the Brazil case study**: for
`brazilRates`, `brazilInit`, `w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `tf = 160`, and `uMax = 1 / 2`,
there exist a continuous admissible optimal control pair `u_star`, optimal state trajectory
`x_star` staying in `InvariantBox brazilRates brazilInit` on `[0, 160]`, and absolutely continuous
costate trajectory `lam` satisfying global optimality, terminal transversality `lam 160 = 0`,
classical interior differentiability of the state and repaired adjoint ODEs on `(0, 160)`, and the
repaired optimal control formulas pointwise on `[0, 160]`. -/
theorem brazil_optimal_control_and_optimality_system :
    ∃ (u_star : ℝ → ℝ × ℝ) (x_star lam : ℝ → EuclideanSpace ℝ (Fin 8)),
      ContinuousOn u_star (Icc 0 160) ∧
      IsAdmissibleControl 160 (1 / 2) u_star ∧
      IsStateTrajectory brazilRates 160 brazilInit u_star x_star ∧
      (∀ t ∈ Icc 0 160, x_star t ∈ InvariantBox brazilRates brazilInit) ∧
      (∀ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl 160 (1 / 2) u → IsStateTrajectory brazilRates 160 brazilInit u x →
        objectiveFunctional 10 10 100 100 160 x_star u_star ≤
          objectiveFunctional 10 10 100 100 160 x u) ∧
      AbsolutelyContinuousOnInterval lam 0 160 ∧
      lam 160 = 0 ∧
      (∀ t ∈ Ioo 0 160,
        HasDerivAt x_star (controlledField brazilRates (x_star t) (u_star t)) t) ∧
      (∀ t ∈ Ioo 0 160,
        HasDerivAt lam (adjointField brazilRates 10 10 (x_star t) (u_star t) (lam t)) t) ∧
      (∀ t ∈ Icc 0 160,
        (u_star t).1 = optimalControl₁ brazilRates 100 (1 / 2) (x_star t) (lam t) ∧
        (u_star t).2 = optimalControl₂ 100 (1 / 2) (x_star t) (lam t)) := by
  obtain ⟨u₀, x_star, hu₀, hx₀_traj, h_opt₀⟩ := exists_optimal_control_brazil
  have htf : (0 : ℝ) < 160 := by norm_num
  have huMax0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have huMax1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨lam, hlam_ac, hlam_tf, hlam_int, _, _, hu_ae⟩ :=
    pontryagin_necessary_conditions positiveRates_brazilRates (by norm_num) (by norm_num)
      htf huMax0 huMax1 brazilInit_mem_biologicalDomain hu₀ hx₀_traj h_opt₀
  have hreg := pontryagin_classical_regularity positiveRates_brazilRates htf huMax0 hx₀_traj
    hlam_ac hlam_int hu_ae
  dsimp only at hreg
  rcases hreg with ⟨hu_cont, hu_box, hu_eq_ae, hx_deriv, hlam_deriv⟩
  let u_star : ℝ → ℝ × ℝ := fun t ↦
    (optimalControl₁ brazilRates 100 (1 / 2) (x_star t) (lam t),
      optimalControl₂ 100 (1 / 2) (x_star t) (lam t))
  have hu_adm : IsAdmissibleControl 160 (1 / 2) u_star := by
    rw [isAdmissibleControl_iff]
    exact ⟨hu_cont.aestronglyMeasurable measurableSet_Icc,
      (ae_restrict_mem measurableSet_Icc).mono hu_box⟩
  have hx_traj : IsStateTrajectory brazilRates 160 brazilInit u_star x_star := by
    rcases (isStateTrajectory_iff brazilRates 160 brazilInit u₀ x_star).mp hx₀_traj with
      ⟨hx_ac, hx_init, hx_N, hx_int⟩
    refine (isStateTrajectory_iff brazilRates 160 brazilInit u_star x_star).mpr
      ⟨hx_ac, hx_init, hx_N, fun t ht ↦ ?_⟩
    rw [hx_int t ht]
    congr 1
    exact intervalIntegral_congr_of_ae_Icc_brazil (left_mem_Icc.mpr htf.le) ht
      (hu_eq_ae.mono fun s hs ↦ by dsimp only [u_star]; rw [hs])
  have hx_box : ∀ t ∈ Icc 0 160, x_star t ∈ InvariantBox brazilRates brazilInit :=
    isStateTrajectory_mem_invariantBox positiveRates_brazilRates htf.le huMax0 huMax1
      brazilInit_mem_biologicalDomain hu_adm hx_traj
  have hobj_eq :
      objectiveFunctional 10 10 100 100 160 x_star u_star =
        objectiveFunctional 10 10 100 100 160 x_star u₀ := by
    rw [objectiveFunctional_apply, objectiveFunctional_apply]
    exact intervalIntegral_congr_of_ae_Icc_brazil (left_mem_Icc.mpr htf.le)
      (right_mem_Icc.mpr htf.le) (hu_eq_ae.mono fun s hs ↦ by dsimp only [u_star]; rw [hs])
  refine ⟨u_star, x_star, lam, hu_cont, hu_adm, hx_traj, hx_box,
    fun u x hu hx ↦ hobj_eq ▸ h_opt₀ u x hu hx, hlam_ac, hlam_tf, hx_deriv, hlam_deriv,
    fun t _ ↦ ⟨rfl, rfl⟩⟩

/-! ### Part B: Printed Expressions in `arXiv:2411.05843v1` and Brazil Case Study Comparisons -/

/-! #### Item 1: Sign of `\mu_m S_m` in the Controlled Susceptible-Mosquito Velocity -/

/-- Susceptible-mosquito velocity with positive mortality sign
`\eta_A A_m - B \beta_{hm} (I / N) S_m + \mu_m S_m - u_2 S_m`. -/
def printedControlledField5 (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) : ℝ :=
  r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 + r.μm * x 5 - u.2 * x 5

lemma printedControlledField5_def (r : ZikaRates) :
    printedControlledField5 r = fun x u ↦
      r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 + r.μm * x 5 - u.2 * x 5 := by
  rfl

@[simp, grind =]
lemma printedControlledField5_apply (r : ZikaRates) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ) :
    printedControlledField5 r x u =
      r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 + r.μm * x 5 - u.2 * x 5 := by
  rfl

/-- On `(brazilRates, brazilInit)` at zero control `(0, 0)`, `printedControlledField5` disagrees
with the uncontrolled susceptible-mosquito velocity `uncontrolledField brazilRates brazilInit 5`,
differing by `2 * brazilRates.μm * brazilInit 5`. -/
theorem printedControlledField5_zero_ne_uncontrolledField_brazil :
    printedControlledField5 brazilRates brazilInit (0, 0) ≠
      uncontrolledField brazilRates brazilInit 5 := by
  simp only [printedControlledField5_apply, uncontrolledField_apply_5, totalWomen_apply,
    brazilRates_ηA, brazilRates_B, brazilRates_βhm, brazilRates_μm,
    brazilInit_0, brazilInit_1, brazilInit_2, brazilInit_3, brazilInit_4, brazilInit_5]
  norm_num

/-! #### Item 2: Derivative Primes in the First Costate Expression -/

/-- Human disease-free constant-population state `(\Lambda / \mu_h, 0, 0, 0, 0, 0, 0, 0)` for the
Brazil rates. -/
def brazilEquilibriumState : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![brazilRates.Λ / brazilRates.μh, 0, 0, 0, 0, 0, 0, 0]

@[simp] lemma brazilEquilibriumState_0 :
    brazilEquilibriumState 0 = brazilRates.Λ / brazilRates.μh := by rfl
@[simp] lemma brazilEquilibriumState_1 : brazilEquilibriumState 1 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_2 : brazilEquilibriumState 2 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_3 : brazilEquilibriumState 3 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_4 : brazilEquilibriumState 4 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_5 : brazilEquilibriumState 5 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_6 : brazilEquilibriumState 6 = 0 := by rfl
@[simp] lemma brazilEquilibriumState_7 : brazilEquilibriumState 7 = 0 := by rfl

/-- At `brazilEquilibriumState ∈ BiologicalDomain brazilRates`, the total-women velocity `N'`
vanishes (`totalWomen (controlledField brazilRates brazilEquilibriumState (0, 0)) = 0`), making the
squared total-women velocity denominator `(N^{*\prime})^2` zero even though `-∇_x H` is finite and
equal to `adjointField`. -/
theorem totalWomen_controlledField_eq_zero_at_equilibrium
    (lam : EuclideanSpace ℝ (Fin 8)) :
    brazilEquilibriumState ∈ BiologicalDomain brazilRates ∧
      totalWomen (controlledField brazilRates brazilEquilibriumState (0, 0)) = 0 ∧
      -gradient (fun y ↦ zikaHamiltonian brazilRates 10 10 100 100 y lam (0, 0))
          brazilEquilibriumState 0 =
        adjointField brazilRates 10 10 brazilEquilibriumState (0, 0) lam 0 := by
  have hmem : brazilEquilibriumState ∈ BiologicalDomain brazilRates := by
    rw [mem_biologicalDomain_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, brazilEquilibriumState_0,
          brazilEquilibriumState_1, brazilEquilibriumState_2, brazilEquilibriumState_3,
          brazilEquilibriumState_4, brazilEquilibriumState_5, brazilEquilibriumState_6,
          brazilEquilibriumState_7, brazilRates_Λ, brazilRates_μh] <;>
        norm_num
    · simp only [totalWomen_apply, brazilEquilibriumState_0, brazilEquilibriumState_1,
        brazilEquilibriumState_2, brazilEquilibriumState_3, brazilRates_Λ, brazilRates_μh]
      norm_num
    · simp only [brazilEquilibriumState_4, brazilRates_K]
      norm_num
  have hN0 : totalWomen (controlledField brazilRates brazilEquilibriumState (0, 0)) = 0 := by
    rw [totalWomen_controlledField]
    simp only [totalWomen_apply, brazilEquilibriumState_0, brazilEquilibriumState_1,
      brazilEquilibriumState_2, brazilEquilibriumState_3, brazilRates_Λ, brazilRates_μh]
    norm_num
  have hN_ne : totalWomen brazilEquilibriumState ≠ 0 :=
    ((mem_biologicalDomain_iff brazilRates brazilEquilibriumState).mp hmem).2.1.ne'
  have hgrad := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 0)
    (neg_gradient_zikaHamiltonian_state brazilRates 10 10 100 100 hN_ne
      positiveRates_brazilRates.K_pos.ne' lam (0, 0))
  exact ⟨hmem, hN0, hgrad⟩

/-- Printed right-hand side of the first costate relation retaining the derivative factors `dx`
and `dlam`. -/
def printedLambda1PrimeRHS (r : ZikaRates) (x dx lam dlam : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) : ℝ :=
  (dlam 0 - dlam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (dx 7 / totalWomen dx ^ 2) *
      (dx 1 + dx 2 + dx 3) +
    (dlam 0 - lam 2) * (1 - r.φ) * r.τ₁ + lam 0 * r.μh -
    (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5

lemma printedLambda1PrimeRHS_def (r : ZikaRates) :
    printedLambda1PrimeRHS r = fun x dx lam dlam u ↦
      (dlam 0 - dlam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (dx 7 / totalWomen dx ^ 2) *
          (dx 1 + dx 2 + dx 3) +
        (dlam 0 - lam 2) * (1 - r.φ) * r.τ₁ + lam 0 * r.μh -
        (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5 := by
  rfl

@[simp, grind =]
lemma printedLambda1PrimeRHS_apply (r : ZikaRates) (x dx lam dlam : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) :
    printedLambda1PrimeRHS r x dx lam dlam u =
      (dlam 0 - dlam 1) * (1 - u.1) * r.φ * r.B * r.βmh * (dx 7 / totalWomen dx ^ 2) *
          (dx 1 + dx 2 + dx 3) +
        (dlam 0 - lam 2) * (1 - r.φ) * r.τ₁ + lam 0 * r.μh -
        (lam 5 - lam 6) * r.B * r.βhm * (x 1 / totalWomen x ^ 2) * x 5 := by
  rfl

/-- Even at `brazilInit` where `totalWomen dx ≠ 0`, substituting the true state velocity
`dx = controlledField brazilRates brazilInit (0, 0)` and true costate velocity `dlam = -∇_x H` at
costate `lam = 0` into `printedLambda1PrimeRHS` yields a nonzero value while `dlam 0 = 0`. -/
theorem printed_lambda1_prime_discrepancy_brazil :
    let dx := controlledField brazilRates brazilInit (0, 0)
    let dlam := -gradient (fun y ↦ zikaHamiltonian brazilRates 10 10 100 100 y 0 (0, 0)) brazilInit
    totalWomen dx ≠ 0 ∧
      dlam 0 = 0 ∧
      printedLambda1PrimeRHS brazilRates brazilInit dx 0 dlam (0, 0) ≠ dlam 0 := by
  intro dx dlam
  have hN_ne : totalWomen brazilInit ≠ 0 :=
    ((mem_biologicalDomain_iff brazilRates brazilInit).mp
      brazilInit_mem_biologicalDomain).2.1.ne'
  have hdlam : dlam = adjointField brazilRates 10 10 brazilInit (0, 0) 0 :=
    neg_gradient_zikaHamiltonian_state brazilRates 10 10 100 100 hN_ne
      positiveRates_brazilRates.K_pos.ne' 0 (0, 0)
  have hdxN : totalWomen dx ≠ 0 := by
    dsimp only [dx]; rw [totalWomen_controlledField]
    simp only [totalWomen_apply, brazilRates_Λ, brazilRates_μh,
      brazilInit_0, brazilInit_1, brazilInit_2, brazilInit_3]; norm_num
  refine ⟨hdxN, by rw [hdlam]; simp, ?_⟩
  rw [hdlam, printedLambda1PrimeRHS_apply]; dsimp only [dx]; rw [totalWomen_controlledField]
  simp only [adjointField_apply_0, adjointField_apply_1, PiLp.zero_apply,
    controlledField_apply_1, controlledField_apply_2, controlledField_apply_3,
    controlledField_apply_7, totalWomen_apply,
    brazilRates_Λ, brazilRates_φ, brazilRates_B, brazilRates_βmh, brazilRates_βhm,
    brazilRates_τ₁, brazilRates_τ₂, brazilRates_μh, brazilRates_ψ, brazilRates_ηm, brazilRates_μm,
    brazilInit_0, brazilInit_1, brazilInit_2, brazilInit_3, brazilInit_5, brazilInit_6,
    brazilInit_7]
  norm_num

/-! #### Item 3: Sign in the Fifth Costate and Index in the Seventh Costate -/

/-- Printed fifth costate right-hand side with leading `-lam 4` sign. -/
def printedAdjointField4 (r : ZikaRates) (x lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  -lam 4 * (r.μb * (1 / r.K) * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) - lam 5 * r.ηA

lemma printedAdjointField4_def (r : ZikaRates) :
    printedAdjointField4 r = fun x lam ↦
      -lam 4 * (r.μb * (1 / r.K) * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) - lam 5 * r.ηA := by rfl

@[simp, grind =]
lemma printedAdjointField4_apply (r : ZikaRates) (x lam : EuclideanSpace ℝ (Fin 8)) :
    printedAdjointField4 r x lam =
      -lam 4 * (r.μb * (1 / r.K) * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) - lam 5 * r.ηA := by rfl

/-- Printed seventh costate right-hand side with trailing `-lam 6 * r.ηm` instead of
`-lam 7 * r.ηm`. -/
def printedAdjointField6 (r : ZikaRates) (w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8)) (u : ℝ × ℝ)
    (lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) + lam 6 * (r.ηm + r.μm + u.2) - lam 6 * r.ηm

lemma printedAdjointField6_def (r : ZikaRates) (w₂ : ℝ) :
    printedAdjointField6 r w₂ = fun x u lam ↦
      -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) + lam 6 * (r.ηm + r.μm + u.2) - lam 6 * r.ηm := by rfl

@[simp, grind =]
lemma printedAdjointField6_apply (r : ZikaRates) (w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : ℝ × ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    printedAdjointField6 r w₂ x u lam =
      -w₂ - lam 4 * r.μb * (1 - x 4 / r.K) + lam 6 * (r.ηm + r.μm + u.2) - lam 6 * r.ηm := by rfl

/-- On `(brazilRates, brazilInit)` for `lam = EuclideanSpace.single 4 1`, `printedAdjointField4`
differs from the negative `A_m`-partial derivative of `zikaHamiltonian`. -/
theorem printedAdjointField4_ne_neg_partial_Am_brazil :
    let lam : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single 4 1
    printedAdjointField4 brazilRates brazilInit lam ≠
      -(gradient (fun y ↦ zikaHamiltonian brazilRates 10 10 100 100 y lam (0, 0))
        brazilInit 4) := by
  intro lam
  have hN_ne : totalWomen brazilInit ≠ 0 :=
    ((mem_biologicalDomain_iff brazilRates brazilInit).mp
      brazilInit_mem_biologicalDomain).2.1.ne'
  have hgrad := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 4)
    (neg_gradient_zikaHamiltonian_state brazilRates 10 10 100 100 hN_ne
      positiveRates_brazilRates.K_pos.ne' lam (0, 0))
  rw [PiLp.neg_apply] at hgrad
  rw [hgrad, printedAdjointField4_apply, adjointField_apply_4]; dsimp only [lam]
  simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
    brazilRates_μb, brazilRates_K, brazilRates_μA, brazilRates_ηA,
    brazilInit_5, brazilInit_6, brazilInit_7]; norm_num

/-- On `(brazilRates, brazilInit)` for `lam = EuclideanSpace.single 7 1`, `printedAdjointField6`
differs from the negative `E_m`-partial derivative of `zikaHamiltonian`. -/
theorem printedAdjointField6_ne_neg_partial_Em_brazil :
    let lam : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single 7 1
    printedAdjointField6 brazilRates 10 brazilInit (0, 0) lam ≠
      -(gradient (fun y ↦ zikaHamiltonian brazilRates 10 10 100 100 y lam (0, 0))
        brazilInit 6) := by
  intro lam
  have hN_ne : totalWomen brazilInit ≠ 0 :=
    ((mem_biologicalDomain_iff brazilRates brazilInit).mp
      brazilInit_mem_biologicalDomain).2.1.ne'
  have hgrad := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 6)
    (neg_gradient_zikaHamiltonian_state brazilRates 10 10 100 100 hN_ne
      positiveRates_brazilRates.K_pos.ne' lam (0, 0))
  rw [PiLp.neg_apply] at hgrad
  rw [hgrad, printedAdjointField6_apply, adjointField_apply_6]; dsimp only [lam]
  simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
    brazilRates_μb, brazilRates_K, brazilRates_ηm, brazilRates_μm, brazilInit_4]; norm_num

/-! #### Item 4: Printed Control Formulas and Dynamical Incompatibility -/

/-- Printed personal-protection control formula with quotient `(lam 0 - lam 1) * ... / w₃`. -/
def printedOptimalControl₁ (r : ZikaRates) (w₃ uMax : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  min (max ((lam 0 - lam 1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 / w₃) 0) uMax

/-- Printed insecticide-spraying control formula with quotient
`-(lam 5 * x 5 + lam 6 * x 7 + lam 7 * x 6) / w₄`. -/
def printedOptimalControl₂ (w₄ uMax : ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  min (max (-(lam 5 * x 5 + lam 6 * x 7 + lam 7 * x 6) / w₄) 0) uMax

lemma printedOptimalControl₁_def (r : ZikaRates) (w₃ uMax : ℝ) :
    printedOptimalControl₁ r w₃ uMax = fun x lam ↦
      min (max ((lam 0 - lam 1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 / w₃) 0) uMax := by
  rfl

@[simp, grind =]
lemma printedOptimalControl₁_apply (r : ZikaRates) (w₃ uMax : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    printedOptimalControl₁ r w₃ uMax x lam =
      min (max ((lam 0 - lam 1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 / w₃) 0)
        uMax := by
  rfl

lemma printedOptimalControl₂_def (w₄ uMax : ℝ) :
    printedOptimalControl₂ w₄ uMax = fun x lam ↦
      min (max (-(lam 5 * x 5 + lam 6 * x 7 + lam 7 * x 6) / w₄) 0) uMax := by
  rfl

@[simp, grind =]
lemma printedOptimalControl₂_apply (w₄ uMax : ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) :
    printedOptimalControl₂ w₄ uMax x lam =
      min (max (-(lam 5 * x 5 + lam 6 * x 7 + lam 7 * x 6) / w₄) 0) uMax := by
  rfl

/-- Transmission-probability symmetry `brazilRates.βmh = brazilRates.βhm`. -/
theorem brazilRates_βmh_eq_βhm : brazilRates.βmh = brazilRates.βhm := by
  simp

/-- On `(brazilRates, brazilInit)` (`w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `uMax = 1 / 2`) with
`lam = (0, 1, 0, 0, 0, 0, 0, 1)`, the printed control pair
`(printedOptimalControl₁ ..., printedOptimalControl₂ ...)` evaluates to `(0, 0)` and does not
minimize `zikaHamiltonian` over `ControlBox (1 / 2)`. -/
theorem printedOptimalControl_not_isMinOn_hamiltonian_brazil :
    let lam : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![0, 1, 0, 0, 0, 0, 0, 1]
    let u_print : ℝ × ℝ :=
      (printedOptimalControl₁ brazilRates 100 (1 / 2) brazilInit lam,
        printedOptimalControl₂ 100 (1 / 2) brazilInit lam)
    u_print = (0, 0) ∧
      ¬ IsMinOn (zikaHamiltonian brazilRates 10 10 100 100 brazilInit lam)
          (ControlBox (1 / 2)) u_print := by
  intro lam u_print
  have hu_eq : u_print = (0, 0) := by
    dsimp only [u_print, lam]
    ext <;>
      simp only [printedOptimalControl₁_apply, printedOptimalControl₂_apply, totalWomen_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        brazilRates_φ, brazilRates_B, brazilRates_βmh,
        brazilInit_0, brazilInit_1, brazilInit_2, brazilInit_3, brazilInit_5, brazilInit_6,
        brazilInit_7] <;> norm_num
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq, isMinOn_zikaHamiltonian_iff brazilRates 10 10 (by norm_num) (by norm_num)
    (by norm_num) brazilInit lam (by rw [mem_controlBox_iff]; norm_num)]
  rintro ⟨_, h2⟩; dsimp only [lam] at h2
  simp only [optimalControl₂_apply, Matrix.cons_val,
    brazilInit_5, brazilInit_6, brazilInit_7] at h2; norm_num at h2

section DynamicalRefutationHelpers

private lemma mosquito_rhs_bounds_of_invariantBox
    {x lam : EuclideanSpace ℝ (Fin 8)} {u : ℝ × ℝ}
    (hx : x ∈ InvariantBox brazilRates brazilInit) (hu : u ∈ ControlBox (1 / 2))
    (hlam : ‖lam‖ < 1 / 20) :
    adjointField brazilRates 10 10 x u lam 5 ≤ -5 ∧
      adjointField brazilRates 10 10 x u lam 6 ≤ -5 ∧
      printedAdjointField6 brazilRates 10 x u lam ≤ -5 ∧
      adjointField brazilRates 10 10 x u lam 7 ≤ -5 := by
  have hNpos : 0 < totalWomen x :=
    ((mem_biologicalDomain_iff brazilRates x).mp
      (invariantBox_subset_biologicalDomain positiveRates_brazilRates
        brazilInit_mem_biologicalDomain hx)).2.1
  rcases (mem_invariantBox_iff brazilRates brazilInit x).mp hx with ⟨hnn, _, _, hK, _⟩
  rw [mem_controlBox_iff] at hu
  have h1N : 0 ≤ x 1 / totalWomen x ∧ x 1 / totalWomen x ≤ 1 :=
    ⟨div_nonneg (hnn 1) hNpos.le, (div_le_one hNpos).mpr (by
      rw [totalWomen_apply]; linarith [hnn 0, hnn 2, hnn 3])⟩
  have h0N : 0 ≤ x 0 / totalWomen x ∧ x 0 / totalWomen x ≤ 1 :=
    ⟨div_nonneg (hnn 0) hNpos.le, (div_le_one hNpos).mpr (by
      rw [totalWomen_apply]; linarith [hnn 1, hnn 2, hnn 3])⟩
  have h4K : 0 ≤ 1 - x 4 / brazilRates.K ∧ 1 - x 4 / brazilRates.K ≤ 1 :=
    ⟨by rw [brazilRates_K] at hK ⊢; linarith,
      by linarith [div_nonneg (hnn 4) positiveRates_brazilRates.K_pos.le]⟩
  have hl : ∀ i : Fin 8, -(1 / 20 : ℝ) ≤ lam i ∧ lam i ≤ 1 / 20 := fun i ↦ abs_le.mp <|
    (show |lam i| ≤ ‖lam‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le lam i).trans
      hlam.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [adjointField_apply_5, brazilRates_μb, brazilRates_B, brazilRates_βhm, brazilRates_μm]
    nlinarith [hl 4, hl 5, hl 6, h4K, h1N, hu.2]
  · rw [adjointField_apply_6, brazilRates_μb, brazilRates_ηm, brazilRates_μm]
    nlinarith [hl 4, hl 6, hl 7, h4K, hu.2]
  · rw [printedAdjointField6_apply, brazilRates_μb, brazilRates_ηm, brazilRates_μm]
    nlinarith [hl 4, hl 6, h4K, hu.2]
  · rw [adjointField_apply_7, brazilRates_φ, brazilRates_B, brazilRates_βmh, brazilRates_μb,
      brazilRates_μm]
    have hc : 0 ≤ (1 - u.1) * (459 / 1000) * 1 * (6 / 10) * (x 0 / totalWomen x) ∧
        (1 - u.1) * (459 / 1000) * 1 * (6 / 10) * (x 0 / totalWomen x) ≤ 1 := by
      have hu1_nn : 0 ≤ 1 - u.1 := by linarith [hu.1.2]
      exact ⟨by have := h0N.1; positivity, by nlinarith [hu.1.1, hu.1.2, h0N.1, h0N.2]⟩
    nlinarith [hl 0, hl 1, hl 4, hl 7, h4K, hc, hu.2]

private lemma integrableOn_adjointField_brazil
    {x lam : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → ℝ × ℝ}
    (hx_cont : ContinuousOn x (Icc 0 160)) (hx_N : ∀ t ∈ Icc 0 160, 0 < totalWomen (x t))
    (hlam_cont : ContinuousOn lam (Icc 0 160)) (hu : IsAdmissibleControl 160 (1 / 2) u) :
    IntegrableOn (fun s ↦ adjointField brazilRates 10 10 (x s) (u s) (lam s)) (Icc 0 160) := by
  rcases (isAdmissibleControl_iff 160 (1 / 2) u).mp hu with ⟨hu_m, hu_box⟩
  have hc_const : ∀ (w : ℝ) (u₀ : ℝ × ℝ),
      ContinuousOn (fun s ↦ adjointField brazilRates w w (x s) u₀ (lam s)) (Icc 0 160) :=
    fun w u₀ ↦ (continuousOn_adjointField brazilRates w w
      positiveRates_brazilRates.K_pos.ne').comp
      ((hx_cont.prodMk continuousOn_const).prodMk hlam_cont)
      fun s hs ↦ ⟨⟨(hx_N s hs).ne', trivial⟩, trivial⟩
  have smul_int : ∀ {a : ℝ → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 8)},
      AEStronglyMeasurable a (volume.restrict (Icc 0 160)) →
      (∀ᵐ s ∂volume.restrict (Icc 0 160), ‖a s‖ ≤ 1) → ContinuousOn g (Icc 0 160) →
      IntegrableOn (fun s ↦ a s • g s) (Icc 0 160) := fun ha_m ha_b hg ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (integrableOn_const (C := max C 0) (hs := measure_Icc_lt_top.ne)).mono'
      (ha_m.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ha_b, ae_restrict_mem measurableSet_Icc] with s has hs
    rw [norm_smul, ← one_mul (max C 0)]
    exact mul_le_mul has ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
  have hu1_b : ∀ᵐ s ∂volume.restrict (Icc 0 160), ‖(u s).1‖ ≤ 1 := hu_box.mono fun s hs ↦ by
    have h := ((mem_controlBox_iff (1 / 2) (u s)).mp hs).1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; linarith [h.2]
  have hu2_b : ∀ᵐ s ∂volume.restrict (Icc 0 160), ‖(u s).2‖ ≤ 1 := hu_box.mono fun s hs ↦ by
    have h := ((mem_controlBox_iff (1 / 2) (u s)).mp hs).2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; linarith [h.2]
  refine (((hc_const 10 (0, 0)).integrableOn_Icc.add
    (smul_int (continuous_fst.comp_aestronglyMeasurable hu_m) hu1_b
      ((hc_const 0 (1, 0)).sub (hc_const 0 (0, 0))))).add
    (smul_int (continuous_snd.comp_aestronglyMeasurable hu_m) hu2_b
      ((hc_const 0 (0, 1)).sub (hc_const 0 (0, 0))))).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.sub_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adjointField_apply_0,
      adjointField_apply_1, adjointField_apply_2, adjointField_apply_3, adjointField_apply_4,
      adjointField_apply_5, adjointField_apply_6, adjointField_apply_7] <;> ring

private lemma integrableOn_printedAdjointField6_brazil
    {x lam : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → ℝ × ℝ}
    (hx_cont : ContinuousOn x (Icc 0 160)) (hx_N : ∀ t ∈ Icc 0 160, 0 < totalWomen (x t))
    (hlam_cont : ContinuousOn lam (Icc 0 160)) (hu : IsAdmissibleControl 160 (1 / 2) u) :
    IntegrableOn (fun s ↦ printedAdjointField6 brazilRates 10 (x s) (u s) (lam s)) (Icc 0 160) := by
  have hadj6 : IntegrableOn
      (fun s ↦ adjointField brazilRates 10 10 (x s) (u s) (lam s) 6) (Icc 0 160) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).integrable_comp
      (integrableOn_adjointField_brazil hx_cont hx_N hlam_cont hu)
  have hdiff : ContinuousOn (fun s ↦ (lam s 7 - lam s 6) * brazilRates.ηm) (Icc 0 160) :=
    (((EuclideanSpace.proj 7).continuous.comp_continuousOn hlam_cont).sub
      ((EuclideanSpace.proj 6).continuous.comp_continuousOn hlam_cont)).mul continuousOn_const
  exact (hadj6.add hdiff.integrableOn_Icc).congr_fun
    (fun s _ ↦ by simp only [Pi.add_apply, adjointField_apply_6, printedAdjointField6_apply]; ring)
    measurableSet_Icc

private lemma pos_of_backward_integral_le_neg_five {g : ℝ → ℝ} {t : ℝ} (ht_lo : 0 ≤ t)
    (ht_lt : t < 160) (hg_int : IntegrableOn g (Icc 0 160))
    (hg_le : ∀ᵐ s ∂volume.restrict (Icc 0 160), s ∈ Icc t 160 → g s ≤ -5) :
    0 < -∫ s in t..160, g s := by
  have hsub : Icc t 160 ⊆ Icc 0 160 := Icc_subset_Icc_left ht_lo
  have hae : ∀ᵐ s ∂volume.restrict (Icc t 160), g s ≤ -5 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg_le,
      ae_restrict_mem measurableSet_Icc] with s hs hmem using hs hmem
  have hmono := intervalIntegral.integral_mono_ae_restrict ht_lt.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_lt.le).mpr (hg_int.mono_set hsub))
    intervalIntegrable_const hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

private lemma exists_left_nhds_norm_lt_twentieth {lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hlam_cont : ContinuousOn lam (Icc 0 160)) (hlam_tf : lam 160 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 160 ∧ ∀ s ∈ Icc (160 - δ) 160, ‖lam s‖ < 1 / 20 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hlam_cont 160 (by norm_num)) (1 / 20) (by norm_num)
  refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀_pos) zero_lt_one,
    (min_le_right _ _).trans (by norm_num), fun s hs ↦ ?_⟩
  have hdist : dist s 160 < δ₀ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2]), neg_sub]
    linarith [hs.1, min_le_left (δ₀ / 2) 1]
  simpa only [hlam_tf, dist_zero_right] using
    hδ₀ ⟨by linarith [hs.1, min_le_right (δ₀ / 2) 1], hs.2⟩ hdist

end DynamicalRefutationHelpers

/-- **Dynamical incompatibility of the printed mosquito costate and control formulas on the
Brazil optimal control problem**: along every optimal control-trajectory pair `(u_star, x_star)`
for `brazilRates`, `brazilInit`, `w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `tf = 160`, and `uMax = 1 / 2`,
no continuous costate `lam : ℝ → EuclideanSpace ℝ (Fin 8)` on `[0, 160]` can simultaneously satisfy
the terminal condition `lam 160 = 0`, the printed adult-mosquito costate integral equations
(`adjointField ... 5`, `printedAdjointField6`, `adjointField ... 7`), and
`printedOptimalControl₂` almost everywhere on `[0, 160]`. -/
theorem printed_theorem1_refuted_on_brazil_optimal_control
    {u_star : ℝ → ℝ × ℝ} {x_star : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hu_star : IsAdmissibleControl 160 (1 / 2) u_star)
    (hx_star : IsStateTrajectory brazilRates 160 brazilInit u_star x_star)
    (h_opt : ∀ (u : ℝ → ℝ × ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8)),
      IsAdmissibleControl 160 (1 / 2) u → IsStateTrajectory brazilRates 160 brazilInit u x →
      objectiveFunctional 10 10 100 100 160 x_star u_star ≤
        objectiveFunctional 10 10 100 100 160 x u) :
    ¬ ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
        ContinuousOn lam (Icc 0 160) ∧
        lam 160 = 0 ∧
        (∀ t ∈ Icc 0 160,
          lam t 5 =
            -∫ s in t..160, adjointField brazilRates 10 10 (x_star s) (u_star s) (lam s) 5) ∧
        (∀ t ∈ Icc 0 160,
          lam t 6 =
            -∫ s in t..160, printedAdjointField6 brazilRates 10 (x_star s) (u_star s) (lam s)) ∧
        (∀ t ∈ Icc 0 160,
          lam t 7 =
            -∫ s in t..160, adjointField brazilRates 10 10 (x_star s) (u_star s) (lam s) 7) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 160),
          (u_star t).2 = printedOptimalControl₂ 100 (1 / 2) (x_star t) (lam t)) := by
  rintro ⟨lam_p, hlp_cont, hlp_tf, hlp5_int, hlp6_int, hlp7_int, hu_print_ae⟩
  have htf : (0 : ℝ) < 160 := by norm_num
  have huMax0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have huMax1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨lam_t, hlt_ac, hlt_tf, hlt_int, _, _, hu_true_ae⟩ :=
    pontryagin_necessary_conditions positiveRates_brazilRates (by norm_num) (by norm_num)
      htf huMax0 huMax1 brazilInit_mem_biologicalDomain hu_star hx_star h_opt
  have hlt_cont : ContinuousOn lam_t (Icc 0 160) := by
    simpa only [uIcc_of_le htf.le] using hlt_ac.continuousOn'
  rcases (isStateTrajectory_iff brazilRates 160 brazilInit u_star x_star).mp hx_star with
    ⟨hx_ac, _, hx_N, _⟩
  have hx_cont : ContinuousOn x_star (Icc 0 160) := by
    simpa only [uIcc_of_le htf.le] using hx_ac.continuousOn'
  have hx_box := isStateTrajectory_mem_invariantBox positiveRates_brazilRates htf.le huMax0 huMax1
    brazilInit_mem_biologicalDomain hu_star hx_star
  have hx_pos : ∀ i ∈ ({5, 6, 7} : Set (Fin 8)), ∀ t ∈ Icc (0 : ℝ) 160, 0 < x_star t i := by
    rintro i (rfl | rfl | rfl)
    · exact stateTrajectory_coord_pos_of_init_pos positiveRates_brazilRates htf.le huMax0 huMax1
        brazilInit_mem_biologicalDomain hu_star hx_star (by simp [brazilInit_5])
    · exact stateTrajectory_coord_pos_of_init_pos positiveRates_brazilRates htf.le huMax0 huMax1
        brazilInit_mem_biologicalDomain hu_star hx_star (by simp [brazilInit_6])
    · exact stateTrajectory_coord_pos_of_init_pos positiveRates_brazilRates htf.le huMax0 huMax1
        brazilInit_mem_biologicalDomain hu_star hx_star (by simp [brazilInit_7])
  have hlt_vec := integrableOn_adjointField_brazil hx_cont hx_N hlt_cont hu_star
  have hlp_vec := integrableOn_adjointField_brazil hx_cont hx_N hlp_cont hu_star
  have hp6_int := integrableOn_printedAdjointField6_brazil hx_cont hx_N hlp_cont hu_star
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_norm⟩ := exists_left_nhds_norm_lt_twentieth hlt_cont hlt_tf
  obtain ⟨δ₂, hδ₂_pos, _, hδ₂_norm⟩ := exists_left_nhds_norm_lt_twentieth hlp_cont hlp_tf
  set η : ℝ := min δ₁ δ₂
  have hη_pos : 0 < η := lt_min hδ₁_pos hδ₂_pos
  have hη_le₁ : η ≤ δ₁ := min_le_left _ _
  have hη_le₂ : η ≤ δ₂ := min_le_right _ _
  have hη_le : η ≤ 160 := hη_le₁.trans hδ₁_le
  have hu_box_ae := ((isAdmissibleControl_iff 160 (1 / 2) u_star).mp hu_star).2
  have hlt_coord : ∀ (i : Fin 8), ∀ t ∈ Icc (0 : ℝ) 160,
      lam_t t i =
        -∫ s in t..160, adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_t s) i :=
    fun i t ht ↦ by
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hlt_vec.mono_set (Icc_subset_Icc_left ht.1))
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (hlt_int t ht)
      rwa [map_neg, ← (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hi] at hproj
  have hlt_pos : ∀ t ∈ Ioo (160 - η) 160,
      0 < lam_t t 5 ∧ 0 < lam_t t 6 ∧ 0 < lam_t t 7 := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hbd : ∀ᵐ s ∂volume.restrict (Icc 0 160), s ∈ Icc t 160 →
        adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_t s) 5 ≤ -5 ∧
        adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_t s) 6 ≤ -5 ∧
        adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_t s) 7 ≤ -5 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_box_ae] with s hs_mem hus hs_t
      have hm := mosquito_rhs_bounds_of_invariantBox (hx_box s hs_mem) hus
        (hδ₁_norm s ⟨by linarith [ht.1, hs_t.1], hs_t.2⟩)
      exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
    exact ⟨hlt_coord 5 t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2
        ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 8)).integrable_comp hlt_vec)
        (hbd.mono fun _ h hs ↦ (h hs).1),
      hlt_coord 6 t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2
        ((EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).integrable_comp hlt_vec)
        (hbd.mono fun _ h hs ↦ (h hs).2.1),
      hlt_coord 7 t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2
        ((EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).integrable_comp hlt_vec)
        (hbd.mono fun _ h hs ↦ (h hs).2.2)⟩
  have hlp_pos : ∀ t ∈ Ioo (160 - η) 160,
      0 < lam_p t 5 ∧ 0 < lam_p t 6 ∧ 0 < lam_p t 7 := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hbd : ∀ᵐ s ∂volume.restrict (Icc 0 160), s ∈ Icc t 160 →
        adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_p s) 5 ≤ -5 ∧
        printedAdjointField6 brazilRates 10 (x_star s) (u_star s) (lam_p s) ≤ -5 ∧
        adjointField brazilRates 10 10 (x_star s) (u_star s) (lam_p s) 7 ≤ -5 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_box_ae] with s hs_mem hus hs_t
      have hm := mosquito_rhs_bounds_of_invariantBox (hx_box s hs_mem) hus
        (hδ₂_norm s ⟨by linarith [ht.1, hs_t.1], hs_t.2⟩)
      exact ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
    exact ⟨hlp5_int t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2
        ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 8)).integrable_comp hlp_vec)
        (hbd.mono fun _ h hs ↦ (h hs).1),
      hlp6_int t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2 hp6_int
        (hbd.mono fun _ h hs ↦ (h hs).2.1),
      hlp7_int t ⟨ht0, ht.2.le⟩ ▸ pos_of_backward_integral_le_neg_five ht0 ht.2
        ((EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).integrable_comp hlp_vec)
        (hbd.mono fun _ h hs ↦ (h hs).2.2)⟩
  have hsub_Ioo : Ioo (160 - η) 160 ⊆ Icc (0 : ℝ) 160 := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have hfalse_ae : ∀ᵐ t ∂volume.restrict (Ioo (160 - η) 160), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hu_true_ae,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hu_print_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht_true ht_print ht_mem
    have htIcc := hsub_Ioo ht_mem
    obtain ⟨hlt5, hlt6, hlt7⟩ := hlt_pos t ht_mem
    obtain ⟨hlp5, hlp6, hlp7⟩ := hlp_pos t ht_mem
    have h5 := hx_pos 5 (by simp) t htIcc
    have h6 := hx_pos 6 (by simp) t htIcc
    have h7 := hx_pos 7 (by simp) t htIcc
    have hnum_t : 0 <
        (lam_t t 5 * x_star t 5 + lam_t t 6 * x_star t 6 + lam_t t 7 * x_star t 7) /
          (2 * 100) := by positivity
    have hu2_pos : 0 < (u_star t).2 := by
      rw [ht_true.2, optimalControl₂_apply, max_eq_left hnum_t.le]
      exact lt_min hnum_t (by norm_num)
    have hnum_p :
        -(lam_p t 5 * x_star t 5 + lam_p t 6 * x_star t 7 + lam_p t 7 * x_star t 6) / 100 ≤ 0 := by
      have : 0 < lam_p t 5 * x_star t 5 + lam_p t 6 * x_star t 7 + lam_p t 7 * x_star t 6 := by
        positivity
      linarith
    have hu2_zero : (u_star t).2 = 0 := by
      rw [ht_print, printedOptimalControl₂_apply, max_eq_right hnum_p, min_eq_left (by norm_num)]
    linarith
  have hvol_zero : volume (Ioo (160 - η) 160) = 0 := by
    have hzero : (volume.restrict (Ioo (160 - η) 160)) Set.univ = 0 := by
      simpa using ae_iff.mp hfalse_ae
    rwa [Measure.restrict_apply_univ] at hzero
  rw [Real.volume_Ioo] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 160 - (160 - η) by linarith)).ne' hvol_zero

end Papers.arxiv_2411_05843

end
