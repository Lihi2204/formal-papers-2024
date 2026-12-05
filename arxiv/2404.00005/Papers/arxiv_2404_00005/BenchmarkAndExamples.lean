/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_00005.ConvergenceRate

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Section 3 Benchmark Function, Communication-Free Baseline, and Domain Witness

Formalization of the one-dimensional non-convex benchmark objective from Section 3, the
communication-free backtracking gradient descent baseline from
Section 3.2, and a non-degenerate multi-agent Euclidean witness
satisfying all smoothness, simplex-mass, and step-size hypotheses of the SBGD algorithm.

## Main declarations

* `benchmarkObjective`, `benchmarkGrad`, `hasDerivAt_benchmarkObjective`,
  `benchmarkObjective_lower_bound`, `benchmarkObjective_upper_bound`: the one-dimensional test
  objective `F(x) = exp(sin(2 x²)) + (1 / 10) (x - π / 2)` on `[-3, 3]`, its exact derivative,
  and uniform bounds on `[-3, 3]`.
* `noCommStep`, `noCommRun`, `noCommStep_apply_le`, `noCommRun_apply_le`: the communication-free
  backtracking gradient descent baseline (`m_i^n ≡ 1 / J`, `ψ_q(m̃_i^n) ≡ 1`) and per-agent
  monotone objective decrease for `L`-smooth objectives.
* `witnessObjective`, `witnessInitPos`, `hasLipschitzGrad_witnessObjective`,
  `witnessInitPos_injective`, `isSimplexMass_witness`, `witnessObjective_sbgdRun_zero_pos`,
  `witnessObjective_sbgdRun_one_le`: joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
  three distinct active agents at non-stationary positions.

## Source correspondence

From `Thesis.tex` (`arXiv:2404.00005`), Section 3:

* Section 3: `benchmarkObjective`, `benchmarkGrad`,
  `hasDerivAt_benchmarkObjective`, `benchmarkObjective_lower_bound`,
  `benchmarkObjective_upper_bound`.
* Section 3.2: `noCommStep`, `noCommRun`, `noCommStep_apply_le`,
  `noCommRun_apply_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

section Section3Benchmark

/-- One-dimensional non-convex benchmark objective
`F(x) = exp(sin(2 x²)) + (1 / 10) (x - π / 2)` from Section 3. -/
def benchmarkObjective (x : ℝ) : ℝ :=
  Real.exp (Real.sin (2 * x ^ 2)) + (1 / 10 : ℝ) * (x - Real.pi / 2)

/-- Defining formula for `benchmarkObjective`. -/
theorem benchmarkObjective_def :
    benchmarkObjective =
      fun x : ℝ ↦ Real.exp (Real.sin (2 * x ^ 2)) + (1 / 10 : ℝ) * (x - Real.pi / 2) := by
  unfold benchmarkObjective
  rfl

/-- Evaluation lemma for `benchmarkObjective`. -/
@[simp]
theorem benchmarkObjective_apply (x : ℝ) :
    benchmarkObjective x = Real.exp (Real.sin (2 * x ^ 2)) + (1 / 10 : ℝ) * (x - Real.pi / 2) := by
  unfold benchmarkObjective
  rfl

/-- Exact derivative `F'(x) = exp(sin(2 x²)) cos(2 x²) (4 x) + 1 / 10` of
`benchmarkObjective`. -/
def benchmarkGrad (x : ℝ) : ℝ :=
  Real.exp (Real.sin (2 * x ^ 2)) * Real.cos (2 * x ^ 2) * (4 * x) + 1 / 10

/-- Defining formula for `benchmarkGrad`. -/
theorem benchmarkGrad_def :
    benchmarkGrad =
      fun x : ℝ ↦ Real.exp (Real.sin (2 * x ^ 2)) * Real.cos (2 * x ^ 2) * (4 * x) + 1 / 10 := by
  unfold benchmarkGrad
  rfl

/-- Evaluation lemma for `benchmarkGrad`. -/
@[simp]
theorem benchmarkGrad_apply (x : ℝ) :
    benchmarkGrad x =
      Real.exp (Real.sin (2 * x ^ 2)) * Real.cos (2 * x ^ 2) * (4 * x) + 1 / 10 := by
  unfold benchmarkGrad
  rfl

/-- `benchmarkObjective` has derivative `benchmarkGrad x` at every `x : ℝ`. -/
theorem hasDerivAt_benchmarkObjective (x : ℝ) :
    HasDerivAt benchmarkObjective (benchmarkGrad x) x := by
  rw [benchmarkObjective_def, benchmarkGrad_apply]
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have hinner : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x := by
    have hmul := hpow.const_mul 2
    have hd : 2 * (2 * x ^ (2 - 1)) = 4 * x := by ring
    exact hd ▸ hmul
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y ^ 2)) (Real.cos (2 * x ^ 2) * (4 * x)) x :=
    hinner.sin
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (Real.sin (2 * y ^ 2)))
      (Real.exp (Real.sin (2 * x ^ 2)) * (Real.cos (2 * x ^ 2) * (4 * x))) x :=
    hsin.exp
  have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 10 : ℝ) * (y - Real.pi / 2)) (1 / 10 : ℝ) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (Real.pi / 2)).const_mul (1 / 10 : ℝ)
  have hsum := hexp.add hlin
  have htot :
      Real.exp (Real.sin (2 * x ^ 2)) * (Real.cos (2 * x ^ 2) * (4 * x)) + 1 / 10 =
        Real.exp (Real.sin (2 * x ^ 2)) * Real.cos (2 * x ^ 2) * (4 * x) + 1 / 10 := by
    ring
  exact htot ▸ hsum

/-- Uniform lower bound `exp(-1) - 1 ≤ benchmarkObjective x` on `[-3, 3]`. -/
theorem benchmarkObjective_lower_bound (x : ℝ) (hx : x ∈ Set.Icc (-3 : ℝ) 3) :
    Real.exp (-1) - 1 ≤ benchmarkObjective x := by
  simp only [benchmarkObjective_apply]
  have hexp : Real.exp (-1) ≤ Real.exp (Real.sin (2 * x ^ 2)) :=
    Real.exp_le_exp.2 (Real.neg_one_le_sin (2 * x ^ 2))
  have hx0 : -3 ≤ x := hx.1
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith

/-- Uniform upper bound `benchmarkObjective x ≤ exp(1) + 1` on `[-3, 3]`. -/
theorem benchmarkObjective_upper_bound (x : ℝ) (hx : x ∈ Set.Icc (-3 : ℝ) 3) :
    benchmarkObjective x ≤ Real.exp 1 + 1 := by
  simp only [benchmarkObjective_apply]
  have hexp : Real.exp (Real.sin (2 * x ^ 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (Real.sin_le_one (2 * x ^ 2))
  have hx1 : x ≤ 3 := hx.2
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

end Section3Benchmark

section CommunicationFreeBaseline

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- One step of the communication-free backtracking gradient descent baseline from Section 3.2,
where masses remain constant and `ψ_q(m̃_i^n) ≡ 1`. -/
def noCommStep (F : E → ℝ) (g : E → E) (L γ lam : ℝ) (x : ι → E) : ι → E :=
  fun i ↦ x i - backtrackingStepSize F g (defaultInitStep L lam 1 1) γ lam (x i) • g (x i)

/-- Defining formula for `noCommStep`. -/
theorem noCommStep_def (F : E → ℝ) (g : E → E) (L γ lam : ℝ) :
    noCommStep (ι := ι) F g L γ lam =
      fun x i ↦
        x i - backtrackingStepSize F g (defaultInitStep L lam 1 1) γ lam (x i) • g (x i) := by
  unfold noCommStep
  rfl

/-- Evaluation lemma for `noCommStep`. -/
@[simp]
theorem noCommStep_apply (F : E → ℝ) (g : E → E) (L γ lam : ℝ) (x : ι → E) (i : ι) :
    noCommStep F g L γ lam x i =
      x i - backtrackingStepSize F g (defaultInitStep L lam 1 1) γ lam (x i) • g (x i) := by
  unfold noCommStep
  rfl

/-- Multi-step trajectory `n ↦ x^n` of the communication-free backtracking gradient descent
baseline from Section 3.2. -/
def noCommRun (F : E → ℝ) (g : E → E) (L γ lam : ℝ) (x₀ : ι → E) : ℕ → ι → E
  | 0 => x₀
  | n + 1 => noCommStep F g L γ lam (noCommRun F g L γ lam x₀ n)

/-- Initial positions of `noCommRun` at `n = 0`. -/
@[simp]
theorem noCommRun_zero (F : E → ℝ) (g : E → E) (L γ lam : ℝ) (x₀ : ι → E) :
    noCommRun F g L γ lam x₀ 0 = x₀ := by
  unfold noCommRun
  rfl

/-- Recurrence relation for `noCommRun` at `n + 1`. -/
@[simp]
theorem noCommRun_succ (F : E → ℝ) (g : E → E) (L γ lam : ℝ) (x₀ : ι → E) (n : ℕ) :
    noCommRun F g L γ lam x₀ (n + 1) =
      noCommStep F g L γ lam (noCommRun F g L γ lam x₀ n) := by
  rw [noCommRun]

/-- In one step of `noCommStep` on an `L`-smooth objective (`0 < L`, `0 < γ < 1`, `0 < lam < 1`),
every agent's objective value is non-increasing: `F(x_i^{n+1}) ≤ F(x_i^n)`. -/
theorem noCommStep_apply_le {L γ lam : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (x : ι → E) (i : ι) :
    F (noCommStep F g L γ lam x i) ≤ F (x i) := by
  simp only [noCommStep_apply]
  have harm := backtrackingStepSize_defaultInit_armijo hsmooth hL hγ0 hγ1 hlam0 hlam1
    zero_le_one zero_le_one le_rfl (x i)
  rw [stepModulation_one, mul_one, isArmijoStep_iff] at harm
  have hh_pos : 0 < backtrackingStepSize F g (defaultInitStep L lam 1 1) γ lam (x i) := by
    refine backtrackingStepSize_pos F g ?_ hγ0 lam (x i)
    rw [defaultInitStep_def, stepModulation_one, mul_one]
    exact mul_pos (div_pos two_pos hL) (sub_pos.2 hlam1)
  have hdec : 0 ≤ lam * backtrackingStepSize F g (defaultInitStep L lam 1 1) γ lam (x i) *
      ‖g (x i)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hlam0.le hh_pos.le) (sq_nonneg _)
  linarith

/-- Along any communication-free backtracking trajectory `noCommRun`, every agent's objective
value stays bounded above by its initial value: `F(x_i^n) ≤ F(x_i^0)`. -/
theorem noCommRun_apply_le {L γ lam : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (x₀ : ι → E) (n : ℕ) (i : ι) :
    F (noCommRun F g L γ lam x₀ n i) ≤ F (x₀ i) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [noCommRun_succ]
    exact (noCommStep_apply_le hsmooth hL hγ0 hγ1 hlam0 hlam1 _ i).trans ih

end CommunicationFreeBaseline

section DomainWitness

/-- Smooth quadratic objective `F(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` used as a
non-degenerate domain witness. -/
def witnessObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Defining formula for `witnessObjective`. -/
theorem witnessObjective_def :
    witnessObjective = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  unfold witnessObjective
  rfl

/-- Evaluation lemma for `witnessObjective`. -/
@[simp]
theorem witnessObjective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObjective x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  unfold witnessObjective
  rfl

/-- `witnessObjective` has `1`-Lipschitz gradient `id` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasLipschitzGrad_witnessObjective :
    TauCeti.HasLipschitzGrad 1 witnessObjective id := by
  have heq : witnessObjective = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := by
    ext x
    simp only [witnessObjective_apply]
    ring
  rw [heq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- Three distinct non-zero initial positions `{(1, 0), (0, 2), (-1, 1)}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessInitPos : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[(1 : ℝ), 0]
  | 1 => !₂[(0 : ℝ), 2]
  | 2 => !₂[(-1 : ℝ), 1]

/-- All three initial witness positions in `EuclideanSpace ℝ (Fin 2)` are pairwise distinct. -/
theorem witnessInitPos_injective : Function.Injective witnessInitPos := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    norm_num [witnessInitPos] at h0)

/-- The uniform initial mass distribution over `Fin 3` satisfies `IsSimplexMass`. -/
theorem isSimplexMass_witness : IsSimplexMass (uniformMass (Fin 3)) :=
  isSimplexMass_uniformMass

/-- Every initial agent in the witness swarm starts at a strictly positive objective value
`0 < witnessObjective ((sbgdRun ... 0).pos i)`. -/
theorem witnessObjective_sbgdRun_zero_pos (i : Fin 3) :
    0 < witnessObjective
      ((sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0).pos i) := by
  rw [sbgdRun_zero, Swarm.init_pos]
  simp only [witnessObjective_apply]
  fin_cases i
  · have hne : witnessInitPos 0 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      norm_num [witnessInitPos] at hc
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hne))
  · have hne : witnessInitPos 1 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      norm_num [witnessInitPos] at hc
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hne))
  · have hne : witnessInitPos 2 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      norm_num [witnessInitPos] at hc
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hne))

/-- Every iterate of the witness SBGD run preserves `IsSimplexMass`. -/
theorem isSimplexMass_witness_sbgdRun (n : ℕ) :
    IsSimplexMass
      (sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n).mass :=
  isSimplexMass_sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n

/-- After one SBGD step on the witness system, every agent's objective value is bounded above by
its initial objective value. -/
theorem witnessObjective_sbgdRun_one_le (i : Fin 3) :
    let run := sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos
    witnessObjective ((run 1).pos i) ≤ witnessObjective ((run 0).pos i) := by
  intro run
  dsimp only [run]
  rw [sbgdRun_succ]
  exact sbgdStep_apply_le hasLipschitzGrad_witnessObjective zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_lt_one zero_lt_one _
    (isSimplexMass_sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0) i

/-- `witnessObjective` satisfies the global Polyak–Łojasiewicz inequality (`μ = 2`) at `0` on
`Set.univ`. -/
theorem hasPolyakLojasiewiczOn_witnessObjective :
    HasPolyakLojasiewiczOn witnessObjective id 0 2 Set.univ := by
  rw [hasPolyakLojasiewiczOn_iff]
  intro x _
  simp only [witnessObjective_apply, norm_zero, id_eq]
  linarith [sq_nonneg ‖x‖]

/-- **Joint non-vacuity for Proposition 5.2:** the 3-agent witness on
`EuclideanSpace ℝ (Fin 2)` satisfies all hypotheses of `sbgd_tsum_min_grad_sq_lt` with strictly
positive initial gradient term `0 < stepGradTerm ... 0`. -/
theorem witness_prop52_strict_tsum_bound :
    let M := fMax witnessObjective witnessInitPos (uniformMass (Fin 3))
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass)
    0 < stepGradTerm witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0 ∧
    ∑' n : ℕ,
      (stepGradTerm witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n) ^ 2 <
      bandConstant 1 (1 / 2) (1 / 2) M *
        sbgdMinVal witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0 := by
  intro M
  have hlower : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ witnessObjective x := fun x ↦ by
    simp only [witnessObjective_apply]
    positivity
  have hpos_i : ∀ i : Fin 3, 0 < ‖witnessInitPos i‖ := fun i ↦ by
    have hobj := witnessObjective_sbgdRun_zero_pos i
    rw [sbgdRun_zero, Swarm.init_pos, witnessObjective_apply] at hobj
    have hsq : 0 < ‖witnessInitPos i‖ ^ 2 := by linarith
    by_contra hle
    have h0 : ‖witnessInitPos i‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    rw [h0] at hsq
    norm_num at hsq
  have hpos_run0 : ∀ i : Fin 3, 0 <
      ‖(sbgdRun witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0).pos i‖ :=
    fun i ↦ by rw [sbgdRun_zero, Swarm.init_pos]; exact hpos_i i
  have hgrad0 : 0 <
      stepGradTerm witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos 0 := by
    rw [stepGradTerm_def, sbgdMaxMassPos_def, sbgdMinPos_def]
    simp only [id_eq, lt_min_iff]
    exact ⟨hpos_run0 _, hpos_run0 _, mul_pos (hpos_run0 _) (hpos_run0 _)⟩
  refine ⟨hgrad0, ?_⟩
  have hlt := sbgd_tsum_min_grad_sq_lt hasLipschitzGrad_witnessObjective zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlower witnessInitPos
    (sub_zero _).le ⟨0, hgrad0⟩
  simpa only [sub_zero] using hlt

/-- **Joint non-vacuity for Theorem 5.3:** the 3-agent witness trajectory on
`EuclideanSpace ℝ (Fin 2)` stays inside `Metric.closedBall 0 3` (compact), has unique stationary
point `0`, and converges in norm to `0`. -/
theorem witness_thm53_full_convergence :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) ∧
    (∀ n : ℕ,
      sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) ∧
    Filter.Tendsto (sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos)
      Filter.atTop (nhds 0) := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :=
    isCompact_closedBall 0 3
  have hfMax_le : fMax witnessObjective witnessInitPos (uniformMass (Fin 3))
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) ≤ 9 / 2 := by
    obtain ⟨j, _, hj⟩ := exists_active_eq_fMax witnessObjective witnessInitPos (uniformMass (Fin 3))
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass)
    rw [← hj]
    fin_cases j
    · change witnessObjective (witnessInitPos 0) ≤ 9 / 2
      rw [witnessObjective_apply]
      have hnorm : ‖witnessInitPos 0‖ ^ 2 = 1 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessInitPos]
      linarith
    · change witnessObjective (witnessInitPos 1) ≤ 9 / 2
      rw [witnessObjective_apply]
      have hnorm : ‖witnessInitPos 1‖ ^ 2 = 4 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessInitPos]
        norm_num
      linarith
    · change witnessObjective (witnessInitPos 2) ≤ 9 / 2
      rw [witnessObjective_apply]
      have hnorm : ‖witnessInitPos 2‖ ^ 2 = 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witnessInitPos]
        norm_num
      linarith
  have hmem : ∀ n : ℕ,
      sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hval_le : witnessObjective
        (sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n) ≤
        9 / 2 := by
      rw [sbgdMinPos_def]
      exact (sbgdRun_apply_le_fMax_init hasLipschitzGrad_witnessObjective zero_lt_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one
        witnessInitPos n (chosenMinIdx_mass_pos witnessObjective _ _)).trans hfMax_le
    rw [witnessObjective_apply] at hval_le
    have hsq : ‖sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one
        witnessInitPos n‖ ^ 2 ≤ 3 ^ 2 := by linarith
    nlinarith [norm_nonneg
      (sbgdMinPos witnessObjective id 1 (1 / 2) (1 / 2) 1 1 zero_lt_one witnessInitPos n)]
  have huniq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
      id x = 0 → id y = 0 → witnessObjective x = witnessObjective y → x = y := by
    intro x _ y _ hx hy _
    exact hx.trans hy.symm
  obtain ⟨xStar, _, hxStar0, htend⟩ := sbgdMinPos_tendsto_of_distinct_critical_values
    hasLipschitzGrad_witnessObjective zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_lt_one zero_lt_one witnessInitPos hK hmem huniq
  have hx0 : xStar = 0 := hxStar0
  rw [hx0] at htend
  exact ⟨hK, hmem, htend⟩

/-- **Joint non-vacuity for Theorem 5.4 (`β = 2`):** on `witnessObjective`, the Polyak–Łojasiewicz
contraction factor `1 - 2 μ γ λ (1 - λ) / L` equals `1 / 2 ∈ (0, 1)`. -/
theorem witness_thm54_pl_contraction :
    0 < 1 - 2 * (2 : ℝ) * (1 / 2) * (1 / 2) * (1 - 1 / 2) / 1 ∧
    1 - 2 * (2 : ℝ) * (1 / 2) * (1 / 2) * (1 - 1 / 2) / 1 < 1 := by
  have hex : ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      witnessObjective 0 < witnessObjective x := by
    refine ⟨witnessInitPos 0, Set.mem_univ _, ?_⟩
    have h := witnessObjective_sbgdRun_zero_pos 0
    rw [sbgdRun_zero, Swarm.init_pos] at h
    simpa [witnessObjective_apply] using h
  exact pl_contraction_factor_bounds hasLipschitzGrad_witnessObjective zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hasPolyakLojasiewiczOn_witnessObjective
    (fun y ↦ by simp [witnessObjective_apply]) hex

end DomainWitness

end Papers.arxiv_2404_00005
