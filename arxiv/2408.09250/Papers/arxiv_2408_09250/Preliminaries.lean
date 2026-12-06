module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Preliminaries for Satellite Constellation Spare Strategy (`arxiv-2408.09250`)

Formalizes Section 2 (plus the indirect-resupply RAAN alignment period formulas from Section 4)
of Seungyeop Han, Takumi Noro, and Koki Ho, *Analysis and Design of Satellite Constellation Spare
Strategy Using Markov Chain* (`arXiv:2408.09250v1`,
`AAStemplatev2_0_6.tex`).

## Main declarations

* **Orbital mechanics and RAAN drift**:
  `Papers.«arxiv-2408.09250».raanDrift`, `Papers.«arxiv-2408.09250».keplerMeanMotion`,
  `Papers.«arxiv-2408.09250».raanDriftKepler`,
  `Papers.«arxiv-2408.09250».raanDriftKepler_ne_of_ne`,
  `Papers.«arxiv-2408.09250».raanAlignmentPeriod`,
  `Papers.«arxiv-2408.09250».raanAlignmentPeriod_pos`,
  `Papers.«arxiv-2408.09250».raanAlignmentPeriod_sync`.
* **Poisson failure distribution and failure transition matrix**:
  `Papers.«arxiv-2408.09250».failureRate`, `Papers.«arxiv-2408.09250».failureProb`,
  `Papers.«arxiv-2408.09250».failureProb_eq_poissonMeasure`,
  `Papers.«arxiv-2408.09250».hasSum_failureProb`,
  `Papers.«arxiv-2408.09250».sum_failureProb_range_lt_one`,
  `Papers.«arxiv-2408.09250».failureMatrix`,
  `Papers.«arxiv-2408.09250».failureMatrix_mem_colStochastic`,
  `Papers.«arxiv-2408.09250».failureMatrix_lower_triangular`,
  `Papers.«arxiv-2408.09250».failureMatrix_bottom_pos`,
  `Papers.«arxiv-2408.09250».failureMatrix_step_down_pos`,
  `Papers.«arxiv-2408.09250».failureMatrix_pow_sub_pos`,
  `Papers.«arxiv-2408.09250».failureMatrix_pow_bottom_pos`,
  `Papers.«arxiv-2408.09250».failureMatrix_diag_le_exp`,
  `Papers.«arxiv-2408.09250».continuous_failureMatrix`,
  `Papers.«arxiv-2408.09250».printedFailureBottomEntry`,
  `Papers.«arxiv-2408.09250».printedFailureCol_sum_lt_one`.
* **Shifted exponential lead-time distribution**:
  `Papers.«arxiv-2408.09250».shiftedExpDensity`,
  `Papers.«arxiv-2408.09250».shiftedExpMeasure`,
  `Papers.«arxiv-2408.09250».leadTimeProb`,
  `Papers.«arxiv-2408.09250».leadTimeProb_eq_measureReal`,
  `Papers.«arxiv-2408.09250».leadTimeProb_eq_intervalIntegral`,
  `Papers.«arxiv-2408.09250».hasSum_leadTimeProb_one`,
  `Papers.«arxiv-2408.09250».leadTimeTailProb`,
  `Papers.«arxiv-2408.09250».leadTimeTailProb_of_lt`,
  `Papers.«arxiv-2408.09250».leadTimeTailProb_of_ge`,
  `Papers.«arxiv-2408.09250».printedLeadTimeProb`,
  `Papers.«arxiv-2408.09250».printedLeadTimeProb_lt_integral`,
  `Papers.«arxiv-2408.09250».printedLeadTimeProb_tsum_lt_one`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`):
  * Eq. (1) (lines 74–77), Eq. (31) (line 407), Eq. (40) (line 458):
    `raanDrift`, `keplerMeanMotion`, `raanDriftKepler`, `raanAlignmentPeriod`.
  * Eq. (11) (lines 193–200), Eq. (12) (lines 214–227):
    `failureRate`, `failureProb`, `failureMatrix`.
  * Section 2.5.2 (lines 229–249): `shiftedExpDensity`, `shiftedExpMeasure`, `leadTimeProb`,
    `leadTimeTailProb`.

-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2408_09250

section OrbitalMechanics

/-- Secular RAAN drift rate `dΩ / dt = -(3 * n * R_earth ^ 2 * J_2) / (2 * a ^ 2) * cos inc`
for mean motion `n`, semi-major axis `a`, planetary radius `R_earth`, second zonal harmonic `J_2`,
and inclination `inc`. -/
noncomputable def raanDrift (n a R_earth J_2 inc : ℝ) : ℝ :=
  -(3 * n * R_earth ^ 2 * J_2) / (2 * a ^ 2) * Real.cos inc

/-- Definitional equality for `raanDrift`. -/
theorem raanDrift_def :
    raanDrift = fun n a R_earth J_2 inc : ℝ ↦
      -(3 * n * R_earth ^ 2 * J_2) / (2 * a ^ 2) * Real.cos inc := by
  rfl

/-- Evaluation formula for `raanDrift`. -/
@[simp, grind =]
theorem raanDrift_apply (n a R_earth J_2 inc : ℝ) :
    raanDrift n a R_earth J_2 inc =
      -(3 * n * R_earth ^ 2 * J_2) / (2 * a ^ 2) * Real.cos inc := by
  rfl

/-- Keplerian mean motion `sqrt (mu_earth / a ^ 3)` for gravitational parameter `mu_earth` and
semi-major axis `a`. -/
noncomputable def keplerMeanMotion (mu_earth a : ℝ) : ℝ :=
  Real.sqrt (mu_earth / a ^ 3)

/-- Definitional equality for `keplerMeanMotion`. -/
theorem keplerMeanMotion_def :
    keplerMeanMotion = fun mu_earth a : ℝ ↦ Real.sqrt (mu_earth / a ^ 3) := by
  rfl

/-- Evaluation formula for `keplerMeanMotion`. -/
@[simp, grind =]
theorem keplerMeanMotion_apply (mu_earth a : ℝ) :
    keplerMeanMotion mu_earth a = Real.sqrt (mu_earth / a ^ 3) := by
  rfl

/-- Keplerian secular RAAN drift rate obtained by substituting `keplerMeanMotion mu_earth a` into
`raanDrift`. -/
noncomputable def raanDriftKepler (mu_earth a R_earth J_2 inc : ℝ) : ℝ :=
  raanDrift (keplerMeanMotion mu_earth a) a R_earth J_2 inc

/-- Definitional equality for `raanDriftKepler`. -/
theorem raanDriftKepler_def :
    raanDriftKepler = fun mu_earth a R_earth J_2 inc : ℝ ↦
      raanDrift (keplerMeanMotion mu_earth a) a R_earth J_2 inc := by
  rfl

/-- Evaluation formula for `raanDriftKepler`. -/
@[simp, grind =]
theorem raanDriftKepler_apply (mu_earth a R_earth J_2 inc : ℝ) :
    raanDriftKepler mu_earth a R_earth J_2 inc =
      raanDrift (keplerMeanMotion mu_earth a) a R_earth J_2 inc := by
  rfl

private lemma keplerFactor_lt_of_lt {mu_earth a₁ a₂ : ℝ}
    (hmu : 0 < mu_earth) (ha₁ : 0 < a₁) (hlt : a₁ < a₂) :
    Real.sqrt (mu_earth / a₂ ^ 3) / a₂ ^ 2 < Real.sqrt (mu_earth / a₁ ^ 3) / a₁ ^ 2 := by
  have ha₂ : 0 < a₂ := ha₁.trans hlt
  have hpow3 : a₁ ^ 3 < a₂ ^ 3 := pow_lt_pow_left₀ hlt ha₁.le (by norm_num)
  have hpow2 : a₁ ^ 2 < a₂ ^ 2 := pow_lt_pow_left₀ hlt ha₁.le (by norm_num)
  have hdiv : mu_earth / a₂ ^ 3 < mu_earth / a₁ ^ 3 :=
    div_lt_div_of_pos_left hmu (pow_pos ha₁ 3) hpow3
  have hsqrt : Real.sqrt (mu_earth / a₂ ^ 3) < Real.sqrt (mu_earth / a₁ ^ 3) :=
    Real.sqrt_lt_sqrt (div_nonneg hmu.le (pow_nonneg ha₂.le 3)) hdiv
  have hsqrt_pos : 0 < Real.sqrt (mu_earth / a₂ ^ 3) :=
    Real.sqrt_pos.mpr (div_pos hmu (pow_pos ha₂ 3))
  have h1 : Real.sqrt (mu_earth / a₂ ^ 3) / a₂ ^ 2 <
      Real.sqrt (mu_earth / a₁ ^ 3) / a₂ ^ 2 :=
    div_lt_div_of_pos_right hsqrt (pow_pos ha₂ 2)
  have h2 : Real.sqrt (mu_earth / a₁ ^ 3) / a₂ ^ 2 <
      Real.sqrt (mu_earth / a₁ ^ 3) / a₁ ^ 2 :=
    div_lt_div_of_pos_left (hsqrt_pos.trans hsqrt) (pow_pos ha₁ 2) hpow2
  exact h1.trans h2

/-- Distinct positive semi-major axes with equal inclination produce distinct Keplerian RAAN drift
rates when `0 < mu_earth`, `0 < R_earth`, `0 < J_2`, and `Real.cos inc ≠ 0`. -/
theorem raanDriftKepler_ne_of_ne {mu_earth R_earth J_2 inc a₁ a₂ : ℝ}
    (hmu : 0 < mu_earth) (hR : 0 < R_earth) (hJ : 0 < J_2) (hinc : Real.cos inc ≠ 0)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) :
    raanDriftKepler mu_earth a₁ R_earth J_2 inc ≠
      raanDriftKepler mu_earth a₂ R_earth J_2 inc := by
  have hfactor :
      ∀ a : ℝ, raanDriftKepler mu_earth a R_earth J_2 inc =
        -(3 * R_earth ^ 2 * J_2 * Real.cos inc / 2) *
          (Real.sqrt (mu_earth / a ^ 3) / a ^ 2) := by
    intro a
    simp only [raanDriftKepler_apply, raanDrift_apply, keplerMeanMotion_apply]
    ring
  have hcoeff : -(3 * R_earth ^ 2 * J_2 * Real.cos inc / 2) ≠ 0 := by
    have hR2 : R_earth ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    have hnum : 3 * R_earth ^ 2 * J_2 * Real.cos inc ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero hR2) hJ.ne') hinc
    exact neg_ne_zero.mpr (div_ne_zero hnum two_ne_zero)
  intro heq
  rw [hfactor a₁, hfactor a₂] at heq
  have hkeq := mul_left_cancel₀ hcoeff heq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (keplerFactor_lt_of_lt hmu ha₁ hlt).ne' hkeq
  · exact (keplerFactor_lt_of_lt hmu ha₂ hlt).ne hkeq

/-- Time period between consecutive RAAN alignments with `N_other` evenly spaced target orbits
having drift rate `driftPark` relative to `driftPlane`. -/
noncomputable def raanAlignmentPeriod (N_other : ℕ) (driftPlane driftPark : ℝ) : ℝ :=
  (2 * Real.pi) / ((N_other : ℝ) * |driftPlane - driftPark|)

/-- Definitional equality for `raanAlignmentPeriod`. -/
theorem raanAlignmentPeriod_def :
    raanAlignmentPeriod = fun (N_other : ℕ) (driftPlane driftPark : ℝ) ↦
      (2 * Real.pi) / ((N_other : ℝ) * |driftPlane - driftPark|) := by
  rfl

/-- Evaluation formula for `raanAlignmentPeriod`. -/
@[simp, grind =]
theorem raanAlignmentPeriod_apply (N_other : ℕ) (driftPlane driftPark : ℝ) :
    raanAlignmentPeriod N_other driftPlane driftPark =
      (2 * Real.pi) / ((N_other : ℝ) * |driftPlane - driftPark|) := by
  rfl

/-- The RAAN alignment period is strictly positive when `1 ≤ N_other` and
`driftPlane ≠ driftPark`. -/
theorem raanAlignmentPeriod_pos {N_other : ℕ} {driftPlane driftPark : ℝ}
    (hN : 1 ≤ N_other) (hd : driftPlane ≠ driftPark) :
    0 < raanAlignmentPeriod N_other driftPlane driftPark := by
  have hNpos : (0 : ℝ) < (N_other : ℝ) := Nat.cast_pos.mpr hN
  have hdpos : 0 < |driftPlane - driftPark| := abs_pos.mpr (sub_ne_zero.mpr hd)
  exact div_pos (mul_pos two_pos Real.pi_pos) (mul_pos hNpos hdpos)

/-- Synchronization relation `N_park * T_plane = N_plane * T_park` between the in-plane alignment
period and parking-orbit alignment period when `1 ≤ N_park`, `1 ≤ N_plane`, and `d₁ ≠ d₂`. -/
theorem raanAlignmentPeriod_sync {N_park N_plane : ℕ} {d₁ d₂ : ℝ}
    (hN_park : 1 ≤ N_park) (hN_plane : 1 ≤ N_plane) (hd : d₁ ≠ d₂) :
    (N_park : ℝ) * raanAlignmentPeriod N_park d₁ d₂ =
      (N_plane : ℝ) * raanAlignmentPeriod N_plane d₁ d₂ := by
  have h1 : (N_park : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_park)
  have h2 : (N_plane : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_plane)
  have h3 : |d₁ - d₂| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hd)
  simp only [raanAlignmentPeriod_apply]
  field_simp

end OrbitalMechanics

section FailureModel

/-- Effective Poisson failure rate `(min n N_sat : ℝ) * lambda_sat` when `n` satellites are
present in-plane, nominal constellation size is `N_sat`, and per-satellite failure rate is
`lambda_sat`. -/
def failureRate (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) : ℝ :=
  ((min n N_sat : ℕ) : ℝ) * lambda_sat

/-- Definitional equality for `failureRate`. -/
theorem failureRate_def :
    failureRate = fun (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) ↦
      ((min n N_sat : ℕ) : ℝ) * lambda_sat := by
  rfl

/-- Evaluation formula for `failureRate`. -/
@[simp, grind =]
theorem failureRate_apply (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) :
    failureRate N_sat lambda_sat n = ((min n N_sat : ℕ) : ℝ) * lambda_sat := by
  rfl

/-- When `n ≤ N_sat`, the effective failure rate equals `n * lambda_sat`. -/
theorem failureRate_le {N_sat : ℕ} {lambda_sat : ℝ} {n : ℕ} (hn : n ≤ N_sat) :
    failureRate N_sat lambda_sat n = (n : ℝ) * lambda_sat := by
  simp [failureRate_apply, Nat.min_eq_left hn]

/-- When `N_sat < n`, spares do not fail, so the effective failure rate saturates at
`N_sat * lambda_sat`. -/
theorem failureRate_gt {N_sat : ℕ} {lambda_sat : ℝ} {n : ℕ} (hn : N_sat < n) :
    failureRate N_sat lambda_sat n = (N_sat : ℝ) * lambda_sat := by
  simp [failureRate_apply, Nat.min_eq_right hn.le]

/-- Nonnegativity of the effective failure rate when `0 ≤ lambda_sat`. -/
theorem failureRate_nonneg {lambda_sat : ℝ} (hlam : 0 ≤ lambda_sat) (N_sat n : ℕ) :
    0 ≤ failureRate N_sat lambda_sat n := by
  rw [failureRate_apply]
  exact mul_nonneg (Nat.cast_nonneg _) hlam

/-- Positivity of the effective failure rate when `0 < lambda_sat`, `1 ≤ N_sat`, and `1 ≤ n`. -/
theorem failureRate_pos {N_sat n : ℕ} {lambda_sat : ℝ}
    (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) (hn : 1 ≤ n) :
    0 < failureRate N_sat lambda_sat n := by
  rw [failureRate_apply]
  have hmin : (0 : ℝ) < ((min n N_sat : ℕ) : ℝ) := by
    exact_mod_cast le_min hn hN
  exact mul_pos hmin hlam

/-- Poisson failure probability `ν_{k, n}` of observing `k` failures in one step starting from
stock level `n`, with nominal operating count `N_sat` and per-satellite rate `lambda_sat`. -/
noncomputable def failureProb (N_sat : ℕ) (lambda_sat : ℝ) (k n : ℕ) : ℝ :=
  (failureRate N_sat lambda_sat n) ^ k / (Nat.factorial k : ℝ) *
    Real.exp (-(failureRate N_sat lambda_sat n))

/-- Definitional equality for `failureProb`. -/
theorem failureProb_def :
    failureProb = fun (N_sat : ℕ) (lambda_sat : ℝ) (k n : ℕ) ↦
      (failureRate N_sat lambda_sat n) ^ k / (Nat.factorial k : ℝ) *
        Real.exp (-(failureRate N_sat lambda_sat n)) := by
  rfl

/-- Evaluation formula for `failureProb`. -/
@[simp, grind =]
theorem failureProb_apply (N_sat : ℕ) (lambda_sat : ℝ) (k n : ℕ) :
    failureProb N_sat lambda_sat k n =
      (failureRate N_sat lambda_sat n) ^ k / (Nat.factorial k : ℝ) *
        Real.exp (-(failureRate N_sat lambda_sat n)) := by
  rfl

/-- Explicit Poisson failure probability when `n ≤ N_sat`. -/
theorem failureProb_le {N_sat : ℕ} {lambda_sat : ℝ} {n : ℕ} (hn : n ≤ N_sat) (k : ℕ) :
    failureProb N_sat lambda_sat k n =
      ((n : ℝ) * lambda_sat) ^ k / (Nat.factorial k : ℝ) *
        Real.exp (-((n : ℝ) * lambda_sat)) := by
  rw [failureProb_apply, failureRate_le hn]

/-- Explicit Poisson failure probability when `N_sat < n`. -/
theorem failureProb_gt {N_sat : ℕ} {lambda_sat : ℝ} {n : ℕ} (hn : N_sat < n) (k : ℕ) :
    failureProb N_sat lambda_sat k n =
      ((N_sat : ℝ) * lambda_sat) ^ k / (Nat.factorial k : ℝ) *
        Real.exp (-((N_sat : ℝ) * lambda_sat)) := by
  rw [failureProb_apply, failureRate_gt hn]

/-- Every failure probability `failureProb N_sat lambda_sat k n` is nonnegative when
`0 ≤ lambda_sat`. -/
theorem failureProb_nonneg {lambda_sat : ℝ} (hlam : 0 ≤ lambda_sat) (N_sat k n : ℕ) :
    0 ≤ failureProb N_sat lambda_sat k n := by
  rw [failureProb_apply]
  have hrate := failureRate_nonneg hlam N_sat n
  positivity

/-- Every failure probability `failureProb N_sat lambda_sat k n` is strictly positive when
`0 < lambda_sat`, `1 ≤ N_sat`, and `1 ≤ n`. -/
theorem failureProb_pos {N_sat n : ℕ} {lambda_sat : ℝ}
    (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) (hn : 1 ≤ n) (k : ℕ) :
    0 < failureProb N_sat lambda_sat k n := by
  rw [failureProb_apply]
  have hrate := failureRate_pos hlam hN hn
  positivity

/-- `failureProb N_sat lambda_sat k n` coincides with the singleton mass of Mathlib's
`ProbabilityTheory.poissonMeasure` at the effective failure rate when `0 ≤ lambda_sat`. -/
theorem failureProb_eq_poissonMeasure (N_sat : ℕ) {lambda_sat : ℝ}
    (hlam : 0 ≤ lambda_sat) (k n : ℕ) :
    failureProb N_sat lambda_sat k n =
      (ProbabilityTheory.poissonMeasure
        (⟨failureRate N_sat lambda_sat n, failureRate_nonneg hlam N_sat n⟩ : NNReal)).real
        {k} := by
  have hr :
      (ProbabilityTheory.poissonMeasure
        (⟨failureRate N_sat lambda_sat n, failureRate_nonneg hlam N_sat n⟩ : NNReal)).real {k} =
        Real.exp (-(failureRate N_sat lambda_sat n)) *
          (failureRate N_sat lambda_sat n) ^ k / (Nat.factorial k : ℝ) :=
    ProbabilityTheory.poissonMeasure_real_singleton _ k
  rw [failureProb_apply, hr]
  ring

/-- The failure probabilities over all failure counts `k : ℕ` sum to `1`. -/
theorem hasSum_failureProb (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) :
    HasSum (fun k ↦ failureProb N_sat lambda_sat k n) 1 := by
  have hsum :=
    (NormedSpace.expSeries_div_hasSum_exp (failureRate N_sat lambda_sat n)).mul_right
      (Real.exp (-(failureRate N_sat lambda_sat n)))
  have hexp :
      Real.exp (failureRate N_sat lambda_sat n) *
          Real.exp (-(failureRate N_sat lambda_sat n)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← Real.exp_eq_exp_ℝ, hexp] at hsum
  simpa [failureProb_apply] using hsum

/-- Any finite prefix sum of `failureProb` over `Finset.range m` is strictly less than `1` when
`0 < lambda_sat`, `1 ≤ N_sat`, and `1 ≤ n`. -/
theorem sum_failureProb_range_lt_one {N_sat n : ℕ} {lambda_sat : ℝ}
    (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ Finset.range m, failureProb N_sat lambda_sat k n < 1 := by
  have hsum := hasSum_failureProb N_sat lambda_sat n
  have hle : ∑ k ∈ Finset.range (m + 1), failureProb N_sat lambda_sat k n ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range (m + 1))
      fun k _ ↦ failureProb_nonneg hlam.le N_sat k n
  rw [Finset.sum_range_succ] at hle
  linarith [failureProb_pos hlam hN hn m]

/-- Repaired banded failure transition matrix `P_f` on state space `Fin (N_bar + 1)` ordered by
descending stock level `x = (Fin.rev i : ℕ)`, `n = (Fin.rev j : ℕ)` (Eq. (12)).
In one step from stock `n`, at most `M = min n N_sat` failures occur (`0 ≤ k ≤ N_sat`):
for `n - M < x ≤ n` the entry is `ν_{n - x, n}`, at the band bottom `x = n - M` it accumulates
the tail probability `1 - ∑ k < M, ν_{k, n}`, and below `n - M` or above `n` the entry is `0`. -/
noncomputable def failureMatrix (N_bar N_sat : ℕ) (lambda_sat : ℝ) :
    Matrix (Fin (N_bar + 1)) (Fin (N_bar + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat then
      1 - ∑ k ∈ Finset.range (min (Fin.rev j : ℕ) N_sat),
        failureProb N_sat lambda_sat k (Fin.rev j : ℕ)
    else if (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
        (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
      failureProb N_sat lambda_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ)
    else 0

/-- Definitional equality for `failureMatrix`. -/
theorem failureMatrix_def (N_bar N_sat : ℕ) (lambda_sat : ℝ) :
    failureMatrix N_bar N_sat lambda_sat =
      Matrix.of fun i j ↦
        if (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat then
          1 - ∑ k ∈ Finset.range (min (Fin.rev j : ℕ) N_sat),
            failureProb N_sat lambda_sat k (Fin.rev j : ℕ)
        else if (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
            (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
          failureProb N_sat lambda_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ)
        else 0 := by
  rfl

/-- Entrywise evaluation formula for `failureMatrix`. -/
@[simp, grind =]
theorem failureMatrix_apply (N_bar N_sat : ℕ) (lambda_sat : ℝ) (i j : Fin (N_bar + 1)) :
    failureMatrix N_bar N_sat lambda_sat i j =
      if (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat then
        1 - ∑ k ∈ Finset.range (min (Fin.rev j : ℕ) N_sat),
          failureProb N_sat lambda_sat k (Fin.rev j : ℕ)
      else if (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
          (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ) then
        failureProb N_sat lambda_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ)
      else 0 := by
  rfl

/-- Bottom-right entry of `failureMatrix` at stock level `x = 0`, `n = 0` equals `1`. -/
theorem failureMatrix_apply_zero_zero {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)} (hi : (Fin.rev i : ℕ) = 0) (hj : (Fin.rev j : ℕ) = 0) :
    failureMatrix N_bar N_sat lambda_sat i j = 1 := by
  rw [failureMatrix_apply, ite_eq_left (by rw [hi, hj, Nat.zero_min, Nat.sub_zero]), hj,
    Nat.zero_min, Finset.range_zero, Finset.sum_empty, sub_zero]

/-- Band-bottom entry of `failureMatrix` at stock level `x = n - min n N_sat` equals
`1 - ∑ k ∈ Finset.range (min n N_sat), failureProb N_sat lambda_sat k n`. -/
theorem failureMatrix_apply_band_bottom {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)}
    (hi : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat) :
    failureMatrix N_bar N_sat lambda_sat i j =
      1 - ∑ k ∈ Finset.range (min (Fin.rev j : ℕ) N_sat),
        failureProb N_sat lambda_sat k (Fin.rev j : ℕ) := by
  rw [failureMatrix_apply, ite_eq_left hi]

/-- Bottom-row entry of `failureMatrix` at stock level `x = 0` and `0 < n ≤ N_sat` equals
`1 - ∑ k ∈ Finset.range n, failureProb N_sat lambda_sat k n`. -/
theorem failureMatrix_apply_zero_pos {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)} (hi : (Fin.rev i : ℕ) = 0) (_hj : 0 < (Fin.rev j : ℕ))
    (hjn : (Fin.rev j : ℕ) ≤ N_sat) :
    failureMatrix N_bar N_sat lambda_sat i j =
      1 - ∑ k ∈ Finset.range (Fin.rev j : ℕ), failureProb N_sat lambda_sat k (Fin.rev j : ℕ) := by
  have hmin : min (Fin.rev j : ℕ) N_sat = (Fin.rev j : ℕ) := min_eq_left hjn
  rw [failureMatrix_apply_band_bottom N_sat lambda_sat (by rw [hi, hmin, Nat.sub_self]), hmin]

/-- Entry of `failureMatrix` in the active failure band `n - min n N_sat < x ≤ n` equals
`failureProb N_sat lambda_sat (n - x) n`. -/
theorem failureMatrix_apply_band_interior {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)}
    (hlo : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ))
    (hhi : (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) :
    failureMatrix N_bar N_sat lambda_sat i j =
      failureProb N_sat lambda_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ) := by
  have h1 : (Fin.rev i : ℕ) ≠ (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat := hlo.ne'
  rw [failureMatrix_apply, ite_eq_right h1, ite_eq_left ⟨hlo, hhi⟩]

/-- Entry of `failureMatrix` when `0 < x ≤ n ≤ N_sat` equals
`failureProb N_sat lambda_sat (n - x) n`. -/
theorem failureMatrix_apply_pos_le {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)} (hi : 0 < (Fin.rev i : ℕ)) (hij : (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ))
    (hjn : (Fin.rev j : ℕ) ≤ N_sat) :
    failureMatrix N_bar N_sat lambda_sat i j =
      failureProb N_sat lambda_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ) := by
  apply failureMatrix_apply_band_interior N_sat lambda_sat _ hij
  rwa [min_eq_left hjn, Nat.sub_self]

/-- Entry of `failureMatrix` vanishes when `n < x`. -/
theorem failureMatrix_apply_gt {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)} (hij : (Fin.rev j : ℕ) < (Fin.rev i : ℕ)) :
    failureMatrix N_bar N_sat lambda_sat i j = 0 := by
  have h1 : (Fin.rev i : ℕ) ≠ (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat := by omega
  have h2 : ¬ ((Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
      (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) := fun h ↦ not_le.mpr hij h.2
  rw [failureMatrix_apply, ite_eq_right h1, ite_eq_right h2]

/-- Entry of `failureMatrix` vanishes below the band (`x < n - min n N_sat`). -/
theorem failureMatrix_apply_lt_band {N_bar : ℕ} (N_sat : ℕ) (lambda_sat : ℝ)
    {i j : Fin (N_bar + 1)}
    (hlt : (Fin.rev i : ℕ) < (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat) :
    failureMatrix N_bar N_sat lambda_sat i j = 0 := by
  have h1 : (Fin.rev i : ℕ) ≠ (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat := hlt.ne
  have h2 : ¬ ((Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
      (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) := fun h ↦ not_lt.mpr hlt.le h.1
  rw [failureMatrix_apply, ite_eq_right h1, ite_eq_right h2]

/-- Every entry of `failureMatrix` is nonnegative when `0 ≤ lambda_sat`. -/
theorem failureMatrix_nonneg (N_bar N_sat : ℕ) {lambda_sat : ℝ} (hlam : 0 ≤ lambda_sat)
    (i j : Fin (N_bar + 1)) :
    0 ≤ failureMatrix N_bar N_sat lambda_sat i j := by
  rw [failureMatrix_apply]
  split_ifs with h1 h2
  · have hsum := hasSum_failureProb N_sat lambda_sat (Fin.rev j : ℕ)
    have hle :
        ∑ k ∈ Finset.range (min (Fin.rev j : ℕ) N_sat),
          failureProb N_sat lambda_sat k (Fin.rev j : ℕ) ≤ 1 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum (Finset.range (min (Fin.rev j : ℕ) N_sat))
        fun k _ ↦ failureProb_nonneg hlam N_sat k (Fin.rev j : ℕ)
    linarith
  · exact failureProb_nonneg hlam N_sat ((Fin.rev j : ℕ) - (Fin.rev i : ℕ)) (Fin.rev j : ℕ)
  · exact le_rfl

/-- Every column of `failureMatrix` sums to `1`. -/
theorem failureMatrix_col_sum (N_bar N_sat : ℕ) (lambda_sat : ℝ) (j : Fin (N_bar + 1)) :
    ∑ i : Fin (N_bar + 1), failureMatrix N_bar N_sat lambda_sat i j = 1 := by
  let n : ℕ := (Fin.rev j : ℕ)
  let M : ℕ := min n N_sat
  let b : ℕ := n - M
  have hn_le : n ≤ N_bar := Nat.le_of_lt_succ (Fin.isLt (Fin.rev j))
  let g1 : ℕ → ℝ := fun x ↦
    if x = b then 1 - ∑ k ∈ Finset.range M, failureProb N_sat lambda_sat k n else 0
  let g2 : ℕ → ℝ := fun x ↦
    if b < x ∧ x ≤ n then failureProb N_sat lambda_sat (n - x) n else 0
  have hrev :
      ∑ i : Fin (N_bar + 1), failureMatrix N_bar N_sat lambda_sat i j =
        ∑ x : Fin (N_bar + 1), (g1 (x : ℕ) + g2 (x : ℕ)) := by
    refine Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun i ↦ ?_
    dsimp only [g1, g2, n, M, b]
    rw [failureMatrix_apply]
    by_cases h1 : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat
    · have h2 : ¬ ((Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
          (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
          (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [hrev, Fin.sum_univ_eq_sum_range (fun x ↦ g1 x + g2 x) (N_bar + 1), Finset.sum_add_distrib]
  have hsum1 : ∑ x ∈ Finset.range (N_bar + 1), g1 x =
      1 - ∑ k ∈ Finset.range M, failureProb N_sat lambda_sat k n := by
    simp only [g1, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left (by omega)
  have hsum2 : ∑ x ∈ Finset.range (N_bar + 1), g2 x =
      ∑ k ∈ Finset.range M, failureProb N_sat lambda_sat k n := by
    have hfilt : (Finset.range (N_bar + 1)).filter (fun x ↦ b < x ∧ x ≤ n) = Finset.Ioc b n := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [Finset.sum_congr rfl (fun x _ ↦ rfl), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      hfilt]
    refine Finset.sum_bij (fun x _ ↦ n - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      rw [Finset.mem_range]
      have hM_le : M ≤ n := min_le_left n N_sat
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_Ioc] at hx₁ hx₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hM_le : M ≤ n := min_le_left n N_sat
      exact ⟨n - k, Finset.mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩, by omega⟩
    · intro x _
      rfl
  rw [hsum1, hsum2]
  ring

/-- For `0 ≤ lambda_sat`, `failureMatrix N_bar N_sat lambda_sat` is column-stochastic. -/
theorem failureMatrix_mem_colStochastic (N_bar N_sat : ℕ) {lambda_sat : ℝ}
    (hlam : 0 ≤ lambda_sat) :
    failureMatrix N_bar N_sat lambda_sat ∈ Matrix.colStochastic ℝ (Fin (N_bar + 1)) :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨failureMatrix_nonneg N_bar N_sat hlam, failureMatrix_col_sum N_bar N_sat lambda_sat⟩

/-- `failureMatrix` is lower triangular: entries strictly above the main diagonal (`i < j`)
equal `0`. -/
theorem failureMatrix_lower_triangular {N_bar N_sat : ℕ} {lambda_sat : ℝ}
    {i j : Fin (N_bar + 1)} (hij : (i : ℕ) < (j : ℕ)) :
    failureMatrix N_bar N_sat lambda_sat i j = 0 := by
  have hrev_lt : (Fin.rev j : ℕ) < (Fin.rev i : ℕ) := by
    simp only [Fin.val_rev]
    have hj : (j : ℕ) ≤ N_bar := Nat.le_of_lt_succ j.isLt
    omega
  exact failureMatrix_apply_gt N_sat lambda_sat hrev_lt

/-- Every entry in the bottom row `Fin.last N_bar` (stock level `0`) of `failureMatrix` is
strictly positive for columns with stock level `≤ N_sat` when `0 < lambda_sat` and
`1 ≤ N_sat`. -/
theorem failureMatrix_bottom_pos (N_bar : ℕ) {N_sat : ℕ} {lambda_sat : ℝ}
    (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) {j : Fin (N_bar + 1)}
    (hj : (Fin.rev j : ℕ) ≤ N_sat) :
    0 < failureMatrix N_bar N_sat lambda_sat (Fin.last N_bar) j := by
  have hi : (Fin.rev (Fin.last N_bar) : ℕ) = 0 := by simp
  rcases Nat.eq_zero_or_pos (Fin.rev j : ℕ) with hj0 | hjpos
  · rw [failureMatrix_apply_zero_zero N_sat lambda_sat hi hj0]
    exact zero_lt_one
  · rw [failureMatrix_apply_zero_pos N_sat lambda_sat hi hjpos hj]
    linarith [sum_failureProb_range_lt_one hlam hN hjpos (Fin.rev j : ℕ)]

/-- Every diagonal entry of `failureMatrix` at positive stock level (`1 ≤ Fin.rev i`) is
bounded above by `exp (-lambda_sat)` when `0 ≤ lambda_sat` and `1 ≤ N_sat`. -/
theorem failureMatrix_diag_le_exp {N_bar N_sat : ℕ} {lambda_sat : ℝ}
    (hlam : 0 ≤ lambda_sat) (hN : 1 ≤ N_sat) {i : Fin (N_bar + 1)}
    (hi : 1 ≤ (Fin.rev i : ℕ)) :
    failureMatrix N_bar N_sat lambda_sat i i ≤ Real.exp (-lambda_sat) := by
  have hmin_pos : 1 ≤ min (Fin.rev i : ℕ) N_sat := le_min hi hN
  have hlo : (Fin.rev i : ℕ) - min (Fin.rev i : ℕ) N_sat < (Fin.rev i : ℕ) := by omega
  rw [failureMatrix_apply_band_interior N_sat lambda_sat hlo le_rfl, Nat.sub_self,
    failureProb_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Real.exp_le_exp]
  have hmin : (1 : ℝ) ≤ ((min (Fin.rev i : ℕ) N_sat : ℕ) : ℝ) := by exact_mod_cast hmin_pos
  rw [failureRate_apply]
  nlinarith

/-- Every power of `failureMatrix N_bar N_sat lambda_sat` is column-stochastic when
`0 ≤ lambda_sat`. -/
theorem failureMatrix_pow_mem_colStochastic (N_bar N_sat : ℕ) {lambda_sat : ℝ}
    (hlam : 0 ≤ lambda_sat) (k : ℕ) :
    failureMatrix N_bar N_sat lambda_sat ^ k ∈ Matrix.colStochastic ℝ (Fin (N_bar + 1)) :=
  pow_mem (failureMatrix_mem_colStochastic N_bar N_sat hlam) k

/-- Every diagonal entry of `failureMatrix` is strictly positive. -/
theorem failureMatrix_diag_pos (N_bar N_sat : ℕ) (lambda_sat : ℝ) (i : Fin (N_bar + 1)) :
    0 < failureMatrix N_bar N_sat lambda_sat i i := by
  rcases Nat.eq_zero_or_pos (min (Fin.rev i : ℕ) N_sat) with h0 | hpos
  · rw [failureMatrix_apply_band_bottom N_sat lambda_sat (by omega), h0, Finset.range_zero,
      Finset.sum_empty, sub_zero]
    exact zero_lt_one
  · rw [failureMatrix_apply_band_interior N_sat lambda_sat (by omega) le_rfl, Nat.sub_self,
      failureProb_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact Real.exp_pos _

/-- In one step of `failureMatrix`, dropping from stock level `n ≥ 1` to `n - 1` has strictly
positive probability whenever `0 < lambda_sat` and `1 ≤ N_sat`. -/
theorem failureMatrix_step_down_pos {N_bar N_sat : ℕ} {lambda_sat : ℝ}
    (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) {i j : Fin (N_bar + 1)}
    (hj : 1 ≤ (Fin.rev j : ℕ)) (hi : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - 1) :
    0 < failureMatrix N_bar N_sat lambda_sat i j := by
  have hmin : 1 ≤ min (Fin.rev j : ℕ) N_sat := le_min hj hN
  by_cases hbot : min (Fin.rev j : ℕ) N_sat = 1
  · rw [failureMatrix_apply_band_bottom N_sat lambda_sat (by rw [hi, hbot]), hbot]
    linarith [sum_failureProb_range_lt_one hlam hN hj 1]
  · have hlo : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) := by omega
    rw [failureMatrix_apply_band_interior N_sat lambda_sat hlo (by omega)]
    exact failureProb_pos hlam hN hj _

/-- For `1 ≤ k`, `0 < lambda_sat`, and `1 ≤ N_sat`, `(failureMatrix N_bar N_sat lambda_sat ^ k) i j`
is strictly positive whenever `(Fin.rev i : ℕ)` lies in the `k`-step reachable downward band
`[(Fin.rev j : ℕ) - k * N_sat, (Fin.rev j : ℕ)]`. -/
theorem failureMatrix_pow_sub_pos {N_bar N_sat k : ℕ} {lambda_sat : ℝ}
    (hk : 1 ≤ k) (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat) {i j : Fin (N_bar + 1)}
    (hlo : (Fin.rev j : ℕ) - k * N_sat ≤ (Fin.rev i : ℕ))
    (hhi : (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) :
    0 < (failureMatrix N_bar N_sat lambda_sat ^ k) i j := by
  induction k, hk using Nat.le_induction generalizing i j with
  | base =>
    rw [pow_one]
    have hmin_le : min (Fin.rev j : ℕ) N_sat ≤ N_sat := min_le_right _ _
    have hband_lo : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat ≤ (Fin.rev i : ℕ) := by
      rw [one_mul] at hlo
      omega
    rcases eq_or_lt_of_le hband_lo with heq | hlt
    · rw [failureMatrix_apply_band_bottom N_sat lambda_sat heq.symm]
      rcases Nat.eq_zero_or_pos (Fin.rev j : ℕ) with hj0 | hjpos
      · rw [hj0, Nat.zero_min, Finset.range_zero, Finset.sum_empty, sub_zero]
        exact zero_lt_one
      · linarith [sum_failureProb_range_lt_one hlam hN hjpos (min (Fin.rev j : ℕ) N_sat)]
    · rw [failureMatrix_apply_band_interior N_sat lambda_sat hlt hhi]
      have hjpos : 1 ≤ (Fin.rev j : ℕ) := by omega
      exact failureProb_pos hlam hN hjpos _
  | succ m hm ih =>
    let y : ℕ := max (Fin.rev i : ℕ) ((Fin.rev j : ℕ) - N_sat)
    have hy_le : y ≤ N_bar := by
      have hj_le : (Fin.rev j : ℕ) ≤ N_bar := Nat.le_of_lt_succ (Fin.isLt (Fin.rev j))
      have hi_le : (Fin.rev i : ℕ) ≤ N_bar := Nat.le_of_lt_succ (Fin.isLt (Fin.rev i))
      exact max_le hi_le (le_trans (Nat.sub_le _ _) hj_le)
    let l : Fin (N_bar + 1) := Fin.rev ⟨y, Nat.lt_succ_of_le hy_le⟩
    have hl_rev : (Fin.rev l : ℕ) = y := by simp [l]
    have h1_lo : (Fin.rev j : ℕ) - 1 * N_sat ≤ (Fin.rev l : ℕ) := by
      rw [one_mul, hl_rev]; exact le_max_right _ _
    have h1_hi : (Fin.rev l : ℕ) ≤ (Fin.rev j : ℕ) := by
      rw [hl_rev]; exact max_le hhi (Nat.sub_le _ _)
    have hm_lo : (Fin.rev l : ℕ) - m * N_sat ≤ (Fin.rev i : ℕ) := by
      rw [hl_rev]
      dsimp only [y]
      rcases max_cases (Fin.rev i : ℕ) ((Fin.rev j : ℕ) - N_sat) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; exact Nat.sub_le _ _
      · rw [hmax]
        have hmul : (m + 1) * N_sat = N_sat + m * N_sat := by ring
        rw [hmul, ← Nat.sub_sub] at hlo
        exact hlo
    have hm_hi : (Fin.rev i : ℕ) ≤ (Fin.rev l : ℕ) := by
      rw [hl_rev]; exact le_max_left _ _
    have hstep1 : 0 < failureMatrix N_bar N_sat lambda_sat l j := by
      have hmin_le : min (Fin.rev j : ℕ) N_sat ≤ N_sat := min_le_right _ _
      have hband_lo : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat ≤ (Fin.rev l : ℕ) := by
        rw [one_mul] at h1_lo; omega
      rcases eq_or_lt_of_le hband_lo with heq | hlt
      · rw [failureMatrix_apply_band_bottom N_sat lambda_sat heq.symm]
        rcases Nat.eq_zero_or_pos (Fin.rev j : ℕ) with hj0 | hjpos
        · rw [hj0, Nat.zero_min, Finset.range_zero, Finset.sum_empty, sub_zero]
          exact zero_lt_one
        · linarith [sum_failureProb_range_lt_one hlam hN hjpos (min (Fin.rev j : ℕ) N_sat)]
      · rw [failureMatrix_apply_band_interior N_sat lambda_sat hlt h1_hi]
        have hjpos : 1 ≤ (Fin.rev j : ℕ) := by omega
        exact failureProb_pos hlam hN hjpos _
    have hstepm : 0 < (failureMatrix N_bar N_sat lambda_sat ^ m) i l := ih hm_lo hm_hi
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
      (Matrix.nonneg_of_mem_colStochastic
        (failureMatrix_pow_mem_colStochastic N_bar N_sat hlam.le m))
      (failureMatrix_nonneg N_bar N_sat hlam.le a j)) ⟨l, Finset.mem_univ l, mul_pos hstepm hstep1⟩

/-- Every entry in the bottom row `Fin.last N_bar` of `failureMatrix ^ k` is strictly positive
when `1 ≤ k`, `N_bar ≤ k * N_sat`, `0 < lambda_sat`, and `1 ≤ N_sat`. -/
theorem failureMatrix_pow_bottom_pos (N_bar : ℕ) {N_sat k : ℕ} {lambda_sat : ℝ}
    (hk : 1 ≤ k) (hreach : N_bar ≤ k * N_sat) (hlam : 0 < lambda_sat) (hN : 1 ≤ N_sat)
    (j : Fin (N_bar + 1)) :
    0 < (failureMatrix N_bar N_sat lambda_sat ^ k) (Fin.last N_bar) j := by
  have hj_le : (Fin.rev j : ℕ) ≤ N_bar := Nat.le_of_lt_succ (Fin.isLt (Fin.rev j))
  have hlo : (Fin.rev j : ℕ) - k * N_sat ≤ (Fin.rev (Fin.last N_bar) : ℕ) := by
    simp only [Fin.val_rev, Fin.val_last, Nat.sub_self]
    omega
  exact failureMatrix_pow_sub_pos hk hlam hN hlo (by simp)

/-- Every diagonal entry of `failureMatrix ^ k` is strictly positive when `0 ≤ lambda_sat`. -/
theorem failureMatrix_pow_diag_pos (N_bar N_sat : ℕ) {lambda_sat : ℝ}
    (hlam : 0 ≤ lambda_sat) (k : ℕ) (i : Fin (N_bar + 1)) :
    0 < (failureMatrix N_bar N_sat lambda_sat ^ k) i i := by
  induction k with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun l _ ↦ mul_nonneg
      (Matrix.nonneg_of_mem_colStochastic (failureMatrix_pow_mem_colStochastic N_bar N_sat hlam m))
      (failureMatrix_nonneg N_bar N_sat hlam l i)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos ih (failureMatrix_diag_pos N_bar N_sat lambda_sat i)

/-- Continuity of `failureMatrix N_bar N_sat` as a function of `lambda_sat`. -/
theorem continuous_failureMatrix (N_bar N_sat : ℕ) :
    Continuous (fun lambda_sat : ℝ ↦ failureMatrix N_bar N_sat lambda_sat) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [failureMatrix_apply, failureProb_apply, failureRate_apply]
  split_ifs <;> fun_prop

/-- Printed bottom-row entry `1 - ∑ k ≤ n, failureProb N_sat lambda_sat k n` in the compiled
failure matrix (Eq. (12), line 222) at column `n = N_sat`. -/
noncomputable def printedFailureBottomEntry (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) : ℝ :=
  1 - ∑ k ∈ Finset.range (n + 1), failureProb N_sat lambda_sat k n

/-- Definitional equality for `printedFailureBottomEntry`. -/
theorem printedFailureBottomEntry_def :
    printedFailureBottomEntry = fun (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) ↦
      1 - ∑ k ∈ Finset.range (n + 1), failureProb N_sat lambda_sat k n := by
  rfl

/-- Evaluation formula for `printedFailureBottomEntry`. -/
@[simp, grind =]
theorem printedFailureBottomEntry_apply (N_sat : ℕ) (lambda_sat : ℝ) (n : ℕ) :
    printedFailureBottomEntry N_sat lambda_sat n =
      1 - ∑ k ∈ Finset.range (n + 1), failureProb N_sat lambda_sat k n := by
  rfl

/-- Counterexample for the printed bottom entry of column `N_sat` in Eq. (12):
for any `1 ≤ N_sat` and `0 < lambda_sat`, summing the off-bottom entries `k < N_sat` with
`printedFailureBottomEntry N_sat lambda_sat N_sat` equals
`1 - failureProb N_sat lambda_sat N_sat N_sat` and is strictly less than `1`. -/
theorem printedFailureCol_sum_lt_one {N_sat : ℕ} {lambda_sat : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lambda_sat) :
    (∑ k ∈ Finset.range N_sat, failureProb N_sat lambda_sat k N_sat) +
        printedFailureBottomEntry N_sat lambda_sat N_sat =
      1 - failureProb N_sat lambda_sat N_sat N_sat ∧
      (∑ k ∈ Finset.range N_sat, failureProb N_sat lambda_sat k N_sat) +
        printedFailureBottomEntry N_sat lambda_sat N_sat < 1 := by
  have heq :
      (∑ k ∈ Finset.range N_sat, failureProb N_sat lambda_sat k N_sat) +
          printedFailureBottomEntry N_sat lambda_sat N_sat =
        1 - failureProb N_sat lambda_sat N_sat N_sat := by
    rw [printedFailureBottomEntry_apply, Finset.sum_range_succ]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [failureProb_pos hlam hN hN N_sat]

end FailureModel

section LeadTimeModel

/-- Shifted exponential probability density `exponentialPDFReal mu_LV (t - T_LV)` for rate `mu_LV`
and deterministic constant shift `T_LV`. -/
noncomputable def shiftedExpDensity (mu_LV T_LV t : ℝ) : ℝ :=
  ProbabilityTheory.exponentialPDFReal mu_LV (t - T_LV)

/-- Definitional equality for `shiftedExpDensity`. -/
theorem shiftedExpDensity_def :
    shiftedExpDensity = fun mu_LV T_LV t : ℝ ↦
      ProbabilityTheory.exponentialPDFReal mu_LV (t - T_LV) := by
  rfl

/-- Evaluation formula for `shiftedExpDensity`. -/
@[simp, grind =]
theorem shiftedExpDensity_apply (mu_LV T_LV t : ℝ) :
    shiftedExpDensity mu_LV T_LV t = ProbabilityTheory.exponentialPDFReal mu_LV (t - T_LV) := by
  rfl

/-- Shifted exponential probability measure `(expMeasure mu_LV).map (fun x ↦ x + T_LV)`. -/
noncomputable def shiftedExpMeasure (mu_LV T_LV : ℝ) : MeasureTheory.Measure ℝ :=
  (ProbabilityTheory.expMeasure mu_LV).map (fun x ↦ x + T_LV)

/-- Definitional equality for `shiftedExpMeasure`. -/
theorem shiftedExpMeasure_def :
    shiftedExpMeasure = fun mu_LV T_LV : ℝ ↦
      (ProbabilityTheory.expMeasure mu_LV).map (fun x ↦ x + T_LV) := by
  rfl

/-- Measurable-set evaluation formula for `shiftedExpMeasure`. -/
@[simp, grind =]
theorem shiftedExpMeasure_apply (mu_LV T_LV : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    shiftedExpMeasure mu_LV T_LV s =
      ProbabilityTheory.expMeasure mu_LV ((fun x ↦ x + T_LV) ⁻¹' s) := by
  exact MeasureTheory.Measure.map_apply (measurable_id.add_const T_LV) hs

/-- Repaired discrete lead-time probability `ρ_k = P(k * T_mc ≤ T < (k + 1) * T_mc)` under
`T ~ Exp(mu_LV) + T_LV`. -/
noncomputable def leadTimeProb (mu_LV T_LV T_mc : ℝ) (k : ℕ) : ℝ :=
  if (k + 1 : ℝ) * T_mc ≤ T_LV then 0
  else if (k : ℝ) * T_mc ≤ T_LV then
    1 - Real.exp (-(mu_LV * ((k + 1 : ℝ) * T_mc - T_LV)))
  else
    Real.exp (-(mu_LV * ((k : ℝ) * T_mc - T_LV))) * (1 - Real.exp (-(mu_LV * T_mc)))

/-- Definitional equality for `leadTimeProb`. -/
theorem leadTimeProb_def :
    leadTimeProb = fun (mu_LV T_LV T_mc : ℝ) (k : ℕ) ↦
      if (k + 1 : ℝ) * T_mc ≤ T_LV then 0
      else if (k : ℝ) * T_mc ≤ T_LV then
        1 - Real.exp (-(mu_LV * ((k + 1 : ℝ) * T_mc - T_LV)))
      else
        Real.exp (-(mu_LV * ((k : ℝ) * T_mc - T_LV))) * (1 - Real.exp (-(mu_LV * T_mc))) := by
  rfl

/-- Evaluation formula for `leadTimeProb`. -/
@[simp, grind =]
theorem leadTimeProb_apply (mu_LV T_LV T_mc : ℝ) (k : ℕ) :
    leadTimeProb mu_LV T_LV T_mc k =
      if (k + 1 : ℝ) * T_mc ≤ T_LV then 0
      else if (k : ℝ) * T_mc ≤ T_LV then
        1 - Real.exp (-(mu_LV * ((k + 1 : ℝ) * T_mc - T_LV)))
      else
        Real.exp (-(mu_LV * ((k : ℝ) * T_mc - T_LV))) * (1 - Real.exp (-(mu_LV * T_mc))) := by
  rfl

private lemma expMeasure_real_Ico_eq_Ioc {mu_LV : ℝ} (a b : ℝ) :
    (ProbabilityTheory.expMeasure mu_LV).real (Set.Ico a b) =
      (ProbabilityTheory.expMeasure mu_LV).real (Set.Ioc a b) := by
  by_cases hab : a ≤ b
  · have hco : (ProbabilityTheory.expMeasure mu_LV).real (Set.Ico a b) =
        (ProbabilityTheory.expMeasure mu_LV).real (Set.Icc a b) := by
      have hunion : Set.Ico a b ∪ {b} = Set.Icc a b := Set.Ico_union_right hab
      have hdisj : Disjoint (Set.Ico a b) {b} :=
        Set.disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl
      simp only [MeasureTheory.measureReal_def]
      rw [← hunion, MeasureTheory.measure_union hdisj (measurableSet_singleton b),
        MeasureTheory.measure_singleton b, add_zero]
    have hoc : (ProbabilityTheory.expMeasure mu_LV).real (Set.Ioc a b) =
        (ProbabilityTheory.expMeasure mu_LV).real (Set.Icc a b) := by
      have hunion : Set.Ioc a b ∪ {a} = Set.Icc a b := Set.Ioc_union_left hab
      have hdisj : Disjoint (Set.Ioc a b) {a} :=
        Set.disjoint_singleton_right.mpr fun h ↦ h.1.ne' rfl
      simp only [MeasureTheory.measureReal_def]
      rw [← hunion, MeasureTheory.measure_union hdisj (measurableSet_singleton a),
        MeasureTheory.measure_singleton a, add_zero]
    rw [hco, hoc]
  · have hlt : b < a := not_le.mp hab
    rw [Set.Ico_eq_empty (not_lt.mpr hlt.le), Set.Ioc_eq_empty (not_lt.mpr hlt.le)]

private lemma expMeasure_real_Ioc_eq_cdf_sub {mu_LV : ℝ} (hmu : 0 < mu_LV) {a b : ℝ}
    (hab : a ≤ b) :
    (ProbabilityTheory.expMeasure mu_LV).real (Set.Ioc a b) =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure mu_LV) b -
        ProbabilityTheory.cdf (ProbabilityTheory.expMeasure mu_LV) a := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure mu_LV) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hmu
  have hsdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
  rw [← hsdiff, MeasureTheory.measureReal_sdiff (Set.Iic_subset_Iic.mpr hab)
    measurableSet_Iic, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]

/-- `leadTimeProb mu_LV T_LV T_mc k` equals the `shiftedExpMeasure` mass of the half-open step
interval `[k * T_mc, (k + 1) * T_mc)` whenever `0 < mu_LV` and `0 < T_mc`. -/
theorem leadTimeProb_eq_measureReal {mu_LV T_mc : ℝ}
    (hmu : 0 < mu_LV) (T_LV : ℝ) (hT_mc : 0 < T_mc) (k : ℕ) :
    leadTimeProb mu_LV T_LV T_mc k =
      (shiftedExpMeasure mu_LV T_LV).real
        (Set.Ico ((k : ℝ) * T_mc) ((k + 1 : ℝ) * T_mc)) := by
  have hm : Measurable (fun x : ℝ ↦ x + T_LV) := by fun_prop
  have hpre :
      (fun x : ℝ ↦ x + T_LV) ⁻¹' Set.Ico ((k : ℝ) * T_mc) ((k + 1 : ℝ) * T_mc) =
        Set.Ico ((k : ℝ) * T_mc - T_LV) ((k + 1 : ℝ) * T_mc - T_LV) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  have hab : (k : ℝ) * T_mc - T_LV ≤ (k + 1 : ℝ) * T_mc - T_LV := by linarith
  rw [shiftedExpMeasure_def, MeasureTheory.map_measureReal_apply hm measurableSet_Ico,
    hpre, expMeasure_real_Ico_eq_Ioc, expMeasure_real_Ioc_eq_cdf_sub hmu hab,
    ProbabilityTheory.cdf_expMeasure_eq hmu, ProbabilityTheory.cdf_expMeasure_eq hmu,
    leadTimeProb_apply]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals
    try linarith
  · have hzero : ((k + 1 : ℝ) * T_mc - T_LV) = 0 := by linarith
    simp [hzero]
  · have hzero : ((k : ℝ) * T_mc - T_LV) = 0 := by linarith
    simp [hzero]
  · have hexp :
        Real.exp (-(mu_LV * ((k + 1 : ℝ) * T_mc - T_LV))) =
          Real.exp (-(mu_LV * ((k : ℝ) * T_mc - T_LV))) * Real.exp (-(mu_LV * T_mc)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

/-- `leadTimeProb mu_LV T_LV T_mc k` equals the interval integral of `shiftedExpDensity` over
`[k * T_mc, (k + 1) * T_mc]` whenever `0 < mu_LV` and `0 < T_mc`. -/
theorem leadTimeProb_eq_intervalIntegral {mu_LV T_mc : ℝ}
    (hmu : 0 < mu_LV) (T_LV : ℝ) (hT_mc : 0 < T_mc) (k : ℕ) :
    leadTimeProb mu_LV T_LV T_mc k =
      ∫ t in (k : ℝ) * T_mc..((k + 1 : ℝ) * T_mc), shiftedExpDensity mu_LV T_LV t := by
  have hm : Measurable (fun x : ℝ ↦ x + T_LV) := by fun_prop
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure mu_LV) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hmu
  let s : Set ℝ := Set.Ioc ((k : ℝ) * T_mc - T_LV) ((k + 1 : ℝ) * T_mc - T_LV)
  have hle : (k : ℝ) * T_mc - T_LV ≤ (k + 1 : ℝ) * T_mc - T_LV := by linarith
  have hint :
      ∫ t in (k : ℝ) * T_mc..((k + 1 : ℝ) * T_mc), shiftedExpDensity mu_LV T_LV t =
        (ProbabilityTheory.expMeasure mu_LV).real s := by
    calc
      ∫ t in (k : ℝ) * T_mc..((k + 1 : ℝ) * T_mc), shiftedExpDensity mu_LV T_LV t
          = ∫ u in ((k : ℝ) * T_mc - T_LV)..((k + 1 : ℝ) * T_mc - T_LV),
              ProbabilityTheory.exponentialPDFReal mu_LV u := by
            simp only [shiftedExpDensity_apply]
            exact intervalIntegral.integral_comp_sub_right _ T_LV
      _ = ∫ u in s, ProbabilityTheory.exponentialPDFReal mu_LV u :=
            intervalIntegral.integral_of_le hle
      _ = ∫ u, s.indicator (ProbabilityTheory.exponentialPDFReal mu_LV) u := by
            rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      _ = ∫ u, ProbabilityTheory.exponentialPDFReal mu_LV u •
            s.indicator (fun _ ↦ (1 : ℝ)) u := by
            refine MeasureTheory.integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            by_cases hu : u ∈ s <;> simp [hu]
      _ = ∫ u, s.indicator (fun _ ↦ (1 : ℝ)) u ∂(ProbabilityTheory.expMeasure mu_LV) :=
            (TauCeti.Probability.integral_expMeasure_eq hmu (s.indicator fun _ ↦ (1 : ℝ))).symm
      _ = (ProbabilityTheory.expMeasure mu_LV).real s :=
            MeasureTheory.integral_indicator_one measurableSet_Ioc
  rw [hint, ← expMeasure_real_Ico_eq_Ioc]
  have hpre :
      (fun x : ℝ ↦ x + T_LV) ⁻¹' Set.Ico ((k : ℝ) * T_mc) ((k + 1 : ℝ) * T_mc) =
        Set.Ico ((k : ℝ) * T_mc - T_LV) ((k + 1 : ℝ) * T_mc - T_LV) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [← hpre, ← MeasureTheory.map_measureReal_apply hm measurableSet_Ico]
  change leadTimeProb mu_LV T_LV T_mc k =
    (shiftedExpMeasure mu_LV T_LV).real (Set.Ico ((k : ℝ) * T_mc) ((k + 1 : ℝ) * T_mc))
  exact leadTimeProb_eq_measureReal hmu T_LV hT_mc k

/-- When `T_LV = m * T_mc` and `k < m`, `leadTimeProb` vanishes. -/
theorem leadTimeProb_of_lt (mu_LV : ℝ) {T_mc : ℝ} {m k : ℕ}
    (hT_mc : 0 < T_mc) (hk : k < m) :
    leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc k = 0 := by
  have hk1 : (k + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  have hcond : (k + 1 : ℝ) * T_mc ≤ (m : ℝ) * T_mc :=
    mul_le_mul_of_nonneg_right hk1 hT_mc.le
  rw [leadTimeProb_apply, ite_eq_left hcond]

/-- When `T_LV = m * T_mc` and `m ≤ k`, `leadTimeProb` equals
`exp (-(mu_LV * (k * T_mc - m * T_mc))) * (1 - exp (-(mu_LV * T_mc)))`. -/
theorem leadTimeProb_of_ge (mu_LV : ℝ) {T_mc : ℝ} {m k : ℕ}
    (hT_mc : 0 < T_mc) (hk : m ≤ k) :
    leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc k =
      Real.exp (-(mu_LV * ((k : ℝ) * T_mc - (m : ℝ) * T_mc))) *
        (1 - Real.exp (-(mu_LV * T_mc))) := by
  have h1 : ¬ ((k + 1 : ℝ) * T_mc ≤ (m : ℝ) * T_mc) := by
    have hk1 : (m : ℝ) < (k + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hk
    exact not_le.mpr (mul_lt_mul_of_pos_right hk1 hT_mc)
  rw [leadTimeProb_apply, ite_eq_right h1]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [ite_eq_left le_rfl]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
    congr 2
    ring
  · have h2 : ¬ ((k : ℝ) * T_mc ≤ (m : ℝ) * T_mc) := by
      have hmk : (m : ℝ) < (k : ℝ) := by exact_mod_cast hlt
      exact not_le.mpr (mul_lt_mul_of_pos_right hmk hT_mc)
    rw [ite_eq_right h2]

/-- Every discrete lead-time probability `leadTimeProb mu_LV T_LV T_mc k` is nonnegative when
`0 < mu_LV` and `0 < T_mc`. -/
theorem leadTimeProb_nonneg {mu_LV T_mc : ℝ}
    (hmu : 0 < mu_LV) (T_LV : ℝ) (hT_mc : 0 < T_mc) (k : ℕ) :
    0 ≤ leadTimeProb mu_LV T_LV T_mc k := by
  rw [leadTimeProb_eq_measureReal hmu T_LV hT_mc k]
  exact MeasureTheory.measureReal_nonneg

private lemma sum_leadTimeProb_eq {mu_LV T_LV T_mc : ℝ}
    (hT_LV : 0 ≤ T_LV) (hT_mc : 0 < T_mc) :
    ∀ n : ℕ, Nat.floor (T_LV / T_mc) + 1 ≤ n →
      ∑ k ∈ Finset.range n, leadTimeProb mu_LV T_LV T_mc k =
        1 - Real.exp (-(mu_LV * ((n : ℝ) * T_mc - T_LV))) := by
  let N : ℕ := Nat.floor (T_LV / T_mc)
  have hN_le : (N : ℝ) * T_mc ≤ T_LV := by
    have hfl : (N : ℝ) ≤ T_LV / T_mc := Nat.floor_le (div_nonneg hT_LV hT_mc.le)
    exact (le_div_iff₀ hT_mc).mp hfl
  have hN_lt : T_LV < ((N : ℝ) + 1) * T_mc := by
    have hfl : T_LV / T_mc < (N : ℝ) + 1 := Nat.lt_floor_add_one (T_LV / T_mc)
    exact (div_lt_iff₀ hT_mc).mp hfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range N, leadTimeProb mu_LV T_LV T_mc k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      have hcond : (k + 1 : ℝ) * T_mc ≤ T_LV :=
        (mul_le_mul_of_nonneg_right hk1 hT_mc.le).trans hN_le
      rw [leadTimeProb_apply, ite_eq_left hcond]
    have hN_val :
        leadTimeProb mu_LV T_LV T_mc N =
          1 - Real.exp (-(mu_LV * (((N : ℝ) + 1) * T_mc - T_LV))) := by
      rw [leadTimeProb_apply, ite_eq_right (not_le.mpr hN_lt), ite_eq_left hN_le]
    rw [hzero, zero_add, hN_val]
    push_cast
    rfl
  | succ m hm ih =>
    have hm_gt : T_LV < (m : ℝ) * T_mc := by
      have hm1 : ((N : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm
      exact hN_lt.trans_le (mul_le_mul_of_nonneg_right hm1 hT_mc.le)
    have hm1_gt : T_LV < ((m : ℝ) + 1) * T_mc := by linarith
    have hm_step :
        leadTimeProb mu_LV T_LV T_mc m =
          Real.exp (-(mu_LV * ((m : ℝ) * T_mc - T_LV))) -
            Real.exp (-(mu_LV * (((m : ℝ) + 1) * T_mc - T_LV))) := by
      rw [leadTimeProb_apply, ite_eq_right (not_le.mpr hm1_gt), ite_eq_right (not_le.mpr hm_gt)]
      have hexp :
          Real.exp (-(mu_LV * (((m : ℝ) + 1) * T_mc - T_LV))) =
            Real.exp (-(mu_LV * ((m : ℝ) * T_mc - T_LV))) * Real.exp (-(mu_LV * T_mc)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [Finset.sum_range_succ, ih, hm_step]
    push_cast
    ring

/-- The discrete lead-time probabilities `leadTimeProb mu_LV T_LV T_mc` sum to `1` over `k : ℕ`
whenever `0 < mu_LV`, `0 ≤ T_LV`, and `0 < T_mc`. -/
theorem hasSum_leadTimeProb_one {mu_LV T_LV T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_mc : 0 < T_mc) :
    HasSum (leadTimeProb mu_LV T_LV T_mc) 1 := by
  refine hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ leadTimeProb_nonneg hmu T_LV hT_mc k) 1 |>.mpr ?_
  have htend_arg :
      Filter.Tendsto (fun n : ℕ ↦ -(mu_LV * ((n : ℝ) * T_mc - T_LV)))
        Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * T_mc - T_LV) Filter.atTop Filter.atTop := by
      simpa only [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right Filter.atTop (-T_LV)
          (tendsto_natCast_atTop_atTop.atTop_mul_const hT_mc)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ mu_LV * ((n : ℝ) * T_mc - T_LV))
        Filter.atTop Filter.atTop :=
      h1.const_mul_atTop hmu
    exact Filter.tendsto_neg_atTop_atBot.comp h2
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(mu_LV * ((n : ℝ) * T_mc - T_LV))))
        Filter.atTop (nhds 1) := by
    simpa only [Function.comp_apply, sub_zero] using
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp htend_arg)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.floor (T_LV / T_mc) + 1)] with n hn
  exact (sum_leadTimeProb_eq hT_LV hT_mc n hn).symm

/-- Complementary cumulative lead-time tail `P(T ≥ (k + 1) * T_mc) = 1 - ∑ i ≤ k, ρ_i`. -/
noncomputable def leadTimeTailProb (mu_LV T_LV T_mc : ℝ) (k : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range (k + 1), leadTimeProb mu_LV T_LV T_mc i

/-- Definitional equality for `leadTimeTailProb`. -/
theorem leadTimeTailProb_def :
    leadTimeTailProb = fun (mu_LV T_LV T_mc : ℝ) (k : ℕ) ↦
      1 - ∑ i ∈ Finset.range (k + 1), leadTimeProb mu_LV T_LV T_mc i := by
  rfl

/-- Evaluation formula for `leadTimeTailProb`. -/
@[simp, grind =]
theorem leadTimeTailProb_apply (mu_LV T_LV T_mc : ℝ) (k : ℕ) :
    leadTimeTailProb mu_LV T_LV T_mc k =
      1 - ∑ i ∈ Finset.range (k + 1), leadTimeProb mu_LV T_LV T_mc i := by
  rfl

/-- When `T_LV = m * T_mc` and `k < m`, the complementary lead-time tail equals `1`. -/
theorem leadTimeTailProb_of_lt (mu_LV : ℝ) {T_mc : ℝ} {m k : ℕ}
    (hT_mc : 0 < T_mc) (hk : k < m) :
    leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc k = 1 := by
  rw [leadTimeTailProb_apply]
  have hsum : ∑ i ∈ Finset.range (k + 1), leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact leadTimeProb_of_lt mu_LV hT_mc ((Finset.mem_range.mp hi).trans_le hk)
  rw [hsum, sub_zero]

/-- When `T_LV = m * T_mc` and `m ≤ k`, the complementary lead-time tail equals
`exp (-(mu_LV * ((k + 1 - m : ℕ) * T_mc)))`. -/
theorem leadTimeTailProb_of_ge (mu_LV : ℝ) {T_mc : ℝ} {m k : ℕ}
    (hT_mc : 0 < T_mc) (hk : m ≤ k) :
    leadTimeTailProb mu_LV ((m : ℝ) * T_mc) T_mc k =
      Real.exp (-(mu_LV * (((k + 1 - m : ℕ) : ℝ) * T_mc))) := by
  have hsum_eq :
      ∀ n : ℕ, m ≤ n →
        ∑ i ∈ Finset.range (n + 1), leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc i =
          1 - Real.exp (-(mu_LV * (((n + 1 - m : ℕ) : ℝ) * T_mc))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ]
      have hzero :
          ∑ i ∈ Finset.range m, leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exact leadTimeProb_of_lt mu_LV hT_mc (Finset.mem_range.mp hi)
      have hm_val :
          leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc m = 1 - Real.exp (-(mu_LV * T_mc)) := by
        rw [leadTimeProb_of_ge mu_LV hT_mc le_rfl]
        simp
      have hdiff : m + 1 - m = 1 := by omega
      rw [hzero, zero_add, hm_val, hdiff, Nat.cast_one, one_mul]
    | succ r hr ih =>
      have hr1 : m ≤ r + 1 := Nat.le_succ_of_le hr
      have hstep :
          leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc (r + 1) =
            Real.exp (-(mu_LV * (((r + 1 - m : ℕ) : ℝ) * T_mc))) -
              Real.exp (-(mu_LV * (((r + 1 + 1 - m : ℕ) : ℝ) * T_mc))) := by
        rw [leadTimeProb_of_ge mu_LV hT_mc hr1]
        have hcast1 :
            ((r + 1 : ℕ) : ℝ) - (m : ℝ) = ((r + 1 - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub hr1]
        have hcast2 : ((r + 1 + 1 - m : ℕ) : ℝ) = ((r + 1 - m : ℕ) : ℝ) + 1 := by
          have hsub : r + 1 + 1 - m = (r + 1 - m) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
        have hexp :
            Real.exp (-(mu_LV * (((r + 1 + 1 - m : ℕ) : ℝ) * T_mc))) =
              Real.exp (-(mu_LV * (((r + 1 - m : ℕ) : ℝ) * T_mc))) *
                Real.exp (-(mu_LV * T_mc)) := by
          rw [hcast2, ← Real.exp_add]
          congr 1
          ring
        rw [hexp, ← sub_mul, hcast1]
        ring
      rw [Finset.sum_range_succ, ih, hstep]
      ring
  rw [leadTimeTailProb_apply, hsum_eq k hk]
  ring

/-- Printed lead-time probability expression
`exp (-(mu_LV * (k * T_mc))) * (1 - exp (-(mu_LV * T_mc)))` from Section 2.5.2 (line 246),
omitting the shift `- T_LV` inside the first exponent. -/
noncomputable def printedLeadTimeProb (mu_LV T_mc : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(mu_LV * ((k : ℝ) * T_mc))) * (1 - Real.exp (-(mu_LV * T_mc)))

/-- Definitional equality for `printedLeadTimeProb`. -/
theorem printedLeadTimeProb_def :
    printedLeadTimeProb = fun (mu_LV T_mc : ℝ) (k : ℕ) ↦
      Real.exp (-(mu_LV * ((k : ℝ) * T_mc))) * (1 - Real.exp (-(mu_LV * T_mc))) := by
  rfl

/-- Evaluation formula for `printedLeadTimeProb`. -/
@[simp, grind =]
theorem printedLeadTimeProb_apply (mu_LV T_mc : ℝ) (k : ℕ) :
    printedLeadTimeProb mu_LV T_mc k =
      Real.exp (-(mu_LV * ((k : ℝ) * T_mc))) * (1 - Real.exp (-(mu_LV * T_mc))) := by
  rfl

/-- Counterexample showing that for `0 < mu_LV`, `0 < T_mc`, and `1 ≤ m`, at `T_LV = m * T_mc`
and `k = m` the printed formula `printedLeadTimeProb mu_LV T_mc m` is strictly smaller than the
shifted exponential integral over `[m * T_mc, (m + 1) * T_mc]`. -/
theorem printedLeadTimeProb_lt_integral {mu_LV T_mc : ℝ} {m : ℕ}
    (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hm : 1 ≤ m) :
    printedLeadTimeProb mu_LV T_mc m <
      ∫ t in (m : ℝ) * T_mc..((m + 1 : ℝ) * T_mc),
        shiftedExpDensity mu_LV ((m : ℝ) * T_mc) t := by
  rw [← leadTimeProb_eq_intervalIntegral hmu ((m : ℝ) * T_mc) hT_mc m,
    leadTimeProb_of_ge mu_LV hT_mc le_rfl]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, printedLeadTimeProb_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_lt : Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu (mul_pos hm_pos hT_mc)))
  have hone_sub : 0 < 1 - Real.exp (-(mu_LV * T_mc)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc)))
  nlinarith

/-- Counterexample showing that for `0 < mu_LV`, `0 < T_mc`, and `1 ≤ m`, summing
`printedLeadTimeProb mu_LV T_mc (m + j)` over `j : ℕ` converges to `exp (-(mu_LV * (m * T_mc)))`,
which is strictly less than `1`. -/
theorem printedLeadTimeProb_tsum_lt_one {mu_LV T_mc : ℝ} {m : ℕ}
    (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ ↦ printedLeadTimeProb mu_LV T_mc (m + j))
        (Real.exp (-(mu_LV * ((m : ℝ) * T_mc)))) ∧
      Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) < 1 := by
  let r : ℝ := Real.exp (-(mu_LV * T_mc))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hgeom := hasSum_geometric_of_lt_one hr_nonneg hr_lt
  have hscaled :=
    hgeom.mul_left (Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) * (1 - r))
  have hterm :
      (fun j : ℕ ↦ Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) * (1 - r) * r ^ j) =
        fun j : ℕ ↦ printedLeadTimeProb mu_LV T_mc (m + j) := by
    funext j
    simp only [printedLeadTimeProb_apply, r, ← Real.exp_nat_mul]
    rw [mul_assoc (Real.exp _), mul_comm (1 - Real.exp (-(mu_LV * T_mc))), ← mul_assoc,
      ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hlim :
      Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) * (1 - r) * (1 - r)⁻¹ =
        Real.exp (-(mu_LV * ((m : ℝ) * T_mc))) := by
    rw [mul_assoc, mul_inv_cancel₀ h1r, mul_one]
  rw [hterm, hlim] at hscaled
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact ⟨hscaled, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu (mul_pos hm_pos hT_mc)))⟩

end LeadTimeModel

end Papers.arxiv_2408_09250
