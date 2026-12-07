module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.StationaryDistribution

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Single-Source Threshold Policy and Intersection Sequence

This module formalizes the steady-state threshold objective
$\overline{s}_n - \lambda \overline{d}_n$, the intersection sequence $\lambda(s_n)$ between
adjacent threshold policies, its closed-form representation, strict monotonicity, positivity, and
asymptotic limit $\lambda_\infty$, and the complete three-regime characterization of the optimal
threshold jamming policy over `ℕ∞` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_16794.thresholdSteadyReward`,
  `Papers.arxiv_2409_16794.tendsto_thresholdSteadyReward_coe`: steady-state average net reward
  $\overline{s}_n - \lambda \overline{d}_n$ of threshold policy `n : ℕ∞` and convergence as
  $n \to \infty$.
* `Papers.arxiv_2409_16794.intersectionLambda`,
  `Papers.arxiv_2409_16794.intersectionLambdaClosedForm`,
  `Papers.arxiv_2409_16794.intersectionLambda_eq_closedForm`: adjacent-threshold intersection
  point $\lambda(s_n) = (\overline{s}_{n+1} - \overline{s}_n)/(\overline{d}_{n+1} - \overline{d}_n)$
  and its closed-form rational expression.
* `Papers.arxiv_2409_16794.intersectionLambda_succ_sub`,
  `Papers.arxiv_2409_16794.intersectionLambda_strictMono`,
  `Papers.arxiv_2409_16794.intersectionLambda_pos`,
  `Papers.arxiv_2409_16794.intersectionLambdaTop`,
  `Papers.arxiv_2409_16794.tendsto_intersectionLambda`: forward difference formula, strict
  monotonicity, positivity, and finite limit $\lambda_\infty$ of $\lambda(s_n)$.
* `Papers.arxiv_2409_16794.steadyReward_ge_succ_of_le`,
  `Papers.arxiv_2409_16794.steadyReward_lt_succ_of_gt`,
  `Papers.arxiv_2409_16794.steadyReward_lt_of_gt_of_le`,
  `Papers.arxiv_2409_16794.steadyReward_ge_of_le_of_gt`: pairwise and prefix/suffix comparison
  inequalities for $\overline{s}_k - \lambda \overline{d}_k$.
* `Papers.arxiv_2409_16794.steadyReward_le_zero_of_le`,
  `Papers.arxiv_2409_16794.steadyReward_le_succ_of_mem_Ioc`,
  `Papers.arxiv_2409_16794.steadyReward_lt_top_of_ge`,
  `Papers.arxiv_2409_16794.optimalThreshold`,
  `Papers.arxiv_2409_16794.steadyReward_le_optimalThreshold`: three-regime optimal threshold
  characterization and universal optimality over all `k : ℕ∞`.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`):
  * Section 2.4: `thresholdSteadyReward`,
    `intersectionLambda`, `thresholdSteadyReward_intersectionLambda`,
    `thresholdSteadyReward_sub_succ`.
  * Section 2.4: `intersectionLambda_succ_sub`,
    `intersectionLambda_strictMono`.
  * Section 2.4 (`\label{eq:L1}`–`\label{eq:L4}`): `steadyReward_ge_succ_of_le`,
    `steadyReward_lt_succ_of_gt`, `steadyReward_lt_of_gt_of_le`, `steadyReward_ge_of_le_of_gt`.
  * Section 2.4:
    `steadyReward_le_zero_of_le`, `steadyReward_le_succ_of_mem_Ioc`, `steadyReward_lt_top_of_ge`,
    `optimalThreshold`, `steadyReward_le_optimalThreshold`.
  * Section 3.3 and Section 4 (`main.tex:799`):
    `intersectionLambdaClosedForm`, `intersectionLambda_eq_closedForm`, `intersectionLambdaTop`,
    `tendsto_intersectionLambda`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section IntersectionPoint

/-- Steady-state net average reward `s̄_n - λ * d̄_n` achieved by the threshold jamming policy with
parameter `n : ℕ∞` at energy cost weight `lam : ℝ`. -/
noncomputable def thresholdSteadyReward (p q r lam : ℝ) (n : ℕ∞) : ℝ :=
  avgEAoII p q r n - lam * avgActiveTime p q n

/-- Definitional formula for `thresholdSteadyReward`. -/
lemma thresholdSteadyReward_def (p q r lam : ℝ) :
    thresholdSteadyReward p q r lam = fun n ↦ avgEAoII p q r n - lam * avgActiveTime p q n := by
  rfl

/-- Evaluation of `thresholdSteadyReward` at threshold `n : ℕ∞`. -/
@[simp, grind =]
lemma thresholdSteadyReward_apply (p q r lam : ℝ) (n : ℕ∞) :
    thresholdSteadyReward p q r lam n = avgEAoII p q r n - lam * avgActiveTime p q n := by
  rfl

/-- Identification of the infinite-horizon POMDP average causal reward of `thresholdPolicy n` with
`thresholdSteadyReward p q r lam n`. -/
theorem avgCausalReward_threshold_eq_steadyReward {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (n : ℕ∞) (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam (stationaryCausalPolicy (thresholdPolicy n)) k₀ =
      thresholdSteadyReward p q r lam n := by
  rw [avgCausalReward_threshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam n k₀, thresholdSteadyReward_apply]

/-- Convergence of the finite-threshold steady-state reward `thresholdSteadyReward p q r lam k` as
`k → ∞` to the never-jamming value `thresholdSteadyReward p q r lam ⊤`. -/
theorem tendsto_thresholdSteadyReward_coe {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) :
    Tendsto (fun k : ℕ ↦ thresholdSteadyReward p q r lam (k : ℕ∞))
      atTop (𝓝 (thresholdSteadyReward p q r lam ⊤)) := by
  have hs := tendsto_avgEAoII_coe hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  have hd := (tendsto_const_nhds (x := lam)).mul (tendsto_avgActiveTime_coe hp₀ hp₁ hq₀ hq₁)
  simpa only [thresholdSteadyReward_apply, avgActiveTime_top] using hs.sub hd

/-- Intersection parameter `λ(s_n) = (s̄_{n+1} - s̄_n) / (d̄_{n+1} - d̄_n)` at which threshold
policies `n` and `n + 1` yield equal steady-state net average reward. -/
noncomputable def intersectionLambda (p q r : ℝ) (n : ℕ) : ℝ :=
  (avgEAoII p q r ((n + 1 : ℕ) : ℕ∞) - avgEAoII p q r (n : ℕ∞)) /
    (avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞))

/-- Definitional formula for `intersectionLambda`. -/
lemma intersectionLambda_def (p q r : ℝ) (n : ℕ) :
    intersectionLambda p q r n =
      (avgEAoII p q r ((n + 1 : ℕ) : ℕ∞) - avgEAoII p q r (n : ℕ∞)) /
        (avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞)) := by
  rfl

/-- Strict negativity of the forward difference `d̄_{n+1} - d̄_n` of steady-state average active
attacking time. -/
lemma avgActiveTime_succ_sub_neg {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (n : ℕ) :
    avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞) < 0 :=
  sub_neg.mpr (avgActiveTime_coe_strictAnti hp₀ hp₁ hq₀ hq₁ (Nat.lt_succ_self n))

/-- At `lam = intersectionLambda p q r n`, adjacent finite thresholds `n` and `n + 1` achieve equal
steady-state net average reward. -/
theorem thresholdSteadyReward_intersectionLambda {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    thresholdSteadyReward p q r (intersectionLambda p q r n) (n : ℕ∞) =
      thresholdSteadyReward p q r (intersectionLambda p q r n) ((n + 1 : ℕ) : ℕ∞) := by
  have hden := (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ n).ne
  simp only [thresholdSteadyReward_apply, intersectionLambda_def]
  field_simp [hden]; ring

/-- Exact affine difference identity
`(s̄_n - λ d̄_n) - (s̄_{n+1} - λ d̄_{n+1}) = (λ - λ(s_n)) * (d̄_{n+1} - d̄_n)`. -/
theorem thresholdSteadyReward_sub_succ {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (lam : ℝ) (n : ℕ) :
    thresholdSteadyReward p q r lam (n : ℕ∞) -
        thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) =
      (lam - intersectionLambda p q r n) *
        (avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞)) := by
  have hden := (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ n).ne
  simp only [thresholdSteadyReward_apply, intersectionLambda_def]
  field_simp [hden]; ring

end IntersectionPoint

section ClosedFormAndMonotonicity

/-- Closed-form expression for the intersection sequence `λ(s_n)` in terms of `p`, `q`, `r`, and
geometric powers at index `n`. -/
noncomputable def intersectionLambdaClosedForm (p q r : ℝ) (n : ℕ) : ℝ :=
  let w := (1 - r) * (1 - p + p * q)
  let x := (1 - 2 * r) * (1 - p + p * q)
  let y := (1 - 2 * r) * (1 - p)
  let z := (1 - r) * (1 - p)
  p * q * (1 - r) / (r * (1 - z)) - p * q * (1 - 2 * r) / (2 * r * (1 - y)) -
    (1 - r) * p * q * (1 - q) * (1 - r) ^ (n + 1) * (1 - z) / (r * (1 - w) * (1 - z)) -
    (1 - r) * p * q * (1 - p) ^ (n + 1) * q * (1 - r) ^ (n + 1) * r / (r * (1 - w) * (1 - z)) +
    (1 - 2 * r) * p * q * (1 - q) * (1 - 2 * r) ^ (n + 1) * (1 - y) /
      (2 * r * (1 - x) * (1 - y)) +
    (1 - 2 * r) * 2 * p * q * (1 - p) ^ (n + 1) * q * (1 - 2 * r) ^ (n + 1) * r /
      (2 * r * (1 - x) * (1 - y))

/-- Definitional formula for `intersectionLambdaClosedForm`. -/
lemma intersectionLambdaClosedForm_def (p q r : ℝ) (n : ℕ) :
    intersectionLambdaClosedForm p q r n =
      let w := (1 - r) * (1 - p + p * q)
      let x := (1 - 2 * r) * (1 - p + p * q)
      let y := (1 - 2 * r) * (1 - p)
      let z := (1 - r) * (1 - p)
      p * q * (1 - r) / (r * (1 - z)) - p * q * (1 - 2 * r) / (2 * r * (1 - y)) -
        (1 - r) * p * q * (1 - q) * (1 - r) ^ (n + 1) * (1 - z) / (r * (1 - w) * (1 - z)) -
        (1 - r) * p * q * (1 - p) ^ (n + 1) * q * (1 - r) ^ (n + 1) * r /
          (r * (1 - w) * (1 - z)) +
        (1 - 2 * r) * p * q * (1 - q) * (1 - 2 * r) ^ (n + 1) * (1 - y) /
          (2 * r * (1 - x) * (1 - y)) +
        (1 - 2 * r) * 2 * p * q * (1 - p) ^ (n + 1) * q * (1 - 2 * r) ^ (n + 1) * r /
          (2 * r * (1 - x) * (1 - y)) := by
  rfl

private lemma one_sub_prod_pos {a b : ℝ} (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    0 < 1 - a * b := by
  have hle : a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha₁.le hb₀
  linarith

private lemma closedForm_denoms_ne_zero {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) :
    1 - (1 - r) * (1 - p + p * q) ≠ 0 ∧
      1 - (1 - 2 * r) * (1 - p + p * q) ≠ 0 ∧
      1 - (1 - 2 * r) * (1 - p) ≠ 0 ∧
      1 - (1 - r) * (1 - p) ≠ 0 :=
  ⟨(one_sub_prod_pos (by linarith) (by nlinarith) (by nlinarith)).ne',
    (one_sub_prod_pos (by linarith) (by nlinarith) (by nlinarith)).ne',
    (one_sub_prod_pos (by linarith) (by linarith) (by linarith)).ne',
    (one_sub_prod_pos (by linarith) (by linarith) (by linarith)).ne'⟩

/-- Equivalence between the ratio definition `intersectionLambda` and the closed-form rational
expression `intersectionLambdaClosedForm`. -/
theorem intersectionLambda_eq_closedForm {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ) :
    intersectionLambda p q r n = intersectionLambdaClosedForm p q r n := by
  have hdd_ne := (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ n).ne
  rw [intersectionLambda_def, div_eq_iff hdd_ne,
    avgEAoII_coe_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (n + 1),
    avgEAoII_coe_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n,
    avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ (n + 1),
    avgActiveTime_coe_eq hp₀ hp₁ hq₀ hq₁ n,
    avgEAoIIClosedForm_def, avgEAoIIClosedForm_def, intersectionLambdaClosedForm_def]
  dsimp only
  obtain ⟨hw_ne, hx_ne, hy_ne, hz_ne⟩ := closedForm_denoms_ne_zero hp₀ hp₁ hq₀ hq₁ hr₀
  set P := (1 - p) ^ n; set R1 := (1 - r) ^ n; set R2 := (1 - 2 * r) ^ n
  set w := (1 - r) * (1 - p + p * q); set x := (1 - 2 * r) * (1 - p + p * q)
  set y := (1 - 2 * r) * (1 - p); set z := (1 - r) * (1 - p)
  have hP0 : 0 ≤ P := pow_nonneg (by linarith) n
  have hD0 : 1 - q + q * P ≠ 0 := by nlinarith
  have hP1 : 0 ≤ (1 - p) * P := mul_nonneg (by linarith) hP0
  have hD1 : 1 - q + q * ((1 - p) * P) ≠ 0 := by nlinarith
  rw [show (1 - p + p * q) * (1 - r) = w by dsimp [w]; ring,
    show (1 - p + p * q) * (1 - 2 * r) = x by dsimp [x]; ring,
    show (1 - p) ^ (n + 1) = (1 - p) * P from pow_succ' (1 - p) n,
    show (1 - r) ^ (n + 1) = (1 - r) * R1 from pow_succ' (1 - r) n,
    show (1 - r) ^ (n + 2) = (1 - r) ^ 2 * R1 by rw [show n + 2 = 2 + n by omega, pow_add],
    show (1 - r) ^ (n + 1 + 2) = (1 - r) ^ 3 * R1 by
      rw [show n + 1 + 2 = 3 + n by omega, pow_add],
    show (1 - 2 * r) ^ (n + 1) = (1 - 2 * r) * R2 from pow_succ' (1 - 2 * r) n,
    show (1 - 2 * r) ^ (n + 2) = (1 - 2 * r) ^ 2 * R2 by
      rw [show n + 2 = 2 + n by omega, pow_add],
    show (1 - 2 * r) ^ (n + 1 + 2) = (1 - 2 * r) ^ 3 * R2 by
      rw [show n + 1 + 2 = 3 + n by omega, pow_add]]
  field_simp [hp₀.ne', hr₀.ne', show 1 - q ≠ 0 by linarith, hw_ne, hx_ne, hy_ne, hz_ne, hD0, hD1]
  dsimp only [w, x, y, z]; ring

/-- Forward difference formula for `intersectionLambda p q r`. -/
theorem intersectionLambda_succ_sub {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ) :
    intersectionLambda p q r (n + 1) - intersectionLambda p q r n =
      (1 - q + (1 - p) ^ (n + 1) * q) * p * q *
        ((1 - r) ^ (n + 2) / (1 - (1 - r) * (1 - p + p * q)) -
          (1 - 2 * r) ^ (n + 2) / (1 - (1 - 2 * r) * (1 - p + p * q))) := by
  rw [intersectionLambda_eq_closedForm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (n + 1),
    intersectionLambda_eq_closedForm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n,
    intersectionLambdaClosedForm_def, intersectionLambdaClosedForm_def]
  dsimp only
  obtain ⟨hw_ne, hx_ne, hy_ne, hz_ne⟩ := closedForm_denoms_ne_zero hp₀ hp₁ hq₀ hq₁ hr₀
  set P1 := (1 - p) ^ (n + 1); set R1 := (1 - r) ^ (n + 1); set R2 := (1 - 2 * r) ^ (n + 1)
  set w := (1 - r) * (1 - p + p * q); set x := (1 - 2 * r) * (1 - p + p * q)
  set y := (1 - 2 * r) * (1 - p); set z := (1 - r) * (1 - p)
  rw [show n + 2 = n + 1 + 1 by omega,
    show (1 - p) ^ (n + 1 + 1) = (1 - p) * P1 from pow_succ' (1 - p) (n + 1),
    show (1 - r) ^ (n + 1 + 1) = (1 - r) * R1 from pow_succ' (1 - r) (n + 1),
    show (1 - 2 * r) ^ (n + 1 + 1) = (1 - 2 * r) * R2 from pow_succ' (1 - 2 * r) (n + 1)]
  field_simp [hr₀.ne', hw_ne, hx_ne, hy_ne, hz_ne]
  dsimp only [w, x, y, z]; ring

private lemma pow_div_one_sub_mul_lt {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hc₀ : 0 < c) (hc₁ : c < 1) {m : ℕ} (hm : m ≠ 0) :
    a ^ m / (1 - a * c) < b ^ m / (1 - b * c) := by
  have h1a : 0 < 1 - a * c := one_sub_prod_pos (hab.trans hb) hc₀.le hc₁
  have h1b : 0 < 1 - b * c := one_sub_prod_pos hb hc₀.le hc₁
  rw [div_lt_div_iff₀ h1a h1b]
  have hpow : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha hm
  have hbm : 0 < b ^ m := pow_pos (ha.trans_lt hab) m
  have hden : 1 - b * c < 1 - a * c := by nlinarith
  exact lt_trans (mul_lt_mul_of_pos_right hpow h1b) (mul_lt_mul_of_pos_left hden hbm)

/-- Strict monotonicity of `intersectionLambda p q r` with respect to the threshold index `n`. -/
theorem intersectionLambda_strictMono {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    StrictMono (intersectionLambda p q r) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [← sub_pos, intersectionLambda_succ_sub hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n]
  have hpow : 0 ≤ (1 - p) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
  have hq_pos : 0 < 1 - q + (1 - p) ^ (n + 1) * q := by nlinarith
  have hdiff :
      0 < (1 - r) ^ (n + 2) / (1 - (1 - r) * (1 - p + p * q)) -
          (1 - 2 * r) ^ (n + 2) / (1 - (1 - 2 * r) * (1 - p + p * q)) :=
    sub_pos.mpr (pow_div_one_sub_mul_lt (by linarith) (by linarith) (by linarith)
      (by nlinarith) (by nlinarith) (by omega))
  exact mul_pos (by positivity) hdiff

/-- Simplified closed-form formula for the initial intersection `intersectionLambda p q r 0`. -/
lemma intersectionLambda_zero_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    intersectionLambda p q r 0 =
      p * q * ((1 - r) / (1 - (1 - r) * (1 - p + p * q)) -
        (1 - 2 * r) / (1 - (1 - 2 * r) * (1 - p + p * q))) := by
  rw [intersectionLambda_eq_closedForm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ 0, intersectionLambdaClosedForm_def]
  dsimp only
  obtain ⟨hw_ne, hx_ne, hy_ne, hz_ne⟩ := closedForm_denoms_ne_zero hp₀ hp₁ hq₀ hq₁ hr₀
  simp only [zero_add, pow_one]
  set w₀ := (1 - r) * (1 - p + p * q)
  set x₀ := (1 - 2 * r) * (1 - p + p * q)
  set y₀ := (1 - 2 * r) * (1 - p)
  set z₀ := (1 - r) * (1 - p)
  field_simp [hr₀.ne', hw_ne, hx_ne, hy_ne, hz_ne]
  dsimp only [w₀, x₀, y₀, z₀]; ring

/-- Strict positivity of `intersectionLambda p q r n` for every `n : ℕ`. -/
theorem intersectionLambda_pos {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ) :
    0 < intersectionLambda p q r n := by
  have h0 : 0 < intersectionLambda p q r 0 := by
    rw [intersectionLambda_zero_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁]
    have hdiff :
        0 < (1 - r) / (1 - (1 - r) * (1 - p + p * q)) -
            (1 - 2 * r) / (1 - (1 - 2 * r) * (1 - p + p * q)) := by
      rw [sub_pos]
      simpa only [pow_one] using pow_div_one_sub_mul_lt (m := 1)
        (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) one_ne_zero
    exact mul_pos (mul_pos hp₀ hq₀) hdiff
  exact lt_of_lt_of_le h0 ((intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁).monotone
    (Nat.zero_le n))

/-- Strict decreasing monotonicity of the steady-state average EAoII `n ↦ avgEAoII p q r n` over
finite thresholds `n : ℕ`. -/
theorem avgEAoII_coe_strictAnti {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    StrictAnti (fun n : ℕ ↦ avgEAoII p q r (n : ℕ∞)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hd := avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ n
  have hlam := intersectionLambda_pos hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n
  rw [← sub_neg, show avgEAoII p q r ((n + 1 : ℕ) : ℕ∞) - avgEAoII p q r (n : ℕ∞) =
    intersectionLambda p q r n *
      (avgActiveTime p q ((n + 1 : ℕ) : ℕ∞) - avgActiveTime p q (n : ℕ∞)) by
    rw [intersectionLambda_def, div_mul_cancel₀ _ hd.ne]]
  exact mul_neg_of_pos_of_neg hlam hd

/-- Asymptotic limit `λ_∞ = lim_{n → ∞} λ(s_n)` beyond which active jamming is strictly
suboptimal. -/
noncomputable def intersectionLambdaTop (p q r : ℝ) : ℝ :=
  p * q * (1 - r) / (r * (1 - (1 - r) * (1 - p))) -
    p * q * (1 - 2 * r) / (2 * r * (1 - (1 - 2 * r) * (1 - p)))

/-- Definitional formula for `intersectionLambdaTop`. -/
lemma intersectionLambdaTop_def (p q r : ℝ) :
    intersectionLambdaTop p q r =
      p * q * (1 - r) / (r * (1 - (1 - r) * (1 - p))) -
        p * q * (1 - 2 * r) / (2 * r * (1 - (1 - 2 * r) * (1 - p))) := by
  rfl

/-- Convergence of `intersectionLambda p q r n` to `intersectionLambdaTop p q r` as `n → ∞`. -/
theorem tendsto_intersectionLambda {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    Tendsto (intersectionLambda p q r) atTop (𝓝 (intersectionLambdaTop p q r)) := by
  let w := (1 - r) * (1 - p + p * q); let x := (1 - 2 * r) * (1 - p + p * q)
  let y := (1 - 2 * r) * (1 - p); let z := (1 - r) * (1 - p)
  have hlim_p : Tendsto (fun n : ℕ ↦ (1 - p) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hlim_r : Tendsto (fun n : ℕ ↦ (1 - r) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hlim_2r : Tendsto (fun n : ℕ ↦ (1 - 2 * r) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hc :
      Tendsto
        (fun _ : ℕ ↦ p * q * (1 - r) / (r * (1 - z)) - p * q * (1 - 2 * r) / (2 * r * (1 - y)))
        atTop (𝓝 (intersectionLambdaTop p q r)) := by
    rw [intersectionLambdaTop_def]; exact tendsto_const_nhds
  have ht1 : Tendsto (fun n : ℕ ↦ (1 - r) * p * q * (1 - q) * (1 - r) ^ (n + 1) * (1 - z) /
      (r * (1 - w) * (1 - z))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      (((tendsto_const_nhds.mul hlim_r).mul tendsto_const_nhds).div_const _)
  have ht2 : Tendsto (fun n : ℕ ↦ (1 - r) * p * q * (1 - p) ^ (n + 1) * q * (1 - r) ^ (n + 1) *
      r / (r * (1 - w) * (1 - z))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      ((((((tendsto_const_nhds.mul hlim_p).mul tendsto_const_nhds).mul hlim_r).mul
        tendsto_const_nhds).div_const _))
  have ht3 : Tendsto (fun n : ℕ ↦ (1 - 2 * r) * p * q * (1 - q) * (1 - 2 * r) ^ (n + 1) *
      (1 - y) / (2 * r * (1 - x) * (1 - y))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      (((tendsto_const_nhds.mul hlim_2r).mul tendsto_const_nhds).div_const _)
  have ht4 : Tendsto (fun n : ℕ ↦ (1 - 2 * r) * 2 * p * q * (1 - p) ^ (n + 1) * q *
      (1 - 2 * r) ^ (n + 1) * r / (2 * r * (1 - x) * (1 - y))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using
      ((((((tendsto_const_nhds.mul hlim_p).mul tendsto_const_nhds).mul hlim_2r).mul
        tendsto_const_nhds).div_const _))
  have hsum := (((hc.sub ht1).sub ht2).add ht3).add ht4
  simp only [sub_zero, add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [intersectionLambda_eq_closedForm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ n, intersectionLambdaClosedForm_def]

/-- Every finite intersection value `intersectionLambda p q r n` is strictly below the asymptotic
limit `intersectionLambdaTop p q r`. -/
theorem intersectionLambda_lt_top {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (n : ℕ) :
    intersectionLambda p q r n < intersectionLambdaTop p q r := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  have hshift := (tendsto_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁).comp
    (tendsto_add_atTop_nat (n + 1))
  have hle : intersectionLambda p q r (n + 1) ≤ intersectionLambdaTop p q r :=
    ge_of_tendsto' hshift fun k ↦ hsm.monotone (Nat.le_add_left (n + 1) k)
  exact lt_of_lt_of_le (hsm (Nat.lt_succ_self n)) hle

end ClosedFormAndMonotonicity

section PairwiseAndRangeComparisons

/-- When `lam ≤ intersectionLambda p q r k`, threshold `k` achieves at least the steady-state
reward of threshold `k + 1`. -/
theorem steadyReward_ge_succ_of_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) {lam : ℝ} {k : ℕ} (hlam : lam ≤ intersectionLambda p q r k) :
    thresholdSteadyReward p q r lam ((k + 1 : ℕ) : ℕ∞) ≤
      thresholdSteadyReward p q r lam (k : ℕ∞) := by
  rw [← sub_nonneg, thresholdSteadyReward_sub_succ hp₀ hp₁ hq₀ hq₁ lam k]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlam)
    (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ k).le

/-- When `lam < intersectionLambda p q r k`, threshold `k` achieves strictly larger steady-state
reward than threshold `k + 1`. -/
theorem steadyReward_gt_succ_of_lt {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) {lam : ℝ} {k : ℕ} (hlam : lam < intersectionLambda p q r k) :
    thresholdSteadyReward p q r lam ((k + 1 : ℕ) : ℕ∞) <
      thresholdSteadyReward p q r lam (k : ℕ∞) := by
  rw [← sub_pos, thresholdSteadyReward_sub_succ hp₀ hp₁ hq₀ hq₁ lam k]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hlam)
    (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ k)

/-- When `intersectionLambda p q r k < lam`, threshold `k + 1` achieves strictly larger
steady-state reward than threshold `k`. -/
theorem steadyReward_lt_succ_of_gt {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) {lam : ℝ} {k : ℕ} (hlam : intersectionLambda p q r k < lam) :
    thresholdSteadyReward p q r lam (k : ℕ∞) <
      thresholdSteadyReward p q r lam ((k + 1 : ℕ) : ℕ∞) := by
  rw [← sub_neg, thresholdSteadyReward_sub_succ hp₀ hp₁ hq₀ hq₁ lam k]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlam)
    (avgActiveTime_succ_sub_neg hp₀ hp₁ hq₀ hq₁ k)

/-- Prefix comparison: when `intersectionLambda p q r n < lam` and `k ≤ n`, threshold `n + 1`
strictly dominates threshold `k`. -/
theorem steadyReward_lt_of_gt_of_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n k : ℕ}
    (hlam : intersectionLambda p q r n < lam) (hkn : k ≤ n) :
    thresholdSteadyReward p q r lam (k : ℕ∞) <
      thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    exact steadyReward_lt_succ_of_gt hp₀ hp₁ hq₀ hq₁ hlam
  | succ n ih =>
    have hstep := steadyReward_lt_succ_of_gt hp₀ hp₁ hq₀ hq₁ hlam
    rcases Nat.of_le_succ hkn with hle | rfl
    · have hlam' : intersectionLambda p q r n < lam :=
        lt_trans (intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (Nat.lt_succ_self n)) hlam
      exact lt_trans (ih hlam' hle) hstep
    · exact hstep

private lemma steadyReward_antitone_tail {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {m j : ℕ}
    (hlam : lam ≤ intersectionLambda p q r m) (hmj : m ≤ j) :
    thresholdSteadyReward p q r lam (j : ℕ∞) ≤
      thresholdSteadyReward p q r lam (m : ℕ∞) := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmj
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with h_eq | hlt
    · exact h_eq ▸ le_rfl
    · have hmj' : m ≤ j := Nat.lt_succ_iff.mp hlt
      have hlam_j : lam ≤ intersectionLambda p q r j :=
        le_trans hlam ((intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁).monotone hmj')
      exact le_trans (steadyReward_ge_succ_of_le hp₀ hp₁ hq₀ hq₁ hlam_j) (ih hmj')

/-- Suffix comparison: when `lam ≤ intersectionLambda p q r (n + 1)` and `n < k`, threshold `n + 1`
weakly dominates every finite threshold `k`. -/
theorem steadyReward_ge_of_le_of_gt {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n k : ℕ}
    (hlam : lam ≤ intersectionLambda p q r (n + 1)) (hnk : n < k) :
    thresholdSteadyReward p q r lam (k : ℕ∞) ≤
      thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) :=
  steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam (Nat.succ_le_of_lt hnk)

private lemma steadyReward_top_le_of_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {m : ℕ}
    (hlam : lam ≤ intersectionLambda p q r m) :
    thresholdSteadyReward p q r lam ⊤ ≤ thresholdSteadyReward p q r lam (m : ℕ∞) := by
  have hshift := (tendsto_thresholdSteadyReward_coe hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).comp
    (tendsto_add_atTop_nat m)
  exact le_of_tendsto' hshift fun j ↦
    steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam (Nat.le_add_left m j)

end PairwiseAndRangeComparisons

section OptimalThresholdRegimes

/-- First regime (`lam ≤ intersectionLambda p q r 0`): threshold `0` maximizes
`thresholdSteadyReward p q r lam` over all `k : ℕ∞`. -/
theorem steadyReward_le_zero_of_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : lam ≤ intersectionLambda p q r 0) (k : ℕ∞) :
    thresholdSteadyReward p q r lam k ≤ thresholdSteadyReward p q r lam 0 := by
  cases k with
  | top => exact steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam
  | coe k => exact steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam (Nat.zero_le k)

/-- In the first regime (`lam ≤ intersectionLambda p q r 0`), threshold `0` strictly dominates
every threshold `k : ℕ∞` with `2 ≤ k` (including `k = ⊤`). -/
theorem steadyReward_lt_zero_of_le_of_two_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : lam ≤ intersectionLambda p q r 0) {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k) :
    thresholdSteadyReward p q r lam k < thresholdSteadyReward p q r lam 0 := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  have h20 : thresholdSteadyReward p q r lam ((2 : ℕ) : ℕ∞) < thresholdSteadyReward p q r lam 0 :=
    lt_of_lt_of_le
      (steadyReward_gt_succ_of_lt hp₀ hp₁ hq₀ hq₁ (lt_of_le_of_lt hlam (hsm Nat.zero_lt_one)))
      (steadyReward_ge_succ_of_le hp₀ hp₁ hq₀ hq₁ hlam)
  have hlam2 : lam ≤ intersectionLambda p q r 2 := le_trans hlam (hsm.monotone (by omega))
  cases k with
  | top => exact lt_of_le_of_lt (steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam2) h20
  | coe m =>
    exact lt_of_le_of_lt
      (steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam2 (Nat.cast_le.mp hk)) h20

/-- Strict optimality in the interior of the first regime (`lam < intersectionLambda p q r 0`):
threshold `0` strictly dominates every nonzero `k : ℕ∞`. -/
theorem steadyReward_lt_zero_of_lt {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : lam < intersectionLambda p q r 0) {k : ℕ∞} (hk : k ≠ 0) :
    thresholdSteadyReward p q r lam k < thresholdSteadyReward p q r lam 0 := by
  have h10 := steadyReward_gt_succ_of_lt hp₀ hp₁ hq₀ hq₁ hlam
  have hlam1 : lam ≤ intersectionLambda p q r 1 :=
    (lt_trans hlam (intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ Nat.zero_lt_one)).le
  cases k with
  | top => exact lt_of_le_of_lt (steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam1) h10
  | coe m =>
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun hm0 ↦ hk (by simp [hm0]))
    exact lt_of_le_of_lt (steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam1 hm) h10

/-- Second regime (`intersectionLambda p q r n < lam ≤ intersectionLambda p q r (n + 1)`):
threshold `n + 1` maximizes `thresholdSteadyReward p q r lam` over all `k : ℕ∞`. -/
theorem steadyReward_le_succ_of_mem_Ioc {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hgt : intersectionLambda p q r n < lam) (hle : lam ≤ intersectionLambda p q r (n + 1))
    (k : ℕ∞) :
    thresholdSteadyReward p q r lam k ≤ thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) := by
  cases k with
  | top => exact steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hle
  | coe m =>
    rcases le_or_gt m n with hmn | hnm
    · exact (steadyReward_lt_of_gt_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt hmn).le
    · exact steadyReward_ge_of_le_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hle hnm

/-- In the second regime, threshold `n + 1` strictly dominates every threshold `k ≤ n`. -/
theorem steadyReward_lt_succ_of_mem_Ioc_of_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hgt : intersectionLambda p q r n < lam) {k : ℕ∞} (hk : k ≤ (n : ℕ∞)) :
    thresholdSteadyReward p q r lam k < thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) := by
  cases k with
  | top => exact absurd hk (by simp)
  | coe m => exact steadyReward_lt_of_gt_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt (Nat.cast_le.mp hk)

/-- In the second regime, threshold `n + 1` strictly dominates every threshold `k ≥ n + 3`
(including `k = ⊤`). -/
theorem steadyReward_lt_succ_of_mem_Ioc_of_add_three_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hle : lam ≤ intersectionLambda p q r (n + 1)) {k : ℕ∞} (hk : ((n + 3 : ℕ) : ℕ∞) ≤ k) :
    thresholdSteadyReward p q r lam k < thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  have h31 :
      thresholdSteadyReward p q r lam ((n + 3 : ℕ) : ℕ∞) <
        thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) :=
    lt_of_lt_of_le
      (steadyReward_gt_succ_of_lt hp₀ hp₁ hq₀ hq₁
        (lt_of_le_of_lt hle (hsm (Nat.lt_succ_self (n + 1)))))
      (steadyReward_ge_succ_of_le hp₀ hp₁ hq₀ hq₁ hle)
  have hlam3 : lam ≤ intersectionLambda p q r (n + 3) := le_trans hle (hsm.monotone (by omega))
  cases k with
  | top => exact lt_of_le_of_lt (steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam3) h31
  | coe m =>
    exact lt_of_le_of_lt
      (steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam3 (Nat.cast_le.mp hk)) h31

/-- Strict optimality in the interior of the second regime
(`intersectionLambda p q r n < lam < intersectionLambda p q r (n + 1)`): threshold `n + 1` strictly
dominates every `k ≠ n + 1` in `ℕ∞`. -/
theorem steadyReward_lt_succ_of_mem_Ioo {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hgt : intersectionLambda p q r n < lam) (hlt : lam < intersectionLambda p q r (n + 1))
    {k : ℕ∞} (hk : k ≠ ((n + 1 : ℕ) : ℕ∞)) :
    thresholdSteadyReward p q r lam k < thresholdSteadyReward p q r lam ((n + 1 : ℕ) : ℕ∞) := by
  have h21 := steadyReward_gt_succ_of_lt hp₀ hp₁ hq₀ hq₁ hlt
  have hlam2 : lam ≤ intersectionLambda p q r (n + 2) :=
    (lt_trans hlt (intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
      (Nat.lt_succ_self (n + 1)))).le
  cases k with
  | top => exact lt_of_le_of_lt (steadyReward_top_le_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam2) h21
  | coe m =>
    rcases lt_trichotomy m (n + 1) with hmlt | rfl | hmgt
    · exact steadyReward_lt_of_gt_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt (Nat.lt_succ_iff.mp hmlt)
    · exact absurd rfl hk
    · exact lt_of_le_of_lt
        (steadyReward_antitone_tail hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam2 (Nat.succ_le_of_lt hmgt)) h21

/-- Third regime (`intersectionLambdaTop p q r ≤ lam`): `thresholdSteadyReward` is strictly
increasing along finite thresholds `k : ℕ`, and every finite threshold `k` is strictly dominated by
both `k + 1` and the infinite threshold `⊤`. -/
theorem steadyReward_lt_top_of_ge {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : intersectionLambdaTop p q r ≤ lam) (k : ℕ) :
    thresholdSteadyReward p q r lam (k : ℕ∞) <
        thresholdSteadyReward p q r lam ((k + 1 : ℕ) : ℕ∞) ∧
      thresholdSteadyReward p q r lam (k : ℕ∞) < thresholdSteadyReward p q r lam ⊤ := by
  have hsm : StrictMono (fun m : ℕ ↦ thresholdSteadyReward p q r lam (m : ℕ∞)) :=
    strictMono_nat_of_lt_succ fun m ↦
      steadyReward_lt_succ_of_gt hp₀ hp₁ hq₀ hq₁
        (lt_of_lt_of_le (intersectionLambda_lt_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ m) hlam)
  have hstep := hsm (Nat.lt_succ_self k)
  have hshift := (tendsto_thresholdSteadyReward_coe hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).comp
    (tendsto_add_atTop_nat (k + 1))
  have hle_top :
      thresholdSteadyReward p q r lam ((k + 1 : ℕ) : ℕ∞) ≤
        thresholdSteadyReward p q r lam ⊤ :=
    ge_of_tendsto' hshift fun j ↦ hsm.monotone (Nat.le_add_left (k + 1) j)
  exact ⟨hstep, lt_of_lt_of_le hstep hle_top⟩

/-- In the third regime (`intersectionLambdaTop p q r ≤ lam`), the infinite threshold `⊤` maximizes
`thresholdSteadyReward p q r lam` over all `k : ℕ∞`. -/
theorem steadyReward_le_top_of_ge {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : intersectionLambdaTop p q r ≤ lam) (k : ℕ∞) :
    thresholdSteadyReward p q r lam k ≤ thresholdSteadyReward p q r lam ⊤ := by
  cases k with
  | top => exact le_rfl
  | coe k => exact (steadyReward_lt_top_of_ge hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam k).2.le

/-- Optimal threshold selector in `ℕ∞` as a function of the energy weight `lam`: the infimum in
`ℕ∞` of all finite indices `k : ℕ` satisfying `lam ≤ intersectionLambda p q r k` (`⊤` when none
exist). -/
noncomputable def optimalThreshold (p q r lam : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | lam ≤ intersectionLambda p q r k})

/-- Definitional formula for `optimalThreshold`. -/
lemma optimalThreshold_def (p q r lam : ℝ) :
    optimalThreshold p q r lam =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | lam ≤ intersectionLambda p q r k}) := by
  rfl

/-- Evaluation of `optimalThreshold` in the first regime `lam ≤ intersectionLambda p q r 0`. -/
lemma optimalThreshold_of_le_zero {p q r lam : ℝ} (hlam : lam ≤ intersectionLambda p q r 0) :
    optimalThreshold p q r lam = 0 := by
  rw [optimalThreshold_def]
  exact le_antisymm (sInf_le ⟨0, hlam, rfl⟩) zero_le

/-- Evaluation of `optimalThreshold` in the second regime
`intersectionLambda p q r n < lam ≤ intersectionLambda p q r (n + 1)`. -/
theorem optimalThreshold_of_mem_Ioc {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hgt : intersectionLambda p q r n < lam) (hle : lam ≤ intersectionLambda p q r (n + 1)) :
    optimalThreshold p q r lam = ((n + 1 : ℕ) : ℕ∞) := by
  have hsm := intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
  rw [optimalThreshold_def]
  refine le_antisymm (sInf_le ⟨n + 1, hle, rfl⟩) (le_sInf ?_)
  rintro _ ⟨k, hk, rfl⟩
  rw [Nat.cast_le]
  by_contra hlt
  exact not_lt_of_ge (le_trans hk (hsm.monotone (Nat.lt_succ_iff.mp (lt_of_not_ge hlt)))) hgt

/-- Evaluation of `optimalThreshold` in the third regime `intersectionLambdaTop p q r ≤ lam`. -/
theorem optimalThreshold_of_ge_top {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : intersectionLambdaTop p q r ≤ lam) :
    optimalThreshold p q r lam = ⊤ := by
  rw [optimalThreshold_def]
  have hemp : ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | lam ≤ intersectionLambda p q r k}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro k hk _
    exact not_lt_of_ge hk
      (lt_of_lt_of_le (intersectionLambda_lt_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k) hlam)
  rw [hemp, sInf_empty]

/-- Universal optimality of `optimalThreshold p q r lam` among all thresholds `k : ℕ∞`. -/
theorem steadyReward_le_optimalThreshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (k : ℕ∞) :
    thresholdSteadyReward p q r lam k ≤
      thresholdSteadyReward p q r lam (optimalThreshold p q r lam) := by
  classical
  by_cases h0 : lam ≤ intersectionLambda p q r 0
  · rw [optimalThreshold_of_le_zero h0]
    exact steadyReward_le_zero_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ h0 k
  · by_cases hex : ∃ n : ℕ, lam ≤ intersectionLambda p q r (n + 1)
    · let n := Nat.find hex
      have hle : lam ≤ intersectionLambda p q r (n + 1) := Nat.find_spec hex
      have hgt : intersectionLambda p q r n < lam := by
        rcases eq_or_ne n 0 with hn0 | hnne
        · exact hn0 ▸ lt_of_not_ge h0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnne
          exact hm ▸ lt_of_not_ge (Nat.find_min hex (show m < n by omega))
      rw [optimalThreshold_of_mem_Ioc hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt hle]
      exact steadyReward_le_succ_of_mem_Ioc hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt hle k
    · have hall : ∀ m : ℕ, intersectionLambda p q r m < lam := fun m ↦ by
        cases m with
        | zero => exact lt_of_not_ge h0
        | succ m => exact lt_of_not_ge fun hm ↦ hex ⟨m, hm⟩
      have htop : intersectionLambdaTop p q r ≤ lam :=
        le_of_tendsto' (tendsto_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁) fun m ↦ (hall m).le
      rw [optimalThreshold_of_ge_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ htop]
      exact steadyReward_le_top_of_ge hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ htop k

/-- Universal optimality of `thresholdPolicy (optimalThreshold p q r lam)` among all threshold
jamming policies with respect to the infinite-horizon POMDP average causal reward. -/
theorem avgCausalReward_threshold_le_optimalThreshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (n : ℕ∞) (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam (stationaryCausalPolicy (thresholdPolicy n)) k₀ ≤
      avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
        (stationaryCausalPolicy (thresholdPolicy (optimalThreshold p q r lam))) k₀ := by
  rw [avgCausalReward_threshold_eq_steadyReward hp₀ hp₁ hq₀ hq₁ hr₀ hr₁,
    avgCausalReward_threshold_eq_steadyReward hp₀ hp₁ hq₀ hq₁ hr₀ hr₁]
  exact steadyReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam n

end OptimalThresholdRegimes

end Papers.arxiv_2409_16794

end
