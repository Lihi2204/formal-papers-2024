module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2406_15945.AntennaPatternsAndRates

/-!
# Angular Expectations for $e(\theta)$, $L = 4$ $r^2(\theta)$, and Erratum 5 Counterexamples

This module formalizes the $L = 4$ directive angular expectation `expectedRateSqL4Dir`, all
Table I probing-power angular expectations (`expectedProbingPower*`) and Remark 4 comparisons for
$L \in \{2, 3, 4\}$, and the formal Erratum 5 counterexamples separating the exact and leading-order
scaling laws from printed exponent and expectation discrepancies in `arXiv:2406.15945v2`.

## Main declarations

* `Papers.arxiv_2406_15945.expectedRateSqL4Dir`, `expectedRateSqL4Dir_eq`,
  `expectedRateSqL4DirPrinted_eq`, `expectedRateSqL4Dir_gt_L4Iso`, `expectedRateSqL4Dir_gt_L2`:
  $L = 4$ directive angular expectation $\frac{3\pi^2}{256} N^3$ and comparisons.
* `Papers.arxiv_2406_15945.expectedProbingPowerL2`, `expectedProbingPowerL2_eq`,
  `expectedProbingPowerL3Iso`, `expectedProbingPowerL3Iso_eq`, `expectedProbingPowerL3Dir`,
  `expectedProbingPowerL3DirPhase1_eq`, `expectedProbingPowerL3DirPhase2_eq`,
  `expectedProbingPowerL3Dir_eq`, `expectedProbingPowerL4Iso`, `expectedProbingPowerL4Iso_eq`,
  `expectedProbingPowerL4Dir`, `expectedProbingPowerL4Dir_eq`,
  `expectedProbingPowerL2_lt_L3Dir`, `expectedProbingPowerL3Dir_gt_L3Iso`,
  `expectedProbingPowerL3Dir_lt_L4Dir`, `expectedProbingPowerL4Dir_gt_L4Iso`:
  Exact angular expectations and Remark 4 orderings for probing power $e(\theta)$.
* `Papers.arxiv_2406_15945.angleRateSqLeadL4_ne_printedN2_counterexample`,
  `probingPowerExact_L2_iso_ne_printedN2_counterexample`,
  `expectedProbingPowerL3Dir_ne_four_thirds`, `expectedProbingPowerL3Dir_lt_printed`:
  Erratum 5 counterexamples for the $L = 4$ $N^2$ exponent, Table I $e(\theta)$ $N^2$ scaling,
  and $L = 3$ directive expectation rational rounding.

## Source correspondence

* Section III.B: $L = 4$ squared angle rate scaling.
* Section III.C: Table I
  probing-power expectations and Remark 4 comparisons.
* Appendix A.5: $L = 4$ directive
  angular expectation.

## Formalization Notes

* In Section III.B `\label{eq_L_4_r}` (arXiv:2406.15945v2, line 422), the $L = 4$ squared angle
  rate prints exponent $N^2$ instead of $N^3$, whereas `\label{eq_rate_insight2}` (line 378),
  Table I `\label{tab2}` (lines 484–486), and Appendix A.5 `\label{eq_app_rate_L4N_scaling}`
  (line 817) all scale as $N^3$. `angleRateSqLeadL4_ne_printedN2_counterexample` proves at
  $N = 8$ ($M = 2$), $\theta = \pi / 2$ with `isoGainLocal` that both `angleRateSqLead` and
  `angleRateSqExact` disagree with the printed $N^2$ expression.
* In Section III.C Table I `\label{tab2}` (arXiv:2406.15945v2, lines 471–486), the $e(\theta)$ and
  $\mathbb{E}_\theta\{e(\theta)\}$ columns print $N^2$ instead of $N$ (verified against
  `probingPowerExact` at $L = 2$, $M = 2$, $N = 4$ in
  `probingPowerExact_L2_iso_ne_printedN2_counterexample`), and the $L = 3$ directive expectation
  prints $1.33 P^{\mathrm{tr}} N^2$ ($4 / 3 \approx 1.33$) whereas the exact integral on both
  $[0, \pi / 3]$ and $[\pi / 3, 2\pi / 3]$ equals $\frac{4}{\pi} P^{\mathrm{tr}} N \approx 1.273
  P^{\mathrm{tr}} N$ (`expectedProbingPowerL3DirPhase1_eq`, `expectedProbingPowerL3DirPhase2_eq`,
  `expectedProbingPowerL3Dir_ne_four_thirds`, `expectedProbingPowerL3Dir_lt_printed`).
* Integrating the sign-flipped Table I printed expression `tableRateSqL4DirPrinted` over
  $[-\pi / 4, \pi / 4]$ yields the same angular expectation $\frac{3\pi^2}{256} N^3$ as
  `expectedRateSqL4Dir` (`expectedRateSqL4Dir_eq`, `expectedRateSqL4DirPrinted_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix

private theorem integral_cos_four_mul_zero :
    ∫ θ in (-Real.pi / 4)..(Real.pi / 4), Real.cos (4 * θ) = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi / 4) (Real.pi / 4),
      HasDerivAt (fun t ↦ Real.sin (4 * t) / 4) (Real.cos (4 * θ)) θ := fun θ _ ↦ by
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 θ := by simpa using (hasDerivAt_id θ).const_mul 4
    convert h4.sin.div_const 4 using 1; ring
  have hc : ContinuousOn (fun θ ↦ Real.cos (4 * θ)) (Set.uIcc (-Real.pi / 4) (Real.pi / 4)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring,
    show (4 : ℝ) * (-Real.pi / 4) = -Real.pi by ring, Real.sin_pi, Real.sin_neg,
    neg_zero, zero_div, sub_zero]

/-- Angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Dir}}$ over
$[-\pi / 4, \pi / 4]$. -/
noncomputable def expectedRateSqL4Dir (N : ℕ) : ℝ :=
  (2 / Real.pi) * (∫ θ in (-Real.pi / 4)..(Real.pi / 4), rateSqL4DirEq39a N θ)

/-- Definitional expansion of `expectedRateSqL4Dir`. -/
theorem expectedRateSqL4Dir_def (N : ℕ) :
    expectedRateSqL4Dir N =
      (2 / Real.pi) * (∫ θ in (-Real.pi / 4)..(Real.pi / 4), rateSqL4DirEq39a N θ) := rfl

/-- Angular expectation $\frac{2}{\pi} \int_{-\pi / 4}^{\pi / 4} \frac{\cos^2(2\theta) + 1}{128}
\pi^2 N^3\,d\theta = \frac{3\pi^2}{256} N^3$ for $L = 4$ directive. -/
theorem expectedRateSqL4Dir_eq (N : ℕ) :
    expectedRateSqL4Dir N = (3 * Real.pi ^ 2 / 256) * (N : ℝ) ^ 3 := by
  unfold expectedRateSqL4Dir
  have h_eq : rateSqL4DirEq39a N = fun θ ↦ (3 * Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) +
      (Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) * Real.cos (4 * θ) := by
    ext θ; rw [rateSqL4DirEq39a_eq_repaired, rateSqL4DirRepaired_def]; ring
  have hc : ContinuousOn (fun θ ↦ (Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) * Real.cos (4 * θ))
      (Set.uIcc (-Real.pi / 4) (Real.pi / 4)) := by fun_prop
  rw [h_eq, intervalIntegral.integral_add intervalIntegrable_const hc.intervalIntegrable,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_four_mul_zero, smul_eq_mul, mul_zero, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Integrating `tableRateSqL4DirPrinted` over $[-\pi / 4, \pi / 4]$ yields the same angular
expectation $\frac{3\pi^2}{256} N^3$. -/
theorem expectedRateSqL4DirPrinted_eq (N : ℕ) :
    (2 / Real.pi) * (∫ θ in (-Real.pi / 4)..(Real.pi / 4), tableRateSqL4DirPrinted N θ) =
      (3 * Real.pi ^ 2 / 256) * (N : ℝ) ^ 3 := by
  have h_eq : tableRateSqL4DirPrinted N = fun θ ↦ (3 * Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) -
      (Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) * Real.cos (4 * θ) := by
    ext θ; rw [tableRateSqL4DirPrinted_def]; ring
  have hc : ContinuousOn (fun θ ↦ (Real.pi ^ 2 * (N : ℝ) ^ 3 / 256) * Real.cos (4 * θ))
      (Set.uIcc (-Real.pi / 4) (Real.pi / 4)) := by fun_prop
  rw [h_eq, intervalIntegral.integral_sub intervalIntegrable_const hc.intervalIntegrable,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_four_mul_zero, smul_eq_mul, mul_zero, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- For $L = 4$ and $N > 0$, the directive expected squared angle rate `expectedRateSqL4Dir N`
($\frac{3\pi^2}{256} N^3$) strictly exceeds the isotropic expectation `expectedRateSqL4Iso N`
($\frac{\pi^2}{96} N^3$). -/
theorem expectedRateSqL4Dir_gt_L4Iso (N : ℕ) (hN : 0 < N) :
    expectedRateSqL4Iso N < expectedRateSqL4Dir N := by
  rw [expectedRateSqL4Iso_eq, expectedRateSqL4Dir_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- For $N > 0$, the $L = 4$ directive expected squared angle rate `expectedRateSqL4Dir N`
($\frac{3\pi^2}{256} N^3$) strictly exceeds the $L = 2$ expected squared angle rate
`expectedRateSqL2 N` ($\frac{\pi^2}{96} N^3$). -/
theorem expectedRateSqL4Dir_gt_L2 (N : ℕ) (hN : 0 < N) :
    expectedRateSqL2 N < expectedRateSqL4Dir N := by
  rw [expectedRateSqL2_eq, expectedRateSqL4Dir_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-! ### Angular Expectations and Comparisons for Probing Power $e(\theta)$ -/

/-- Angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=2}$ of the $L = 2$ probing power over
$[-\pi / 2, \pi / 2]$. -/
noncomputable def expectedProbingPowerL2 (P_tr : ℝ) (N : ℕ) : ℝ :=
  (1 / Real.pi) * (∫ _ in (-Real.pi / 2)..(Real.pi / 2), P_tr * (N : ℝ))

/-- Definitional expansion of `expectedProbingPowerL2`. -/
theorem expectedProbingPowerL2_def (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL2 P_tr N =
      (1 / Real.pi) * (∫ _ in (-Real.pi / 2)..(Real.pi / 2), P_tr * (N : ℝ)) := rfl

/-- Angular expectation $\frac{1}{\pi} \int_{-\pi / 2}^{\pi / 2} P^{\mathrm{tr}} N\,d\theta =
P^{\mathrm{tr}} N$ for $L = 2$ probing power. -/
theorem expectedProbingPowerL2_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL2 P_tr N = P_tr * (N : ℝ) := by
  unfold expectedProbingPowerL2
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Full-period angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Iso}}$ over
$[0, 2\pi / 3]$ combining Phase 1 $[0, \pi / 3]$ and Phase 2 $[\pi / 3, 2\pi / 3]$. -/
noncomputable def expectedProbingPowerL3Iso (P_tr : ℝ) (N : ℕ) : ℝ :=
  (3 / (2 * Real.pi)) *
    ((∫ _ in (0 : ℝ)..(Real.pi / 3), (2 / 3) * P_tr * (N : ℝ)) +
      (∫ _ in (Real.pi / 3)..(2 * Real.pi / 3), (4 / 3) * P_tr * (N : ℝ)))

/-- Definitional expansion of `expectedProbingPowerL3Iso`. -/
theorem expectedProbingPowerL3Iso_def (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL3Iso P_tr N =
      (3 / (2 * Real.pi)) *
        ((∫ _ in (0 : ℝ)..(Real.pi / 3), (2 / 3) * P_tr * (N : ℝ)) +
          (∫ _ in (Real.pi / 3)..(2 * Real.pi / 3), (4 / 3) * P_tr * (N : ℝ))) := rfl

/-- Full-period angular expectation $\frac{3}{2\pi} (\int_0^{\pi / 3} \frac{2}{3} P^{\mathrm{tr}} N
\,d\theta + \int_{\pi / 3}^{2\pi / 3} \frac{4}{3} P^{\mathrm{tr}} N\,d\theta) = P^{\mathrm{tr}} N$
for $L = 3$ isotropic probing power. -/
theorem expectedProbingPowerL3Iso_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL3Iso P_tr N = P_tr * (N : ℝ) := by
  unfold expectedProbingPowerL3Iso
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Full-period angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Dir}}$ over
$[0, 2\pi / 3]$ combining Phase 1 $[0, \pi / 3]$ and Phase 2 $[\pi / 3, 2\pi / 3]$. -/
noncomputable def expectedProbingPowerL3Dir (P_tr : ℝ) (N : ℕ) : ℝ :=
  (3 / (2 * Real.pi)) *
    ((∫ θ in (0 : ℝ)..(Real.pi / 3), (4 / 3) * P_tr * (N : ℝ) * Real.cos (θ - Real.pi / 6)) +
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), (4 / 3) * P_tr * (N : ℝ) * Real.sin θ))

/-- Definitional expansion of `expectedProbingPowerL3Dir`. -/
theorem expectedProbingPowerL3Dir_def (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL3Dir P_tr N =
      (3 / (2 * Real.pi)) *
        ((∫ θ in (0 : ℝ)..(Real.pi / 3),
            (4 / 3) * P_tr * (N : ℝ) * Real.cos (θ - Real.pi / 6)) +
          (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            (4 / 3) * P_tr * (N : ℝ) * Real.sin θ)) := rfl

/-- Angular expectation $\frac{3}{\pi} \int_0^{\pi / 3} \frac{4}{3} P^{\mathrm{tr}} N
\cos(\theta - \pi / 6)\,d\theta = \frac{4}{\pi} P^{\mathrm{tr}} N$ for $L = 3$ directive Phase 1. -/
theorem expectedProbingPowerL3DirPhase1_eq (P_tr : ℝ) (N : ℕ) :
    (3 / Real.pi) *
      (∫ θ in (0 : ℝ)..(Real.pi / 3), (4 / 3) * P_tr * (N : ℝ) * Real.cos (θ - Real.pi / 6)) =
      (4 / Real.pi) * P_tr * (N : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_cos_sub_pi_div_six, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

/-- Angular expectation $\frac{3}{\pi} \int_{\pi / 3}^{2\pi / 3} \frac{4}{3} P^{\mathrm{tr}} N
\sin(\theta)\,d\theta = \frac{4}{\pi} P^{\mathrm{tr}} N$ for $L = 3$ directive in Phase 2. -/
theorem expectedProbingPowerL3DirPhase2_eq (P_tr : ℝ) (N : ℕ) :
    (3 / Real.pi) *
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), (4 / 3) * P_tr * (N : ℝ) * Real.sin θ) =
      (4 / Real.pi) * P_tr * (N : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_sin_phase2, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

/-- Full-period angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Dir}} =
\frac{4}{\pi} P^{\mathrm{tr}} N$ over $[0, 2\pi / 3]$. -/
theorem expectedProbingPowerL3Dir_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL3Dir P_tr N = (4 / Real.pi) * P_tr * (N : ℝ) := by
  unfold expectedProbingPowerL3Dir
  rw [intervalIntegral.integral_const_mul, integral_cos_sub_pi_div_six, mul_one,
    intervalIntegral.integral_const_mul, integral_sin_phase2, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=4}^{\mathrm{Iso}}$ over
$[-\pi / 4, \pi / 4]$. -/
noncomputable def expectedProbingPowerL4Iso (P_tr : ℝ) (N : ℕ) : ℝ :=
  (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), P_tr * (N : ℝ))

/-- Definitional expansion of `expectedProbingPowerL4Iso`. -/
theorem expectedProbingPowerL4Iso_def (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL4Iso P_tr N =
      (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), P_tr * (N : ℝ)) := rfl

/-- Angular expectation $\frac{2}{\pi} \int_{-\pi / 4}^{\pi / 4} P^{\mathrm{tr}} N\,d\theta =
P^{\mathrm{tr}} N$ for $L = 4$ isotropic probing power. -/
theorem expectedProbingPowerL4Iso_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL4Iso P_tr N = P_tr * (N : ℝ) := by
  unfold expectedProbingPowerL4Iso
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Angular expectation $\mathbb{E}_\theta\{e(\theta)\}|_{L=4}^{\mathrm{Dir}}$ over
$[-\pi / 4, \pi / 4]$. -/
noncomputable def expectedProbingPowerL4Dir (P_tr : ℝ) (N : ℕ) : ℝ :=
  (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), (3 / 2) * P_tr * (N : ℝ))

/-- Definitional expansion of `expectedProbingPowerL4Dir`. -/
theorem expectedProbingPowerL4Dir_def (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL4Dir P_tr N =
      (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), (3 / 2) * P_tr * (N : ℝ)) := rfl

/-- Angular expectation $\frac{2}{\pi} \int_{-\pi / 4}^{\pi / 4} \frac{3}{2} P^{\mathrm{tr}} N
\,d\theta = \frac{3}{2} P^{\mathrm{tr}} N$ for $L = 4$ directive probing power. -/
theorem expectedProbingPowerL4Dir_eq (P_tr : ℝ) (N : ℕ) :
    expectedProbingPowerL4Dir P_tr N = (3 / 2) * P_tr * (N : ℝ) := by
  unfold expectedProbingPowerL4Dir
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, the $L = 3$ directive expected probing power
`expectedProbingPowerL3Dir P_tr N` ($\frac{4}{\pi} P^{\mathrm{tr}} N$) strictly exceeds the $L = 2$
expected probing power `expectedProbingPowerL2 P_tr N` ($P^{\mathrm{tr}} N$). -/
theorem expectedProbingPowerL2_lt_L3Dir (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL2 P_tr N < expectedProbingPowerL3Dir P_tr N := by
  rw [expectedProbingPowerL2_eq, expectedProbingPowerL3Dir_eq]
  have hPN : 0 < P_tr * (N : ℝ) := by positivity
  have h_gt_one : 1 < 4 / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  simpa [mul_assoc] using mul_lt_mul_of_pos_right h_gt_one hPN

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, the $L = 3$ directive expected probing power strictly
exceeds the $L = 3$ full-period isotropic expectation. -/
theorem expectedProbingPowerL3Dir_gt_L3Iso (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL3Iso P_tr N < expectedProbingPowerL3Dir P_tr N := by
  rw [expectedProbingPowerL3Iso_eq, ← expectedProbingPowerL2_eq]
  exact expectedProbingPowerL2_lt_L3Dir P_tr N hP hN

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, the $L = 4$ directive expected probing power
`expectedProbingPowerL4Dir P_tr N` ($\frac{3}{2} P^{\mathrm{tr}} N$) strictly exceeds
`expectedProbingPowerL3Dir P_tr N` ($\frac{4}{\pi} P^{\mathrm{tr}} N$). -/
theorem expectedProbingPowerL3Dir_lt_L4Dir (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL3Dir P_tr N < expectedProbingPowerL4Dir P_tr N := by
  rw [expectedProbingPowerL3Dir_eq, expectedProbingPowerL4Dir_eq]
  have hPN : 0 < P_tr * (N : ℝ) := by positivity
  have h_lt : 4 / Real.pi < 3 / 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  simpa [mul_assoc] using mul_lt_mul_of_pos_right h_lt hPN

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, the $L = 4$ directive expected probing power strictly
exceeds the $L = 4$ isotropic expectation. -/
theorem expectedProbingPowerL4Dir_gt_L4Iso (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL4Iso P_tr N < expectedProbingPowerL4Dir P_tr N := by
  rw [expectedProbingPowerL4Iso_eq, expectedProbingPowerL4Dir_eq]
  have hPN : 0 < P_tr * (N : ℝ) := by positivity
  linarith

/-! ### Source Discrepancy Counterexamples for Exponent and Expectation Discrepancies -/

private theorem isoGainLocal_sector4_on_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :
    isoGainLocal (t - sectorAngle 4 1) = 2 ∧ isoGainLocal (t - sectorAngle 4 2) = 0 ∧
      isoGainLocal (t - sectorAngle 4 3) = 0 ∧ isoGainLocal (t - sectorAngle 4 4) = 2 := by
  have hpi := Real.pi_pos
  have hc1 : 0 < Real.cos (t - 3 * Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, hpi]⟩
  have hc4 : 0 < Real.cos (t - Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hpi], by linarith [ht.2]⟩
  have ha1 : t - sectorAngle 4 1 = t - 3 * Real.pi / 4 := by rw [sectorAngle_def]; push_cast; ring
  have ha2 : t - sectorAngle 4 2 = (t - Real.pi / 4) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha3 : t - sectorAngle 4 3 = (t - 3 * Real.pi / 4) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have ha4 : t - sectorAngle 4 4 = (t - Real.pi / 4) - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  refine ⟨by simp [isoGainLocal_def, ha1, hc1.le], ?_, ?_,
    by simp [isoGainLocal_def, ha4, Real.cos_sub_two_pi, hc4.le]⟩
  · have hn : ¬ 0 ≤ Real.cos (t - sectorAngle 4 2) := by rw [ha2, Real.cos_sub_pi]; linarith
    simp [isoGainLocal_def, hn]
  · have hn : ¬ 0 ≤ Real.cos (t - sectorAngle 4 3) := by rw [ha3, Real.cos_sub_pi]; linarith
    simp [isoGainLocal_def, hn]

private theorem hasDerivAt_sqrt_isoGainLocal_sector4 (l : ℕ) (hl : l ∈ Finset.Icc 1 4) :
    HasDerivAt (fun t ↦ Real.sqrt (isoGainLocal (t - sectorAngle 4 l))) 0 (Real.pi / 2) := by
  have h_mem : Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∈ nhds (Real.pi / 2) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hl_cases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
  rcases hl_cases with rfl | rfl | rfl | rfl
  · exact (hasDerivAt_const (Real.pi / 2) (Real.sqrt 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ by rw [(isoGainLocal_sector4_on_Ioo ht).1])
  · exact (hasDerivAt_const (Real.pi / 2) 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ by
        rw [(isoGainLocal_sector4_on_Ioo ht).2.1, Real.sqrt_zero])
  · exact (hasDerivAt_const (Real.pi / 2) 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ by
        rw [(isoGainLocal_sector4_on_Ioo ht).2.2.1, Real.sqrt_zero])
  · exact (hasDerivAt_const (Real.pi / 2) (Real.sqrt 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem h_mem fun t ht ↦ by rw [(isoGainLocal_sector4_on_Ioo ht).2.2.2])

/-- Counterexample at $L = 4$, $M = 2$ ($N = 8$), $\theta = \pi / 2$ under `isoGainLocal` proving
that both `angleRateSqLead 4 8 F (Real.pi / 2)` ($\frac{16}{3} \pi^2$) and
`angleRateSqExact 4 2 F (Real.pi / 2)` ($5 \pi^2$) disagree with the $N^2$-scaled expression. -/
theorem angleRateSqLeadL4_ne_printedN2_counterexample :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 4 l))
    let printedN2 : ℝ :=
      (((F (Real.pi / 2) 1) ^ 2 * (2 * Real.sin (Real.pi / 2 - sectorAngle 4 1) ^ 2 + 1) +
        (F (Real.pi / 2) 4) ^ 2 * (2 * Real.sin (Real.pi / 2 - sectorAngle 4 4) ^ 2 + 1)) *
        Real.pi ^ 2 / 768) * ((8 : ℕ) : ℝ) ^ 2
    angleRateSqLead 4 8 F (Real.pi / 2) ≠ printedN2 ∧
      angleRateSqExact 4 2 F (Real.pi / 2) ≠ printedN2 := by
  intro F printedN2; have hpi := Real.pi_pos
  obtain ⟨hg1, hg2, hg3, hg4⟩ :=
    isoGainLocal_sector4_on_Ioo (t := Real.pi / 2) ⟨by linarith, by linarith⟩
  have hF1 : F (Real.pi / 2) 1 = Real.sqrt 2 := by dsimp [F]; rw [hg1]
  have hF2 : F (Real.pi / 2) 2 = 0 := by dsimp [F]; rw [hg2, Real.sqrt_zero]
  have hF3 : F (Real.pi / 2) 3 = 0 := by dsimp [F]; rw [hg3, Real.sqrt_zero]
  have hF4 : F (Real.pi / 2) 4 = Real.sqrt 2 := by dsimp [F]; rw [hg4]
  have hs1 : Real.sin (Real.pi / 2 - sectorAngle 4 1) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 - sectorAngle 4 1 = -(Real.pi / 4) by
      rw [sectorAngle_def]; push_cast; ring,
      Real.sin_neg, Real.sin_pi_div_four, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : Real.sin (Real.pi / 2 - sectorAngle 4 4) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 - sectorAngle 4 4 = Real.pi / 4 - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_two_pi, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have h_printed : printedN2 = (2 / 3) * Real.pi ^ 2 := by
    dsimp [printedN2]; rw [hF1, hF4, hs1, hs4, Real.sq_sqrt (by norm_num)]; norm_num; ring
  have h_lead : angleRateSqLead 4 8 F (Real.pi / 2) = (16 / 3) * Real.pi ^ 2 := by
    rw [angleRateSqLead_four_eq_L4 8 F (Real.pi / 2) hF2 hF3,
      angleRateSqLeadL4_uniform_eq (Real.sqrt 2) 8 F (Real.pi / 2) hF1 hF4,
      Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h_exact : angleRateSqExact 4 2 F (Real.pi / 2) = 5 * Real.pi ^ 2 := by
    rw [angleRateSqExact_eq_closedForm 4 2 (by decide) F (fun _ _ ↦ 0) (Real.pi / 2)
      (fun l hl ↦ hasDerivAt_sqrt_isoGainLocal_sector4 l hl), show (4 * 2 : ℕ) = 8 by rfl,
      angleRateSqClosedForm_eq_tan (by decide), sum_Icc_four, hF1, hF2, hF3, hF4, hs1, hs4,
      Real.sq_sqrt (by norm_num)]
    have htan : Real.tan (Real.pi / (4 : ℕ)) = 1 := by push_cast; exact Real.tan_pi_div_four
    rw [htan]; push_cast; ring
  rw [h_lead, h_exact, h_printed]
  exact ⟨fun h ↦ by linarith [sq_pos_of_pos hpi], fun h ↦ by linarith [sq_pos_of_pos hpi]⟩

/-- Counterexample at $L = 2$, $M = 2$ ($N = 4$), $P^{\mathrm{tr}} = 1$, $\theta = 0$ under
`isoGainLocal` proving `probingPowerExact 1 2 2 F 0 = 4` and inequality with
$P^{\mathrm{tr}} N^2$. -/
theorem probingPowerExact_L2_iso_ne_printedN2_counterexample :
    let F : ℝ → ℕ → ℝ := fun t l ↦ Real.sqrt (isoGainLocal (t - sectorAngle 2 l))
    probingPowerExact 1 2 2 F 0 = 4 ∧ probingPowerExact 1 2 2 F 0 ≠ 1 * ((4 : ℕ) : ℝ) ^ 2 := by
  intro F
  have hF1 : F 0 1 = 0 := by
    dsimp [F]; rw [isoGainLocal_def]
    have hc : ¬ 0 ≤ Real.cos ((0 : ℝ) - sectorAngle 2 1) := by
      rw [show (0 : ℝ) - sectorAngle 2 1 = -Real.pi by rw [sectorAngle_def]; push_cast; ring,
        Real.cos_neg, Real.cos_pi]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Real.sqrt_zero]
  have hF2 : F 0 2 = Real.sqrt 2 := by
    dsimp [F]
    rw [isoGainLocal_def, sectorAngle_two_two, zero_sub, Real.cos_neg, Real.cos_two_pi,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
  have h_val : probingPowerExact 1 2 2 F 0 = 4 := by
    rw [probingPowerExact_def]
    have h_entry : ∀ m : Fin 2,
        ‖∑ l ∈ Finset.Icc 1 2, patternWeightedTxSector 2 2 l F 0 m‖ ^ 2 = 2 := fun m ↦ by
      rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
        patternWeightedTxSector_def 2 2 1, hF1, Complex.ofReal_zero, zero_mul, zero_add,
        norm_patternWeightedTxSector_sq, hF2, Real.sq_sqrt (by norm_num)]
    simp_rw [h_entry]; norm_num
  exact ⟨h_val, by rw [h_val]; norm_num⟩

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, `expectedProbingPowerL3Dir P_tr N`
($\frac{4}{\pi} P^{\mathrm{tr}} N$) differs from $\frac{4}{3} P^{\mathrm{tr}} N$. -/
theorem expectedProbingPowerL3Dir_ne_four_thirds (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr)
    (hN : 0 < N) :
    expectedProbingPowerL3Dir P_tr N ≠ (4 / 3) * P_tr * (N : ℝ) := by
  rw [expectedProbingPowerL3Dir_eq]
  intro h
  have hPN : P_tr * (N : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_coeff : (4 / Real.pi : ℝ) = 4 / 3 :=
    mul_right_cancel₀ hPN (by linear_combination h)
  have : Real.pi = 3 := by field_simp [hpi] at h_coeff; linarith
  linarith [Real.pi_gt_three]

/-- Numerical bound $\mathbb{E}_\theta\{e(\theta)\}|_{L=3}^{\mathrm{Dir}} =
\frac{4}{\pi} P^{\mathrm{tr}} N < 1.28 P^{\mathrm{tr}} N$ separating $\frac{4}{\pi} \approx 1.273$
from the rational approximation $1.33$. -/
theorem expectedProbingPowerL3Dir_lt_printed (P_tr : ℝ) (N : ℕ) (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL3Dir P_tr N < (128 / 100) * P_tr * (N : ℝ) := by
  rw [expectedProbingPowerL3Dir_eq]
  have hPN : 0 < P_tr * (N : ℝ) := by positivity
  have h_lt : 4 / Real.pi < 128 / 100 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  simpa [mul_assoc] using mul_lt_mul_of_pos_right h_lt hPN

/-- For $P^{\mathrm{tr}} > 0$ and $N > 0$, `expectedProbingPowerL3Dir P_tr N`
($\frac{4}{\pi} P^{\mathrm{tr}} N$) is strictly unequal to the Table I rational approximation
$\frac{133}{100} P^{\mathrm{tr}} N$ (as well as $\frac{133}{100} P^{\mathrm{tr}} N^2$). -/
theorem expectedProbingPowerL3Dir_ne_133_div_100 (P_tr : ℝ) (N : ℕ)
    (hP : 0 < P_tr) (hN : 0 < N) :
    expectedProbingPowerL3Dir P_tr N ≠ (133 / 100) * P_tr * (N : ℝ) ∧
      expectedProbingPowerL3Dir P_tr N ≠ (133 / 100) * P_tr * (N : ℝ) ^ 2 := by
  have hlt := expectedProbingPowerL3Dir_lt_printed P_tr N hP hN
  have hPN : 0 < P_tr * (N : ℝ) := by positivity
  have h133 : (128 / 100 : ℝ) * P_tr * (N : ℝ) < (133 / 100) * P_tr * (N : ℝ) := by
    nlinarith
  have hN1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have h133_sq : (133 / 100 : ℝ) * P_tr * (N : ℝ) ≤ (133 / 100) * P_tr * (N : ℝ) ^ 2 := by
    nlinarith
  exact ⟨ne_of_lt (lt_trans hlt h133), ne_of_lt (lt_of_lt_of_le (lt_trans hlt h133) h133_sq)⟩

end Papers.arxiv_2406_15945
