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

public import Papers.arxiv_2406_15945.ScalingExpectationsAndErrata

/-!
# Fluctuation Bounds on the Nuisance-Projection Factor $\Gamma(\theta)$

This module formalizes Appendix A.3 of `arXiv:2406.15945v2`, proving that
the asymptotic correlation loss $1 - \Gamma(\theta)$ (`1 - gammaAsympDerived L F θ`) vanishes
identically for $L = 2$ and satisfies the explicit uniform upper bounds $\le 1 / 4$ for $L = 3$
(across both Phase 1 and Phase 2 under isotropic and directive antenna patterns), $\le 3 / 8$ for
$L = 4$ under the half-space isotropic antenna pattern, and $\le 1 / 4$ for $L = 4$ under the
half-space directive antenna pattern.

## Main declarations

* `Papers.arxiv_2406_15945.one_sub_gammaAsympDerived_two`:
  For $L = 2$, `1 - gammaAsympDerived 2 F θ = 0`.
* `Papers.arxiv_2406_15945.one_sub_gammaAsympDerived_three_eq`,
  `one_sub_gammaAsympDerived_L3Phase1_le_quarter`,
  `one_sub_gammaAsympDerived_L3Phase2Iso_le_quarter`,
  `one_sub_gammaAsympDerived_L3Phase2Dir_le_quarter`:
  Exact $L = 3$ correlation-loss formula and sharp $\le 1 / 4$ upper bounds on
  `1 - gammaAsympDerived 3 F θ` across Phase 1 and Phase 2 for isotropic and directive patterns.
* `Papers.arxiv_2406_15945.gammaRatioL4Iso_eq`, `gammaRatioL4Iso_le_three_eighths`:
  For $L = 4$ isotropic on $[\pi / 4, 3\pi / 4]$,
  `1 - gammaAsympDerived 4 F θ = (3 / 4) * Real.cos θ ^ 2 ≤ 3 / 8`.
* `Papers.arxiv_2406_15945.one_sub_gammaAsympDerived_L4Dir_le_quarter`,
  `one_sub_gammaAsympDerived_L4Dir_dirFieldFactor_le_quarter`, `gammaDenomL4Dir_eq`,
  `gammaDenomL4Dir_ge`, `gammaRatioL4Dir_le_quarter`, `gammaNumL4Iso_exact`,
  `gammaNumL4Iso_ne_printed_counterexample`, `gammaNumL4Dir_exact`,
  `gammaNumL4Dir_ne_printed_counterexample`, `gammaNumL4Dir_ne_shifted_printed_counterexample`:
  Exact $L = 4$ directive bound `1 - gammaAsympDerived 4 F θ ≤ 1 / 4` on $[\pi / 4, 3\pi / 4]$,
  the Appendix A.3 `sectorAngle` denominator and upper-bound displays, and formal counterexamples
  for the Appendix A.3 $L = 4$ numerator discrepancies.

## Source correspondence

* Remark 3 and Appendix A.3: upper bounds on
  $1 - \Gamma_{\mathrm{I/S}}(\theta)$ for $L = 2, 3, 4$.

## Formalization Notes

* In Appendix A.3 (arXiv:2406.15945v2, line 750), the $L = 4$ isotropic numerator display for
  $\|\dot{\mathbf{a}}^{\mathrm{p}}(\theta)^H \mathbf{a}^{\mathrm{p}}(\theta)\|^2$ prints the
  denominator expression $8 M^4 \pi^2 \sum_l [\cos^2(\theta - \phi_l) / 12 +
  \sin^2(\theta - \phi_l) / 4] = \frac{8 M^4 \pi^2}{3}$ instead of the exact leading numerator
  $2 \pi^2 M^4 \cos^2(\theta)$ (`gammaNumL4Iso_exact`, `gammaNumL4Iso_ne_printed_counterexample`,
  which evaluates to $0 \ne 8 \pi^2 / 3$ at $\theta = \pi / 2$, $M = 1$).
* In Appendix A.3 (arXiv:2406.15945v2, line 750), the $L = 4$ directive numerator display writes
  $\frac{3\pi^2 M^4}{8} [\sum_{l \in \{1, 4\}} \sin(2\theta - \phi_l)]^2$ instead of the exact
  leading numerator $\frac{9}{4} \pi^2 M^4 \cos^2(2\theta)(1 + \cos(2\theta))$
  (`gammaNumL4Dir_exact`). This printed expression disagrees with the exact numerator both under
  the global sector angles $\phi_l = \mathrm{sectorAngle}(4, l)$ at $\theta = \pi / 2$ (yielding
  $3\pi^2 M^4 / 4 \ne 0$, `gammaNumL4Dir_ne_printed_counterexample`) and under the shifted local
  angles $\phi_1 = \pi / 4$, $\phi_4 = -\pi / 4$ at $\theta = 2\pi / 3$ (yielding
  $9\pi^2 M^4 / 16 \ne 9\pi^2 M^4 / 32$, `gammaNumL4Dir_ne_shifted_printed_counterexample`), while
  the resulting upper bound $1 - \Gamma(\theta) \le 1 / 4$ remains valid
  (`one_sub_gammaAsympDerived_L4Dir_le_quarter`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

private theorem sin_sq_le_of_mem_symm {x α : ℝ} (hx0 : -α ≤ x) (hx1 : x ≤ α)
    (hα : α ≤ Real.pi / 2) : Real.sin x ^ 2 ≤ Real.sin α ^ 2 := by
  have h_lo : -Real.sin α ≤ Real.sin x := by
    rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx0
  have h_hi : Real.sin x ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα hx1
  have h_prod : 0 ≤ (Real.sin α - Real.sin x) * (Real.sin α + Real.sin x) :=
    mul_nonneg (by linarith) (by linarith)
  linarith [show (Real.sin α - Real.sin x) * (Real.sin α + Real.sin x) =
    Real.sin α ^ 2 - Real.sin x ^ 2 by ring]

/-! ### Subsection A.3.1: $L = 2$ -/

/-- For $L = 2$, the asymptotic correlation loss vanishes identically:
$1 - \Gamma(\theta) = 0$ under the non-degeneracy hypothesis `hF`, which excludes blind angles
($\cos(\theta - \phi_l) = 0$ for all active sectors) and identically zero sector patterns
($F(\theta, l) = 0$ for all $l \in \{1, 2\}$). -/
theorem one_sub_gammaAsympDerived_two (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF : ∑ l ∈ Finset.Icc 1 2, (F θ l) ^ 2 * Real.cos (θ - sectorAngle 2 l) ^ 2 ≠ 0) :
    1 - gammaAsympDerived 2 F θ = 0 := by
  rw [gammaAsympDerived_two F θ hF, sub_self]

/-! ### Subsection A.3.2: $L = 3$ (Phase 1 and Phase 2) -/

/-- For $L = 3$, since $\tan^2(\pi / 3) = 3$, the cleared denominator bracket
$\sin^2(\theta - \phi_l) + \cos^2(\theta - \phi_l) \tan^2(\pi / 3) / 3$ equals $1$ at every
sector, so `1 - gammaAsympDerived 3 F θ` simplifies identically to
$\left(\sum_{l=1}^3 F(\theta, l)^2 \sin(\theta - \phi_l)\right)^2 /
\left(\sum_{l=1}^3 F(\theta, l)^2\right)^2$. -/
theorem one_sub_gammaAsympDerived_three_eq (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    1 - gammaAsympDerived 3 F θ =
      (∑ l ∈ Finset.Icc 1 3, (F θ l) ^ 2 * Real.sin (θ - sectorAngle 3 l)) ^ 2 /
        (∑ l ∈ Finset.Icc 1 3, (F θ l) ^ 2) ^ 2 := by
  rw [gammaAsympDerived_eq_cleared (by decide), sub_sub_cancel]
  congr 1
  have htan : Real.tan (Real.pi / (3 : ℕ)) ^ 2 = 3 := by
    push_cast; rw [Real.tan_pi_div_three, Real.sq_sqrt (by norm_num)]
  rw [htan]
  have h_one : ∀ l ∈ Finset.Icc 1 3,
      (F θ l) ^ 2 * (Real.sin (θ - sectorAngle 3 l) ^ 2 +
        Real.cos (θ - sectorAngle 3 l) ^ 2 * 3 / 3) = (F θ l) ^ 2 := fun l _ ↦ by
    linear_combination (F θ l) ^ 2 * Real.cos_sq_add_sin_sq (θ - sectorAngle 3 l)
  rw [Finset.sum_congr rfl h_one, sq]

/-- For $L = 3$ in Phase 1 ($\theta \in [0, \pi / 3]$), $\sin^2(\theta - \pi / 6) \le 1 / 4$. -/
theorem gammaRatioL3Phase1_le_quarter (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) :
    Real.sin (θ - Real.pi / 6) ^ 2 ≤ 1 / 4 := by
  have h := sin_sq_le_of_mem_symm (x := θ - Real.pi / 6) (α := Real.pi / 6)
    (by linarith) (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at h; linarith

/-- For $L = 3$ in Phase 1 ($\theta \in [0, \pi / 3]$) when only sector $3$ is active
($F(\theta, 1) = F(\theta, 2) = 0$, $F(\theta, 3) \neq 0$), `1 - gammaAsympDerived 3 F θ` equals
$\sin^2(\theta - \pi / 6)$ and is bounded above by $1 / 4$ for every antenna pattern. -/
theorem one_sub_gammaAsympDerived_L3Phase1_le_quarter (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) (hF1 : F θ 1 = 0) (hF2 : F θ 2 = 0)
    (hF3 : F θ 3 ≠ 0) :
    1 - gammaAsympDerived 3 F θ = Real.sin (θ - Real.pi / 6) ^ 2 ∧
      1 - gammaAsympDerived 3 F θ ≤ 1 / 4 := by
  have h_eq : 1 - gammaAsympDerived 3 F θ = Real.sin (θ - Real.pi / 6) ^ 2 := by
    rw [one_sub_gammaAsympDerived_three_eq, sum_Icc_three, sum_Icc_three, hF1, hF2,
      show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_two_pi]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (pow_ne_zero 2 hF3))]
  exact ⟨h_eq, h_eq ▸ gammaRatioL3Phase1_le_quarter θ h0 h1⟩

/-- Trigonometric identity $\sin(\theta - \pi / 6) + \sin(\theta - 5\pi / 6) = -\cos(\theta)$. -/
theorem sin_sub_pi_div_six_add_sin_sub_five_pi_div_six (θ : ℝ) :
    Real.sin (θ - Real.pi / 6) + Real.sin (θ - 5 * Real.pi / 6) = -Real.cos θ := by
  rw [show θ - 5 * Real.pi / 6 = (θ + Real.pi / 6) - Real.pi by ring, Real.sin_sub_pi,
    Real.sin_sub, Real.sin_add, Real.sin_pi_div_six]; ring

private theorem cos_sq_le_quarter_of_mem_phase2 (θ : ℝ) (h0 : Real.pi / 3 ≤ θ)
    (h1 : θ ≤ 2 * Real.pi / 3) : Real.cos θ ^ 2 ≤ 1 / 4 := by
  have h_shift : Real.cos θ ^ 2 = Real.sin (θ - Real.pi / 2) ^ 2 := by
    conv_lhs => rw [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    ring
  have h := sin_sq_le_of_mem_symm (x := θ - Real.pi / 2) (α := Real.pi / 6)
    (by linarith) (by linarith) (by linarith [Real.pi_pos])
  rw [h_shift]; rw [Real.sin_pi_div_six] at h; linarith

/-- For $L = 3$ in Phase 2 ($\theta \in [\pi / 3, 2\pi / 3]$) under the isotropic antenna pattern,
the correlation ratio is at most $1 / 4$. -/
theorem gammaRatioL3Phase2Iso_le_quarter (θ : ℝ) (h0 : Real.pi / 3 ≤ θ)
    (h1 : θ ≤ 2 * Real.pi / 3) :
    (2 * Real.sin (θ - Real.pi / 6) + 2 * Real.sin (θ - 5 * Real.pi / 6)) ^ 2 / (2 + 2) ^ 2 ≤
      1 / 4 := by
  have h_num : 2 * Real.sin (θ - Real.pi / 6) + 2 * Real.sin (θ - 5 * Real.pi / 6) =
      -2 * Real.cos θ := by linear_combination 2 * sin_sub_pi_div_six_add_sin_sub_five_pi_div_six θ
  rw [h_num]; linarith [cos_sq_le_quarter_of_mem_phase2 θ h0 h1]

/-- For $L = 3$ in Phase 2 ($\theta \in [\pi / 3, 2\pi / 3]$) under the half-space isotropic
antenna pattern ($F(\theta, 1)^2 = F(\theta, 3)^2 = 2$, $F(\theta, 2) = 0$),
`1 - gammaAsympDerived 3 F θ` equals $\cos^2(\theta) / 4$ and is at most $1 / 4$. -/
theorem one_sub_gammaAsympDerived_L3Phase2Iso_le_quarter (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi / 3)
    (hF1 : (F θ 1) ^ 2 = 2) (hF2 : F θ 2 = 0) (hF3 : (F θ 3) ^ 2 = 2) :
    1 - gammaAsympDerived 3 F θ = Real.cos θ ^ 2 / 4 ∧
      1 - gammaAsympDerived 3 F θ ≤ 1 / 4 := by
  have h_eq : 1 - gammaAsympDerived 3 F θ = Real.cos θ ^ 2 / 4 := by
    rw [one_sub_gammaAsympDerived_three_eq, sum_Icc_three, sum_Icc_three, hF1, hF2, hF3,
      show θ - sectorAngle 3 1 = θ - 5 * Real.pi / 6 by rw [sectorAngle_def]; push_cast; ring,
      show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_two_pi]
    have h_sum : 2 * Real.sin (θ - 5 * Real.pi / 6) + 0 ^ 2 * Real.sin (θ - sectorAngle 3 2) +
        2 * Real.sin (θ - Real.pi / 6) = -2 * Real.cos θ := by
      linear_combination 2 * sin_sub_pi_div_six_add_sin_sub_five_pi_div_six θ
    rw [h_sum]; ring
  exact ⟨h_eq, by rw [h_eq]; linarith [cos_sq_le_quarter_of_mem_phase2 θ h0 h1]⟩

/-- For $L = 3$ in Phase 2 ($\theta \in [\pi / 3, 2\pi / 3]$) under the directive antenna pattern,
the correlation ratio equals $\cos^2(\theta)$ and is at most $1 / 4$. -/
theorem gammaRatioL3Phase2Dir_le_quarter (θ : ℝ) (h0 : Real.pi / 3 ≤ θ)
    (h1 : θ ≤ 2 * Real.pi / 3) :
    (4 * Real.cos (θ - Real.pi / 6) * Real.sin (θ - Real.pi / 6) +
      4 * Real.cos (θ - 5 * Real.pi / 6) * Real.sin (θ - 5 * Real.pi / 6)) ^ 2 /
      (4 * Real.cos (θ - Real.pi / 6) + 4 * Real.cos (θ - 5 * Real.pi / 6)) ^ 2 ≤ 1 / 4 := by
  have h_den : 4 * Real.cos (θ - Real.pi / 6) + 4 * Real.cos (θ - 5 * Real.pi / 6) =
      4 * Real.sin θ := by linear_combination 4 * cos_sub_pi_div_six_add_cos_sub_five_pi_div_six θ
  have h_num : 4 * Real.cos (θ - Real.pi / 6) * Real.sin (θ - Real.pi / 6) +
      4 * Real.cos (θ - 5 * Real.pi / 6) * Real.sin (θ - 5 * Real.pi / 6) =
      4 * Real.sin θ * Real.cos θ := by
    rw [show θ - 5 * Real.pi / 6 = (θ + Real.pi / 6) - Real.pi by ring, Real.cos_sub_pi,
      Real.sin_sub_pi, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.sin_pi_div_six,
      Real.cos_pi_div_six]
    linear_combination (2 * Real.sin θ * Real.cos θ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [h_num, h_den]
  have h_sin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [mul_pow, mul_div_cancel_left₀ (Real.cos θ ^ 2) (pow_ne_zero 2 (by linarith))]
  exact cos_sq_le_quarter_of_mem_phase2 θ h0 h1

/-- For $L = 3$ in Phase 2 ($\theta \in [\pi / 3, 2\pi / 3]$) under the half-space directive
antenna pattern (`dirFieldFactor (directiveExponent 3)` at sectors $1$ and $3$, $F(\theta, 2) = 0$),
`1 - gammaAsympDerived 3 F θ` equals $\cos^2(\theta)$ and is bounded above by $1 / 4$. -/
theorem one_sub_gammaAsympDerived_L3Phase2Dir_le_quarter (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi / 3)
    (hF1 : F θ 1 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 1))
    (hF2 : F θ 2 = 0)
    (hF3 : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3)) :
    1 - gammaAsympDerived 3 F θ = Real.cos θ ^ 2 ∧
      1 - gammaAsympDerived 3 F θ ≤ 1 / 4 := by
  obtain ⟨hc1, hc3⟩ := cos_sub_sectorAngle_three_nonneg_of_phase2 θ h0 h1
  have h_eq : 1 - gammaAsympDerived 3 F θ = Real.cos θ ^ 2 := by
    rw [one_sub_gammaAsympDerived_three_eq, sum_Icc_three, sum_Icc_three, hF1, hF2, hF3,
      dirFieldFactor_three_sq θ _ hc1, dirFieldFactor_three_sq θ _ hc3,
      show θ - sectorAngle 3 1 = θ - 5 * Real.pi / 6 by rw [sectorAngle_def]; push_cast; ring,
      show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have h_den : 4 * Real.cos (θ - 5 * Real.pi / 6) + 0 ^ 2 +
        4 * Real.cos (θ - Real.pi / 6) = 4 * Real.sin θ := by
      linear_combination 4 * cos_sub_pi_div_six_add_cos_sub_five_pi_div_six θ
    have h_num : 4 * Real.cos (θ - 5 * Real.pi / 6) * Real.sin (θ - 5 * Real.pi / 6) +
        0 ^ 2 * Real.sin (θ - sectorAngle 3 2) +
        4 * Real.cos (θ - Real.pi / 6) * Real.sin (θ - Real.pi / 6) =
        4 * Real.sin θ * Real.cos θ := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
      rw [show θ - 5 * Real.pi / 6 = (θ + Real.pi / 6) - Real.pi by ring, Real.cos_sub_pi,
        Real.sin_sub_pi, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
        Real.sin_pi_div_six, Real.cos_pi_div_six]
      linear_combination (2 * Real.sin θ * Real.cos θ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [h_num, h_den]
    have h_sin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [mul_pow, mul_div_cancel_left₀ (Real.cos θ ^ 2) (by positivity)]
  exact ⟨h_eq, h_eq ▸ cos_sq_le_quarter_of_mem_phase2 θ h0 h1⟩

/-! ### Subsection A.3.3: $L = 4$ (Isotropic and Directive Patterns) -/

private theorem sin_sub_sectorAngle_four_one_add_four (θ : ℝ) :
    Real.sin (θ - sectorAngle 4 1) + Real.sin (θ - sectorAngle 4 4) =
      -Real.sqrt 2 * Real.cos θ := by
  rw [show θ - sectorAngle 4 1 = (θ - Real.pi / 4) - Real.pi / 2 by
      rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_pi_div_two,
    show θ - sectorAngle 4 4 = (θ - Real.pi / 4) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_two_pi, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- For $L = 4$ with isotropic gains $F(\theta, 1)^2 = F(\theta, 4)^2 = 2$ and
$F(\theta, 2) = F(\theta, 3) = 0$, `1 - gammaAsympDerived 4 F θ` equals
$\frac{3}{4} \cos^2(\theta)$. -/
theorem gammaRatioL4Iso_eq (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : (F θ 1) ^ 2 = 2) (h2 : F θ 2 = 0) (h3 : F θ 3 = 0) (h4 : (F θ 4) ^ 2 = 2) :
    1 - gammaAsympDerived 4 F θ = (3 / 4) * Real.cos θ ^ 2 := by
  rw [gammaAsympDerived_eq_cleared (by decide), sub_sub_cancel]
  simp_rw [sum_Icc_four, h1, h2, h3, h4]
  have htan : Real.tan (Real.pi / (4 : ℕ)) = 1 := by push_cast; exact Real.tan_pi_div_four
  rw [htan]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, zero_mul,
    mul_one, add_zero]
  have h_num : (2 * Real.sin (θ - sectorAngle 4 1) + 2 * Real.sin (θ - sectorAngle 4 4)) ^ 2 =
      8 * Real.cos θ ^ 2 := by
    rw [show 2 * Real.sin (θ - sectorAngle 4 1) + 2 * Real.sin (θ - sectorAngle 4 4) =
      2 * (Real.sin (θ - sectorAngle 4 1) + Real.sin (θ - sectorAngle 4 4)) by ring,
      sin_sub_sectorAngle_four_one_add_four, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]
    ring
  have h_den :
      2 * (Real.sin (θ - sectorAngle 4 1) ^ 2 + Real.cos (θ - sectorAngle 4 1) ^ 2 / 3) +
        2 * (Real.sin (θ - sectorAngle 4 4) ^ 2 + Real.cos (θ - sectorAngle 4 4) ^ 2 / 3) =
        8 / 3 := by
    linear_combination (4 / 3 : ℝ) * sin_sq_sub_sectorAngle_four_one_add_four θ +
      (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq (θ - sectorAngle 4 1) +
      (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq (θ - sectorAngle 4 4)
  rw [h_num, h_den]; ring

/-- For $L = 4$ with isotropic gains $F(\theta, 1)^2 = F(\theta, 4)^2 = 2$ and
$F(\theta, 2) = F(\theta, 3) = 0$ on $\theta \in [\pi / 4, 3\pi / 4]$, the correlation ratio
`1 - gammaAsympDerived 4 F θ` equals $\frac{3}{4} \cos^2(\theta)$ and is at most $3 / 8$. -/
theorem gammaRatioL4Iso_le_three_eighths (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hθ0 : Real.pi / 4 ≤ θ) (hθ1 : θ ≤ 3 * Real.pi / 4)
    (h1 : (F θ 1) ^ 2 = 2) (h2 : F θ 2 = 0) (h3 : F θ 3 = 0) (h4 : (F θ 4) ^ 2 = 2) :
    1 - gammaAsympDerived 4 F θ = (3 / 4) * Real.cos θ ^ 2 ∧
      1 - gammaAsympDerived 4 F θ ≤ 3 / 8 := by
  have h_eq := gammaRatioL4Iso_eq F θ h1 h2 h3 h4
  refine ⟨h_eq, ?_⟩; rw [h_eq]
  have h_shift : Real.cos θ ^ 2 = Real.sin (θ - Real.pi / 2) ^ 2 := by
    conv_lhs => rw [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    ring
  have h := sin_sq_le_of_mem_symm (x := θ - Real.pi / 2) (α := Real.pi / 4)
    (by linarith) (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at h
  rw [h_shift]; linarith

/-- For $L = 4$ under the half-space directive antenna pattern
($F(\theta, l)^2 = 6 \cos^2(\theta - \phi_l)$ at sectors $1$ and $4$, $F(\theta, 2) = F(\theta, 3)
= 0$) on the co-illuminated quadrant $\theta \in [\pi / 4, 3\pi / 4]$, the correlation loss
`1 - gammaAsympDerived 4 F θ` is at most $1 / 4$. -/
theorem one_sub_gammaAsympDerived_L4Dir_le_quarter (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hθ0 : Real.pi / 4 ≤ θ) (hθ1 : θ ≤ 3 * Real.pi / 4)
    (h1 : (F θ 1) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 1) ^ 2)
    (h2 : F θ 2 = 0) (h3 : F θ 3 = 0)
    (h4 : (F θ 4) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 4) ^ 2) :
    1 - gammaAsympDerived 4 F θ ≤ 1 / 4 := by
  rw [gammaAsympDerived_eq_cleared (by decide), sub_sub_cancel]
  simp_rw [sum_Icc_four, h1, h2, h3, h4]
  have htan : Real.tan (Real.pi / (4 : ℕ)) = 1 := by push_cast; exact Real.tan_pi_div_four
  rw [htan]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, zero_mul,
    mul_one, add_zero]
  set u : ℝ := θ - 3 * Real.pi / 4
  have ha1 : θ - sectorAngle 4 1 = u := by dsimp [u]; rw [sectorAngle_def]; push_cast; ring
  have ha4 : θ - sectorAngle 4 4 = (u + Real.pi / 2) - 2 * Real.pi := by
    dsimp [u]; rw [sectorAngle_def]; push_cast; ring
  rw [ha1, ha4, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  have hcos_u : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp [u]; linarith [Real.pi_pos], by dsimp [u]; linarith⟩
  have hsin_u : Real.sin u ≤ 0 := by
    have h_neg : 0 ≤ Real.sin (-u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u]; linarith)
        (by dsimp [u]; linarith [Real.pi_pos])
    rw [Real.sin_neg] at h_neg; linarith
  set c : ℝ := -2 * Real.sin u * Real.cos u
  have hc_nn : 0 ≤ c := by dsimp [c]; nlinarith
  have h_sum_F : 6 * Real.cos u ^ 2 + 6 * (-Real.sin u) ^ 2 = 6 := by
    linear_combination 6 * Real.cos_sq_add_sin_sq u
  have h_num :
      (6 * Real.cos u ^ 2 * Real.sin u + 6 * (-Real.sin u) ^ 2 * Real.cos u) ^ 2 =
        9 * c ^ 2 * (1 - c) := by
    dsimp [c]
    linear_combination (36 * Real.sin u ^ 2 * Real.cos u ^ 2) * Real.cos_sq_add_sin_sq u
  have h_den2 :
      6 * Real.cos u ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2 / 3) +
        6 * (-Real.sin u) ^ 2 * (Real.cos u ^ 2 + (-Real.sin u) ^ 2 / 3) =
        2 * (1 + c ^ 2) := by
    dsimp [c]
    linear_combination (2 * (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)) * Real.cos_sq_add_sin_sq u
  rw [h_sum_F, h_num, h_den2]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  have h_pos : 0 ≤ 9 * c * (c - 1 / 2) ^ 2 + 3 * (c - 3 / 8) ^ 2 + 165 / 64 := by positivity
  linarith [show 6 * (2 * (1 + c ^ 2)) * (1 / 4) - 9 * c ^ 2 * (1 - c) =
    9 * c * (c - 1 / 2) ^ 2 + 3 * (c - 3 / 8) ^ 2 + 165 / 64 by ring]

/-- Specialization of `one_sub_gammaAsympDerived_L4Dir_le_quarter` to
`dirFieldFactor (directiveExponent 4)` at active sectors $1$ and $4$. -/
theorem one_sub_gammaAsympDerived_L4Dir_dirFieldFactor_le_quarter (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hθ0 : Real.pi / 4 ≤ θ) (hθ1 : θ ≤ 3 * Real.pi / 4)
    (h1 : F θ 1 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 1))
    (h2 : F θ 2 = 0) (h3 : F θ 3 = 0)
    (h4 : F θ 4 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 4)) :
    1 - gammaAsympDerived 4 F θ ≤ 1 / 4 := by
  obtain ⟨hc1, hc4⟩ := cos_sub_sectorAngle_four_nonneg_of_mem_Icc θ ⟨hθ0, hθ1⟩
  exact one_sub_gammaAsympDerived_L4Dir_le_quarter F θ hθ0 hθ1
    (by rw [h1, dirFieldFactor_four_sq _ _ hc1]) h2 h3
    (by rw [h4, dirFieldFactor_four_sq _ _ hc4])

/-- Exact algebraic simplification of the Appendix A.3 $L = 4$ directive denominator:
$3 \pi^2 M^4 \sum_{l \in \{1, 4\}} (2 \cos^2(\theta - \phi_l)\sin^2(\theta - \phi_l) +
\cos^2(\theta - \phi_l)) = 3 \pi^2 M^4 (1 + \cos^2(2\theta))$. -/
theorem gammaDenomL4Dir_eq (M : ℕ) (θ : ℝ) :
    3 * Real.pi ^ 2 * (M : ℝ) ^ 4 *
      ((2 * Real.cos (θ - sectorAngle 4 1) ^ 2 * Real.sin (θ - sectorAngle 4 1) ^ 2 +
          Real.cos (θ - sectorAngle 4 1) ^ 2) +
        (2 * Real.cos (θ - sectorAngle 4 4) ^ 2 * Real.sin (θ - sectorAngle 4 4) ^ 2 +
          Real.cos (θ - sectorAngle 4 4) ^ 2)) =
      3 * Real.pi ^ 2 * (M : ℝ) ^ 4 * (1 + Real.cos (2 * θ) ^ 2) := by
  set u : ℝ := θ - sectorAngle 4 1
  have ha4 : θ - sectorAngle 4 4 = (u + Real.pi / 2) - 2 * Real.pi := by
    dsimp [u]; simp_rw [sectorAngle_def]; push_cast; ring
  rw [ha4, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  have h2u : 2 * Real.sin u * Real.cos u = Real.cos (2 * θ) := by
    rw [← Real.sin_two_mul,
      show 2 * u = (2 * θ + Real.pi / 2) - 2 * Real.pi by
        dsimp [u]; rw [sectorAngle_def]; push_cast; ring,
      Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
  have h_prod_sq : 4 * Real.cos u ^ 2 * Real.sin u ^ 2 = Real.cos (2 * θ) ^ 2 := by
    calc 4 * Real.cos u ^ 2 * Real.sin u ^ 2 = (2 * Real.sin u * Real.cos u) ^ 2 := by ring
      _ = Real.cos (2 * θ) ^ 2 := by rw [h2u]
  linear_combination (3 * Real.pi ^ 2 * (M : ℝ) ^ 4) * Real.cos_sq_add_sin_sq u +
    (3 * Real.pi ^ 2 * (M : ℝ) ^ 4) * h_prod_sq

/-- For $L = 4$ directive, the correlation denominator with sector angles `sectorAngle 4 1` and
`sectorAngle 4 4` is bounded below by $3 \pi^2 M^4$. -/
theorem gammaDenomL4Dir_ge (M : ℕ) (θ : ℝ) :
    3 * Real.pi ^ 2 * (M : ℝ) ^ 4 ≤
      3 * Real.pi ^ 2 * (M : ℝ) ^ 4 *
        ((2 * Real.cos (θ - sectorAngle 4 1) ^ 2 * Real.sin (θ - sectorAngle 4 1) ^ 2 +
            Real.cos (θ - sectorAngle 4 1) ^ 2) +
          (2 * Real.cos (θ - sectorAngle 4 4) ^ 2 * Real.sin (θ - sectorAngle 4 4) ^ 2 +
            Real.cos (θ - sectorAngle 4 4) ^ 2)) := by
  rw [gammaDenomL4Dir_eq]
  have h_nn : 0 ≤ 3 * Real.pi ^ 2 * (M : ℝ) ^ 4 * Real.cos (2 * θ) ^ 2 := by positivity
  linarith

/-- For $L = 4$ directive, the Appendix A.3 upper-bound ratio written with `sectorAngle 4 1` and
`sectorAngle 4 4` is at most $1 / 4$ (in fact equal to
$\frac{\cos^2(2\theta)}{4(1 + \cos^2(2\theta))}$). -/
theorem gammaRatioL4Dir_le_quarter (θ : ℝ) :
    ((3 / 8 : ℝ) *
        (Real.sin (2 * θ - sectorAngle 4 1) + Real.sin (2 * θ - sectorAngle 4 4)) ^ 2) /
      (3 * ((2 * Real.cos (θ - sectorAngle 4 1) ^ 2 * Real.sin (θ - sectorAngle 4 1) ^ 2 +
          Real.cos (θ - sectorAngle 4 1) ^ 2) +
        (2 * Real.cos (θ - sectorAngle 4 4) ^ 2 * Real.sin (θ - sectorAngle 4 4) ^ 2 +
          Real.cos (θ - sectorAngle 4 4) ^ 2))) ≤ 1 / 4 := by
  have h_num : Real.sin (2 * θ - sectorAngle 4 1) + Real.sin (2 * θ - sectorAngle 4 4) =
      -Real.sqrt 2 * Real.cos (2 * θ) := by
    rw [show 2 * θ - sectorAngle 4 1 = (2 * θ - Real.pi / 2) - Real.pi / 4 by
        rw [sectorAngle_def]; push_cast; ring,
      show 2 * θ - sectorAngle 4 4 = ((2 * θ - Real.pi / 2) + Real.pi / 4) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring,
      Real.sin_sub_two_pi, Real.sin_sub, Real.sin_add, Real.cos_pi_div_four,
      Real.sin_sub_pi_div_two]
    ring
  have h_den := gammaDenomL4Dir_eq 1 θ
  simp only [Nat.cast_one, one_pow, mul_one] at h_den
  have h_den_pi : Real.pi ^ 2 * (3 * ((2 * Real.cos (θ - sectorAngle 4 1) ^ 2 *
      Real.sin (θ - sectorAngle 4 1) ^ 2 + Real.cos (θ - sectorAngle 4 1) ^ 2) +
      (2 * Real.cos (θ - sectorAngle 4 4) ^ 2 * Real.sin (θ - sectorAngle 4 4) ^ 2 +
      Real.cos (θ - sectorAngle 4 4) ^ 2))) =
      Real.pi ^ 2 * (3 * (1 + Real.cos (2 * θ) ^ 2)) := by
    linear_combination h_den
  have h_den_eq :
      3 * ((2 * Real.cos (θ - sectorAngle 4 1) ^ 2 * Real.sin (θ - sectorAngle 4 1) ^ 2 +
          Real.cos (θ - sectorAngle 4 1) ^ 2) +
        (2 * Real.cos (θ - sectorAngle 4 4) ^ 2 * Real.sin (θ - sectorAngle 4 4) ^ 2 +
          Real.cos (θ - sectorAngle 4 4) ^ 2)) =
      3 * (1 + Real.cos (2 * θ) ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) h_den_pi
  rw [h_num, h_den_eq, mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  linarith [sq_nonneg (Real.cos (2 * θ))]

/-- Exact squared norm of the pattern-weighted steering-derivative inner product for $L = 4$
under isotropic gains $F(\theta, 1)^2 = F(\theta, 4)^2 = 2$ and $F(\theta, 2) = F(\theta, 3) = 0$:
$\|\sum_{l=1}^4 F(\theta, l)^2 \dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta)\|^2 =
2 \pi^2 M^4 \cos^2(\theta)$. -/
theorem gammaNumL4Iso_exact (M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : (F θ 1) ^ 2 = 2) (h2 : F θ 2 = 0) (h3 : F θ 3 = 0) (h4 : (F θ 4) ^ 2 = 2) :
    ‖∑ l ∈ Finset.Icc 1 4, ((F θ l) ^ 2 : ℂ) *
      ∑ m : Fin M,
        star (deriv (fun t ↦ rxSteeringSector 4 M l t m) θ) *
          rxSteeringSector 4 M l θ m‖ ^ 2 =
      2 * Real.pi ^ 2 * (M : ℝ) ^ 4 * Real.cos θ ^ 2 := by
  rw [norm_sum_weighted_star_deriv_rxSteeringSector_sq, sum_Icc_four, h1, h2, h3, h4,
    sectorInradiusFactor_eq_one_div_two_tan (by decide)]
  push_cast
  rw [Real.tan_pi_div_four]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_one]
  have h_sum : 2 * (1 / 2 * Real.sin (θ - sectorAngle 4 1)) +
      2 * (1 / 2 * Real.sin (θ - sectorAngle 4 4)) =
      -Real.sqrt 2 * Real.cos θ := by
    linear_combination sin_sub_sectorAngle_four_one_add_four θ
  rw [h_sum, mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]
  ring

/-- The expression $8 M^4 \pi^2 \sum_{l \in \{1, 4\}} (\cos^2(\theta - \phi_l)/12 +
\sin^2(\theta - \phi_l)/4)$ printed as the numerator for $L = 4$ isotropic in Appendix A.3
evaluates identically to $\frac{8}{3} M^4 \pi^2$. -/
theorem gammaNumL4Iso_printed_eq (M : ℕ) (θ : ℝ) :
    8 * (M : ℝ) ^ 4 * Real.pi ^ 2 *
      ((Real.cos (θ - sectorAngle 4 1) ^ 2 / 12 + Real.sin (θ - sectorAngle 4 1) ^ 2 / 4) +
        (Real.cos (θ - sectorAngle 4 4) ^ 2 / 12 + Real.sin (θ - sectorAngle 4 4) ^ 2 / 4)) =
      (8 / 3 : ℝ) * (M : ℝ) ^ 4 * Real.pi ^ 2 := by
  linear_combination (4 / 3 * (M : ℝ) ^ 4 * Real.pi ^ 2) *
    sin_sq_sub_sectorAngle_four_one_add_four θ +
    (2 / 3 * (M : ℝ) ^ 4 * Real.pi ^ 2) * Real.cos_sq_add_sin_sq (θ - sectorAngle 4 1) +
    (2 / 3 * (M : ℝ) ^ 4 * Real.pi ^ 2) * Real.cos_sq_add_sin_sq (θ - sectorAngle 4 4)

/-- Counterexample proving that for every $M \ge 1$, the exact $L = 4$ isotropic numerator
at $\theta = \pi / 2$ ($0$) strictly differs from the Appendix A.3 printed expression
$\frac{8}{3} M^4 \pi^2$. -/
theorem gammaNumL4Iso_ne_printed_counterexample (M : ℕ) (hM : 1 ≤ M) (F : ℝ → ℕ → ℝ)
    (h1 : (F (Real.pi / 2) 1) ^ 2 = 2) (h2 : F (Real.pi / 2) 2 = 0)
    (h3 : F (Real.pi / 2) 3 = 0) (h4 : (F (Real.pi / 2) 4) ^ 2 = 2) :
    ‖∑ l ∈ Finset.Icc 1 4, ((F (Real.pi / 2) l) ^ 2 : ℂ) *
      ∑ m : Fin M,
        star (deriv (fun t ↦ rxSteeringSector 4 M l t m) (Real.pi / 2)) *
          rxSteeringSector 4 M l (Real.pi / 2) m‖ ^ 2 ≠
      8 * (M : ℝ) ^ 4 * Real.pi ^ 2 *
        ((Real.cos (Real.pi / 2 - sectorAngle 4 1) ^ 2 / 12 +
            Real.sin (Real.pi / 2 - sectorAngle 4 1) ^ 2 / 4) +
          (Real.cos (Real.pi / 2 - sectorAngle 4 4) ^ 2 / 12 +
            Real.sin (Real.pi / 2 - sectorAngle 4 4) ^ 2 / 4)) := by
  rw [gammaNumL4Iso_exact M F (Real.pi / 2) h1 h2 h3 h4, Real.cos_pi_div_two,
    gammaNumL4Iso_printed_eq]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith [show (0 : ℝ) < (8 / 3 : ℝ) * (M : ℝ) ^ 4 * Real.pi ^ 2 by positivity]

/-- Exact squared norm of the pattern-weighted steering-derivative inner product for $L = 4$
under half-space directive gains $F(\theta, 1)^2 = 6 \cos^2(\theta - \phi_1)$,
$F(\theta, 4)^2 = 6 \cos^2(\theta - \phi_4)$, and $F(\theta, 2) = F(\theta, 3) = 0$:
$\|\sum_{l=1}^4 F(\theta, l)^2 \dot{\mathbf{a}}_l(\theta)^H \mathbf{a}_l(\theta)\|^2 =
\frac{9}{4} \pi^2 M^4 \cos^2(2\theta) (1 + \cos(2\theta))$. -/
theorem gammaNumL4Dir_exact (M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : (F θ 1) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 1) ^ 2)
    (h2 : F θ 2 = 0) (h3 : F θ 3 = 0)
    (h4 : (F θ 4) ^ 2 = 6 * Real.cos (θ - sectorAngle 4 4) ^ 2) :
    ‖∑ l ∈ Finset.Icc 1 4, ((F θ l) ^ 2 : ℂ) *
      ∑ m : Fin M,
        star (deriv (fun t ↦ rxSteeringSector 4 M l t m) θ) *
          rxSteeringSector 4 M l θ m‖ ^ 2 =
      (9 / 4 : ℝ) * Real.pi ^ 2 * (M : ℝ) ^ 4 *
        Real.cos (2 * θ) ^ 2 * (1 + Real.cos (2 * θ)) := by
  rw [norm_sum_weighted_star_deriv_rxSteeringSector_sq, sum_Icc_four, h1, h2, h3, h4,
    sectorInradiusFactor_eq_one_div_two_tan (by decide)]
  push_cast
  rw [Real.tan_pi_div_four]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_one]
  set u : ℝ := θ - sectorAngle 4 1
  have ha4 : θ - sectorAngle 4 4 = (u + Real.pi / 2) - 2 * Real.pi := by
    dsimp [u]; simp_rw [sectorAngle_def]; push_cast; ring
  rw [ha4, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  have h2u : 2 * Real.sin u * Real.cos u = Real.cos (2 * θ) := by
    rw [← Real.sin_two_mul,
      show 2 * u = (2 * θ + Real.pi / 2) - 2 * Real.pi by
        dsimp [u]; rw [sectorAngle_def]; push_cast; ring,
      Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
  have h_sum_sq :
      (6 * Real.cos u ^ 2 * (1 / 2 * Real.sin u) +
        6 * (-Real.sin u) ^ 2 * (1 / 2 * Real.cos u)) ^ 2 =
      (9 / 4 : ℝ) * (2 * Real.sin u * Real.cos u) ^ 2 *
        (1 + 2 * Real.sin u * Real.cos u) := by
    linear_combination (9 * Real.sin u ^ 2 * Real.cos u ^ 2) * Real.cos_sq_add_sin_sq u
  rw [h_sum_sq, h2u]
  ring

/-- Counterexample at $\theta = \pi / 2$ ($M \ge 1$) showing that the exact $L = 4$ directive
numerator ($0$) strictly differs from the literal Appendix A.3 printed expression
$\frac{3\pi^2 M^4}{8} [\sin(2\theta - \phi_1) + \sin(2\theta - \phi_4)]^2$
($\frac{3}{4}\pi^2 M^4$). -/
theorem gammaNumL4Dir_ne_printed_counterexample (M : ℕ) (hM : 1 ≤ M) (F : ℝ → ℕ → ℝ)
    (h1 : (F (Real.pi / 2) 1) ^ 2 = 6 * Real.cos (Real.pi / 2 - sectorAngle 4 1) ^ 2)
    (h2 : F (Real.pi / 2) 2 = 0) (h3 : F (Real.pi / 2) 3 = 0)
    (h4 : (F (Real.pi / 2) 4) ^ 2 = 6 * Real.cos (Real.pi / 2 - sectorAngle 4 4) ^ 2) :
    ‖∑ l ∈ Finset.Icc 1 4, ((F (Real.pi / 2) l) ^ 2 : ℂ) *
      ∑ m : Fin M,
        star (deriv (fun t ↦ rxSteeringSector 4 M l t m) (Real.pi / 2)) *
          rxSteeringSector 4 M l (Real.pi / 2) m‖ ^ 2 ≠
      (3 * Real.pi ^ 2 * (M : ℝ) ^ 4 / 8) *
        (Real.sin (2 * (Real.pi / 2) - sectorAngle 4 1) +
          Real.sin (2 * (Real.pi / 2) - sectorAngle 4 4)) ^ 2 := by
  rw [gammaNumL4Dir_exact M F (Real.pi / 2) h1 h2 h3 h4,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have ha1 : Real.pi - sectorAngle 4 1 = Real.pi / 4 := by
    rw [sectorAngle_def]; push_cast; ring
  have ha4 : Real.pi - sectorAngle 4 4 = 3 * Real.pi / 4 - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have hs4 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  rw [ha1, ha4, Real.sin_sub_two_pi, Real.sin_pi_div_four, hs4]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h_rhs :
      (3 * Real.pi ^ 2 * (M : ℝ) ^ 4 / 8) * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) ^ 2 =
      (3 / 4 : ℝ) * Real.pi ^ 2 * (M : ℝ) ^ 4 := by
    rw [show Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 by ring, Real.sq_sqrt (by norm_num)]
    ring
  rw [h_rhs]
  have h_pos : 0 < (3 / 4 : ℝ) * Real.pi ^ 2 * (M : ℝ) ^ 4 := by
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (pow_pos hM_pos 4)
  intro h_eq
  linarith

/-- Counterexample at $\theta = 2\pi / 3$ ($M \ge 1$) showing that even under the shifted local
angles $\phi_1 = \pi / 4$, $\phi_4 = -\pi / 4$, the Appendix A.3 printed numerator
$\frac{3\pi^2 M^4}{8} [\sin(2\theta - \pi/4) + \sin(2\theta + \pi/4)]^2$
($\frac{9}{16} \pi^2 M^4$) strictly differs from the exact $L = 4$ directive numerator
($\frac{9}{32} \pi^2 M^4$). -/
theorem gammaNumL4Dir_ne_shifted_printed_counterexample (M : ℕ) (hM : 1 ≤ M) (F : ℝ → ℕ → ℝ)
    (h1 : (F (2 * Real.pi / 3) 1) ^ 2 = 6 * Real.cos (2 * Real.pi / 3 - sectorAngle 4 1) ^ 2)
    (h2 : F (2 * Real.pi / 3) 2 = 0) (h3 : F (2 * Real.pi / 3) 3 = 0)
    (h4 : (F (2 * Real.pi / 3) 4) ^ 2 = 6 * Real.cos (2 * Real.pi / 3 - sectorAngle 4 4) ^ 2) :
    ‖∑ l ∈ Finset.Icc 1 4, ((F (2 * Real.pi / 3) l) ^ 2 : ℂ) *
      ∑ m : Fin M,
        star (deriv (fun t ↦ rxSteeringSector 4 M l t m) (2 * Real.pi / 3)) *
          rxSteeringSector 4 M l (2 * Real.pi / 3) m‖ ^ 2 ≠
      (3 * Real.pi ^ 2 * (M : ℝ) ^ 4 / 8) *
        (Real.sin (2 * (2 * Real.pi / 3) - Real.pi / 4) +
          Real.sin (2 * (2 * Real.pi / 3) + Real.pi / 4)) ^ 2 := by
  rw [gammaNumL4Dir_exact M F (2 * Real.pi / 3) h1 h2 h3 h4]
  have hcos : Real.cos (2 * (2 * Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * (2 * Real.pi / 3)) ^ 2 = 3 / 4 := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_sum :
      (Real.sin (2 * (2 * Real.pi / 3) - Real.pi / 4) +
        Real.sin (2 * (2 * Real.pi / 3) + Real.pi / 4)) ^ 2 =
      2 * Real.sin (2 * (2 * Real.pi / 3)) ^ 2 := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_pi_div_four]
    linear_combination (Real.sin (2 * (2 * Real.pi / 3)) ^ 2) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hcos, h_sum, hsin]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h_gap : 0 < (9 / 32 : ℝ) * Real.pi ^ 2 * (M : ℝ) ^ 4 := by positivity
  intro h_eq
  linarith

end Papers.arxiv_2406_15945
