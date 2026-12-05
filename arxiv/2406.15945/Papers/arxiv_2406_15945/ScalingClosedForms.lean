module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.AsymptoticGammaBeta

/-!
# Closed-Form and Leading-Order Scaling Expressions for $e(\theta)$ and $r^2(\theta)$

This module formalizes the Section III.B closed-form and leading-order asymptotic expressions for
the probing power $e(\theta)$ and squared rate of target angle $r^2(\theta)$ for general sector
counts $L$ and their specializations to $L = 2, 3, 4$.

## Main declarations

* `Papers.arxiv_2406_15945.probingPowerDiag_eq_div_sectors`, `angleRateSqClosedForm`,
  `angleRateSqClosedForm_eq_tan`, `angleRateSqExact_eq_closedForm`, `angleRateSqLead`,
  `angleRateSqLead_eq_tan`, `angleRateSqLead_nonneg`, `angleRateSqLead_eq_sin_sq_form`:
  General closed-form and leading-order expressions for $e(\theta)$ and $r^2(\theta)$ via
  `sectorInradiusFactor` with exact $\tan(\pi / L)$ bridges for $L \ge 3$.
* `Papers.arxiv_2406_15945.sum_Icc_two`, `sum_Icc_three`, `sum_Icc_four`, `sectorAngle_two_two`,
  `probingPowerL2`, `probingPowerDiag_two_eq_probingPowerL2`, `angleRateSqLeadL2`,
  `angleRateSqLead_two_eq_of_sector_one_zero`, `angleRateSqLeadL2_pi_div_two`,
  `angleRateSqLeadL2_neg_pi_div_two`: Finite sector-sum helpers and $L = 2$ specializations.
* `Papers.arxiv_2406_15945.angleRateSqLead_L3_eq`, `probingPowerL3Phase1`,
  `probingPowerDiag_three_eq_probingPowerL3Phase1`, `angleRateSqLeadL3Phase1`,
  `angleRateSqLead_three_eq_Phase1`, `probingPowerL3Phase2`,
  `probingPowerDiag_three_eq_probingPowerL3Phase2`, `angleRateSqLeadL3Phase2`,
  `angleRateSqLead_three_eq_Phase2`, `probingPowerL3Phase1_lt_Phase2_of_uniform`,
  `angleRateSqLeadL3Phase1_lt_Phase2_of_uniform`: $L = 3$ Phase 1 and Phase 2 specializations.
* `Papers.arxiv_2406_15945.angleRateSqLead_L4_eq`, `probingPowerL4`,
  `probingPowerDiag_four_eq_probingPowerL4`, `angleRateSqLeadL4`, `angleRateSqLead_four_eq_L4`,
  `sin_sq_sub_sectorAngle_four_one_add_four`, `probingPowerL4_uniform_eq`,
  `angleRateSqLeadL4_uniform_eq`: $L = 4$ specializations and uniform-illumination identities.

## Source correspondence

* Section III.B (`\label{sec3-2:e_r2}`,
  `\label{eq_power_insights1}`–`\label{eq_power_insights3}`): closed-form expressions for
  $e(\theta)$ and $r^2(\theta)$ and $L = 2, 3, 4$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix

/-! ### Section III.B: Closed-Form and Asymptotic Expressions for $e(\theta)$ and $r^2(\theta)$ -/

/-- Closed-form asymptotic probing power $e(\theta) = P^{\mathrm{tr}} N \sum_{l=1}^L F(\theta, l)^2
/ L$ for $N = L M$ and $L > 0$. -/
theorem probingPowerDiag_eq_div_sectors (P_tr : ℝ) (L M : ℕ) (hL : 0 < L)
    (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerDiag P_tr L M F θ =
      P_tr * ((L * M : ℕ) : ℝ) * (∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2) / (L : ℝ) := by
  rw [probingPowerDiag_eq]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]

/-- Closed-form squared rate of target angle $r^2(\theta)$ in terms of total sensor count $N = L M$,
`sectorInradiusFactor L`, and angular pattern derivative $\dot{F}$. -/
noncomputable def angleRateSqClosedForm (L N : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L,
    (Real.pi ^ 2 * (F θ l) ^ 2 *
      (-(((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
        (N : ℝ) ^ 3 * sectorInradiusFactor L ^ 2 / (L : ℝ) ^ 3) *
      Real.sin (θ - sectorAngle L l) ^ 2 +
    Real.pi ^ 2 * (F θ l) ^ 2 * (((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
    (dF θ l) ^ 2 * ((N : ℝ) / (L : ℝ)))

/-- Definitional expansion of `angleRateSqClosedForm`. -/
theorem angleRateSqClosedForm_def (L N : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqClosedForm L N F dF θ =
      ∑ l ∈ Finset.Icc 1 L,
        (Real.pi ^ 2 * (F θ l) ^ 2 *
          (-(((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
            (N : ℝ) ^ 3 * sectorInradiusFactor L ^ 2 / (L : ℝ) ^ 3) *
          Real.sin (θ - sectorAngle L l) ^ 2 +
        Real.pi ^ 2 * (F θ l) ^ 2 *
          (((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
        (dF θ l) ^ 2 * ((N : ℝ) / (L : ℝ))) := rfl

/-- For $L \ge 3$, `angleRateSqClosedForm` equals the $\frac{N^3}{4 L^3 \tan^2(\pi / L)}$ closed
form with strictly positive $\tan(\pi / L)$. -/
theorem angleRateSqClosedForm_eq_tan {L : ℕ} (hL : 3 ≤ L) (N : ℕ) (F dF : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqClosedForm L N F dF θ =
      ∑ l ∈ Finset.Icc 1 L,
        (Real.pi ^ 2 * (F θ l) ^ 2 *
          (-(((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
            (N : ℝ) ^ 3 / (4 * (L : ℝ) ^ 3 * Real.tan (Real.pi / (L : ℝ)) ^ 2)) *
          Real.sin (θ - sectorAngle L l) ^ 2 +
        Real.pi ^ 2 * (F θ l) ^ 2 *
          (((N : ℝ) ^ 3 - (N : ℝ) * (L : ℝ) ^ 2) / (12 * (L : ℝ) ^ 3)) +
        (dF θ l) ^ 2 * ((N : ℝ) / (L : ℝ))) := by
  unfold angleRateSqClosedForm
  rw [sectorInradiusFactor_eq_one_div_two_tan hL]
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have htan : Real.tan (Real.pi / (L : ℝ)) ≠ 0 := (tan_pi_div_pos hL).ne'
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp [hL_ne, htan]; ring

private theorem norm_add_I_mul_ofReal_sq (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, show (a : ℂ) + Complex.I * (b : ℂ) = ⟨a, b⟩ by
    apply Complex.ext <;> simp, Complex.normSq_mk]
  ring

private theorem deriv_patternWeightedRxSector_norm_sq (L M l : ℕ) (F : ℝ → ℕ → ℝ)
    (dF_l : ℝ) (θ : ℝ) (hF : HasDerivAt (fun t ↦ F t l) dF_l θ) (m : Fin M) :
    ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2 =
      dF_l ^ 2 +
        Real.pi ^ 2 * (F θ l) ^ 2 *
          (localElemY M m * Real.cos (θ - sectorAngle L l) -
            (M : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) ^ 2 := by
  set ψ : ℝ := localElemY M m * Real.cos (θ - sectorAngle L l) -
    (M : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)
  have ha : HasDerivAt (fun t ↦ rxSteeringSector L M l t m)
      (Complex.I * Real.pi * (ψ : ℂ) * rxSteeringSector L M l θ m) θ := by
    convert hasDerivAt_rxSteeringSector L M l θ m using 1
    dsimp only [ψ]; push_cast; ring
  have h_prod : HasDerivAt (fun t ↦ patternWeightedRxSector L M l F t m)
      (((dF_l : ℂ) + Complex.I * ((Real.pi * F θ l * ψ : ℝ) : ℂ)) *
        rxSteeringSector L M l θ m) θ := by
    simp_rw [patternWeightedRxSector_def]
    convert hF.ofReal_comp.mul ha using 1
    push_cast; ring
  rw [h_prod.deriv, norm_mul, norm_rxSteeringSector, mul_one, norm_add_I_mul_ofReal_sq]; ring

/-- The exact squared rate of target angle `angleRateSqExact` equals `angleRateSqClosedForm` for
$N = L M$ and $L > 0$. -/
theorem angleRateSqExact_eq_closedForm (L M : ℕ) (hL : 0 < L) (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ) :
    angleRateSqExact L M F θ = angleRateSqClosedForm L (L * M) F dF θ := by
  rw [angleRateSqExact_def, angleRateSqClosedForm_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h_term : ∀ m : Fin M,
      ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2 =
        (dF θ l) ^ 2 +
          Real.pi ^ 2 * (F θ l) ^ 2 * Real.cos (θ - sectorAngle L l) ^ 2 * (localElemY M m) ^ 2 -
          Real.pi ^ 2 * (F θ l) ^ 2 * Real.cos (θ - sectorAngle L l) *
            (2 * (M : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) *
            localElemY M m +
          Real.pi ^ 2 * (F θ l) ^ 2 *
            ((M : ℝ) ^ 2 * sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) := by
    intro m; rw [deriv_patternWeightedRxSector_norm_sq L M l F (dF θ l) θ (hF l hl) m]; ring
  simp_rw [h_term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_localElemY_sq, sum_localElemY, mul_zero, sub_zero,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, Real.cos_sq']
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]; ring

/-- Leading-order $N^3$ term of the squared rate of target angle parameterized via
`sectorInradiusFactor L`. -/
noncomputable def angleRateSqLead (L N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L,
    Real.pi ^ 2 * (F θ l) ^ 2 *
      (Real.cos (θ - sectorAngle L l) ^ 2 / (12 * (L : ℝ) ^ 3) +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2 / (L : ℝ) ^ 3) *
      (N : ℝ) ^ 3

/-- Definitional expansion of `angleRateSqLead`. -/
theorem angleRateSqLead_def (L N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLead L N F θ =
      ∑ l ∈ Finset.Icc 1 L,
        Real.pi ^ 2 * (F θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / (12 * (L : ℝ) ^ 3) +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2 / (L : ℝ) ^ 3) *
          (N : ℝ) ^ 3 := rfl

/-- For $L \ge 3$, `angleRateSqLead` equals the $\frac{\sin^2(\theta - \phi_l)}{4 L^3
\tan^2(\pi / L)}$ leading-order formula with strictly positive $\tan(\pi / L)$. -/
theorem angleRateSqLead_eq_tan {L : ℕ} (hL : 3 ≤ L) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLead L N F θ =
      ∑ l ∈ Finset.Icc 1 L,
        Real.pi ^ 2 * (F θ l) ^ 2 *
          (Real.cos (θ - sectorAngle L l) ^ 2 / (12 * (L : ℝ) ^ 3) +
            Real.sin (θ - sectorAngle L l) ^ 2 /
              (4 * (L : ℝ) ^ 3 * Real.tan (Real.pi / (L : ℝ)) ^ 2)) *
          (N : ℝ) ^ 3 := by
  unfold angleRateSqLead
  rw [sectorInradiusFactor_eq_one_div_two_tan hL]
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have htan : Real.tan (Real.pi / (L : ℝ)) ≠ 0 := (tan_pi_div_pos hL).ne'
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp [hL_ne, htan]; ring

/-- The leading-order squared rate of target angle `angleRateSqLead` is always non-negative. -/
theorem angleRateSqLead_nonneg (L N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    0 ≤ angleRateSqLead L N F θ := by
  unfold angleRateSqLead; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Equivalence between `angleRateSqLead` and the $\sin^2(\theta - \phi_l)$ decomposition obtained
from the $N^3$ terms of `angleRateSqClosedForm`. -/
theorem angleRateSqLead_eq_sin_sq_form (L N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLead L N F θ =
      ∑ l ∈ Finset.Icc 1 L,
        (Real.pi ^ 2 * (F θ l) ^ 2 *
          (-((N : ℝ) ^ 3 / (12 * (L : ℝ) ^ 3)) +
            (N : ℝ) ^ 3 * sectorInradiusFactor L ^ 2 / (L : ℝ) ^ 3) *
          Real.sin (θ - sectorAngle L l) ^ 2 +
        Real.pi ^ 2 * (F θ l) ^ 2 * ((N : ℝ) ^ 3 / (12 * (L : ℝ) ^ 3))) := by
  unfold angleRateSqLead; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Real.cos_sq']; ring

/-! ### Specializations of $e(\theta)$ and $r^2(\theta)$ to $L = 2, 3, 4$ -/

/-- Expansion of a sum over `Finset.Icc 1 2` into two terms. -/
theorem sum_Icc_two (g : ℕ → ℝ) : ∑ l ∈ Finset.Icc 1 2, g l = g 1 + g 2 := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

/-- Expansion of a sum over `Finset.Icc 1 3` into three terms. -/
theorem sum_Icc_three (g : ℕ → ℝ) : ∑ l ∈ Finset.Icc 1 3, g l = g 1 + g 2 + g 3 := by
  rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; simp [add_assoc]

/-- Expansion of a sum over `Finset.Icc 1 4` into four terms. -/
theorem sum_Icc_four (g : ℕ → ℝ) : ∑ l ∈ Finset.Icc 1 4, g l = g 1 + g 2 + g 3 + g 4 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp [add_assoc]

/-- For $L = 2$, the rotation angle of sector $2$ is $\phi_2 = 2\pi$. -/
theorem sectorAngle_two_two : sectorAngle 2 2 = 2 * Real.pi := by
  rw [sectorAngle_def]; push_cast; ring

/-- Probing power $e(\theta)|_{L=2} = \frac{P^{\mathrm{tr}} F(\theta, 2)^2}{2} N$ at sector $2$. -/
noncomputable def probingPowerL2 (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (P_tr * (F θ 2) ^ 2 / 2) * (N : ℝ)

/-- Definitional expansion of `probingPowerL2`. -/
theorem probingPowerL2_def (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerL2 P_tr N F θ = (P_tr * (F θ 2) ^ 2 / 2) * (N : ℝ) := rfl

/-- When $F(\theta, 1) = 0$, `probingPowerDiag P_tr 2 M F θ = probingPowerL2 P_tr (2 * M) F θ`. -/
theorem probingPowerDiag_two_eq_probingPowerL2 (P_tr : ℝ) (M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF1 : F θ 1 = 0) : probingPowerDiag P_tr 2 M F θ = probingPowerL2 P_tr (2 * M) F θ := by
  rw [probingPowerDiag_eq, sum_Icc_two, hF1]; unfold probingPowerL2; push_cast; ring

/-- Leading-order squared angle rate $r^2(\theta)|_{L=2}$ when illuminated by sector $2$. -/
noncomputable def angleRateSqLeadL2 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (Real.pi ^ 2 * (F θ 2) ^ 2 * Real.cos θ ^ 2 / 96) * (N : ℝ) ^ 3

/-- Definitional expansion of `angleRateSqLeadL2`. -/
theorem angleRateSqLeadL2_def (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLeadL2 N F θ = (Real.pi ^ 2 * (F θ 2) ^ 2 * Real.cos θ ^ 2 / 96) * (N : ℝ) ^ 3 := rfl

/-- When $F(\theta, 1) = 0$, `angleRateSqLead 2 N F θ` reduces to `angleRateSqLeadL2 N F θ` via
`sectorInradiusFactor_two` without division by $\tan(\pi / 2)$. -/
theorem angleRateSqLead_two_eq_of_sector_one_zero (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF1 : F θ 1 = 0) : angleRateSqLead 2 N F θ = angleRateSqLeadL2 N F θ := by
  unfold angleRateSqLead angleRateSqLeadL2
  rw [sum_Icc_two, hF1, sectorInradiusFactor_two, sectorAngle_two_two, Real.cos_sub_two_pi]
  push_cast; ring

/-- Blind sensing angle at $\theta = \pi / 2$ for $L = 2$: $r^2(\pi / 2)|_{L=2} = 0$. -/
@[simp] theorem angleRateSqLeadL2_pi_div_two (N : ℕ) (F : ℝ → ℕ → ℝ) :
    angleRateSqLeadL2 N F (Real.pi / 2) = 0 := by
  unfold angleRateSqLeadL2; rw [Real.cos_pi_div_two]; ring

/-- Blind sensing angle at $\theta = -\pi / 2$ for $L = 2$: $r^2(-\pi / 2)|_{L=2} = 0$. -/
@[simp] theorem angleRateSqLeadL2_neg_pi_div_two (N : ℕ) (F : ℝ → ℕ → ℝ) :
    angleRateSqLeadL2 N F (-Real.pi / 2) = 0 := by
  unfold angleRateSqLeadL2; rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]; ring

/-- For $L = 3$, `angleRateSqLead 3 N F θ` simplifies to
$\sum_{l=1}^3 \frac{\pi^2 F(\theta, l)^2}{324} N^3$. -/
theorem angleRateSqLead_L3_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLead 3 N F θ =
      ∑ l ∈ Finset.Icc 1 3, (Real.pi ^ 2 * (F θ l) ^ 2 / 324) * (N : ℝ) ^ 3 := by
  rw [angleRateSqLead_eq_tan (by decide)]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htan : Real.tan (Real.pi / (3 : ℕ)) ^ 2 = 3 := by
    push_cast; rw [Real.tan_pi_div_three, Real.sq_sqrt (by norm_num)]
  rw [htan]; push_cast
  linear_combination
    (Real.pi ^ 2 * (F θ l) ^ 2 * (N : ℝ) ^ 3 / 324) *
      Real.cos_sq_add_sin_sq (θ - sectorAngle 3 l)

/-- Probing power $e(\theta)|_{L=3} = \frac{P^{\mathrm{tr}} F(\theta, 3)^2}{3} N$ in Phase 1. -/
noncomputable def probingPowerL3Phase1 (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (P_tr * (F θ 3) ^ 2 / 3) * (N : ℝ)

/-- Definitional expansion of `probingPowerL3Phase1`. -/
theorem probingPowerL3Phase1_def (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerL3Phase1 P_tr N F θ = (P_tr * (F θ 3) ^ 2 / 3) * (N : ℝ) := rfl

/-- When $F(\theta, 1) = F(\theta, 2) = 0$, `probingPowerDiag` reduces to `probingPowerL3Phase1`. -/
theorem probingPowerDiag_three_eq_probingPowerL3Phase1 (P_tr : ℝ) (M : ℕ) (F : ℝ → ℕ → ℝ)
    (θ : ℝ) (hF1 : F θ 1 = 0) (hF2 : F θ 2 = 0) :
    probingPowerDiag P_tr 3 M F θ = probingPowerL3Phase1 P_tr (3 * M) F θ := by
  rw [probingPowerDiag_eq, sum_Icc_three, hF1, hF2]; unfold probingPowerL3Phase1; push_cast; ring

/-- Leading-order squared angle rate $r^2(\theta)|_{L=3}$ in Phase 1. -/
noncomputable def angleRateSqLeadL3Phase1 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (Real.pi ^ 2 * (F θ 3) ^ 2 / 324) * (N : ℝ) ^ 3

/-- Definitional expansion of `angleRateSqLeadL3Phase1`. -/
theorem angleRateSqLeadL3Phase1_def (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLeadL3Phase1 N F θ = (Real.pi ^ 2 * (F θ 3) ^ 2 / 324) * (N : ℝ) ^ 3 := rfl

/-- When $F_1 = F_2 = 0$, `angleRateSqLead 3` reduces to `angleRateSqLeadL3Phase1`. -/
theorem angleRateSqLead_three_eq_Phase1 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF1 : F θ 1 = 0) (hF2 : F θ 2 = 0) :
    angleRateSqLead 3 N F θ = angleRateSqLeadL3Phase1 N F θ := by
  rw [angleRateSqLead_L3_eq, sum_Icc_three, hF1, hF2]; unfold angleRateSqLeadL3Phase1; ring

/-- Probing power $e(\theta)|_{L=3}$ in Phase 2 when illuminated by sectors $1$ and $3$. -/
noncomputable def probingPowerL3Phase2 (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (P_tr * ((F θ 1) ^ 2 + (F θ 3) ^ 2) / 3) * (N : ℝ)

/-- Definitional expansion of `probingPowerL3Phase2`. -/
theorem probingPowerL3Phase2_def (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerL3Phase2 P_tr N F θ = (P_tr * ((F θ 1) ^ 2 + (F θ 3) ^ 2) / 3) * (N : ℝ) := rfl

/-- When $F(\theta, 2) = 0$, `probingPowerDiag 3` reduces to `probingPowerL3Phase2`. -/
theorem probingPowerDiag_three_eq_probingPowerL3Phase2 (P_tr : ℝ) (M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF2 : F θ 2 = 0) : probingPowerDiag P_tr 3 M F θ = probingPowerL3Phase2 P_tr (3 * M) F θ := by
  rw [probingPowerDiag_eq, sum_Icc_three, hF2]; unfold probingPowerL3Phase2; push_cast; ring

/-- Leading-order squared angle rate $r^2(\theta)|_{L=3}$ in Phase 2. -/
noncomputable def angleRateSqLeadL3Phase2 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (Real.pi ^ 2 * ((F θ 1) ^ 2 + (F θ 3) ^ 2) / 324) * (N : ℝ) ^ 3

/-- Definitional expansion of `angleRateSqLeadL3Phase2`. -/
theorem angleRateSqLeadL3Phase2_def (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLeadL3Phase2 N F θ =
      (Real.pi ^ 2 * ((F θ 1) ^ 2 + (F θ 3) ^ 2) / 324) * (N : ℝ) ^ 3 := rfl

/-- When $F(\theta, 2) = 0$, `angleRateSqLead 3` reduces to `angleRateSqLeadL3Phase2`. -/
theorem angleRateSqLead_three_eq_Phase2 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) (hF2 : F θ 2 = 0) :
    angleRateSqLead 3 N F θ = angleRateSqLeadL3Phase2 N F θ := by
  rw [angleRateSqLead_L3_eq, sum_Icc_three, hF2]; unfold angleRateSqLeadL3Phase2; ring

/-- Under uniform active illumination $F_0 > 0$, $L = 3$ Phase 2 probing power exceeds Phase 1. -/
theorem probingPowerL3Phase1_lt_Phase2_of_uniform (P_tr F₀ : ℝ) (N : ℕ)
    (hP : 0 < P_tr) (hF₀ : 0 < F₀) (hN : 0 < N) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : F θ 1 = F₀) (h3 : F θ 3 = F₀) :
    probingPowerL3Phase1 P_tr N F θ < probingPowerL3Phase2 P_tr N F θ := by
  unfold probingPowerL3Phase1 probingPowerL3Phase2; rw [h1, h3]
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith [show 0 < (P_tr * F₀ ^ 2 / 3) * (N : ℝ) by positivity]

/-- Under uniform active illumination $F_0 > 0$, $L = 3$ Phase 2 angle rate exceeds Phase 1. -/
theorem angleRateSqLeadL3Phase1_lt_Phase2_of_uniform (F₀ : ℝ) (N : ℕ)
    (hF₀ : 0 < F₀) (hN : 0 < N) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : F θ 1 = F₀) (h3 : F θ 3 = F₀) :
    angleRateSqLeadL3Phase1 N F θ < angleRateSqLeadL3Phase2 N F θ := by
  unfold angleRateSqLeadL3Phase1 angleRateSqLeadL3Phase2; rw [h1, h3]
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith [show 0 < (Real.pi ^ 2 * F₀ ^ 2 / 324) * (N : ℝ) ^ 3 by positivity]

/-- For $L = 4$, `angleRateSqLead 4 N F θ` simplifies to
$\sum_{l=1}^4 \frac{\pi^2 F(\theta, l)^2 (2 \sin^2(\theta - \phi_l) + 1)}{768} N^3$. -/
theorem angleRateSqLead_L4_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLead 4 N F θ =
      ∑ l ∈ Finset.Icc 1 4,
        (Real.pi ^ 2 * (F θ l) ^ 2 *
          (2 * Real.sin (θ - sectorAngle 4 l) ^ 2 + 1) / 768) * (N : ℝ) ^ 3 := by
  rw [angleRateSqLead_eq_tan (by decide)]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htan : Real.tan (Real.pi / (4 : ℕ)) = 1 := by push_cast; exact Real.tan_pi_div_four
  rw [htan, Real.cos_sq']; push_cast; ring

/-- Probing power $e(\theta)|_{L=4}$ when illuminated by sectors $1$ and $4$. -/
noncomputable def probingPowerL4 (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (P_tr * ((F θ 1) ^ 2 + (F θ 4) ^ 2) / 4) * (N : ℝ)

/-- Definitional expansion of `probingPowerL4`. -/
theorem probingPowerL4_def (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerL4 P_tr N F θ = (P_tr * ((F θ 1) ^ 2 + (F θ 4) ^ 2) / 4) * (N : ℝ) := rfl

/-- When $F(\theta, 2) = F(\theta, 3) = 0$, `probingPowerDiag 4` reduces to `probingPowerL4`. -/
theorem probingPowerDiag_four_eq_probingPowerL4 (P_tr : ℝ) (M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF2 : F θ 2 = 0) (hF3 : F θ 3 = 0) :
    probingPowerDiag P_tr 4 M F θ = probingPowerL4 P_tr (4 * M) F θ := by
  rw [probingPowerDiag_eq, sum_Icc_four, hF2, hF3]; unfold probingPowerL4; push_cast; ring

/-- Leading-order squared angle rate $r^2(\theta)|_{L=4}$ at sectors $1$ and $4$. -/
noncomputable def angleRateSqLeadL4 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  (((F θ 1) ^ 2 * (2 * Real.sin (θ - sectorAngle 4 1) ^ 2 + 1) +
    (F θ 4) ^ 2 * (2 * Real.sin (θ - sectorAngle 4 4) ^ 2 + 1)) * Real.pi ^ 2 / 768) *
    (N : ℝ) ^ 3

/-- Definitional expansion of `angleRateSqLeadL4`. -/
theorem angleRateSqLeadL4_def (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqLeadL4 N F θ =
      (((F θ 1) ^ 2 * (2 * Real.sin (θ - sectorAngle 4 1) ^ 2 + 1) +
        (F θ 4) ^ 2 * (2 * Real.sin (θ - sectorAngle 4 4) ^ 2 + 1)) * Real.pi ^ 2 / 768) *
        (N : ℝ) ^ 3 := rfl

/-- When $F(\theta, 2) = F(\theta, 3) = 0$, `angleRateSqLead 4` reduces to `angleRateSqLeadL4`. -/
theorem angleRateSqLead_four_eq_L4 (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hF2 : F θ 2 = 0) (hF3 : F θ 3 = 0) :
    angleRateSqLead 4 N F θ = angleRateSqLeadL4 N F θ := by
  rw [angleRateSqLead_L4_eq, sum_Icc_four, hF2, hF3]; unfold angleRateSqLeadL4; ring

/-- Orthogonality $\sin^2(\theta - \phi_1) + \sin^2(\theta - \phi_4) = 1$ for $L = 4$. -/
theorem sin_sq_sub_sectorAngle_four_one_add_four (θ : ℝ) :
    Real.sin (θ - sectorAngle 4 1) ^ 2 + Real.sin (θ - sectorAngle 4 4) ^ 2 = 1 := by
  rw [show θ - sectorAngle 4 4 = (θ - sectorAngle 4 1) - Real.pi / 2 - Real.pi by
    simp_rw [sectorAngle_def]; push_cast; ring, Real.sin_sub_pi, Real.sin_sub_pi_div_two]
  linarith [Real.cos_sq_add_sin_sq (θ - sectorAngle 4 1)]

/-- Under uniform illumination $F_0$, `probingPowerL4` equals $(P^{\mathrm{tr}} F_0^2 / 2) N$. -/
theorem probingPowerL4_uniform_eq (P_tr F₀ : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : F θ 1 = F₀) (h4 : F θ 4 = F₀) :
    probingPowerL4 P_tr N F θ = (P_tr * F₀ ^ 2 / 2) * (N : ℝ) := by
  unfold probingPowerL4; rw [h1, h4]; ring

/-- Under uniform illumination $F_0$, `angleRateSqLeadL4` equals $\frac{\pi^2 F_0^2}{192} N^3$. -/
theorem angleRateSqLeadL4_uniform_eq (F₀ : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : F θ 1 = F₀) (h4 : F θ 4 = F₀) :
    angleRateSqLeadL4 N F θ = (Real.pi ^ 2 * F₀ ^ 2 / 192) * (N : ℝ) ^ 3 := by
  unfold angleRateSqLeadL4; rw [h1, h4]
  linear_combination
    (F₀ ^ 2 * Real.pi ^ 2 * (N : ℝ) ^ 3 / 384) * sin_sq_sub_sectorAngle_four_one_add_four θ

end Papers.arxiv_2406_15945
