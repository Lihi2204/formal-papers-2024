module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10319.BloodAlcoholModel

import Papers.arxiv_2402_10319.SolutionRegularity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Specializations, Scaling Laws, Non-Vacuity Witnesses, and Source Discrepancies

Formalizes Section 3.2 of Wanassi and Torres (`arXiv:2402.10319v1`) together with non-vacuity
witnesses on concrete domains from Tables 5 and 7 and formal counterexamples for the five local
source discrepancies logged in `README.md#formalization-notes`:

- Error metric Eq. (13) (`totalSquareError`) and efficiency gain Eq. (20)
  (`efficiencyGain`).
- Section 3.2.1: classical integer-order specialization ($\psi(t) = t$, $\alpha = \beta = 1$,
  $B_0 = 0$) recovering Eq. (15) (`stomachAlcohol_classical`), Eq. (16)
  (`bloodAlcohol_classical_of_ne`), the resonant case $k_1 = k_2$ (`bloodAlcohol_classical_of_eq`),
  and the classical ODE system Eq. (14).
- Section 3.2.2: standard Caputo fractional specialization ($\psi(t) = t$, $\alpha, \beta \in
  (0, 1)$, $B_0 = 0$) recovering Eq. (21) and the repaired closed-form double series
  with the missing factor $k_1$ restored (`bloodAlcohol_caputo`).
- Section 3.2.3: affine scale $\psi(t) = a_1 + a_2 t$ ($a_2 > 0$) recovering Eq. (23)
  (`bloodAlcohol_affine_doubleSeries`), the bivariate Mittag-Leffler form
  (`bloodAlcohol_affine_bivariate`), $a_1$-invariance (Table 5), exact operator scaling laws
  ($a_2^\alpha$ for the $\psi$-Riemann–Liouville integral; repaired $a_2^{-\alpha}$ for both the
  $\psi$-Caputo and $\psi$-Riemann–Liouville derivatives), and exact rescaling reduction to
  classical Caputo (`isBloodAlcoholSolution_affine_iff`, `bloodAlcohol_affine_eq_caputo_rescaled`).
- Non-vacuity witnesses for Table 7 ($\psi(t) = (t + 0.5)^{0.97}$, $\alpha = \beta = 0.972$),
  Table 5 ($\alpha, \beta > 1$), and joint inhabitation of all hypotheses of
  `theorem_new_uniqueness_le_one`, `theorem_new_uniqueness_le_one_of_isAbsContOn`, and complex
  Lemma 7 on the genuinely fractional Table 7 regime.
- Formal counterexamples under standard Lean axioms for all five compiled source discrepancies.

## Main declarations

- `Papers.arxiv_2402_10319.totalSquareError`, `Papers.arxiv_2402_10319.efficiencyGain`
- `Papers.arxiv_2402_10319.stomachAlcohol_classical`,
  `Papers.arxiv_2402_10319.bloodAlcohol_classical_of_ne`,
  `Papers.arxiv_2402_10319.bloodAlcohol_classical_of_eq`,
  `Papers.arxiv_2402_10319.classical_ode_solution`
- `Papers.arxiv_2402_10319.stomachAlcohol_caputo`,
  `Papers.arxiv_2402_10319.bloodAlcohol_caputo`,
  `Papers.arxiv_2402_10319.caputo_fractional_solution`
- `Papers.arxiv_2402_10319.bloodAlcohol_affine_doubleSeries`,
  `Papers.arxiv_2402_10319.bloodAlcohol_affine_bivariate`,
  `Papers.arxiv_2402_10319.stomachAlcohol_affine_indep`,
  `Papers.arxiv_2402_10319.bloodAlcohol_affine_indep`,
  `Papers.arxiv_2402_10319.bloodAlcohol_of_eq_order_of_ne`
- `Papers.arxiv_2402_10319.psiRiemannLiouvilleIntegral_affine`,
  `Papers.arxiv_2402_10319.psiCaputoDeriv_affine`,
  `Papers.arxiv_2402_10319.psiRiemannLiouvilleDeriv_affine`,
  `Papers.arxiv_2402_10319.isBloodAlcoholSolution_affine_iff`,
  `Papers.arxiv_2402_10319.bloodAlcohol_affine_eq_caputo_rescaled`
- `Papers.arxiv_2402_10319.witness_table7_nonlinear_psi`,
  `Papers.arxiv_2402_10319.witness_table5_higher_order`,
  `Papers.arxiv_2402_10319.witness_uniqueness_hypotheses`,
  `Papers.arxiv_2402_10319.witness_uniqueness_ac_hypotheses`
- `Papers.arxiv_2402_10319.erratum_eq_B_alternat_counterexample`,
  `Papers.arxiv_2402_10319.erratum_PL_int_lhs_counterexample`,
  `Papers.arxiv_2402_10319.erratum_caputo_missing_k1_counterexample`,
  `Papers.arxiv_2402_10319.erratum_affine_deriv_scaling_counterexample`,
  `Papers.arxiv_2402_10319.erratum_nonuniqueness_higher_order`

## Source correspondence

* `Wanassi_Torres-accepted.tex` (`arXiv:2402.10319v1`):
  - Section 3.2 (Eq. (13), Eq. (20), L473–485, L588–599):
    `totalSquareError`, `efficiencyGain`.
  - Section 3.2.1 (Eq. (14), Eq. (15), Eq. (16), L489–513):
    `stomachAlcohol_classical`, `bloodAlcohol_classical_of_ne`, `bloodAlcohol_classical_of_eq`,
    `classical_ode_solution`.
  - Section 3.2.2 (Eq. (21), L603–627): `stomachAlcohol_caputo`, `bloodAlcohol_caputo`,
    `caputo_fractional_solution`.
  - Section 3.2.3 (Eq. (23), Table 5, Table 7, L678–845):
    `bloodAlcohol_affine_doubleSeries`, `bloodAlcohol_affine_bivariate`,
    `stomachAlcohol_affine_indep`, `bloodAlcohol_affine_indep`,
    `psiRiemannLiouvilleIntegral_affine`, `psiCaputoDeriv_affine`,
    `psiRiemannLiouvilleDeriv_affine`, `isBloodAlcoholSolution_affine_iff`,
    `bloodAlcohol_affine_eq_caputo_rescaled`, `witness_table7_nonlinear_psi`,
    `witness_table5_higher_order`.

## Formalization Notes

All five local discrepancies logged in `README.md#formalization-notes` are formally disproved
in Section `ErrataCounterexamples` below and repaired in `BloodAlcoholModel.lean` and this module.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_10319

/-! ### Error Metric Eq. (13) and Efficiency Gain Eq. (20) -/

section ErrorMetrics

/-- Total square error Eq. (13) between observed data `(tVal i, bObs i)` and model
predictions `B (tVal i)` over an index set `s`. -/
def totalSquareError {ι : Type*} (s : Finset ι) (tVal bObs : ι → ℝ) (B : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, (bObs i - B (tVal i)) ^ 2

lemma totalSquareError_def {ι : Type*} (s : Finset ι) (tVal bObs : ι → ℝ) (B : ℝ → ℝ) :
    totalSquareError s tVal bObs B = ∑ i ∈ s, (bObs i - B (tVal i)) ^ 2 := by
  rw [totalSquareError]

theorem totalSquareError_nonneg {ι : Type*} (s : Finset ι) (tVal bObs : ι → ℝ) (B : ℝ → ℝ) :
    0 ≤ totalSquareError s tVal bObs B := by
  rw [totalSquareError_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem totalSquareError_eq_zero_iff {ι : Type*} (s : Finset ι) (tVal bObs : ι → ℝ) (B : ℝ → ℝ) :
    totalSquareError s tVal bObs B = 0 ↔ ∀ i ∈ s, B (tVal i) = bObs i := by
  rw [totalSquareError_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i hi
    have hsq : bObs i - B (tVal i) = 0 := sq_eq_zero_iff.mp (h i hi)
    linarith
  · intro h i hi
    rw [h i hi, sub_self, sq_eq_zero_iff]

/-- Efficiency gain Eq. (20) comparing classical error $E_{\mathrm{classical}}$ and
fractional error $E_{\mathrm{fractional}}$. -/
noncomputable def efficiencyGain (eClassical eFractional : ℝ) : ℝ :=
  |(eClassical - eFractional) / eClassical|

lemma efficiencyGain_def (eClassical eFractional : ℝ) :
    efficiencyGain eClassical eFractional = |(eClassical - eFractional) / eClassical| := by
  rw [efficiencyGain]

theorem efficiencyGain_nonneg (eClassical eFractional : ℝ) :
    0 ≤ efficiencyGain eClassical eFractional := by
  rw [efficiencyGain_def]
  exact abs_nonneg _

end ErrorMetrics

/-! ### Section 3.2.1: Classical Integer-Order Model ($\psi(t) = t$, $\alpha = \beta = 1$) -/

section ClassicalModel

/-- **Section 3.2.1, Eq. (15)**: for $\alpha = 1$ and $\psi = \mathrm{id}$,
`stomachAlcohol` simplifies to $A(t) = A_0 e^{-k_1 t}$. -/
theorem stomachAlcohol_classical (k₁ A₀ t : ℝ) :
    stomachAlcohol 1 k₁ A₀ id t = A₀ * Real.exp (-k₁ * t) := by
  rw [stomachAlcohol_def, id_eq, id_eq, sub_zero, Real.rpow_one, Real.mittagLefflerOne_one]

/-- **Section 3.2.1, Eq. (16)**: for $\alpha = \beta = 1$, $\psi = \mathrm{id}$,
$B_0 = 0$, $k_1 \neq k_2$, and $t \ge 0$, `bloodAlcohol` simplifies to
$$B(t) = A_0 \frac{k_1}{k_2 - k_1} \bigl(e^{-k_1 t} - e^{-k_2 t}\bigr).$$ -/
theorem bloodAlcohol_classical_of_ne {k₁ k₂ : ℝ} (hne : k₁ ≠ k₂) (A₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bloodAlcohol 1 1 k₁ k₂ A₀ 0 id t =
      A₀ * (k₁ / (k₂ - k₁)) * (Real.exp (-k₁ * t) - Real.exp (-k₂ * t)) := by
  rw [bloodAlcohol_eq_psiConvolution zero_lt_one zero_lt_one k₁ k₂ A₀ 0 (isPsiScaleOnIci_id 0) ht,
    zero_mul, zero_add,
    psiConvolution_comp_sub (isPsiScaleOnIci_id 0)
      (fun u ↦ u ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-k₂ * u ^ (1 : ℝ)))]
  have hcongr : EqOn
      (fun τ ↦ (id t - id τ) ^ ((1 : ℝ) - 1) *
        Real.mittagLeffler 1 1 (-k₂ * (id t - id τ) ^ (1 : ℝ)) *
        stomachAlcohol 1 k₁ A₀ id τ * deriv id τ)
      (fun τ ↦ A₀ * Real.exp (-k₂ * t) * Real.exp ((k₂ - k₁) * τ)) (Ioo 0 t) := fun τ _ ↦ by
    simp only [id_eq, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, deriv_id, mul_one,
      ← Real.mittagLefflerOne_def, Real.mittagLefflerOne_one, stomachAlcohol_classical]
    rw [mul_assoc, mul_left_comm (Real.exp (-k₂ * (t - τ))) A₀, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hprim : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ Real.exp ((k₂ - k₁) * x) / (k₂ - k₁))
        (Real.exp ((k₂ - k₁) * τ)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp ((k₂ - k₁) * x) / (k₂ - k₁))
        (Real.exp ((k₂ - k₁) * τ) * ((k₂ - k₁) * 1) / (k₂ - k₁)) τ :=
      ((hasDerivAt_id τ).const_mul (k₂ - k₁)).exp.div_const (k₂ - k₁)
    convert h1 using 1
    field_simp [hsub]
  have hint_cont : IntervalIntegrable (fun x ↦ Real.exp ((k₂ - k₁) * x)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont, mul_zero, Real.exp_zero,
    ← sub_div]
  have hexp_mul : Real.exp (-k₂ * t) * Real.exp ((k₂ - k₁) * t) = Real.exp (-k₁ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcalc : k₁ * (A₀ * Real.exp (-k₂ * t) * ((Real.exp ((k₂ - k₁) * t) - 1) / (k₂ - k₁))) =
      A₀ * (k₁ / (k₂ - k₁)) *
        (Real.exp (-k₂ * t) * Real.exp ((k₂ - k₁) * t) - Real.exp (-k₂ * t)) := by
    ring
  rw [hcalc, hexp_mul]

/-- **Section 3.2.1, resonant integer-order case ($k_1 = k_2$)**: for $\alpha = \beta = 1$,
$\psi = \mathrm{id}$, $B_0 = 0$, $k_1 = k_2$, and $t \ge 0$,
$$B(t) = k_1 A_0 t e^{-k_1 t}.$$ -/
theorem bloodAlcohol_classical_of_eq (k₁ A₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bloodAlcohol 1 1 k₁ k₁ A₀ 0 id t = k₁ * A₀ * t * Real.exp (-k₁ * t) := by
  rw [bloodAlcohol_eq_psiConvolution zero_lt_one zero_lt_one k₁ k₁ A₀ 0 (isPsiScaleOnIci_id 0) ht,
    zero_mul, zero_add,
    psiConvolution_comp_sub (isPsiScaleOnIci_id 0)
      (fun u ↦ u ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-k₁ * u ^ (1 : ℝ)))]
  have hcongr : EqOn
      (fun τ ↦ (id t - id τ) ^ ((1 : ℝ) - 1) *
        Real.mittagLeffler 1 1 (-k₁ * (id t - id τ) ^ (1 : ℝ)) *
        stomachAlcohol 1 k₁ A₀ id τ * deriv id τ)
      (fun _ ↦ A₀ * Real.exp (-k₁ * t)) (Ioo 0 t) := fun τ _ ↦ by
    simp only [id_eq, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, deriv_id, mul_one,
      ← Real.mittagLefflerOne_def, Real.mittagLefflerOne_one, stomachAlcohol_classical]
    rw [mul_left_comm (Real.exp (-k₁ * (t - τ))) A₀, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht), sub_zero, smul_eq_mul]
  ring

/-- **Section 3.2.1, repaired classical ODE system Eq. (14)**: the pair
`(stomachAlcohol 1 k₁ A₀ id, bloodAlcohol 1 1 k₁ k₂ A₀ 0 id)` satisfies
$A'(t) = -k_1 A(t)$, $B'(t) = k_1 A(t) - k_2 B(t)$, $A(0) = A_0$, $B(0) = 0$ for all $t > 0$. -/
theorem classical_ode_solution (k₁ k₂ A₀ : ℝ) :
    stomachAlcohol 1 k₁ A₀ id 0 = A₀ ∧
      bloodAlcohol 1 1 k₁ k₂ A₀ 0 id 0 = 0 ∧
      (∀ t > (0 : ℝ), deriv (stomachAlcohol 1 k₁ A₀ id) t = -k₁ * stomachAlcohol 1 k₁ A₀ id t) ∧
      (∀ t > (0 : ℝ), deriv (bloodAlcohol 1 1 k₁ k₂ A₀ 0 id) t =
        k₁ * stomachAlcohol 1 k₁ A₀ id t - k₂ * bloodAlcohol 1 1 k₁ k₂ A₀ 0 id t) := by
  have hsol := theorem_new_existence zero_lt_one zero_lt_one k₁ k₂ A₀ 0 (isPsiScaleOnIci_id 0)
  obtain ⟨hA0, hB0, hAeq, hBeq⟩ := isBloodAlcoholSolution_iff.mp hsol
  refine ⟨hA0, hB0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [psiCaputoDeriv_one_id] using hAeq t ht
  · simpa only [psiCaputoDeriv_one_id] using hBeq t ht

end ClassicalModel

/-! ### Section 3.2.2: Standard Caputo Fractional Model ($\psi(t) = t$, $\alpha, \beta < 1$) -/

section CaputoModel

/-- **Section 3.2.2, stomach concentration**: $A(t) = A_0 E_\alpha(-k_1 t^\alpha)$. -/
theorem stomachAlcohol_caputo (α k₁ A₀ t : ℝ) :
    stomachAlcohol α k₁ A₀ id t = A₀ * Real.mittagLefflerOne α (-k₁ * t ^ α) := by
  simp [stomachAlcohol_def]

/-- **Section 3.2.2, repaired blood concentration** (restoring the omitted factor $k_1$ in the
unnumbered display at L624–626): for $\alpha, \beta > 0$ and $t \ge 0$,
$$B(t) = k_1 A_0 \sum_{n=0}^\infty \sum_{m=0}^\infty
  \frac{(-k_2)^n (-k_1)^m}{\Gamma(n\beta + \beta + m\alpha + 1)} t^{n\beta + \beta + m\alpha}.$$ -/
theorem bloodAlcohol_caputo {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ : ℝ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ 0 id t =
      k₁ * A₀ * ∑' n : ℕ, ∑' m : ℕ,
        ((-k₂) ^ n * (-k₁) ^ m) / Real.Gamma ((n : ℝ) * β + β + (m : ℝ) * α + 1) *
          t ^ ((n : ℝ) * β + β + (m : ℝ) * α) := by
  rw [bloodAlcohol_def, zero_mul, zero_add]
  congr 1
  refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  have hbeta := psiBetaIntegral_term_eq hα hβ (isIncreasingC1On_id (by linarith : (0 : ℝ) < t + 1))
    ⟨ht, by linarith⟩ n m
  simp only [id_eq, sub_zero] at hbeta ⊢
  rw [div_eq_mul_inv, mul_assoc, hbeta,
    show ((n : ℝ) + 1) * β + α * (m : ℝ) = (n : ℝ) * β + β + (m : ℝ) * α by ring]
  ring

/-- **Section 3.2.2, system Eq. (21)**: for $\alpha, \beta \in (0, 1)$,
`(stomachAlcohol α k₁ A₀ id, bloodAlcohol α β k₁ k₂ A₀ 0 id)` solves the standard Caputo
blood alcohol system ${}^C D_{0^+}^\alpha A(t) = -k_1 A(t)$,
${}^C D_{0^+}^\beta B(t) = k_1 A(t) - k_2 B(t)$, $A(0) = A_0$, $B(0) = 0$. -/
theorem caputo_fractional_solution {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (k₁ k₂ A₀ : ℝ) :
    stomachAlcohol α k₁ A₀ id 0 = A₀ ∧
      bloodAlcohol α β k₁ k₂ A₀ 0 id 0 = 0 ∧
      (∀ t > (0 : ℝ), caputoDeriv α 0 (stomachAlcohol α k₁ A₀ id) t =
        -k₁ * stomachAlcohol α k₁ A₀ id t) ∧
      (∀ t > (0 : ℝ), caputoDeriv β 0 (bloodAlcohol α β k₁ k₂ A₀ 0 id) t =
        k₁ * stomachAlcohol α k₁ A₀ id t - k₂ * bloodAlcohol α β k₁ k₂ A₀ 0 id t) := by
  have hsol := theorem_new_existence hα0 hβ0 k₁ k₂ A₀ 0 (isPsiScaleOnIci_id 0)
  obtain ⟨hA0, hB0, hAeq, hBeq⟩ := isBloodAlcoholSolution_iff.mp hsol
  refine ⟨hA0, hB0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [psiCaputoDeriv_id hα0 hα1] using hAeq t ht
  · simpa only [psiCaputoDeriv_id hβ0 hβ1] using hBeq t ht

end CaputoModel

/-! ### Section 3.2.3: Affine Scale $\psi(t) = a_1 + a_2 t$, Bivariate ML, and Scaling -/

section AffineModelAndScaling

private lemma deriv_affine_eq (a₁ a₂ τ : ℝ) :
    deriv (fun x : ℝ ↦ a₁ + a₂ * x) τ = a₂ := by
  have h : HasDerivAt (fun x : ℝ ↦ a₁ + a₂ * x) (0 + a₂ * 1) τ :=
    (hasDerivAt_const τ a₁).add ((hasDerivAt_id τ).const_mul a₂)
  simp [h.deriv]

/-- **Table 5 $a_1$-invariance (stomach concentration)**: for $\psi(\tau) = a_1 + a_2 \tau$,
`stomachAlcohol` is completely independent of the constant shift $a_1 \in \mathbb{R}$. -/
theorem stomachAlcohol_affine_indep (α k₁ A₀ a₁ a₂ t : ℝ) :
    stomachAlcohol α k₁ A₀ (fun τ ↦ a₁ + a₂ * τ) t =
      stomachAlcohol α k₁ A₀ (fun τ ↦ a₂ * τ) t := by
  simp [stomachAlcohol_def]

/-- **Table 5 $a_1$-invariance (blood concentration)**: for $\psi(\tau) = a_1 + a_2 \tau$,
`bloodAlcohol` is completely independent of the constant shift $a_1 \in \mathbb{R}$. -/
theorem bloodAlcohol_affine_indep (α β k₁ k₂ A₀ B₀ a₁ a₂ t : ℝ) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ (fun τ ↦ a₁ + a₂ * τ) t =
      bloodAlcohol α β k₁ k₂ A₀ B₀ (fun τ ↦ a₂ * τ) t := by
  have hderiv : deriv (fun τ : ℝ ↦ a₁ + a₂ * τ) = deriv (fun τ : ℝ ↦ a₂ * τ) := by
    ext τ
    rw [deriv_affine_eq a₁ a₂ τ, show (fun x : ℝ ↦ a₂ * x) = fun x : ℝ ↦ 0 + a₂ * x by
      ext x; rw [zero_add], deriv_affine_eq 0 a₂ τ]
  have hsub : ∀ x y : ℝ, a₁ + a₂ * x - (a₁ + a₂ * y) = a₂ * x - a₂ * y := fun _ _ ↦ by ring
  simp only [bloodAlcohol_def, hderiv, hsub]

/-- **Section 3.2.3, Eq. (23)**: for $\psi(\tau) = a_1 + a_2 \tau$ with
$a_2 > 0$, $\alpha, \beta > 0$, $B_0 = 0$, and $t \ge 0$,
$$B(t) = k_1 A_0 \sum_{n=0}^\infty \sum_{m=0}^\infty
  \frac{(-k_2)^n (-k_1)^m}{\Gamma((n+1)\beta + \alpha m + 1)}
  (a_2 t)^{\alpha m + \beta (n+1)}.$$ -/
theorem bloodAlcohol_affine_doubleSeries {α β a₂ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha₂ : 0 < a₂)
    (k₁ k₂ A₀ a₁ : ℝ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ 0 (fun τ ↦ a₁ + a₂ * τ) t =
      k₁ * A₀ * ∑' n : ℕ, ∑' m : ℕ,
        ((-k₂) ^ n * (-k₁) ^ m) / Real.Gamma (((n : ℝ) + 1) * β + α * (m : ℝ) + 1) *
          (a₂ * t) ^ (α * (m : ℝ) + β * ((n : ℝ) + 1)) := by
  rw [bloodAlcohol_def, zero_mul, zero_add]
  congr 1
  refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  have hψ := (isPsiScaleOnIci_affine 0 a₁ ha₂).isIncreasingC1On (by linarith : (0 : ℝ) < t + 1)
  have hbeta := psiBetaIntegral_term_eq hα hβ hψ ⟨ht, by linarith⟩ n m
  rw [show a₁ + a₂ * t - (a₁ + a₂ * 0) = a₂ * t by ring] at hbeta
  rw [div_eq_mul_inv, mul_assoc, hbeta,
    show ((n : ℝ) + 1) * β + α * (m : ℝ) = α * (m : ℝ) + β * ((n : ℝ) + 1) by ring]
  ring

/-- **Section 3.2.3, bivariate Mittag-Leffler formula (L712–714)**: for affine
$\psi(\tau) = a_1 + a_2 \tau$ with $a_2 > 0$, $\alpha, \beta > 0$, $B_0 = 0$, and $t \ge 0$,
$$B(t) = k_1 A_0 (a_2 t)^\beta E_{\alpha, \beta, \beta + 1}
  \bigl(-k_1 (a_2 t)^\alpha, -k_2 (a_2 t)^\beta\bigr).$$ -/
theorem bloodAlcohol_affine_bivariate {α β a₂ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha₂ : 0 < a₂)
    (k₁ k₂ A₀ a₁ : ℝ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ 0 (fun τ ↦ a₁ + a₂ * τ) t =
      k₁ * A₀ * (a₂ * t) ^ β *
        bivariateMittagLeffler α β (β + 1) (-k₁ * (a₂ * t) ^ α) (-k₂ * (a₂ * t) ^ β) := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [bloodAlcohol_zero hβ α, mul_zero, Real.zero_rpow hβ.ne', mul_zero, zero_mul]
  · rw [bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ 0
        (isPsiScaleOnIci_affine 0 a₁ ha₂) hpos.le,
      zero_mul, zero_add, show a₁ + a₂ * t - (a₁ + a₂ * 0) = a₂ * t by ring,
      forcedMittagLefflerKernel_of_pos (mul_pos ha₂ hpos)]
    ring

/-- **Section 3.2.3, affine integral scaling law (L816–819)**: for $\psi(\tau) = a_1 + a_2 \tau$
with $a_2 > 0$,
$$I_{a^+}^{\alpha, a_1 + a_2 \cdot} f(t) = a_2^\alpha I_{a^+}^\alpha f(t).$$ -/
theorem psiRiemannLiouvilleIntegral_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₂ : ℝ} (ha₂ : 0 < a₂) (α a₁ a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleIntegral (fun τ ↦ a₁ + a₂ * τ) α a f t =
      a₂ ^ α • psiRiemannLiouvilleIntegral id α a f t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [deriv_affine_eq a₁ a₂ τ, id_eq, id_eq, deriv_id, one_mul,
    show a₁ + a₂ * t - (a₁ + a₂ * τ) = a₂ * (t - τ) by ring,
    Real.mul_rpow ha₂.le (sub_pos.mpr hτ.2).le, smul_smul]
  congr 1
  have hrp : a₂ * a₂ ^ (α - 1) = a₂ ^ α := by
    rw [show a₂ * a₂ ^ (α - 1) = a₂ ^ (1 : ℝ) * a₂ ^ (α - 1) by rw [Real.rpow_one],
      ← Real.rpow_add ha₂, add_sub_cancel]
  rw [← mul_div_assoc, ← mul_assoc, hrp]

/-- Iterated $\psi$-derivative scaling law for an affine scale $\psi(\tau) = a_1 + a_2 \tau$:
$\delta_{a_1 + a_2 \cdot}^n f = a_2^{-n} f^{(n)}$. -/
theorem iteratedPsiDeriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a₁ a₂ : ℝ) (n : ℕ) (f : ℝ → E) :
    iteratedPsiDeriv n (fun τ ↦ a₁ + a₂ * τ) f = (a₂ ^ n)⁻¹ • iteratedDeriv n f := by
  induction n with
  | zero => simp [iteratedPsiDeriv_zero]
  | succ n ih =>
    ext t
    rw [iteratedPsiDeriv_succ, ih, psiDeriv_def, deriv_affine_eq a₁ a₂ t,
      deriv_const_smul_field, Pi.smul_apply, smul_smul, iteratedDeriv_succ, pow_succ', mul_inv]

/-- **Section 3.2.3, repaired affine $\psi$-Caputo derivative scaling law (L820–823)**: for
$\psi(\tau) = a_1 + a_2 \tau$ with $a_2 > 0$,
$${}^C D_{a^+}^{\alpha, a_1 + a_2 \cdot} f(t) = a_2^{-\alpha} {}^C D_{a^+}^\alpha f(t)$$
(correcting the exponent $a_2^\alpha$ printed at L822 of `Wanassi_Torres-accepted.tex`). -/
theorem psiCaputoDeriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₂ : ℝ} (ha₂ : 0 < a₂) (α a₁ a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiCaputoDeriv α a (fun τ ↦ a₁ + a₂ * τ) f t =
      a₂ ^ (-α) • psiCaputoDeriv α a id f t := by
  set n := Nat.ceil α
  rw [psiCaputoDeriv_def, psiCaputoDeriv_def]
  split_ifs with hnat
  · have hαeq : a₂ ^ (-α) = (a₂ ^ n)⁻¹ := by
      rw [hnat, Real.rpow_neg ha₂.le, Real.rpow_natCast]
    rw [iteratedPsiDeriv_affine a₁ a₂ n f, iteratedPsiDeriv_id, Pi.smul_apply, hαeq]
  · rw [psiCaputoDerivOrder_def, psiCaputoDerivOrder_def,
      iteratedPsiDeriv_affine a₁ a₂ n f, iteratedPsiDeriv_id,
      psiRiemannLiouvilleIntegral_affine ha₂ ((n : ℝ) - α) a₁ a]
    change a₂ ^ ((n : ℝ) - α) •
        psiRiemannLiouvilleIntegral id ((n : ℝ) - α) a
          (fun η ↦ (a₂ ^ n)⁻¹ • iteratedDeriv n f η) t = _
    rw [psiRiemannLiouvilleIntegral_const_smul, smul_smul,
      ← Real.rpow_natCast a₂ n, ← Real.rpow_neg ha₂.le, ← Real.rpow_add ha₂,
      show (n : ℝ) - α + -(n : ℝ) = -α by ring]

/-- **Section 3.2.3, repaired affine $\psi$-Riemann–Liouville derivative scaling law (L820–823)**:
for $\psi(\tau) = a_1 + a_2 \tau$ with $a_2 > 0$,
$${}^{RL} D_{a^+}^{\alpha, a_1 + a_2 \cdot} f(t) = a_2^{-\alpha} {}^{RL} D_{a^+}^\alpha f(t).$$ -/
theorem psiRiemannLiouvilleDeriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₂ : ℝ} (ha₂ : 0 < a₂) (α a₁ a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv α a (fun τ ↦ a₁ + a₂ * τ) f t =
      a₂ ^ (-α) • psiRiemannLiouvilleDeriv α a id f t := by
  set n := Nat.floor α + 1
  have hfun : psiRiemannLiouvilleIntegral (fun τ ↦ a₁ + a₂ * τ) ((n : ℝ) - α) a f =
      a₂ ^ ((n : ℝ) - α) • psiRiemannLiouvilleIntegral id ((n : ℝ) - α) a f := by
    ext x
    exact psiRiemannLiouvilleIntegral_affine ha₂ ((n : ℝ) - α) a₁ a f x
  rw [psiRiemannLiouvilleDeriv_def, psiRiemannLiouvilleDeriv_def,
    psiRiemannLiouvilleDerivOrder_def, psiRiemannLiouvilleDerivOrder_def, hfun,
    iteratedPsiDeriv_affine a₁ a₂ n, iteratedPsiDeriv_id, Pi.smul_apply,
    iteratedDeriv_const_smul_field, smul_smul, ← Real.rpow_natCast a₂ n,
    ← Real.rpow_neg ha₂.le, ← Real.rpow_add ha₂, show -(n : ℝ) + ((n : ℝ) - α) = -α by ring]

/-- **Section 3.2.3, rescaling reduction for affine $\psi(t) = a_1 + a_2 t$ (L824–826)**:
solving the $\psi$-Caputo blood alcohol system Eq. (9) with $\psi(\tau) = a_1 + a_2 \tau$
($a_2 > 0$) and rates $(k_1, k_2)$ is equivalent to solving the classical Caputo system
($\psi = \mathrm{id}$) for $(a_2^{\beta - \alpha} A, B)$ with rescaled parameters
$(a_2^\alpha k_1, a_2^\beta k_2, a_2^{\beta - \alpha} A_0, B_0)$. -/
theorem isBloodAlcoholSolution_affine_iff {α β a₂ : ℝ} (ha₂ : 0 < a₂)
    (k₁ k₂ A₀ B₀ a₁ : ℝ) (A B : ℝ → ℝ) :
    IsBloodAlcoholSolution α β k₁ k₂ A₀ B₀ (fun τ ↦ a₁ + a₂ * τ) A B ↔
      IsBloodAlcoholSolution α β (a₂ ^ α * k₁) (a₂ ^ β * k₂) (a₂ ^ (β - α) * A₀) B₀ id
        (fun t ↦ a₂ ^ (β - α) * A t) B := by
  simp only [isBloodAlcoholSolution_iff]
  have hinvα : a₂ ^ α * a₂ ^ (-α) = 1 := by
    rw [← Real.rpow_add ha₂, add_neg_cancel, Real.rpow_zero]
  have hinvβ : a₂ ^ β * a₂ ^ (-β) = 1 := by
    rw [← Real.rpow_add ha₂, add_neg_cancel, Real.rpow_zero]
  have hba : a₂ ^ α * a₂ ^ (β - α) = a₂ ^ β := by
    rw [← Real.rpow_add ha₂, add_sub_cancel]
  have hpos_ba : a₂ ^ (β - α) ≠ 0 := (Real.rpow_pos_of_pos ha₂ _).ne'
  have hsmulA : (fun t ↦ a₂ ^ (β - α) * A t) = a₂ ^ (β - α) • A := rfl
  constructor
  · rintro ⟨hA0, hB0, hAeq, hBeq⟩
    refine ⟨by rw [hA0], hB0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h := hAeq t ht
      rw [psiCaputoDeriv_affine ha₂ α a₁ 0 A t, smul_eq_mul] at h
      have hA_id : psiCaputoDeriv α 0 id A t = -(a₂ ^ α * k₁) * A t := by
        have hmul := congrArg (a₂ ^ α * ·) h
        rw [← mul_assoc, hinvα, one_mul] at hmul
        linarith
      rw [hsmulA, psiCaputoDeriv_const_smul, smul_eq_mul, hA_id]
      ring
    · have h := hBeq t ht
      rw [psiCaputoDeriv_affine ha₂ β a₁ 0 B t, smul_eq_mul] at h
      have hmul := congrArg (a₂ ^ β * ·) h
      rw [← mul_assoc, hinvβ, one_mul] at hmul
      calc psiCaputoDeriv β 0 id B t
          = a₂ ^ β * (k₁ * A t - k₂ * B t) := hmul
        _ = (a₂ ^ α * a₂ ^ (β - α)) * k₁ * A t - a₂ ^ β * k₂ * B t := by rw [hba]; ring
        _ = a₂ ^ α * k₁ * (a₂ ^ (β - α) * A t) - a₂ ^ β * k₂ * B t := by ring
  · rintro ⟨hA0, hB0, hAeq, hBeq⟩
    refine ⟨mul_left_cancel₀ hpos_ba hA0, hB0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h := hAeq t ht
      rw [hsmulA, psiCaputoDeriv_const_smul, smul_eq_mul] at h
      have hA_id : psiCaputoDeriv α 0 id A t = -(a₂ ^ α * k₁) * A t :=
        mul_left_cancel₀ hpos_ba (by linarith)
      rw [psiCaputoDeriv_affine ha₂ α a₁ 0 A t, smul_eq_mul, hA_id]
      calc a₂ ^ (-α) * (-(a₂ ^ α * k₁) * A t)
          = -(a₂ ^ α * a₂ ^ (-α)) * k₁ * A t := by ring
        _ = -k₁ * A t := by rw [hinvα]; ring
    · rw [psiCaputoDeriv_affine ha₂ β a₁ 0 B t, smul_eq_mul, hBeq t ht]
      calc a₂ ^ (-β) * (a₂ ^ α * k₁ * (a₂ ^ (β - α) * A t) - a₂ ^ β * k₂ * B t)
          = a₂ ^ (-β) * ((a₂ ^ α * a₂ ^ (β - α)) * k₁ * A t - a₂ ^ β * k₂ * B t) := by ring
        _ = a₂ ^ (-β) * (a₂ ^ β * k₁ * A t - a₂ ^ β * k₂ * B t) := by rw [hba]
        _ = (a₂ ^ β * a₂ ^ (-β)) * (k₁ * A t - k₂ * B t) := by ring
        _ = k₁ * A t - k₂ * B t := by rw [hinvβ, one_mul]

/-- Exact equality of blood alcohol curves: the affine $\psi$-Caputo blood alcohol solution with
$\psi(\tau) = a_1 + a_2 \tau$ ($a_2 > 0$) coincides pointwise on $[0, \infty)$ with the classical
Caputo blood alcohol solution with rescaled parameters
$(a_2^\alpha k_1, a_2^\beta k_2, a_2^{\beta - \alpha} A_0, B_0)$. -/
theorem bloodAlcohol_affine_eq_caputo_rescaled {α β a₂ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha₂ : 0 < a₂) (k₁ k₂ A₀ B₀ a₁ : ℝ) (ht : 0 ≤ t) :
    bloodAlcohol α β k₁ k₂ A₀ B₀ (fun τ ↦ a₁ + a₂ * τ) t =
      bloodAlcohol α β (a₂ ^ α * k₁) (a₂ ^ β * k₂) (a₂ ^ (β - α) * A₀) B₀ id t := by
  rw [bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ B₀
      (isPsiScaleOnIci_affine 0 a₁ ha₂) ht,
    bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ (a₂ ^ α * k₁) (a₂ ^ β * k₂)
      (a₂ ^ (β - α) * A₀) B₀ (isPsiScaleOnIci_id 0) ht,
    show a₁ + a₂ * t - (a₁ + a₂ * 0) = a₂ * t by ring, id_eq, id_eq, sub_zero]
  have h1 : -k₂ * (a₂ * t) ^ β = -(a₂ ^ β * k₂) * t ^ β := by
    rw [Real.mul_rpow ha₂.le ht]; ring
  rw [h1]
  congr 1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [forcedMittagLefflerKernel_of_pos (mul_pos ha₂ ht_pos),
      forcedMittagLefflerKernel_of_pos ht_pos, Real.mul_rpow ha₂.le ht_pos.le,
      Real.mul_rpow ha₂.le ht_pos.le,
      show -k₁ * (a₂ ^ α * t ^ α) = -(a₂ ^ α * k₁) * t ^ α by ring,
      show -k₂ * (a₂ ^ β * t ^ β) = -(a₂ ^ β * k₂) * t ^ β by ring]
    have hba : a₂ ^ α * a₂ ^ (β - α) = a₂ ^ β := by
      rw [← Real.rpow_add ha₂, add_sub_cancel]
    set E := bivariateMittagLeffler α β (β + 1)
      (-(a₂ ^ α * k₁) * t ^ α) (-(a₂ ^ β * k₂) * t ^ β)
    calc k₁ * A₀ * (a₂ ^ β * t ^ β * E)
        = (a₂ ^ α * a₂ ^ (β - α)) * k₁ * A₀ * (t ^ β * E) := by rw [hba]; ring
      _ = a₂ ^ α * k₁ * (a₂ ^ (β - α) * A₀) * (t ^ β * E) := by ring

/-- **Equal-order partial-fraction identity ($\alpha = \beta > 0$, $k_1 \neq k_2$, $B_0 = 0$)**:
for any `IsPsiScaleOnIci 0 ψ` and $t \ge 0$,
$$B(t) = A_0 \frac{k_1}{k_2 - k_1}
  \Bigl(E_\alpha(-k_1 (\psi(t) - \psi(0))^\alpha)
    - E_\alpha(-k_2 (\psi(t) - \psi(0))^\alpha)\Bigr).$$ -/
theorem bloodAlcohol_of_eq_order_of_ne {α k₁ k₂ A₀ t : ℝ} {ψ : ℝ → ℝ}
    (hα : 0 < α) (hne : k₁ ≠ k₂) (hψ : IsPsiScaleOnIci 0 ψ) (ht : 0 ≤ t) :
    bloodAlcohol α α k₁ k₂ A₀ 0 ψ t =
      A₀ * (k₁ / (k₂ - k₁)) *
        (Real.mittagLefflerOne α (-k₁ * (ψ t - ψ 0) ^ α) -
          Real.mittagLefflerOne α (-k₂ * (ψ t - ψ 0) ^ α)) := by
  let rhs : ℝ → ℝ := fun τ ↦
    A₀ * (k₁ / (k₂ - k₁)) *
      (Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ 0) ^ α) -
        Real.mittagLefflerOne α (-k₂ * (ψ τ - ψ 0) ^ α))
  let s₁ : ℝ := max 1 (max ((|k₁| + 1) ^ (1 / α)) ((|k₂| + 1) ^ (1 / α)))
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk₁_lt : ∀ s ≥ s₁, |k₁| < s ^ α := fun s hs ↦ by
    have hbase : (|k₁| + 1) ^ (1 / α) ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    linarith
  have hk₂_lt : ∀ s ≥ s₁, |k₂| < s ^ α := fun s hs ↦ by
    have hbase : (|k₂| + 1) ^ (1 / α) ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    linarith
  have hrhs_cont : ContinuousOn rhs (Ici 0) :=
    continuousOn_const.mul
      ((continuousOn_stomachAlcohol hα k₁ 1 hψ).congr (fun τ _ ↦ by simp [stomachAlcohol_def])
        |>.sub ((continuousOn_stomachAlcohol hα k₂ 1 hψ).congr
          (fun τ _ ↦ by simp [stomachAlcohol_def])))
  have hml_int : ∀ (k s : ℝ), 0 < s → |k| < s ^ α →
      PsiLaplaceIntegrable ψ 0 (fun τ ↦ Real.mittagLefflerOne α (-k * (ψ τ - ψ 0) ^ α)) s :=
    fun k s hs hk ↦ psiLaplaceIntegrable_mittagLefflerOne hψ hα hs (by rwa [abs_neg])
  have hrhs_int : ∀ s ≥ s₁, PsiLaplaceIntegrable ψ 0 rhs s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hi1 := psiLaplaceIntegrable_iff.mp (hml_int k₁ s hs_pos (hk₁_lt s hs))
    have hi2 := psiLaplaceIntegrable_iff.mp (hml_int k₂ s hs_pos (hk₂_lt s hs))
    rw [psiLaplaceIntegrable_iff]
    exact IntegrableOn.congr_fun ((hi1.sub hi2).const_mul (A₀ * (k₁ / (k₂ - k₁))))
      (fun τ _ ↦ by dsimp only [rhs]; simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hlap_eq : ∀ s ≥ s₁,
      realPsiLaplaceTransform ψ 0 (bloodAlcohol α α k₁ k₂ A₀ 0 ψ) s =
        realPsiLaplaceTransform ψ 0 rhs s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs
    have hL := (realPsiLaplaceTransform_bloodAlcohol (A₀ := A₀) (B₀ := 0) hψ hα hα hs_pos
      (hk₁_lt s hs) (hk₂_lt s hs)).2
    have h1 := realPsiLaplaceTransform_mittagLefflerOne hψ hα hs_pos
      (by rw [abs_neg]; exact hk₁_lt s hs)
    have h2 := realPsiLaplaceTransform_mittagLefflerOne hψ hα hs_pos
      (by rw [abs_neg]; exact hk₂_lt s hs)
    rw [hL]
    dsimp only [rhs]
    rw [realPsiLaplaceTransform_const_mul,
      realPsiLaplaceTransform_sub (hml_int k₁ s hs_pos (hk₁_lt s hs))
        (hml_int k₂ s hs_pos (hk₂_lt s hs)), h1, h2]
    have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hd1 : s ^ α + k₁ ≠ 0 := by linarith [lt_of_le_of_lt (neg_le_abs k₁) (hk₁_lt s hs)]
    have hd2 : s ^ α + k₂ ≠ 0 := by linarith [lt_of_le_of_lt (neg_le_abs k₂) (hk₂_lt s hs)]
    have hsub1 : s ^ α - -k₁ = s ^ α + k₁ := by ring
    have hsub2 : s ^ α - -k₂ = s ^ α + k₂ := by ring
    rw [hsub1, hsub2]
    field_simp [hsub, hd1, hd2]
    ring
  exact eqOn_of_realPsiLaplaceTransform_eq hψ (continuousOn_bloodAlcohol hα hα k₁ k₂ A₀ 0 hψ)
    hrhs_cont
    (realPsiLaplaceTransform_bloodAlcohol (A₀ := A₀) (B₀ := 0) hψ hα hα hs₁_pos
      (hk₁_lt s₁ le_rfl) (hk₂_lt s₁ le_rfl)).1
    (hrhs_int s₁ le_rfl) hlap_eq ht

end AffineModelAndScaling

/-! ### Non-Vacuity Witnesses (Tables 5 and 7, and Fractional Uniqueness Hypotheses) -/

section NonVacuityWitnesses

private lemma contDiffOn_mittagLefflerOne_psi {α : ℝ} (hα : 0 < α) (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) :
    ContDiffOn ℝ 1 (fun t ↦ Real.mittagLefflerOne α (c * (ψ t - ψ 0) ^ α)) (Ioi 0) := by
  have hpk : ContDiffOn ℝ 1 (Real.prabhakarKernel α 1 c 1) (Ioi 0) :=
    (Real.contDiffOn_prabhakarKernel_Ioi hα 1 c 1).of_le (by exact_mod_cast le_top)
  have hsub : ContDiffOn ℝ 1 (fun t ↦ ψ t - ψ 0) (Ioi 0) :=
    (hψ.contDiffOn.mono Ioi_subset_Ici_self).sub contDiffOn_const
  have hmaps : MapsTo (fun t ↦ ψ t - ψ 0) (Ioi 0) (Ioi 0) := fun t ht ↦
    sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht)
  exact (hpk.comp hsub hmaps).congr fun t _ ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
      Real.mittagLefflerOne_def]

private lemma psiDeriv_mittagLefflerOne_psi {α t : ℝ} (hα : 0 < α) (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (ht : 0 < t) :
    psiDeriv ψ (fun τ ↦ Real.mittagLefflerOne α (c * (ψ τ - ψ 0) ^ α)) t =
      c * (ψ t - ψ 0) ^ (α - 1) * Real.mittagLeffler α α (c * (ψ t - ψ 0) ^ α) := by
  have hu : 0 < ψ t - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (Ioi_subset_Ici_self ht) ht)
  have hpk_da : HasDerivAt (Real.prabhakarKernel α 1 c 1)
      (deriv (Real.prabhakarKernel α 1 c 1) (ψ t - ψ 0)) (ψ t - ψ 0) :=
    (((Real.contDiffOn_prabhakarKernel_Ioi hα 1 c 1).differentiableOn (by simp)) (ψ t - ψ 0) hu
      |>.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hcomp : HasDerivAt (Real.prabhakarKernel α 1 c 1 ∘ fun τ ↦ ψ τ - ψ 0)
      (deriv (Real.prabhakarKernel α 1 c 1) (ψ t - ψ 0) * deriv ψ t) t :=
    hpk_da.comp t ((hψ.hasDerivAt ht).sub_const (ψ 0))
  have heq : (fun τ ↦ Real.mittagLefflerOne α (c * (ψ τ - ψ 0) ^ α)) =ᶠ[𝓝 t]
      (Real.prabhakarKernel α 1 c 1 ∘ fun τ ↦ ψ τ - ψ 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ _
    dsimp only [Function.comp_apply]
    rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
      Real.mittagLefflerOne_def]
  have hd : deriv (fun τ ↦ Real.mittagLefflerOne α (c * (ψ τ - ψ 0) ^ α)) t =
      deriv (Real.prabhakarKernel α 1 c 1) (ψ t - ψ 0) * deriv ψ t := by
    rw [heq.deriv_eq, hcomp.deriv]
  rw [psiDeriv_def, smul_eq_mul, hd, mul_left_comm, inv_mul_cancel₀ (hψ.deriv_pos ht).ne', mul_one,
    ← iteratedDeriv_one, Real.iteratedDeriv_prabhakarKernel_of_pos hα 1 c 1 1 hu,
    Nat.cast_one, sub_self, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
    ← (Real.hasSum_mittagLeffler hα 0 (c * (ψ t - ψ 0) ^ α)).tsum_eq,
    ← (Real.hasSum_mittagLeffler hα α (c * (ψ t - ψ 0) ^ α)).tsum_eq]
  have hsum := (Real.hasSum_mittagLeffler hα 0 (c * (ψ t - ψ 0) ^ α)).summable
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, Real.Gamma_zero, div_zero, zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [pow_succ', mul_pow, show α * ((j + 1 : ℕ) : ℝ) + 0 = α * (j : ℝ) + α by push_cast; ring,
    show (0 : ℝ) - 1 = -1 by norm_num, show α - 1 = -1 + α by ring, Real.rpow_add hu]
  ring

private lemma psiLaplaceIntegrable_psiDeriv_mittagLefflerOne_psi {α c s : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hα : 0 < α) (hs : 0 < s) (hc : |c| < s ^ α) :
    PsiLaplaceIntegrable ψ 0
      (psiDeriv ψ (fun τ ↦ Real.mittagLefflerOne α (c * (ψ τ - ψ 0) ^ α))) s := by
  have hi := psiLaplaceIntegrable_iff.mp
    (psiLaplaceIntegrable_rpow_mul_mittagLeffler hψ hα hα hs hc)
  rw [psiLaplaceIntegrable_iff]
  refine IntegrableOn.congr_fun (hi.const_mul c) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [psiDeriv_mittagLefflerOne_psi hα c hψ ht]
  ring

/-- **Non-vacuity witness (Table 7)**: the genuinely nonlinear scale
$\psi(t) = (t + 0.5)^{0.97}$ with $\alpha = \beta = 0.972$ and Table 7 parameters
$A_0 = 850.085$, $k_1 = 0.030960$, $k_2 = 0.08887702$ satisfies `IsPsiScaleOnIci 0 ψ` and yields
an explicit solution of Eq. (9). -/
theorem witness_table7_nonlinear_psi :
    let ψ : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)
    IsPsiScaleOnIci 0 ψ ∧
      IsBloodAlcoholSolution (972 / 1000) (972 / 1000) (3096 / 100000) (8887702 / 100000000)
        (850085 / 1000) 0 ψ
        (stomachAlcohol (972 / 1000) (3096 / 100000) (850085 / 1000) ψ)
        (bloodAlcohol (972 / 1000) (972 / 1000) (3096 / 100000) (8887702 / 100000000)
          (850085 / 1000) 0 ψ) := by
  have hψ : IsPsiScaleOnIci 0 (fun t : ℝ ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)) :=
    isPsiScaleOnIci_shift_rpow (by norm_num) (by norm_num)
  exact ⟨hψ, theorem_new_existence (by norm_num) (by norm_num) _ _ _ _ hψ⟩

/-- **Non-vacuity witness (Table 5, higher orders $\alpha, \beta > 1$)**: the optimal Table 5
parameters $\alpha = 1.012392 > 1$, $\beta = 1.288845 > 1$, and $\psi(t) = a_1 + 0.621767 t$
satisfy `IsPsiScaleOnIci 0 ψ` and yield an explicit solution of Eq. (9) for every
$a_1 \in \mathbb{R}$. -/
theorem witness_table5_higher_order (a₁ : ℝ) :
    let ψ : ℝ → ℝ := fun t ↦ a₁ + (621767 / 1000000 : ℝ) * t
    IsPsiScaleOnIci 0 ψ ∧
      IsBloodAlcoholSolution (1012392 / 1000000) (1288845 / 1000000)
        (217903 / 10000000) (1330596 / 10000000) (1270679 / 1000) 0 ψ
        (stomachAlcohol (1012392 / 1000000) (217903 / 10000000) (1270679 / 1000) ψ)
        (bloodAlcohol (1012392 / 1000000) (1288845 / 1000000)
          (217903 / 10000000) (1330596 / 10000000) (1270679 / 1000) 0 ψ) := by
  have hψ : IsPsiScaleOnIci 0 (fun t : ℝ ↦ a₁ + (621767 / 1000000 : ℝ) * t) :=
    isPsiScaleOnIci_affine 0 a₁ (by norm_num)
  exact ⟨hψ, theorem_new_existence (by norm_num) (by norm_num) _ _ _ _ hψ⟩

/-- **Joint non-vacuity witness for `theorem_new_uniqueness_le_one` and Lemma 7 on the genuinely
non-integer fractional Table 7 regime**: on the nonlinear scale $\psi(t) = (t + 0.5)^{0.97}$ with
non-integer fractional orders $\alpha = \beta = 0.972 \in (0, 1)$ and strictly positive constants
$k_1 = 0.030960$, $k_2 = 0.08887702$, $A_0 = 850.085$, $B_0 = 0$, the exact Mittag-Leffler
solutions `(stomachAlcohol, bloodAlcohol)` jointly satisfy every hypothesis of
`theorem_new_uniqueness_le_one` and `realPsiLaplaceTransform_psiCaputoDeriv` (Lemma 7). -/
theorem witness_uniqueness_hypotheses :
    let ψ : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)
    let α : ℝ := 972 / 1000
    let k₁ : ℝ := 3096 / 100000
    let k₂ : ℝ := 8887702 / 100000000
    let A₀ : ℝ := 850085 / 1000
    let A : ℝ → ℝ := stomachAlcohol α k₁ A₀ ψ
    let B : ℝ → ℝ := bloodAlcohol α α k₁ k₂ A₀ 0 ψ
    IsPsiScaleOnIci 0 ψ ∧
      IsBloodAlcoholSolution α α k₁ k₂ A₀ 0 ψ A B ∧
      ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
      ContDiffOn ℝ 1 A (Ioi 0) ∧ ContDiffOn ℝ 1 B (Ioi 0) ∧
      (∀ s ≥ (1 : ℝ), PsiLaplaceIntegrable ψ 0 (psiDeriv ψ A) s) ∧
      (∀ s ≥ (1 : ℝ), PsiLaplaceIntegrable ψ 0 (psiDeriv ψ B) s) ∧
      EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
      EqOn B (bloodAlcohol α α k₁ k₂ A₀ 0 ψ) (Ici 0) := by
  let ψ : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)
  let α : ℝ := 972 / 1000
  let k₁ : ℝ := 3096 / 100000
  let k₂ : ℝ := 8887702 / 100000000
  let A₀ : ℝ := 850085 / 1000
  let A : ℝ → ℝ := stomachAlcohol α k₁ A₀ ψ
  let B : ℝ → ℝ := bloodAlcohol α α k₁ k₂ A₀ 0 ψ
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hne : k₁ ≠ k₂ := by norm_num [k₁, k₂]
  have hψ : IsPsiScaleOnIci 0 ψ := isPsiScaleOnIci_shift_rpow (by norm_num) (by norm_num)
  have hsol : IsBloodAlcoholSolution α α k₁ k₂ A₀ 0 ψ A B :=
    theorem_new_existence hα0 hα0 k₁ k₂ A₀ 0 hψ
  have hA_cont : ContinuousOn A (Ici 0) := continuousOn_stomachAlcohol hα0 k₁ A₀ hψ
  have hB_cont : ContinuousOn B (Ici 0) := continuousOn_bloodAlcohol hα0 hα0 k₁ k₂ A₀ 0 hψ
  have hA_cd : ContDiffOn ℝ 1 A (Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_mittagLefflerOne_psi hα0 (-k₁) hψ)).congr
      fun t _ ↦ stomachAlcohol_def α k₁ A₀ ψ t
  let c : ℝ := A₀ * (k₁ / (k₂ - k₁))
  let B_pf : ℝ → ℝ := fun t ↦
    c * (Real.mittagLefflerOne α (-k₁ * (ψ t - ψ 0) ^ α) -
      Real.mittagLefflerOne α (-k₂ * (ψ t - ψ 0) ^ α))
  have hB_eq_pf : EqOn B B_pf (Ici 0) := fun t ht ↦
    bloodAlcohol_of_eq_order_of_ne hα0 hne hψ ht
  have hB_pf_cd : ContDiffOn ℝ 1 B_pf (Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_mittagLefflerOne_psi hα0 (-k₁) hψ).sub
      (contDiffOn_mittagLefflerOne_psi hα0 (-k₂) hψ))
  have hB_cd : ContDiffOn ℝ 1 B (Ioi 0) := hB_pf_cd.congr (hB_eq_pf.mono Ioi_subset_Ici_self)
  have hpow_ge : ∀ s ≥ (1 : ℝ), (1 : ℝ) ≤ s ^ α := fun s hs ↦
    Real.one_le_rpow hs hα0.le
  have hk₁_lt : ∀ s ≥ (1 : ℝ), |-k₁| < s ^ α := fun s hs ↦ by
    have h1 : |-k₁| < 1 := by norm_num [k₁]
    exact lt_of_lt_of_le h1 (hpow_ge s hs)
  have hk₂_lt : ∀ s ≥ (1 : ℝ), |-k₂| < s ^ α := fun s hs ↦ by
    have h2 : |-k₂| < 1 := by norm_num [k₂]
    exact lt_of_lt_of_le h2 (hpow_ge s hs)
  have hA_int : ∀ s ≥ (1 : ℝ), PsiLaplaceIntegrable ψ 0 (psiDeriv ψ A) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hi := psiLaplaceIntegrable_iff.mp
      (psiLaplaceIntegrable_psiDeriv_mittagLefflerOne_psi hψ hα0 hs_pos (hk₁_lt s hs))
    rw [psiLaplaceIntegrable_iff]
    refine IntegrableOn.congr_fun (hi.const_mul A₀) (fun t ht ↦ ?_) measurableSet_Ioi
    have hA_eq : A = A₀ • fun τ ↦ Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ 0) ^ α) := by
      ext τ; simp [A, stomachAlcohol_def]
    simp only [hA_eq, psiDeriv_def, deriv_const_smul_field, smul_eq_mul]
    ring
  have hB_int : ∀ s ≥ (1 : ℝ), PsiLaplaceIntegrable ψ 0 (psiDeriv ψ B) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hi1 := psiLaplaceIntegrable_iff.mp
      (psiLaplaceIntegrable_psiDeriv_mittagLefflerOne_psi hψ hα0 hs_pos (hk₁_lt s hs))
    have hi2 := psiLaplaceIntegrable_iff.mp
      (psiLaplaceIntegrable_psiDeriv_mittagLefflerOne_psi hψ hα0 hs_pos (hk₂_lt s hs))
    rw [psiLaplaceIntegrable_iff]
    refine IntegrableOn.congr_fun ((hi1.sub hi2).const_mul c) (fun t ht ↦ ?_) measurableSet_Ioi
    have hev : B =ᶠ[𝓝 t] B_pf :=
      (hB_eq_pf.mono Ioi_subset_Ici_self).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)
    have hd1 : DifferentiableAt ℝ (fun τ ↦ Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ 0) ^ α)) t :=
      ((contDiffOn_mittagLefflerOne_psi hα0 (-k₁) hψ).differentiableOn one_ne_zero t ht
        |>.differentiableAt (isOpen_Ioi.mem_nhds ht))
    have hd2 : DifferentiableAt ℝ (fun τ ↦ Real.mittagLefflerOne α (-k₂ * (ψ τ - ψ 0) ^ α)) t :=
      ((contDiffOn_mittagLefflerOne_psi hα0 (-k₂) hψ).differentiableOn one_ne_zero t ht
        |>.differentiableAt (isOpen_Ioi.mem_nhds ht))
    have hdB : deriv B t = c *
        (deriv (fun τ ↦ Real.mittagLefflerOne α (-k₁ * (ψ τ - ψ 0) ^ α)) t -
          deriv (fun τ ↦ Real.mittagLefflerOne α (-k₂ * (ψ τ - ψ 0) ^ α)) t) := by
      rw [hev.deriv_eq]
      exact ((hd1.hasDerivAt.sub hd2.hasDerivAt).const_mul c).deriv
    simp only [Pi.sub_apply, psiDeriv_def, hdB, smul_eq_mul]
    ring
  have huniq := theorem_new_uniqueness_le_one (s₀ := 1) hψ hα0 hα1 hα0 hα1
    hsol hA_cont hB_cont hA_cd hB_cd hA_int hB_int
  exact ⟨hψ, hsol, hA_cont, hB_cont, hA_cd, hB_cd, hA_int, hB_int, huniq.1, huniq.2⟩

private lemma isPsiExpOrder_mono_exponent' {ψ : ℝ → ℝ} {c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hcc : c₁ ≤ c₂) (hf : IsPsiExpOrder ψ c₁ f) :
    IsPsiExpOrder ψ c₂ f := by
  obtain ⟨M, hM, T, hT0, hT⟩ := isPsiExpOrder_iff.mp hf
  obtain ⟨T₁, hT₁⟩ := (hψ.tendsto_atTop.eventually_ge_atTop 0).exists_forall_of_atTop
  refine isPsiExpOrder_iff.mpr ⟨M, hM, max T (max T₁ 0), le_max_of_le_right (le_max_right _ _),
    fun t ht ↦ ?_⟩
  have htT : T < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htT₁ : T₁ ≤ t :=
    (le_max_left T₁ 0 |>.trans (le_max_right T (max T₁ 0))).trans ht.le
  exact (hT t htT).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcc (hT₁ t htT₁))) hM.le)

/-- **Joint non-vacuity witness for full $AC_\psi^n$, $\psi$-exponential order, and complex Lemma 7
on the genuinely non-integer fractional Table 7 regime**: on $\psi(t) = (t + 0.5)^{0.97}$ with
$\alpha = \beta = 0.972 \in (0, 1)$, $A_0 = 850.085$, $k_1 = 0.030960$, $k_2 = 0.08887702$, and
$B_0 = 0$, the exact Mittag-Leffler solutions `(stomachAlcohol, bloodAlcohol)` are locally
absolutely continuous on $[0, b]$ ($\forall b > 0$), have uniform $\psi$-exponential order $c > 0$
together with their $\psi$-derivatives, satisfy the complex-$s$ Lemma 7 formula at a genuinely
non-real frequency $s = (c + 1) + i$, and satisfy every hypothesis of
`theorem_new_uniqueness_le_one_of_isAbsContOn`. -/
theorem witness_uniqueness_ac_hypotheses :
    let ψ : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)
    let α : ℝ := 972 / 1000
    let k₁ : ℝ := 3096 / 100000
    let k₂ : ℝ := 8887702 / 100000000
    let A₀ : ℝ := 850085 / 1000
    let A : ℝ → ℝ := stomachAlcohol α k₁ A₀ ψ
    let B : ℝ → ℝ := bloodAlcohol α α k₁ k₂ A₀ 0 ψ
    IsPsiScaleOnIci 0 ψ ∧
      IsBloodAlcoholSolution α α k₁ k₂ A₀ 0 ψ A B ∧
      (∀ b > (0 : ℝ), IsAbsContOn A 0 b) ∧
      (∀ b > (0 : ℝ), IsAbsContOn B 0 b) ∧
      ∃ c > (0 : ℝ),
        IsPsiExpOrder ψ c A ∧ IsPsiExpOrder ψ c (psiDeriv ψ A) ∧
        IsPsiExpOrder ψ c B ∧ IsPsiExpOrder ψ c (psiDeriv ψ B) ∧
        let s : ℂ := ((c + 1 : ℝ) : ℂ) + Complex.I
        (PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (A t : ℂ)) s ∧
          PsiLaplaceIntegrableComplex ψ 0 (fun t ↦ (B t : ℂ)) s ∧
          psiLaplaceTransform ψ 0 (fun t ↦ (A t : ℂ)) s =
            (A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ))) ∧
          psiLaplaceTransform ψ 0 (fun t ↦ (B t : ℂ)) s =
            (k₁ : ℂ) * ((A₀ : ℂ) * (s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (k₁ : ℂ)))) /
              (s ^ (α : ℂ) + (k₂ : ℂ))) ∧
        EqOn A (stomachAlcohol α k₁ A₀ ψ) (Ici 0) ∧
        EqOn B (bloodAlcohol α α k₁ k₂ A₀ 0 ψ) (Ici 0) := by
  let ψ : ℝ → ℝ := fun t ↦ (t + 1 / 2) ^ ((97 : ℝ) / 100)
  let α : ℝ := 972 / 1000
  let k₁ : ℝ := 3096 / 100000
  let k₂ : ℝ := 8887702 / 100000000
  let A₀ : ℝ := 850085 / 1000
  let A : ℝ → ℝ := stomachAlcohol α k₁ A₀ ψ
  let B : ℝ → ℝ := bloodAlcohol α α k₁ k₂ A₀ 0 ψ
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hψ : IsPsiScaleOnIci 0 ψ := isPsiScaleOnIci_shift_rpow (by norm_num) (by norm_num)
  have hsol : IsBloodAlcoholSolution α α k₁ k₂ A₀ 0 ψ A B :=
    theorem_new_existence hα0 hα0 k₁ k₂ A₀ 0 hψ
  have hA_ac : ∀ b > (0 : ℝ), IsAbsContOn A 0 b := fun b hb ↦
    isAbsContOn_stomachAlcohol hα0 k₁ A₀ hψ hb
  have hB_ac : ∀ b > (0 : ℝ), IsAbsContOn B 0 b := fun b hb ↦
    isAbsContOn_bloodAlcohol hα0 hα0 k₁ k₂ A₀ 0 hψ hb
  obtain ⟨cA, hcA, hA_exp⟩ := exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv hα0 k₁ A₀ hψ
  obtain ⟨cB, hcB, hB_exp⟩ :=
    exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv hα0 hα0 k₁ k₂ A₀ 0 hψ
  let c : ℝ := max cA cB
  have hc_pos : 0 < c := lt_of_lt_of_le hcA (le_max_left _ _)
  have hca : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  have hA0_exp : IsPsiExpOrder ψ c A := isPsiExpOrder_mono_exponent' hψ (le_max_left _ _)
    (by simpa only [iteratedPsiDeriv_zero] using hA_exp 0 (Nat.zero_le _))
  have hdA_exp : IsPsiExpOrder ψ c (psiDeriv ψ A) := isPsiExpOrder_mono_exponent' hψ
    (le_max_left _ _) (by simpa only [iteratedPsiDeriv_one] using hA_exp 1 (hca ▸ le_rfl))
  have hB0_exp : IsPsiExpOrder ψ c B := isPsiExpOrder_mono_exponent' hψ (le_max_right _ _)
    (by simpa only [iteratedPsiDeriv_zero] using hB_exp 0 (Nat.zero_le _))
  have hdB_exp : IsPsiExpOrder ψ c (psiDeriv ψ B) := isPsiExpOrder_mono_exponent' hψ
    (le_max_right _ _) (by simpa only [iteratedPsiDeriv_one] using hB_exp 1 (hca ▸ le_rfl))
  let s : ℂ := ((c + 1 : ℝ) : ℂ) + Complex.I
  have hs_re : s.re = c + 1 := by simp [s]
  have hs_gt : max c 0 < s.re := by rw [hs_re]; exact max_lt (by linarith) (by linarith)
  have h1_lt_re : 1 < s.re := by rw [hs_re]; linarith
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1_lt_re; linarith
  have hs_norm : 1 < ‖s‖ := lt_of_lt_of_le h1_lt_re (Complex.re_le_norm s)
  have hnorm_cpow : 1 < ‖s ^ (α : ℂ)‖ := by
    have hnorm_eq : ‖s ^ (α : ℂ)‖ = ‖s‖ ^ α := by
      rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hs_ne)]
    rw [hnorm_eq]
    exact Real.one_lt_rpow hs_norm hα0
  have hdenA : s ^ (α : ℂ) + (k₁ : ℂ) ≠ 0 := by
    intro h
    have heq : s ^ (α : ℂ) = -(k₁ : ℂ) := add_eq_zero_iff_eq_neg.mp h
    have hn : ‖s ^ (α : ℂ)‖ = |k₁| := by
      rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hk1_lt : |k₁| < 1 := by norm_num [k₁]
    linarith
  have hdenB : s ^ (α : ℂ) + (k₂ : ℂ) ≠ 0 := by
    intro h
    have heq : s ^ (α : ℂ) = -(k₂ : ℂ) := add_eq_zero_iff_eq_neg.mp h
    have hn : ‖s ^ (α : ℂ)‖ = |k₂| := by
      rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hk2_lt : |k₂| < 1 := by norm_num [k₂]
    linarith
  have hlap := theorem_new_psiLaplaceTransform_of_isPsiAbsContOn hψ hα0 hα0 hsol
    (fun b hb ↦ by rw [hca, isPsiAbsContOn_one_iff]; exact hA_ac b hb)
    (fun b hb ↦ by rw [hca, isPsiAbsContOn_one_iff]; exact hB_ac b hb)
    (fun k hk ↦ by
      rw [hca] at hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simpa only [iteratedPsiDeriv_zero] using hA0_exp
      · simpa only [iteratedPsiDeriv_one] using hdA_exp)
    (fun k hk ↦ by
      rw [hca] at hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simpa only [iteratedPsiDeriv_zero] using hB0_exp
      · simpa only [iteratedPsiDeriv_one] using hdB_exp)
    (fun k hk1 hk2 ↦ by omega) (fun k hk1 hk2 ↦ by omega) hs_gt hdenA hdenB
  have huniq := theorem_new_uniqueness_le_one_of_isAbsContOn hψ hα0 hα1 hα0 hα1
    hsol hA_ac hB_ac hA0_exp hdA_exp hB0_exp hdB_exp
  refine ⟨hψ, hsol, hA_ac, hB_ac, c, hc_pos, hA0_exp, hdA_exp, hB0_exp, hdB_exp, ?_,
    huniq.1, huniq.2⟩
  refine ⟨hlap.1, hlap.2.1, hlap.2.2.1, ?_⟩
  rw [hlap.2.2.2, Complex.ofReal_zero, zero_mul, zero_add]

end NonVacuityWitnesses

/-! ### Formal Counterexamples to Compiled Source Discrepancies -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample (Eq. (12), L449–450)**: the printed formula
$$B_{\mathrm{lit}}(t) = B_0 E_\alpha(-k_2 (\psi(t) - \psi(0))^\alpha) +
  \bigl((\psi(\cdot) - \psi(0))^{\alpha - 1}
    E_{\alpha, \alpha}(-k_2 (\psi(\cdot) - \psi(0))^\alpha) *_\psi A\bigr)(t)$$
fails to agree with `bloodAlcohol` under all standing assumptions ($k_1, k_2 \neq 0$): (1) because
of the omitted factor $k_1$ (at $\alpha = \beta = 1, k_1 = 2, k_2 = 1, A_0 = 1, B_0 = 0,
\psi = \mathrm{id}, t = 1$) and (2) because $\alpha$ appears in place of $\beta$ in the
homogeneous and convolution terms (at $\alpha = 1, \beta = 2, k_1 = 1, k_2 = 1, A_0 = 0, B_0 = 1,
\psi = \mathrm{id}, t = 1$). -/
theorem erratum_eq_B_alternat_counterexample :
    (bloodAlcohol 1 1 2 1 1 0 id 1 ≠
      0 * Real.mittagLefflerOne 1 (-1 * (id 1 - id 0) ^ (1 : ℝ)) +
        psiConvolution id 0
          (fun τ ↦ (id τ - id 0) ^ ((1 : ℝ) - 1) *
            Real.mittagLeffler 1 1 (-1 * (id τ - id 0) ^ (1 : ℝ)))
          (stomachAlcohol 1 2 1 id) 1) ∧
    (bloodAlcohol 1 2 1 1 0 1 id 1 ≠
      1 * Real.mittagLefflerOne 1 (-1 * (id 1 - id 0) ^ (1 : ℝ)) +
        psiConvolution id 0
          (fun τ ↦ (id τ - id 0) ^ ((1 : ℝ) - 1) *
            Real.mittagLeffler 1 1 (-1 * (id τ - id 0) ^ (1 : ℝ)))
          (stomachAlcohol 1 1 0 id) 1) := by
  constructor
  · have htrue := bloodAlcohol_eq_psiConvolution zero_lt_one zero_lt_one 2 1 1 0
      (isPsiScaleOnIci_id 0) zero_le_one
    rw [zero_mul, zero_add] at htrue ⊢
    rw [htrue]
    have hval := bloodAlcohol_classical_of_ne (by norm_num : (2 : ℝ) ≠ 1) 1 zero_le_one
    rw [htrue] at hval
    have hpos : 0 < Real.exp (-1) - Real.exp (-2) := by
      have : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    intro heq
    have hconv0 : psiConvolution id 0
        (fun τ ↦ (id τ - id 0) ^ ((1 : ℝ) - 1) *
          Real.mittagLeffler 1 1 (-1 * (id τ - id 0) ^ (1 : ℝ)))
        (stomachAlcohol 1 2 1 id) 1 = 0 := by
      linarith
    rw [hconv0] at hval
    norm_num at hval
    linarith
  · have hA0 : stomachAlcohol 1 1 0 id = 0 := by ext τ; simp [stomachAlcohol_def]
    have hconv0 : psiConvolution id 0
        (fun τ ↦ (id τ - id 0) ^ ((1 : ℝ) - 1) *
          Real.mittagLeffler 1 1 (-1 * (id τ - id 0) ^ (1 : ℝ)))
        (stomachAlcohol 1 1 0 id) 1 = 0 := by
      rw [psiConvolution_def, hA0]
      simp
    rw [bloodAlcohol_eq_forcedMittagLefflerKernel zero_lt_one (by norm_num : (0 : ℝ) < 2)
      1 1 0 1 (isPsiScaleOnIci_id 0) zero_le_one, hconv0]
    simp only [mul_zero, zero_mul, add_zero, one_mul, id_eq, sub_zero, Real.one_rpow,
      Real.mittagLefflerOne_one, mul_one]
    have hml2 : Real.mittagLefflerOne 2 (-1) = Real.cos 1 := by
      rw [Real.mittagLefflerOne_def]
      simpa using Real.mittagLeffler_two_one_neg_sq 1
    rw [hml2]
    have hcos : (1 : ℝ) / 2 < Real.cos 1 := by
      have h1 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
      have hlt : Real.cos (Real.pi / 3) < Real.cos 1 :=
        Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
          ⟨by positivity, by linarith [Real.pi_gt_three]⟩ h1
      rwa [Real.cos_pi_div_three] at hlt
    have hexp : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    linarith

/-- **Erratum 2 counterexample (Eq. (14), L500)**: the extra factor $B(t)$ printed on
the left-hand side of $\frac{dB(t)}{dt} B(t) = k_1 A(t) - k_2 B(t)$ is violated under all
standing assumptions ($k_1, k_2 \neq 0$) by the classical solution Eqs. (15)–(16)
at $k_1 = 1$, $k_2 = 2$, $A_0 = 1$, $t = 1 > 0$. -/
theorem erratum_PL_int_lhs_counterexample :
    deriv (bloodAlcohol 1 1 1 2 1 0 id) 1 * bloodAlcohol 1 1 1 2 1 0 id 1 ≠
      1 * stomachAlcohol 1 1 1 id 1 - 2 * bloodAlcohol 1 1 1 2 1 0 id 1 := by
  have hode := classical_ode_solution 1 2 1
  rw [hode.2.2.2 1 zero_lt_one, stomachAlcohol_classical,
    bloodAlcohol_classical_of_ne (by norm_num : (1 : ℝ) ≠ 2) 1 zero_le_one]
  norm_num
  have h1 : (2 : ℝ) * Real.exp (-2) < Real.exp (-1) := by
    have he : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hmul : 2 * Real.exp (-2) < Real.exp 1 * Real.exp (-2) :=
      mul_lt_mul_of_pos_right he (Real.exp_pos _)
    rwa [← Real.exp_add, show (1 : ℝ) + -2 = -1 by norm_num] at hmul
  have h2 : Real.exp (-1) - Real.exp (-2) < 1 := by
    have he1 : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    have he2 : 0 < Real.exp (-2) := Real.exp_pos _
    linarith
  nlinarith

/-- **Erratum 3 counterexample (Section 3.2.2, L624–626)**: the unnumbered display
$$B_{\mathrm{lit}}(t) = A_0 \sum_{n=0}^\infty \sum_{m=0}^\infty
  \frac{(-k_2)^n (-k_1)^m}{\Gamma(n\beta + \beta + m\alpha + 1)} t^{n\beta + \beta + m\alpha}$$
omits the leading factor $k_1$ and therefore differs from `bloodAlcohol` for $\alpha = \beta = 1/2
\in (0, 1)$ and strictly positive constants $k_1 = 2$, $k_2 = 1$, $A_0 = 1$ at some $t > 0$. -/
theorem erratum_caputo_missing_k1_counterexample :
    ∃ t > (0 : ℝ),
      bloodAlcohol (1 / 2) (1 / 2) 2 1 1 0 id t ≠
        1 * ∑' n : ℕ, ∑' m : ℕ,
          ((-1 : ℝ) ^ n * (-2 : ℝ) ^ m) /
            Real.Gamma ((n : ℝ) * (1 / 2) + (1 / 2) + (m : ℝ) * (1 / 2) + 1) *
            t ^ ((n : ℝ) * (1 / 2) + (1 / 2) + (m : ℝ) * (1 / 2)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have htend : Tendsto
      (fun t : ℝ ↦ bivariateMittagLeffler (1 / 2) (1 / 2) (1 / 2 + 1)
        (-2 * t ^ (1 / 2 : ℝ)) (-1 * t ^ (1 / 2 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.Gamma (1 / 2 + 1))⁻¹) := by
    have hbound_sum := summable_norm_bivariateMittagLeffler_term hα hα (1 / 2 + 1) 2 1
    have hlim : Tendsto
        (fun t : ℝ ↦ ∑' p : ℕ × ℕ, (-2 * t ^ (1 / 2 : ℝ)) ^ p.1 * (-1 * t ^ (1 / 2 : ℝ)) ^ p.2 /
          Real.Gamma ((1 / 2 : ℝ) * (p.1 : ℝ) + (1 / 2 : ℝ) * (p.2 : ℝ) + (1 / 2 + 1)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' p : ℕ × ℕ, if p = (0, 0) then (Real.Gamma (1 / 2 + 1))⁻¹ else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun p ↦ ?_) ?_
      · by_cases hp : p = (0, 0)
        · subst hp
          simp only [↓reduceIte, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_div]
          exact tendsto_const_nhds
        · simp only [hp, ↓reduceIte]
          have hpow : Tendsto (fun t : ℝ ↦ (-2 * t ^ (1 / 2 : ℝ)) ^ p.1 *
              (-1 * t ^ (1 / 2 : ℝ)) ^ p.2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have ht0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
                continuousAt_id.rpow_const (Or.inr hα.le)
              simpa [Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
            have h1 : Tendsto (fun t : ℝ ↦ (-2 * t ^ (1 / 2 : ℝ)) ^ p.1)
                (𝓝[>] (0 : ℝ)) (𝓝 ((-2 * 0) ^ p.1)) :=
              (tendsto_const_nhds.mul ht0).pow p.1
            have h2 : Tendsto (fun t : ℝ ↦ (-1 * t ^ (1 / 2 : ℝ)) ^ p.2)
                (𝓝[>] (0 : ℝ)) (𝓝 ((-1 * 0) ^ p.2)) :=
              (tendsto_const_nhds.mul ht0).pow p.2
            have hprod := h1.mul h2
            have hzero : (-2 * (0 : ℝ)) ^ p.1 * (-1 * (0 : ℝ)) ^ p.2 = 0 := by
              simp only [mul_zero]
              rcases Nat.eq_zero_or_pos p.1 with h1' | h1'
              · have h2' : p.2 ≠ 0 := fun h2' ↦ hp (Prod.ext h1' h2')
                simp [zero_pow h2']
              · simp [zero_pow h1'.ne']
            rwa [hzero] at hprod
          simpa using hpow.div_const
            (Real.Gamma ((1 / 2 : ℝ) * (p.1 : ℝ) + (1 / 2 : ℝ) * (p.2 : ℝ) + (1 / 2 + 1)))
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht p
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul,
          abs_pow, abs_pow, abs_pow, abs_pow, abs_mul, abs_mul,
          show |(-2 : ℝ)| = 2 by norm_num, show |(-1 : ℝ)| = 1 by norm_num,
          show |(2 : ℝ)| = 2 by norm_num, show |(1 : ℝ)| = 1 by norm_num,
          abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
        refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
        have hle1 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hα.le
        have ht1 : 0 < t := ht.1
        exact mul_le_mul
          (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
          (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
          (by positivity) (by positivity)
    rw [tsum_ite_eq] at hlim
    simpa only [bivariateMittagLeffler_def] using hlim
  have hGpos : 0 < (Real.Gamma (1 / 2 + 1 : ℝ))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 < bivariateMittagLeffler (1 / 2) (1 / 2) (1 / 2 + 1)
        (-2 * t ^ (1 / 2 : ℝ)) (-1 * t ^ (1 / 2 : ℝ)) :=
    htend.eventually (Ioi_mem_nhds hGpos)
  obtain ⟨t, hml_pos, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t, ht_pos, ?_⟩
  have hcap := bloodAlcohol_caputo hα hα 2 1 1 ht_pos.le
  have hfk := bloodAlcohol_eq_forcedMittagLefflerKernel hα hα 2 1 1 0
    (isPsiScaleOnIci_id 0) ht_pos.le
  simp only [zero_mul, zero_add, id_eq, sub_zero, mul_one] at hfk
  rw [forcedMittagLefflerKernel_of_pos ht_pos] at hfk
  have hpos_B : 0 < bloodAlcohol (1 / 2) (1 / 2) 2 1 1 0 id t := by
    rw [hfk]
    exact mul_pos zero_lt_two (mul_pos (Real.rpow_pos_of_pos ht_pos _) hml_pos)
  rw [hcap] at hpos_B ⊢
  linarith

/-- **Erratum 4 counterexample (Section 3.2.3, L820–823)**: for $\psi(t) = 2 t$ ($a_1 = 0$,
$a_2 = 2$) and $\alpha = 1/2 \in (0, 1)$ applied to $f(t) = t$ at $t = 1$, neither the
$\psi$-Caputo derivative nor the $\psi$-Riemann–Liouville derivative equals $2^{1/2}$ times the
corresponding classical fractional derivative (the true scaling factor is $2^{-1/2}$). -/
theorem erratum_affine_deriv_scaling_counterexample :
    psiCaputoDeriv (1 / 2) 0 (fun τ ↦ 0 + 2 * τ) id 1 ≠
      (2 : ℝ) ^ (1 / 2 : ℝ) • psiCaputoDeriv (1 / 2) 0 id id 1 ∧
    psiRiemannLiouvilleDeriv (1 / 2) 0 (fun τ ↦ 0 + 2 * τ) id 1 ≠
      (2 : ℝ) ^ (1 / 2 : ℝ) • psiRiemannLiouvilleDeriv (1 / 2) 0 id id 1 := by
  have h2ne : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    exact hlt.ne
  have hcap_val : psiCaputoDeriv (1 / 2) 0 id id 1 = 1 / Real.Gamma (3 / 2) := by
    rw [psiCaputoDeriv_of_mem_Ioo_zero_one (by norm_num) (by norm_num)]
    have h1 : psiDeriv id (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by
      ext τ; rw [psiDeriv_id, deriv_id]
    rw [h1]
    have hrl := psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg (α := 1 - 1 / 2) (γ := 0)
      (by norm_num) le_rfl (isIncreasingC1On_id zero_lt_two) ⟨zero_le_one, one_le_two⟩ (1 : ℝ)
    simp only [id_eq, sub_zero, Real.rpow_zero, zero_add, Real.Gamma_one,
      Real.one_rpow, mul_one, smul_eq_mul] at hrl
    rw [hrl]
    norm_num
  have hcap_ne : psiCaputoDeriv (1 / 2) 0 id id 1 ≠ 0 := by
    rw [hcap_val]
    exact div_ne_zero one_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hrl_val : psiRiemannLiouvilleDeriv (1 / 2) 0 id id 1 = 1 / Real.Gamma (3 / 2) := by
    have hfl : Nat.floor (1 / 2 : ℝ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [psiRiemannLiouvilleDeriv_def, hfl, zero_add, psiRiemannLiouvilleDerivOrder_def,
      Nat.cast_one, iteratedPsiDeriv_one, psiDeriv_id]
    have heq : EqOn (psiRiemannLiouvilleIntegral id (1 - 1 / 2) 0 id)
        (fun τ : ℝ ↦ (1 / Real.Gamma (5 / 2)) * τ ^ (3 / 2 : ℝ)) (Ioo 0 2) := fun τ hτ ↦ by
      have h := psiRiemannLiouvilleIntegral_sub_rpow_of_nonneg (α := 1 - 1 / 2) (γ := 1)
        (by norm_num) zero_le_one (isIncreasingC1On_id zero_lt_two) (Ioo_subset_Icc_self hτ) (1 : ℝ)
      simp only [id_eq, sub_zero, Real.rpow_one, smul_eq_mul, mul_one] at h
      have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hG2, show (1 : ℝ) - 1 / 2 + 1 + 1 = 5 / 2 by norm_num,
        show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by norm_num] at h
      exact h
    have hda : HasDerivAt (fun τ : ℝ ↦ (1 / Real.Gamma (5 / 2)) * τ ^ (3 / 2 : ℝ))
        ((1 / Real.Gamma (5 / 2)) * ((3 / 2 : ℝ) * (1 : ℝ) ^ ((3 / 2 : ℝ) - 1))) 1 := by
      have h := ((hasDerivAt_id (1 : ℝ)).rpow_const (p := 3 / 2) (Or.inl one_ne_zero)).const_mul
        (1 / Real.Gamma (5 / 2))
      simpa using h
    rw [(heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩)).deriv_eq,
      hda.deriv, Real.one_rpow, mul_one]
    have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2) * Real.Gamma (3 / 2) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hG52]
    field_simp [hG32]
  have hrl_ne : psiRiemannLiouvilleDeriv (1 / 2) 0 id id 1 ≠ 0 := by
    rw [hrl_val]
    exact div_ne_zero one_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine ⟨?_, ?_⟩
  · rw [psiCaputoDeriv_affine zero_lt_two (1 / 2) 0 0 id 1, smul_eq_mul, smul_eq_mul]
    exact fun h ↦ h2ne (mul_right_cancel₀ hcap_ne h)
  · rw [psiRiemannLiouvilleDeriv_affine zero_lt_two (1 / 2) 0 0 id 1,
      smul_eq_mul, smul_eq_mul]
    exact fun h ↦ h2ne (mul_right_cancel₀ hrl_ne h)

/-- **Erratum 5 counterexample (higher-order non-uniqueness for $\alpha > 1$ without additional
initial conditions)**: for $\alpha = 2$, $\beta = 1$, $k_1 = 1$, $k_2 = 1$, $A_0 = B_0 = 0$,
and $\psi = \mathrm{id}$, the pair $A(t) = \sin t$ and
$B(t) = \frac{1}{2}(\sin t - \cos t + e^{-t})$ solves Eq. (9) with $A(0) = B(0) = 0$, yet
$A(\pi / 2) = 1 \neq 0 = \text{stomachAlcohol}\,2\,1\,0\,\mathrm{id}\,(\pi / 2)$. -/
theorem erratum_nonuniqueness_higher_order :
    let A : ℝ → ℝ := Real.sin
    let B : ℝ → ℝ := fun t ↦ (Real.sin t - Real.cos t + Real.exp (-t)) / 2
    IsBloodAlcoholSolution 2 1 1 1 0 0 id A B ∧
      A (Real.pi / 2) ≠ stomachAlcohol 2 1 0 id (Real.pi / 2) := by
  let A : ℝ → ℝ := Real.sin
  let B : ℝ → ℝ := fun t ↦ (Real.sin t - Real.cos t + Real.exp (-t)) / 2
  refine ⟨?_, ?_⟩
  · rw [isBloodAlcoholSolution_iff]
    refine ⟨Real.sin_zero, by simp, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, psiCaputoDeriv_natCast, iteratedPsiDeriv_id,
        iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv Real.sin = Real.cos := by ext x; exact (Real.hasDerivAt_sin x).deriv
      rw [hd1, (Real.hasDerivAt_cos t).deriv]
      ring
    · rw [psiCaputoDeriv_one_id]
      have hd : HasDerivAt B ((Real.cos t - -Real.sin t + Real.exp (-t) * (-1)) / 2) t :=
        (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
          ((hasDerivAt_id t).neg.exp)).div_const 2
      rw [hd.deriv]
      ring
  · rw [Real.sin_pi_div_two, stomachAlcohol_def, zero_mul]
    exact one_ne_zero

end ErrataCounterexamples

end Papers.arxiv_2402_10319
