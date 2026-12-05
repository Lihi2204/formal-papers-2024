module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.HFSemiDiscrete

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution Quadrature Discretizations (CQ-BDF1, CQ-BDF2, CQ-TR)

Formalizes the Section 4.1 convolution quadrature (CQ) temporal discretizations of the
high-frequency semi-discrete system `\eqref{eq:linear-sys-hf}` for Samardhi Yadav and Vishal
Vaibhav, *"Transparent boundary condition and its high frequency approximation for the Schrödinger
equation on a rectangular computational domain"* (`arXiv:2405.16291v1`), under standard Lean
axioms.

## Main declarations

* `cqWeightBDF1`, `cqWeightBDF2`, `cqWeightTR`, `cqWeightTR_recurrence`,
  `cqWeightTR_half_eq_neg_one_pow_mul`, `centralQuarterRatio`, `cqWeightTR_neg_half_closed`:
  CQ quadrature weights, recurrence, sign symmetry, and closed-form central-binomial expression.
* `stepAlpha`, `stepAlpha_sq`, `stepAlpha_inv_sq`, `stepAlpha_inv`, `stepAlpha_inv_mul_inv`,
  `stepAlpha_inv_mul_inv_sq`: temporal step parameters $\alpha_p = \sqrt{\rho / \beta_p}
  e^{-i\pi/4}$.
* `cqFracStep`, `cqImplicitLHS`, `cqHistoryPos`, `cqHistoryNeg`, `SatisfiesCQBDF1`,
  `SatisfiesCQBDF2`, `SatisfiesCQTR`: discrete fractional-operator step, implicit LHS operator,
  history sums, and CQ-BDF1/BDF2/TR step equations.
* `cqBDF1_step_equiv`, `cqBDF2_step_equiv`, `cqTR_step_equiv`,
  `erratum_cqBDF1_history_sign_counterexample`: exact algebraic equivalences between the
  uneliminated CQ discretizations of `\eqref{eq:linear-sys-hf}` and the implicit linear systems,
  plus a concrete counterexample witnessing the printed `+ B_+ + B_-` history-sign error.
* `cqSegHistLeft`, `cqSegHistRight`, `cqSegHistBottom`, `cqSegHistTop`,
  `cqHistoryPos_eq_vecMulVec`, `cqHistoryNeg_eq_vecMulVec`: Remark 1 rank-1 outer-product
  decompositions of $\mathcal{B}_+^{j+1}$ and $\mathcal{B}_-^{j+1}$ along the four boundary
  segments.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 4.1 (lines 1110–1280).

## Formalization Notes

* On line 1145, the CQ-TR closed-form sign prints $\omega_k^{(1/2)} = (-1)^j \omega_k^{(-1/2)}$;
  `cqWeightTR_half_eq_neg_one_pow_mul` proves the exact factor $(-1)^k$.
* On lines 1178, 1256, and 1275, the eliminated CQ-BDF1/BDF2/TR right-hand sides print
  $+\mathcal{B}_+ + \mathcal{B}_-$ while defining $\mathcal{B}_\pm$ with positive signs on lines
  1184–1189; dividing $(i\rho)M_1(\hat{U}^{j+1} - \hat{U}^j)M_2$ by $i\rho$ yields
  $-\mathcal{B}_+ - \mathcal{B}_-$ (`cqBDF1_step_equiv`, `cqBDF2_step_equiv`, `cqTR_step_equiv`,
  `erratum_cqBDF1_history_sign_counterexample`).
* On lines 1226–1233, Remark 1 prints $\hat{\mathcal{B}}_{l/r/b/t, +}^{j+1}$ inside
  $\mathcal{B}_-^{j+1}$ instead of $\hat{\mathcal{B}}_{l/r/b/t, -}^{j+1}$;
  `cqHistoryNeg_eq_vecMulVec` proves the exact formula with `cqSegHist* ωNeg`.
-/

@[expose] public section

open scoped BigOperators Nat

namespace Papers.arxiv_2405_16291

/-! ### Convolution Quadrature Weights (Section 4.1) -/

/-- Convolution quadrature weights $\omega_k^{(\nu)}$ for BDF1:
$\omega_0^{(\nu)} = 1$, $\omega_k^{(\nu)} = \frac{k - 1 - \nu}{k}\omega_{k-1}^{(\nu)}$. -/
noncomputable def cqWeightBDF1 (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k : ℝ) - ν) / ((k + 1 : ℕ) : ℝ) * cqWeightBDF1 ν k

/-- Convolution quadrature weights $\omega_k^{(\nu)}$ for BDF2:
$\omega_0^{(\nu)} = 1$, $\omega_1^{(\nu)} = -4\nu/3$,
$\omega_k^{(\nu)} = \frac{4(k - 1 - \nu)}{3k}\omega_{k-1}^{(\nu)} -
\frac{k - 2 - 2\nu}{3k}\omega_{k-2}^{(\nu)}$. -/
noncomputable def cqWeightBDF2 (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -4 * ν / 3
  | k + 2 =>
      (4 * (((k + 1 : ℕ) : ℝ) - ν) / (3 * ((k + 2 : ℕ) : ℝ))) * cqWeightBDF2 ν (k + 1) -
      ((((k : ℝ) - 2 * ν)) / (3 * ((k + 2 : ℕ) : ℝ))) * cqWeightBDF2 ν k

/-- Convolution quadrature weights $\omega_k^{(\nu)}$ for TR via the three-term recurrence
(Section 4.1.3): $\omega_0^{(\nu)} = 1$, $\omega_1^{(\nu)} = -2\nu$,
$(k + 1)\omega_{k+1}^{(\nu)} = (k - 1)\omega_{k-1}^{(\nu)} - 2\nu\omega_k^{(\nu)}$. -/
noncomputable def cqWeightTR (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -2 * ν
  | k + 2 =>
      (((k : ℝ)) * cqWeightTR ν k - 2 * ν * cqWeightTR ν (k + 1)) / ((k + 2 : ℕ) : ℝ)

@[simp, grind =]
theorem cqWeightBDF1_zero (ν : ℝ) : cqWeightBDF1 ν 0 = 1 := rfl

@[simp, grind =]
theorem cqWeightBDF2_zero (ν : ℝ) : cqWeightBDF2 ν 0 = 1 := rfl

@[simp, grind =]
theorem cqWeightBDF2_one (ν : ℝ) : cqWeightBDF2 ν 1 = -4 * ν / 3 := rfl

@[simp, grind =]
theorem cqWeightTR_zero (ν : ℝ) : cqWeightTR ν 0 = 1 := rfl

@[simp, grind =]
theorem cqWeightTR_one (ν : ℝ) : cqWeightTR ν 1 = -2 * ν := rfl

/-- Three-term recurrence $(k + 1)\omega_{k+1}^{(\nu)} = (k - 1)\omega_{k-1}^{(\nu)} -
2\nu\omega_k^{(\nu)}$ for TR CQ weights (`k ≥ 1`). -/
theorem cqWeightTR_recurrence (ν : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * cqWeightTR ν (k + 1) =
      ((k - 1 : ℕ) : ℝ) * cqWeightTR ν (k - 1) - 2 * ν * cqWeightTR ν k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [cqWeightTR]
  have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  field_simp [hne]

/-- Symmetry relation $\omega_k^{(1/2)} = (-1)^k \omega_k^{(-1/2)}$ for TR quadrature weights
(repairing the $(-1)^j$ index typo on line 1145). -/
theorem cqWeightTR_half_eq_neg_one_pow_mul (k : ℕ) :
    cqWeightTR (1 / 2) k = (-1) ^ k * cqWeightTR (-(1 / 2)) k := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [cqWeightTR, cqWeightTR, ih1, ih0]
      have hpow1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
      have hpow2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
        rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      rw [hpow1, hpow2]
      ring

/-- Central binomial sequence $C_n = \frac{(2n)!}{(n!)^2 4^n}$ appearing in TR CQ weights. -/
noncomputable def centralQuarterRatio (n : ℕ) : ℝ :=
  ((Nat.centralBinom n : ℝ)) / ((4 : ℝ) ^ n)

/-- Step ratio $C_{n+1} = \frac{2n + 1}{2n + 2} C_n$ for `centralQuarterRatio`. -/
theorem centralQuarterRatio_succ (n : ℕ) :
    centralQuarterRatio (n + 1) =
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * centralQuarterRatio n := by
  rw [centralQuarterRatio, centralQuarterRatio]
  have hcb : ((Nat.centralBinom (n + 1) : ℝ)) =
      (2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * (Nat.centralBinom n : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hnat
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    linarith
  rw [hcb, pow_succ]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hne, h4]
  ring

/-- Closed form $\omega_k^{(-1/2)} = C_{\lfloor k / 2 \rfloor}$ for TR quadrature weights. -/
theorem cqWeightTR_neg_half_closed (k : ℕ) :
    cqWeightTR (-(1 / 2)) k = centralQuarterRatio (k / 2) := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp [centralQuarterRatio]
    · simp [centralQuarterRatio]
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [cqWeightTR, ih1, ih0]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr
        have hdiv0 : (r + r) / 2 = r := by omega
        have hdiv1 : (r + r + 1) / 2 = r := by omega
        have hdiv2 : (r + r + 2) / 2 = r + 1 := by omega
        rw [hdiv0, hdiv1, hdiv2, centralQuarterRatio_succ]
        push_cast
        have hne : (2 * (r : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hne]; ring
      · subst hr
        have hdiv0 : (2 * r + 1) / 2 = r := by omega
        have hdiv1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        have hdiv2 : (2 * r + 1 + 2) / 2 = r + 1 := by omega
        rw [hdiv0, hdiv1, hdiv2, centralQuarterRatio_succ]
        push_cast
        have hne1 : (2 * (r : ℝ) + 2) ≠ 0 := by positivity
        have hne2 : (2 * (r : ℝ) + 3) ≠ 0 := by positivity
        field_simp [hne1, hne2]; ring

/-! ### Step Parameters and Discrete CQ Operators -/

/-- CQ-BDF1 / CQ-BDF2 / CQ-TR implicit step parameter $\alpha_p = \sqrt{\rho / \beta_p}
e^{-i\pi/4}$ ($p \in \{1, 2\}$). -/
noncomputable def stepAlpha (ρ β : ℝ) : ℂ :=
  ((Real.sqrt (ρ / β) : ℝ) : ℂ) * phaseNegPiFour

theorem stepAlpha_sq {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    stepAlpha ρ β ^ 2 = -Complex.I * ((ρ / β : ℝ) : ℂ) := by
  rw [stepAlpha, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hρ.le hβ.le),
    phaseNegPiFour_sq]
  ring

theorem stepAlpha_inv_sq {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (stepAlpha ρ β)⁻¹ ^ 2 = Complex.I * ((β / ρ : ℝ) : ℂ) := by
  rw [inv_pow, stepAlpha_sq hρ hβ, Complex.ofReal_div, Complex.ofReal_div]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  field_simp [hρc, hβc]
  rw [Complex.I_sq]

theorem stepAlpha_inv {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (stepAlpha ρ β)⁻¹ = ((Real.sqrt (β / ρ) : ℝ) : ℂ) * phasePosPiFour := by
  rw [stepAlpha, mul_inv, phaseNegPiFour_eq_inv_phasePosPiFour, inv_inv,
    ← Complex.ofReal_inv, Real.sqrt_div hρ.le, inv_div, ← Real.sqrt_div hβ.le, mul_comm]

theorem stepAlpha_inv_mul_inv {ρ β1 β2 : ℝ}
    (hρ : 0 < ρ) (hβ1 : 0 < β1) (hβ2 : 0 < β2) :
    (stepAlpha ρ β1)⁻¹ * (stepAlpha ρ β2)⁻¹ =
      Complex.I * ((Real.sqrt (β1 * β2) / ρ : ℝ) : ℂ) := by
  rw [stepAlpha_inv hρ hβ1, stepAlpha_inv hρ hβ2]
  have hmul : Real.sqrt (β1 / ρ) * Real.sqrt (β2 / ρ) = Real.sqrt (β1 * β2) / ρ := by
    rw [← Real.sqrt_mul (div_nonneg hβ1.le hρ.le),
      show (β1 / ρ) * (β2 / ρ) = (β1 * β2) / ρ ^ 2 by ring,
      Real.sqrt_div (mul_nonneg hβ1.le hβ2.le), Real.sqrt_sq hρ.le]
  calc ((Real.sqrt (β1 / ρ) : ℝ) : ℂ) * phasePosPiFour *
        (((Real.sqrt (β2 / ρ) : ℝ) : ℂ) * phasePosPiFour)
      = (phasePosPiFour ^ 2) * (((Real.sqrt (β1 / ρ) * Real.sqrt (β2 / ρ) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = Complex.I * ((Real.sqrt (β1 * β2) / ρ : ℝ) : ℂ) := by
          rw [phasePosPiFour_sq, hmul]

theorem stepAlpha_inv_mul_inv_sq {ρ β1 β2 : ℝ}
    (hρ : 0 < ρ) (hβ1 : 0 < β1) (hβ2 : 0 < β2) :
    (stepAlpha ρ β1)⁻¹ * ((stepAlpha ρ β2)⁻¹ ^ 2) =
      -phaseNegPiFour * ((Real.sqrt β1 * β2 / (ρ * Real.sqrt ρ) : ℝ) : ℂ) := by
  rw [stepAlpha_inv hρ hβ1, stepAlpha_inv_sq hρ hβ2]
  have hmul : Real.sqrt (β1 / ρ) * (β2 / ρ) = Real.sqrt β1 * β2 / (ρ * Real.sqrt ρ) := by
    rw [Real.sqrt_div hβ1.le]
    ring
  calc ((Real.sqrt (β1 / ρ) : ℝ) : ℂ) * phasePosPiFour *
        (Complex.I * ((β2 / ρ : ℝ) : ℂ))
      = (Complex.I * phasePosPiFour) *
          (((Real.sqrt (β1 / ρ) * (β2 / ρ) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = -phaseNegPiFour * ((Real.sqrt β1 * β2 / (ρ * Real.sqrt ρ) : ℝ) : ℂ) := by
          rw [I_mul_phasePosPiFour, hmul]

/-- Discrete CQ operator $[\partial_t^{\nu} F]^{j+1} = \rho^{\nu} \left( F^{j+1} +
\sum_{k=1}^j \omega_{j+1-k}^{(\nu)} F^k \right)$. -/
noncomputable def cqFracStep {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (ρ : ℝ) (ν : ℝ) (ω : ℕ → ℝ) (F : ℕ → E) (j : ℕ) : E :=
  ((ρ ^ ν : ℝ) : ℂ) •
    (F (j + 1) + ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) • F k)

theorem cqFracStep_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (ρ : ℝ) (ν : ℝ) (ω : ℕ → ℝ) (F : ℕ → E) (j : ℕ) :
    cqFracStep ρ ν ω F j =
      ((ρ ^ ν : ℝ) : ℂ) •
        (F (j + 1) + ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) • F k) := rfl

/-- Implicit LHS matrix operator shared by CQ-BDF1, CQ-BDF2, and CQ-TR. -/
noncomputable def cqImplicitLHS {N1 N2 : ℕ} (α1 α2 : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  M1 * U * M2 +
    (α1⁻¹ ^ 2) • (S1 * U * M2) + (α2⁻¹ ^ 2) • (M1 * U * S2) +
    (α1⁻¹ • (L1 * U * M2) + α2⁻¹ • (M1 * U * L2)) +
    (1 / 2 : ℂ) • ((α1⁻¹ * (α2⁻¹ ^ 2)) • (L1 * U * S2) +
      ((α1⁻¹ ^ 2) * α2⁻¹) • (S1 * U * L2)) +
    ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) • (L1 * U * L2)

theorem cqImplicitLHS_def {N1 N2 : ℕ} (α1 α2 : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cqImplicitLHS α1 α2 U =
      lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2 +
        (α1⁻¹ ^ 2) • (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) +
        (α2⁻¹ ^ 2) • (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) +
        (α1⁻¹ • (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) +
          α2⁻¹ • (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)) +
        (1 / 2 : ℂ) • ((α1⁻¹ * (α2⁻¹ ^ 2)) •
            (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2) +
          ((α1⁻¹ ^ 2) * α2⁻¹) • (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2)) +
        ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) •
          (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) := rfl

@[simp]
theorem cqImplicitLHS_zero {N1 N2 : ℕ} (α1 α2 : ℂ) :
    cqImplicitLHS (N1 := N1) (N2 := N2) α1 α2 0 = 0 := by
  simp [cqImplicitLHS_def]

theorem cqImplicitLHS_add {N1 N2 : ℕ} (α1 α2 : ℂ)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cqImplicitLHS α1 α2 (U + V) = cqImplicitLHS α1 α2 U + cqImplicitLHS α1 α2 V := by
  simp only [cqImplicitLHS_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem cqImplicitLHS_smul {N1 N2 : ℕ} (α1 α2 : ℂ) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    cqImplicitLHS α1 α2 (c • U) = c • cqImplicitLHS α1 α2 U := by
  simp only [cqImplicitLHS_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

/-- History term $\mathcal{B}_+^{j+1}$ for CQ-BDF1/BDF2/TR. -/
noncomputable def cqHistoryPos {N1 N2 : ℕ} (ωPos : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  ∑ k ∈ Finset.Icc 1 j, ((ωPos (j + 1 - k) : ℝ) : ℂ) •
    (α1⁻¹ • (L1 * U k * M2) + α2⁻¹ • (M1 * U k * L2))

theorem cqHistoryPos_def {N1 N2 : ℕ} (ωPos : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    cqHistoryPos ωPos α1 α2 U j =
      ∑ k ∈ Finset.Icc 1 j, ((ωPos (j + 1 - k) : ℝ) : ℂ) •
        (α1⁻¹ • (lobattoBoundaryProjC N1 * U k * lobattoMassMatrixC N2) +
          α2⁻¹ • (lobattoMassMatrixC N1 * U k * lobattoBoundaryProjC N2)) := rfl

/-- History term $\mathcal{B}_-^{j+1}$ for CQ-BDF1/BDF2/TR. -/
noncomputable def cqHistoryNeg {N1 N2 : ℕ} (ωNeg : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  (1 / 2 : ℂ) • ∑ k ∈ Finset.Icc 1 j, ((ωNeg (j + 1 - k) : ℝ) : ℂ) •
    ((α1⁻¹ * (α2⁻¹ ^ 2)) • (L1 * U k * S2) + ((α1⁻¹ ^ 2) * α2⁻¹) • (S1 * U k * L2))

theorem cqHistoryNeg_def {N1 N2 : ℕ} (ωNeg : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    cqHistoryNeg ωNeg α1 α2 U j =
      (1 / 2 : ℂ) • ∑ k ∈ Finset.Icc 1 j, ((ωNeg (j + 1 - k) : ℝ) : ℂ) •
        ((α1⁻¹ * (α2⁻¹ ^ 2)) • (lobattoBoundaryProjC N1 * U k * lobattoStiffnessMatrixC N2) +
          ((α1⁻¹ ^ 2) * α2⁻¹) • (lobattoStiffnessMatrixC N1 * U k * lobattoBoundaryProjC N2)) :=
  rfl

/-- CQ-BDF1 step condition ($\rho = 1 / \Delta t$). Note the minus sign before the history sums
`cqHistoryPos` and `cqHistoryNeg`, repairing the printed `+ B_+ + B_-` sign on line 1178. -/
def SatisfiesCQBDF1 {N1 N2 : ℕ} (d : RectDomain) (Δt : ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let ρ := 1 / Δt
  let α1 := stepAlpha ρ (rectBeta1 d)
  let α2 := stepAlpha ρ (rectBeta2 d)
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  ∀ j : ℕ,
    cqImplicitLHS α1 α2 (U (j + 1)) =
      M1 * U j * M2 - cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U j -
        cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U j

/-- CQ-BDF2 step condition ($\rho = 3 / (2\Delta t)$). -/
def SatisfiesCQBDF2 {N1 N2 : ℕ} (d : RectDomain) (Δt : ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let ρ := 3 / (2 * Δt)
  let α1 := stepAlpha ρ (rectBeta1 d)
  let α2 := stepAlpha ρ (rectBeta2 d)
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  ∀ j : ℕ,
    cqImplicitLHS α1 α2 (U (j + 2)) =
      (4 / 3 : ℂ) • (M1 * U (j + 1) * M2) - (1 / 3 : ℂ) • (M1 * U j * M2) -
        cqHistoryPos (cqWeightBDF2 (1 / 2)) α1 α2 U (j + 1) -
        cqHistoryNeg (cqWeightBDF2 (-(1 / 2))) α1 α2 U (j + 1)

/-- CQ-TR step condition ($\rho = 2 / \Delta t$, midpoint $V^{j+1} = \frac{U^{j+1} + U^j}{2}$). -/
def SatisfiesCQTR {N1 N2 : ℕ} (d : RectDomain) (Δt : ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let ρ := 2 / Δt
  let α1 := stepAlpha ρ (rectBeta1 d)
  let α2 := stepAlpha ρ (rectBeta2 d)
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  ∀ j : ℕ,
    let V := (1 / 2 : ℂ) • (U (j + 1) + U j)
    let Bpos := (1 / 2 : ℂ) • (cqHistoryPos (cqWeightTR (1 / 2)) α1 α2 U j +
      if j = 0 then 0 else cqHistoryPos (cqWeightTR (1 / 2)) α1 α2 U (j - 1))
    let Bneg := (1 / 2 : ℂ) • (cqHistoryNeg (cqWeightTR (-(1 / 2))) α1 α2 U j +
      if j = 0 then 0 else cqHistoryNeg (cqWeightTR (-(1 / 2))) α1 α2 U (j - 1))
    cqImplicitLHS α1 α2 V = M1 * U j * M2 - Bpos - Bneg

/-! ### Uneliminated-to-Implicit CQ Step Equivalences and Sign Erratum Witness -/

private lemma cqStep_inv_irho_localRHS {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ) (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    (-((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d X)) =
      (α1⁻¹ ^ 2) • (lobattoStiffnessMatrixC N1 * X * lobattoMassMatrixC N2) +
      (α2⁻¹ ^ 2) • (lobattoMassMatrixC N1 * X * lobattoStiffnessMatrixC N2) +
      ((3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹)) •
        (lobattoBoundaryProjC N1 * X * lobattoBoundaryProjC N2) := by
  intro α1 α2
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hc1 : -((Complex.I * (ρ : ℂ))⁻¹ * (rectBeta1 d : ℂ)) = α1⁻¹ ^ 2 := by
    rw [show α1 = stepAlpha ρ (rectBeta1 d) from rfl, stepAlpha_inv_sq hρ hβ1]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc2 : -((Complex.I * (ρ : ℂ))⁻¹ * (rectBeta2 d : ℂ)) = α2⁻¹ ^ 2 := by
    rw [show α2 = stepAlpha ρ (rectBeta2 d) from rfl, stepAlpha_inv_sq hρ hβ2]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc12 : -((Complex.I * (ρ : ℂ))⁻¹ *
      (((3 / 4 : ℝ) * Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ)) =
      (3 / 4 : ℂ) * (α1⁻¹ * α2⁻¹) := by
    rw [show α1 = stepAlpha ρ (rectBeta1 d) from rfl,
      show α2 = stepAlpha ρ (rectBeta2 d) from rfl, stepAlpha_inv_mul_inv hρ hβ1 hβ2]
    push_cast; field_simp [hρc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hfSemiDiscreteLocalRHS_def]
  simp only [smul_add, smul_smul, neg_add, ← neg_smul, hc1, hc2, hc12]

private lemma cqStep_inv_irho_FPlus {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ) (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    (-((Complex.I * (ρ : ℂ))⁻¹ • (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) • hfSemiDiscreteFPlus d X))) =
      α1⁻¹ • (lobattoBoundaryProjC N1 * X * lobattoMassMatrixC N2) +
      α2⁻¹ • (lobattoMassMatrixC N1 * X * lobattoBoundaryProjC N2) := by
  intro α1 α2
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hrp : (ρ ^ (1 / 2 : ℝ) : ℝ) = Real.sqrt ρ := by rw [Real.sqrt_eq_rpow]
  have hI : -phaseNegPiFour / Complex.I = phasePosPiFour := by
    rw [div_eq_iff Complex.I_ne_zero, mul_comm, I_mul_phasePosPiFour]
  have hc1 : -((Complex.I * (ρ : ℂ))⁻¹ * (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ)))) = α1⁻¹ := by
    rw [hrp, show α1 = stepAlpha ρ (rectBeta1 d) from rfl, stepAlpha_inv hρ hβ1,
      Real.sqrt_div hβ1.le]
    calc -((Complex.I * (ρ : ℂ))⁻¹ * ((Real.sqrt ρ : ℂ) *
            (phaseNegPiFour * ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ))))
        = (-phaseNegPiFour / Complex.I) * (Real.sqrt ρ : ℂ) *
            ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) / (ρ : ℂ) := by ring
      _ = phasePosPiFour * (Real.sqrt ρ : ℂ) *
            ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) / ((Real.sqrt ρ : ℂ) ^ 2) := by rw [hI, hsq]
      _ = ((Real.sqrt (rectBeta1 d) / Real.sqrt ρ : ℝ) : ℂ) * phasePosPiFour := by
            push_cast; field_simp [hsr]
  have hc2 : -((Complex.I * (ρ : ℂ))⁻¹ * (((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ)))) = α2⁻¹ := by
    rw [hrp, show α2 = stepAlpha ρ (rectBeta2 d) from rfl, stepAlpha_inv hρ hβ2,
      Real.sqrt_div hβ2.le]
    calc -((Complex.I * (ρ : ℂ))⁻¹ * ((Real.sqrt ρ : ℂ) *
            (phaseNegPiFour * ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ))))
        = (-phaseNegPiFour / Complex.I) * (Real.sqrt ρ : ℂ) *
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) / (ρ : ℂ) := by ring
      _ = phasePosPiFour * (Real.sqrt ρ : ℂ) *
            ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) / ((Real.sqrt ρ : ℂ) ^ 2) := by rw [hI, hsq]
      _ = ((Real.sqrt (rectBeta2 d) / Real.sqrt ρ : ℝ) : ℂ) * phasePosPiFour := by
            push_cast; field_simp [hsr]
  rw [hfSemiDiscreteFPlus_def]
  simp only [smul_add, smul_smul, neg_add, ← neg_smul, hc1, hc2]

private lemma cqStep_inv_irho_FMinus {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ) (X : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    (-((Complex.I * (ρ : ℂ))⁻¹ • (((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • hfSemiDiscreteFMinus d X))) =
      (1 / 2 : ℂ) • ((α1⁻¹ * (α2⁻¹ ^ 2)) •
          (lobattoBoundaryProjC N1 * X * lobattoStiffnessMatrixC N2) +
        ((α1⁻¹ ^ 2) * α2⁻¹) • (lobattoStiffnessMatrixC N1 * X * lobattoBoundaryProjC N2)) := by
  intro α1 α2
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hrp : (ρ ^ (-(1 / 2 : ℝ)) : ℝ) = (Real.sqrt ρ)⁻¹ := by
    rw [Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow]
  have hI : -phasePosPiFour / Complex.I = -phaseNegPiFour := by
    rw [div_eq_iff Complex.I_ne_zero, neg_mul, mul_comm, ← neg_mul, neg_I_mul_phaseNegPiFour]
  have hc12 : -((Complex.I * (ρ : ℂ))⁻¹ * (((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * phasePosPiFour * ((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ)))) =
      (1 / 2 : ℂ) * (α1⁻¹ * (α2⁻¹ ^ 2)) := by
    rw [hrp, show α1 = stepAlpha ρ (rectBeta1 d) from rfl,
      show α2 = stepAlpha ρ (rectBeta2 d) from rfl, stepAlpha_inv_mul_inv_sq hρ hβ1 hβ2]
    push_cast
    calc -((Complex.I * (ρ : ℂ))⁻¹ * ((Real.sqrt ρ : ℂ)⁻¹ *
            ((1 / 2 : ℂ) * phasePosPiFour * ((Real.sqrt (rectBeta1 d) : ℂ) * (rectBeta2 d : ℂ)))))
        = (1 / 2 : ℂ) * (-phasePosPiFour / Complex.I) *
            ((Real.sqrt (rectBeta1 d) : ℂ) * (rectBeta2 d : ℂ)) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)) :=
            by field_simp [hρc, hsr, Complex.I_ne_zero]
      _ = (1 / 2 : ℂ) * (-phaseNegPiFour) *
            ((Real.sqrt (rectBeta1 d) : ℂ) * (rectBeta2 d : ℂ)) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)) :=
            by rw [hI]
      _ = (1 / 2 : ℂ) * (-phaseNegPiFour *
            ((Real.sqrt (rectBeta1 d) : ℂ) * (rectBeta2 d : ℂ) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)))) :=
            by ring
  have hc21 : -((Complex.I * (ρ : ℂ))⁻¹ * (((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * phasePosPiFour * ((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ)))) =
      (1 / 2 : ℂ) * ((α1⁻¹ ^ 2) * α2⁻¹) := by
    rw [hrp, show α1 = stepAlpha ρ (rectBeta1 d) from rfl,
      show α2 = stepAlpha ρ (rectBeta2 d) from rfl, mul_comm (α1⁻¹ ^ 2) α2⁻¹,
      stepAlpha_inv_mul_inv_sq hρ hβ2 hβ1]
    push_cast
    calc -((Complex.I * (ρ : ℂ))⁻¹ * ((Real.sqrt ρ : ℂ)⁻¹ *
            ((1 / 2 : ℂ) * phasePosPiFour * ((rectBeta1 d : ℂ) * (Real.sqrt (rectBeta2 d) : ℂ)))))
        = (1 / 2 : ℂ) * (-phasePosPiFour / Complex.I) *
            ((Real.sqrt (rectBeta2 d) : ℂ) * (rectBeta1 d : ℂ)) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)) :=
            by field_simp [hρc, hsr, Complex.I_ne_zero]
      _ = (1 / 2 : ℂ) * (-phaseNegPiFour) *
            ((Real.sqrt (rectBeta2 d) : ℂ) * (rectBeta1 d : ℂ)) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)) :=
            by rw [hI]
      _ = (1 / 2 : ℂ) * (-phaseNegPiFour *
            ((Real.sqrt (rectBeta2 d) : ℂ) * (rectBeta1 d : ℂ) / ((ρ : ℂ) * (Real.sqrt ρ : ℂ)))) :=
            by ring
  rw [hfSemiDiscreteFMinus_def]
  simp only [smul_add, smul_smul, neg_add, ← neg_smul, hc12, hc21]

private lemma cqStep_inv_irho_cqFrac_FPlus {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ) (ωPos : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    (-((Complex.I * (ρ : ℂ))⁻¹ •
        cqFracStep ρ (1 / 2) ωPos (fun k ↦ hfSemiDiscreteFPlus d (U k)) j)) =
      (α1⁻¹ • (lobattoBoundaryProjC N1 * U (j + 1) * lobattoMassMatrixC N2) +
        α2⁻¹ • (lobattoMassMatrixC N1 * U (j + 1) * lobattoBoundaryProjC N2)) +
      cqHistoryPos ωPos α1 α2 U j := by
  intro α1 α2
  rw [cqFracStep_def, smul_add, smul_add, neg_add, cqStep_inv_irho_FPlus hd hρ (U (j + 1))]
  congr 1
  rw [cqHistoryPos_def, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm ((ρ ^ (1 / 2 : ℝ) : ℝ) : ℂ), smul_comm (Complex.I * (ρ : ℂ))⁻¹, ← smul_neg,
    cqStep_inv_irho_FPlus hd hρ (U k)]

private lemma cqStep_inv_irho_cqFrac_FMinus {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ : ℝ} (hρ : 0 < ρ) (ωNeg : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    (-((Complex.I * (ρ : ℂ))⁻¹ •
        cqFracStep ρ (-(1 / 2)) ωNeg (fun k ↦ hfSemiDiscreteFMinus d (U k)) j)) =
      (1 / 2 : ℂ) • ((α1⁻¹ * (α2⁻¹ ^ 2)) •
          (lobattoBoundaryProjC N1 * U (j + 1) * lobattoStiffnessMatrixC N2) +
        ((α1⁻¹ ^ 2) * α2⁻¹) •
          (lobattoStiffnessMatrixC N1 * U (j + 1) * lobattoBoundaryProjC N2)) +
      cqHistoryNeg ωNeg α1 α2 U j := by
  intro α1 α2
  rw [cqFracStep_def, smul_add, smul_add, neg_add, cqStep_inv_irho_FMinus hd hρ (U (j + 1))]
  congr 1
  rw [cqHistoryNeg_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm ((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), smul_comm (Complex.I * (ρ : ℂ))⁻¹, ← smul_neg,
    cqStep_inv_irho_FMinus hd hρ (U k), smul_comm ((ωNeg (j + 1 - k) : ℝ) : ℂ) (1 / 2 : ℂ)]

private lemma eq_iff_inv_irho_smul_sub_eq_zero {N1 N2 : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (X Y : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    (X = Y) ↔ ((Complex.I * (ρ : ℂ))⁻¹ • (X - Y) = 0) := by
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [← sub_eq_zero]
  constructor
  · intro h; rw [h, smul_zero]
  · intro h
    have h' := congrArg ((Complex.I * (ρ : ℂ)) • ·) h
    rwa [smul_zero, smul_smul, mul_inv_cancel₀ hirho, one_smul] at h'

/-- Exact algebraic equivalence between the uneliminated CQ-BDF1 discretization of
`\eqref{eq:linear-sys-hf}` and the implicit linear system `SatisfiesCQBDF1` (establishing the
corrected `- B_+ - B_-` history sign on the RHS). -/
theorem cqBDF1_step_equiv {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let ρ := 1 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    ((Complex.I * (ρ : ℂ)) • (M1 * (U (j + 1) - U j) * M2) =
      hfSemiDiscreteLocalRHS d (U (j + 1)) +
        cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k)) j +
        cqFracStep ρ (-(1 / 2)) (cqWeightBDF1 (-(1 / 2)))
          (fun k ↦ hfSemiDiscreteFMinus d (U k)) j) ↔
    (cqImplicitLHS α1 α2 (U (j + 1)) =
      M1 * U j * M2 - cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U j -
        cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U j) := by
  intro ρ α1 α2 M1 M2
  have hρ : 0 < ρ := by positivity
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [eq_iff_inv_irho_smul_sub_eq_zero hρ]
  have hsimp : (Complex.I * (ρ : ℂ))⁻¹ •
      ((Complex.I * (ρ : ℂ)) • (M1 * (U (j + 1) - U j) * M2) -
        (hfSemiDiscreteLocalRHS d (U (j + 1)) +
          cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k)) j +
          cqFracStep ρ (-(1 / 2)) (cqWeightBDF1 (-(1 / 2)))
            (fun k ↦ hfSemiDiscreteFMinus d (U k)) j)) =
      cqImplicitLHS α1 α2 (U (j + 1)) -
        (M1 * U j * M2 - cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U j -
          cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U j) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hirho, one_smul, smul_add, smul_add,
      Matrix.mul_sub, Matrix.sub_mul]
    have hL := cqStep_inv_irho_localRHS hd hρ (U (j + 1))
    have hP := cqStep_inv_irho_cqFrac_FPlus hd hρ (cqWeightBDF1 (1 / 2)) U j
    have hN := cqStep_inv_irho_cqFrac_FMinus hd hρ (cqWeightBDF1 (-(1 / 2))) U j
    rw [cqImplicitLHS_def]
    calc (M1 * U (j + 1) * M2 - M1 * U j * M2) -
          ((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d (U (j + 1)) +
            (Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2))
              (fun k ↦ hfSemiDiscreteFPlus d (U k)) j +
            (Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (-(1 / 2)) (cqWeightBDF1 (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) j)
        = (M1 * U (j + 1) * M2 - M1 * U j * M2) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d (U (j + 1)))) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (1 / 2) (cqWeightBDF1 (1 / 2))
              (fun k ↦ hfSemiDiscreteFPlus d (U k)) j)) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (-(1 / 2)) (cqWeightBDF1 (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) j)) := by abel
      _ = _ := by rw [hL, hP, hN]; abel
  rw [hsimp, sub_eq_zero]

/-- Exact algebraic equivalence between the uneliminated CQ-BDF2 discretization of
`\eqref{eq:linear-sys-hf}` and `SatisfiesCQBDF2` ($\rho = 3 / (2\Delta t)$). -/
theorem cqBDF2_step_equiv {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let ρ := 3 / (2 * Δt)
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    ((Complex.I * (ρ : ℂ)) •
        (M1 * (U (j + 2) - (4 / 3 : ℂ) • U (j + 1) + (1 / 3 : ℂ) • U j) * M2) =
      hfSemiDiscreteLocalRHS d (U (j + 2)) +
        cqFracStep ρ (1 / 2) (cqWeightBDF2 (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k)) (j + 1) +
        cqFracStep ρ (-(1 / 2)) (cqWeightBDF2 (-(1 / 2)))
          (fun k ↦ hfSemiDiscreteFMinus d (U k)) (j + 1)) ↔
    (cqImplicitLHS α1 α2 (U (j + 2)) =
      (4 / 3 : ℂ) • (M1 * U (j + 1) * M2) - (1 / 3 : ℂ) • (M1 * U j * M2) -
        cqHistoryPos (cqWeightBDF2 (1 / 2)) α1 α2 U (j + 1) -
        cqHistoryNeg (cqWeightBDF2 (-(1 / 2))) α1 α2 U (j + 1)) := by
  intro ρ α1 α2 M1 M2
  have hρ : 0 < ρ := by positivity
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [eq_iff_inv_irho_smul_sub_eq_zero hρ]
  have hsimp : (Complex.I * (ρ : ℂ))⁻¹ •
      ((Complex.I * (ρ : ℂ)) •
          (M1 * (U (j + 2) - (4 / 3 : ℂ) • U (j + 1) + (1 / 3 : ℂ) • U j) * M2) -
        (hfSemiDiscreteLocalRHS d (U (j + 2)) +
          cqFracStep ρ (1 / 2) (cqWeightBDF2 (1 / 2))
            (fun k ↦ hfSemiDiscreteFPlus d (U k)) (j + 1) +
          cqFracStep ρ (-(1 / 2)) (cqWeightBDF2 (-(1 / 2)))
            (fun k ↦ hfSemiDiscreteFMinus d (U k)) (j + 1))) =
      cqImplicitLHS α1 α2 (U (j + 2)) -
        ((4 / 3 : ℂ) • (M1 * U (j + 1) * M2) - (1 / 3 : ℂ) • (M1 * U j * M2) -
          cqHistoryPos (cqWeightBDF2 (1 / 2)) α1 α2 U (j + 1) -
          cqHistoryNeg (cqWeightBDF2 (-(1 / 2))) α1 α2 U (j + 1)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hirho, one_smul, smul_add, smul_add,
      Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    have hL := cqStep_inv_irho_localRHS hd hρ (U (j + 2))
    have hP := cqStep_inv_irho_cqFrac_FPlus hd hρ (cqWeightBDF2 (1 / 2)) U (j + 1)
    have hN := cqStep_inv_irho_cqFrac_FMinus hd hρ (cqWeightBDF2 (-(1 / 2))) U (j + 1)
    rw [cqImplicitLHS_def]
    calc (M1 * U (j + 2) * M2 - (4 / 3 : ℂ) • (M1 * U (j + 1) * M2) +
            (1 / 3 : ℂ) • (M1 * U j * M2)) -
          ((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d (U (j + 2)) +
            (Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (1 / 2) (cqWeightBDF2 (1 / 2))
              (fun k ↦ hfSemiDiscreteFPlus d (U k)) (j + 1) +
            (Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (-(1 / 2)) (cqWeightBDF2 (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) (j + 1))
        = (M1 * U (j + 2) * M2 - (4 / 3 : ℂ) • (M1 * U (j + 1) * M2) +
            (1 / 3 : ℂ) • (M1 * U j * M2)) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d (U (j + 2)))) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (1 / 2) (cqWeightBDF2 (1 / 2))
              (fun k ↦ hfSemiDiscreteFPlus d (U k)) (j + 1))) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • cqFracStep ρ (-(1 / 2)) (cqWeightBDF2 (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) (j + 1))) := by abel
      _ = _ := by rw [hL, hP, hN]; abel
  rw [hsimp, sub_eq_zero]

/-- Exact algebraic equivalence between the uneliminated CQ-TR trapezoidal discretization of
`\eqref{eq:linear-sys-hf}` (assuming initial boundary support $\Lambda_1 U^0 = 0$ and
$U^0 \Lambda_2 = 0$ from $\mathrm{supp}\, u_0 \subset \Omega_i$ when $j = 0$) and
`SatisfiesCQTR` ($\rho = 2 / \Delta t$, $V^{j+1} = \frac{1}{2}(U^{j+1} + U^j)$). -/
theorem cqTR_step_equiv {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ)
    (hj0 : j = 0 → lobattoBoundaryProjC N1 * U 0 = 0 ∧ U 0 * lobattoBoundaryProjC N2 = 0) :
    let ρ := 2 / Δt
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    let V := (1 / 2 : ℂ) • (U (j + 1) + U j)
    let Fp := fun k ↦ hfSemiDiscreteFPlus d (U k)
    let Fm := fun k ↦ hfSemiDiscreteFMinus d (U k)
    let Dp := (1 / 2 : ℂ) • (cqFracStep ρ (1 / 2) (cqWeightTR (1 / 2)) Fp j +
      if j = 0 then 0 else cqFracStep ρ (1 / 2) (cqWeightTR (1 / 2)) Fp (j - 1))
    let Dm := (1 / 2 : ℂ) • (cqFracStep ρ (-(1 / 2)) (cqWeightTR (-(1 / 2))) Fm j +
      if j = 0 then 0 else cqFracStep ρ (-(1 / 2)) (cqWeightTR (-(1 / 2))) Fm (j - 1))
    let Bpos := (1 / 2 : ℂ) • (cqHistoryPos (cqWeightTR (1 / 2)) α1 α2 U j +
      if j = 0 then 0 else cqHistoryPos (cqWeightTR (1 / 2)) α1 α2 U (j - 1))
    let Bneg := (1 / 2 : ℂ) • (cqHistoryNeg (cqWeightTR (-(1 / 2))) α1 α2 U j +
      if j = 0 then 0 else cqHistoryNeg (cqWeightTR (-(1 / 2))) α1 α2 U (j - 1))
    ((Complex.I * (ρ : ℂ)) • (M1 * (V - U j) * M2) =
      hfSemiDiscreteLocalRHS d V + Dp + Dm) ↔
    (cqImplicitLHS α1 α2 V = M1 * U j * M2 - Bpos - Bneg) := by
  intro ρ α1 α2 M1 M2 V Fp Fm Dp Dm Bpos Bneg
  have hρ : 0 < ρ := by positivity
  have hirho : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
  rw [eq_iff_inv_irho_smul_sub_eq_zero hρ]
  have hDp : -((Complex.I * (ρ : ℂ))⁻¹ • Dp) =
      (α1⁻¹ • (lobattoBoundaryProjC N1 * V * lobattoMassMatrixC N2) +
        α2⁻¹ • (lobattoMassMatrixC N1 * V * lobattoBoundaryProjC N2)) + Bpos := by
    dsimp only [Dp, Bpos, V]
    rw [smul_comm (Complex.I * (ρ : ℂ))⁻¹ (1 / 2 : ℂ), smul_add, ← smul_neg, neg_add]
    have hP0 := cqStep_inv_irho_cqFrac_FPlus hd hρ (cqWeightTR (1 / 2)) U j
    rcases j with _ | m
    · obtain ⟨hL10, hL20⟩ := hj0 rfl
      simp only [↓reduceIte, smul_zero, neg_zero, add_zero]
      change (1 / 2 : ℂ) • (-((Complex.I * (ρ : ℂ))⁻¹ •
          cqFracStep ρ (1 / 2) (cqWeightTR (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k)) 0)) = _
      rw [hP0]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hL10, hL20, Matrix.zero_mul, Matrix.mul_zero, smul_add, smul_smul]
      module
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hP1 := cqStep_inv_irho_cqFrac_FPlus hd hρ (cqWeightTR (1 / 2)) U m
      change (1 / 2 : ℂ) • (-((Complex.I * (ρ : ℂ))⁻¹ •
            cqFracStep ρ (1 / 2) (cqWeightTR (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k))
              (m + 1)) +
          -((Complex.I * (ρ : ℂ))⁻¹ •
            cqFracStep ρ (1 / 2) (cqWeightTR (1 / 2)) (fun k ↦ hfSemiDiscreteFPlus d (U k)) m)) =
        _
      rw [hP0, hP1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        smul_smul]
      module
  have hDm : -((Complex.I * (ρ : ℂ))⁻¹ • Dm) =
      (1 / 2 : ℂ) • ((α1⁻¹ * (α2⁻¹ ^ 2)) •
          (lobattoBoundaryProjC N1 * V * lobattoStiffnessMatrixC N2) +
        ((α1⁻¹ ^ 2) * α2⁻¹) • (lobattoStiffnessMatrixC N1 * V * lobattoBoundaryProjC N2)) +
      Bneg := by
    dsimp only [Dm, Bneg, V]
    rw [smul_comm (Complex.I * (ρ : ℂ))⁻¹ (1 / 2 : ℂ), smul_add, ← smul_neg, neg_add]
    have hN0 := cqStep_inv_irho_cqFrac_FMinus hd hρ (cqWeightTR (-(1 / 2))) U j
    rcases j with _ | m
    · obtain ⟨hL10, hL20⟩ := hj0 rfl
      simp only [↓reduceIte, smul_zero, neg_zero, add_zero]
      change (1 / 2 : ℂ) • (-((Complex.I * (ρ : ℂ))⁻¹ •
          cqFracStep ρ (-(1 / 2)) (cqWeightTR (-(1 / 2)))
            (fun k ↦ hfSemiDiscreteFMinus d (U k)) 0)) = _
      rw [hN0]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hL10, hL20, Matrix.zero_mul, Matrix.mul_zero, smul_add, smul_smul]
      module
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hN1 := cqStep_inv_irho_cqFrac_FMinus hd hρ (cqWeightTR (-(1 / 2))) U m
      change (1 / 2 : ℂ) • (-((Complex.I * (ρ : ℂ))⁻¹ •
            cqFracStep ρ (-(1 / 2)) (cqWeightTR (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) (m + 1)) +
          -((Complex.I * (ρ : ℂ))⁻¹ •
            cqFracStep ρ (-(1 / 2)) (cqWeightTR (-(1 / 2)))
              (fun k ↦ hfSemiDiscreteFMinus d (U k)) m)) = _
      rw [hN0, hN1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        smul_smul]
      module
  have hsimp : (Complex.I * (ρ : ℂ))⁻¹ •
      ((Complex.I * (ρ : ℂ)) • (M1 * (V - U j) * M2) -
        (hfSemiDiscreteLocalRHS d V + Dp + Dm)) =
      cqImplicitLHS α1 α2 V - (M1 * U j * M2 - Bpos - Bneg) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hirho, one_smul, smul_add, smul_add,
      Matrix.mul_sub, Matrix.sub_mul]
    have hL := cqStep_inv_irho_localRHS hd hρ V
    rw [cqImplicitLHS_def]
    calc (M1 * V * M2 - M1 * U j * M2) -
          ((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d V +
            (Complex.I * (ρ : ℂ))⁻¹ • Dp + (Complex.I * (ρ : ℂ))⁻¹ • Dm)
        = (M1 * V * M2 - M1 * U j * M2) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • hfSemiDiscreteLocalRHS d V)) +
            (-((Complex.I * (ρ : ℂ))⁻¹ • Dp)) + (-((Complex.I * (ρ : ℂ))⁻¹ • Dm)) := by abel
      _ = _ := by rw [hL, hDp, hDm]; abel
  rw [hsimp, sub_eq_zero]

/-- **Erratum witness for CQ-BDF1/BDF2/TR history sign (lines 1178, 1256, 1275)**:
On $d = (-1, 1)^2$, $N_1 = N_2 = 1$, $\Delta t = 1$ ($\rho = 1$), $j = 1$, with $U^1 = I_2$,
the true eliminated CQ-BDF1 RHS `M1 * U 1 * M2 - B_+ - B_-` (from `cqBDF1_step_equiv`) strictly
disagrees with the printed `M1 * U 1 * M2 + B_+ + B_-` because `(B_+ + B_-) 0 0 ≠ 0`. -/
theorem erratum_cqBDF1_history_sign_counterexample :
    let d : RectDomain := ⟨-1, 1, -1, 1⟩
    let ρ : ℝ := 1
    let α1 := stepAlpha ρ (rectBeta1 d)
    let α2 := stepAlpha ρ (rectBeta2 d)
    let M1 := lobattoMassMatrixC 1
    let M2 := lobattoMassMatrixC 1
    let U : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    (M1 * U 1 * M2 - cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 -
        cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1) ≠
    (M1 * U 1 * M2 + cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 +
        cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1) := by
  intro d ρ α1 α2 M1 M2 U heq
  have hd : d.IsNonDegenerate := ⟨by norm_num, by norm_num⟩
  have hβ1 : rectBeta1 d = 1 := by rw [rectBeta1_def, rectJac1_def]; norm_num [d]
  have hβ2 : rectBeta2 d = 1 := by rw [rectBeta2_def, rectJac2_def]; norm_num [d]
  have hα1 : α1⁻¹ = phasePosPiFour := by
    rw [show α1 = stepAlpha 1 (rectBeta1 d) from rfl, stepAlpha_inv one_pos (rectBeta1_pos hd),
      hβ1, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  have hα2 : α2⁻¹ = phasePosPiFour := by
    rw [show α2 = stepAlpha 1 (rectBeta2 d) from rfl, stepAlpha_inv one_pos (rectBeta2_pos hd),
      hβ2, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  have hwP : cqWeightBDF1 (1 / 2) 1 = -(1 / 2 : ℝ) := by
    rw [cqWeightBDF1, cqWeightBDF1]; norm_num
  have hwN : cqWeightBDF1 (-(1 / 2)) 1 = (1 / 2 : ℝ) := by
    rw [cqWeightBDF1, cqWeightBDF1]; norm_num
  have hM00 : lobattoMassMatrixC 1 0 0 = ((2 / 3 : ℝ) : ℂ) := by
    rw [lobattoMassMatrixC_apply, lobattoMassMatrix_boundary_eq 1 0 0 (by decide) (by decide)]
    norm_num
  have hS00 : lobattoStiffnessMatrixC 1 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [lobattoStiffnessMatrixC_apply, lobattoStiffnessMatrix_eq 1 0 0]
    norm_num
  have hsum0 : cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 +
      cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1 = 0 := by
    have h2 : (2 : ℂ) • (cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 +
        cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1) = 0 := by
      have hsub : (M1 * U 1 * M2 + cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 +
          cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1) -
        (M1 * U 1 * M2 - cqHistoryPos (cqWeightBDF1 (1 / 2)) α1 α2 U 1 -
          cqHistoryNeg (cqWeightBDF1 (-(1 / 2))) α1 α2 U 1) = 0 := sub_eq_zero.mpr heq.symm
      rw [← hsub]; module
    have hmul := congrArg ((1 / 2 : ℂ) • ·) h2
    rw [smul_smul, smul_zero] at hmul
    norm_num at hmul
    exact hmul
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hsum0
  simp only [cqHistoryPos_def, cqHistoryNeg_def, Finset.Icc_self, Finset.sum_singleton,
    Nat.add_sub_cancel, U, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    lobattoBoundaryProjC_mul_apply, mul_lobattoBoundaryProjC_apply, Fin.val_zero,
    Nat.zero_lt_two, ↓reduceIte, hM00, hS00, hwP, hwN, hα1, hα2, Matrix.zero_apply] at h00
  rw [phasePosPiFour_sq, mul_comm phasePosPiFour Complex.I, I_mul_phasePosPiFour,
    phasePosPiFour_eq_sqrt_two_div_two, phaseNegPiFour_eq_sqrt_two_div_two] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_im,
    Complex.add_im, Complex.sub_im, Complex.neg_im] at hre
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-! ### Remark 1: Rank-1 Outer-Product History Decompositions -/

/-- Left-segment history vector $\hat{\mathcal{B}}_{l,\pm}^{j+1} =
\sum_{k=1}^j \omega_{j+1-k} \hat{u}_l^k$ (row `0` of $\hat{U}^k$). -/
noncomputable def cqSegHistLeft {N1 N2 : ℕ} (ω : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) * U k 0 q2

/-- Right-segment history vector $\hat{\mathcal{B}}_{r,\pm}^{j+1} =
\sum_{k=1}^j \omega_{j+1-k} \hat{u}_r^k$ (row `1` of $\hat{U}^k$, for $N_1 \ge 1$). -/
noncomputable def cqSegHistRight {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (ω : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Fin (N2 + 1) → ℂ :=
  fun q2 ↦ ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) * U k ⟨1, by omega⟩ q2

/-- Bottom-segment history vector $\hat{\mathcal{B}}_{b,\pm}^{j+1} =
\sum_{k=1}^j \omega_{j+1-k} \hat{u}_b^k$ (column `0` of $\hat{U}^k$). -/
noncomputable def cqSegHistBottom {N1 N2 : ℕ} (ω : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) * U k q1 0

/-- Top-segment history vector $\hat{\mathcal{B}}_{t,\pm}^{j+1} =
\sum_{k=1}^j \omega_{j+1-k} \hat{u}_t^k$ (column `1` of $\hat{U}^k$, for $N_2 \ge 1$). -/
noncomputable def cqSegHistTop {N1 N2 : ℕ} (hN2 : 1 ≤ N2) (ω : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) : Fin (N1 + 1) → ℂ :=
  fun q1 ↦ ∑ k ∈ Finset.Icc 1 j, ((ω (j + 1 - k) : ℝ) : ℂ) * U k q1 ⟨1, by omega⟩

/-- Remark 1 rank-1 decomposition of $\mathcal{B}_+^{j+1}$ (lines 1218–1225):
$\mathcal{B}_+^{j+1} = \alpha_1^{-1} e_0^{(1)} \otimes (\hat{\mathcal{B}}_{l,+}^\top M_2)
+ \alpha_1^{-1} e_1^{(1)} \otimes (\hat{\mathcal{B}}_{r,+}^\top M_2)
+ \alpha_2^{-1} (M_1 \hat{\mathcal{B}}_{b,+}) \otimes (e_0^{(2)})^\top
+ \alpha_2^{-1} (M_1 \hat{\mathcal{B}}_{t,+}) \otimes (e_1^{(2)})^\top$. -/
theorem cqHistoryPos_eq_vecMulVec {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (ωPos : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let M1 := lobattoMassMatrixC N1
    let M2 := lobattoMassMatrixC N2
    cqHistoryPos ωPos α1 α2 U j =
      α1⁻¹ • Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (cqSegHistLeft ωPos U j) M2) +
      α1⁻¹ • Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
        (Matrix.vecMul (cqSegHistRight hN1 ωPos U j) M2) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (cqSegHistBottom ωPos U j)) (Pi.single 0 1) +
      α2⁻¹ • Matrix.vecMulVec (Matrix.mulVec M1 (cqSegHistTop hN2 ωPos U j))
        (Pi.single ⟨1, by omega⟩ 1) := by
  intro M1 M2
  let H : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k ∈ Finset.Icc 1 j, ((ωPos (j + 1 - k) : ℝ) : ℂ) • U k
  have hH_eq : cqHistoryPos ωPos α1 α2 U j =
      α1⁻¹ • (lobattoBoundaryProjC N1 * H * M2) +
      α2⁻¹ • (M1 * H * lobattoBoundaryProjC N2) := by
    rw [cqHistoryPos_def]
    simp only [H, smul_add, Finset.sum_add_distrib, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  have hrow0 : (fun q2 ↦ H 0 q2) = cqSegHistLeft ωPos U j := by
    ext q2; simp [H, cqSegHistLeft, Matrix.sum_apply, Matrix.smul_apply]
  have hrow1 : (fun q2 ↦ H ⟨1, by omega⟩ q2) = cqSegHistRight hN1 ωPos U j := by
    ext q2; simp [H, cqSegHistRight, Matrix.sum_apply, Matrix.smul_apply]
  have hcol0 : (fun q1 ↦ H q1 0) = cqSegHistBottom ωPos U j := by
    ext q1; simp [H, cqSegHistBottom, Matrix.sum_apply, Matrix.smul_apply]
  have hcol1 : (fun q1 ↦ H q1 ⟨1, by omega⟩) = cqSegHistTop hN2 ωPos U j := by
    ext q1; simp [H, cqSegHistTop, Matrix.sum_apply, Matrix.smul_apply]
  rw [hH_eq, lobattoBoundaryProjC_mul_mul_eq_vecMulVec hN1 H M2,
    mul_mul_lobattoBoundaryProjC_eq_vecMulVec hN2 M1 H, hrow0, hrow1, hcol0, hcol1,
    smul_add, smul_add]
  abel

/-- Remark 1 rank-1 decomposition of $\mathcal{B}_-^{j+1}$ (lines 1226–1233, repairing the
printed $\hat{\mathcal{B}}_{*,+}^{j+1}$ index typo to use `ωNeg`):
$\mathcal{B}_-^{j+1} = \frac{1}{2\alpha_1\alpha_2^2}(e_0^{(1)} \otimes (\hat{\mathcal{B}}_{l,-}^\top
S_2) + e_1^{(1)} \otimes (\hat{\mathcal{B}}_{r,-}^\top S_2)) + \frac{1}{2\alpha_1^2\alpha_2}
((S_1\hat{\mathcal{B}}_{b,-}) \otimes (e_0^{(2)})^\top + (S_1\hat{\mathcal{B}}_{t,-}) \otimes
(e_1^{(2)})^\top)$. -/
theorem cqHistoryNeg_eq_vecMulVec {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (ωNeg : ℕ → ℝ) (α1 α2 : ℂ)
    (U : ℕ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (j : ℕ) :
    let S1 := lobattoStiffnessMatrixC N1
    let S2 := lobattoStiffnessMatrixC N2
    cqHistoryNeg ωNeg α1 α2 U j =
      ((1 / 2 : ℂ) * (α1⁻¹ * (α2⁻¹ ^ 2))) •
        (Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (cqSegHistLeft ωNeg U j) S2) +
          Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
            (Matrix.vecMul (cqSegHistRight hN1 ωNeg U j) S2)) +
      ((1 / 2 : ℂ) * ((α1⁻¹ ^ 2) * α2⁻¹)) •
        (Matrix.vecMulVec (Matrix.mulVec S1 (cqSegHistBottom ωNeg U j)) (Pi.single 0 1) +
          Matrix.vecMulVec (Matrix.mulVec S1 (cqSegHistTop hN2 ωNeg U j))
            (Pi.single ⟨1, by omega⟩ 1)) := by
  intro S1 S2
  let H : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    ∑ k ∈ Finset.Icc 1 j, ((ωNeg (j + 1 - k) : ℝ) : ℂ) • U k
  have hH_eq : cqHistoryNeg ωNeg α1 α2 U j =
      ((1 / 2 : ℂ) * (α1⁻¹ * (α2⁻¹ ^ 2))) • (lobattoBoundaryProjC N1 * H * S2) +
      ((1 / 2 : ℂ) * ((α1⁻¹ ^ 2) * α2⁻¹)) • (S1 * H * lobattoBoundaryProjC N2) := by
    rw [cqHistoryNeg_def]
    simp only [H, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    · refine Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hrow0 : (fun q2 ↦ H 0 q2) = cqSegHistLeft ωNeg U j := by
    ext q2; simp [H, cqSegHistLeft, Matrix.sum_apply, Matrix.smul_apply]
  have hrow1 : (fun q2 ↦ H ⟨1, by omega⟩ q2) = cqSegHistRight hN1 ωNeg U j := by
    ext q2; simp [H, cqSegHistRight, Matrix.sum_apply, Matrix.smul_apply]
  have hcol0 : (fun q1 ↦ H q1 0) = cqSegHistBottom ωNeg U j := by
    ext q1; simp [H, cqSegHistBottom, Matrix.sum_apply, Matrix.smul_apply]
  have hcol1 : (fun q1 ↦ H q1 ⟨1, by omega⟩) = cqSegHistTop hN2 ωNeg U j := by
    ext q1; simp [H, cqSegHistTop, Matrix.sum_apply, Matrix.smul_apply]
  rw [hH_eq, lobattoBoundaryProjC_mul_mul_eq_vecMulVec hN1 H S2,
    mul_mul_lobattoBoundaryProjC_eq_vecMulVec hN2 S1 H, hrow0, hrow1, hcol0, hcol1]

end Papers.arxiv_2405_16291
