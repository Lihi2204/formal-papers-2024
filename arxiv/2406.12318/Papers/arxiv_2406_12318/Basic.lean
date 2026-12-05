module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka, M. Zafar, "Intrinsic phenomena of
   delta shock waves in a more realistic Chaplygin Aw-Rascle model", arXiv:2406.12318,
   https://arxiv.org/abs/2406.12318, DOI: https://doi.org/10.1080/00036811.2025.2537681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realistic Extended Chaplygin Gas Equation of State and Aw–Rascle Eigenstructure

This module formalizes the physical parameter space, the equation of state `\eqref{p2}`, its
first and second derivatives, strict monotonicity and asymptotic boundary behavior, and the
quasilinear Jacobian matrix `\eqref{p5}` with its characteristic speeds and eigenvectors for the
Aw–Rascle conservation law system `\eqref{p1}` in Priyanka and M. Zafar (`arXiv:2406.12318`).

## Main declarations

* `Papers.arxiv_2406_12318.ModelParams`: physical parameters $(A, B, a, \Gamma, \kappa)$ with
  $A > 0$, $B > 0$, $a > 0$, $1 \le \Gamma \le 3$, and $0 < \kappa \le 1$, together with the
  concrete benchmark instance `ModelParams.benchmark`.
* `Papers.arxiv_2406_12318.IsAdmissibleState`: admissible physical state predicate
  $0 < \varrho < 1/a$ and $\upsilon \ge 0$.
* `Papers.arxiv_2406_12318.chaplyginPressure`,
  `Papers.arxiv_2406_12318.chaplyginPressureDeriv`,
  `Papers.arxiv_2406_12318.chaplyginPressureSecondDeriv`: realistic extended Chaplygin gas
  pressure $p(\varrho) = A(\varrho / (1 - a\varrho))^\Gamma - B / \varrho^\kappa$ (`\eqref{p2}`),
  its derivative $p'(\varrho)$ (`\eqref{p5}`), and second derivative $p''(\varrho)$.
* `Papers.arxiv_2406_12318.hasDerivAt_chaplyginPressure`,
  `Papers.arxiv_2406_12318.chaplyginPressureDeriv_pos`,
  `Papers.arxiv_2406_12318.strictMonoOn_chaplyginPressure`,
  `Papers.arxiv_2406_12318.tendsto_chaplyginPressure_zero_atBot`,
  `Papers.arxiv_2406_12318.tendsto_chaplyginPressure_inv_a_atTop`: differentiability, strict
  monotonicity on $(0, 1/a)$, and boundary limits as $\varrho \to 0^+$ and $\varrho \to (1/a)^-$.
* `Papers.arxiv_2406_12318.awRascleJacobian`, `Papers.arxiv_2406_12318.charSpeedOne`,
  `Papers.arxiv_2406_12318.charSpeedTwo`, `Papers.arxiv_2406_12318.rightEigvecOne`,
  `Papers.arxiv_2406_12318.rightEigvecTwo`: quasilinear Jacobian matrix (`\eqref{p5}` /
  `\eqref{p2.5}`), eigenvalues $\lambda_1 < \lambda_2$, right eigenvectors $\vec{r}_1, \vec{r}_2$,
  genuine nonlinearity of $\lambda_1$, and linear degeneracy of $\lambda_2$.

## Source correspondence

* `Aw_Rascle_Delta_Shock.tex` (`arXiv:2406.12318`):
  * `\eqref{p1}`–`\eqref{p2}`: `ModelParams`, `IsAdmissibleState`, `chaplyginPressure`.
  * `\eqref{p5}`: `chaplyginPressureDeriv`, `awRascleJacobian`, `charSpeedOne`, `charSpeedTwo`,
    `rightEigvecOne`, `rightEigvecTwo`, `charSpeedOne_lt_charSpeedTwo`,
    `genuine_nonlinearity_one`, `linear_degeneracy_two`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12318

open Filter Set Topology

/-! ### 1. Model Parameters and Admissible States -/

section Parameters

/-- Physical parameters $(A, B, a, \Gamma, \kappa)$ for the realistic extended Chaplygin gas
equation of state `\eqref{p2}` with $A > 0$, $B > 0$, $a > 0$, $1 \le \Gamma \le 3$, and
$0 < \kappa \le 1$. -/
@[ext]
structure ModelParams where
  /-- Early-time high-density pressure coefficient $A > 0$. -/
  A : ℝ
  /-- Late-time vacuum energy coefficient $B > 0$. -/
  B : ℝ
  /-- Van der Waals excluded volume parameter $a > 0$ ($\varrho_{\max} = 1/a$). -/
  a : ℝ
  /-- Barotropic polytropic exponent $\Gamma \in [1, 3]$. -/
  Γ : ℝ
  /-- Generalized Chaplygin exponent $\kappa \in (0, 1]$. -/
  κ : ℝ
  hA : 0 < A
  hB : 0 < B
  ha : 0 < a
  hΓ_lo : 1 ≤ Γ
  hΓ_hi : Γ ≤ 3
  hκ_lo : 0 < κ
  hκ_hi : κ ≤ 1

/-- Concrete benchmark parameter choice ($A = 1$, $B = 1$, $a = 10^{-2}$, $\Gamma = 2$,
$\kappa = 1/4$) from `\eqref{p107}`. -/
def ModelParams.benchmark : ModelParams where
  A := 1
  B := 1
  a := 1 / 100
  Γ := 2
  κ := 1 / 4
  hA := by norm_num
  hB := by norm_num
  ha := by norm_num
  hΓ_lo := by norm_num
  hΓ_hi := by norm_num
  hκ_lo := by norm_num
  hκ_hi := by norm_num

namespace ModelParams

theorem hΓ_pos (P : ModelParams) : 0 < P.Γ := lt_of_lt_of_le zero_lt_one P.hΓ_lo

theorem hκ_pos (P : ModelParams) : 0 < P.κ := P.hκ_lo

theorem inv_a_pos (P : ModelParams) : 0 < 1 / P.a := one_div_pos.mpr P.ha

theorem one_sub_mul_pos (P : ModelParams) {ρ : ℝ} (hρ : P.a * ρ < 1) : 0 < 1 - P.a * ρ :=
  sub_pos.mpr hρ

theorem lt_inv_a_iff (P : ModelParams) {ρ : ℝ} : ρ < 1 / P.a ↔ P.a * ρ < 1 := by
  rw [lt_div_iff₀' P.ha]

end ModelParams

/-- Admissible physical state $(\varrho, \upsilon)$ satisfying $0 < \varrho < 1/a$ and
$\upsilon \ge 0$. -/
def IsAdmissibleState (P : ModelParams) (ρ v : ℝ) : Prop :=
  0 < ρ ∧ P.a * ρ < 1 ∧ 0 ≤ v

theorem isAdmissibleState_def (P : ModelParams) (ρ v : ℝ) :
    IsAdmissibleState P ρ v = (0 < ρ ∧ P.a * ρ < 1 ∧ 0 ≤ v) := rfl

@[simp, grind =]
theorem isAdmissibleState_iff (P : ModelParams) (ρ v : ℝ) :
    IsAdmissibleState P ρ v ↔ 0 < ρ ∧ P.a * ρ < 1 ∧ 0 ≤ v := Iff.rfl

end Parameters

/-! ### 2. Equation of State, Derivatives, Monotonicity, and Asymptotics -/

section EquationOfState

/-- Realistic extended Chaplygin gas pressure
$p(\varrho) = A(\varrho / (1 - a\varrho))^\Gamma - B / \varrho^\kappa$ (`\eqref{p2}`). -/
def chaplyginPressure (P : ModelParams) (ρ : ℝ) : ℝ :=
  P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ - P.B / ρ ^ P.κ

theorem chaplyginPressure_def (P : ModelParams) (ρ : ℝ) :
    chaplyginPressure P ρ = P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ - P.B / ρ ^ P.κ := rfl

/-- First derivative
$p'(\varrho) = \frac{\Gamma A \varrho^{\Gamma - 1}}{(1 - a\varrho)^{\Gamma + 1}} +
\frac{\kappa B}{\varrho^{\kappa + 1}}$ (`\eqref{p5}`). -/
def chaplyginPressureDeriv (P : ModelParams) (ρ : ℝ) : ℝ :=
  P.Γ * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 1) + P.κ * P.B / ρ ^ (P.κ + 1)

theorem chaplyginPressureDeriv_def (P : ModelParams) (ρ : ℝ) :
    chaplyginPressureDeriv P ρ =
      P.Γ * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 1) + P.κ * P.B / ρ ^ (P.κ + 1) := rfl

/-- Second derivative $p''(\varrho)$ on $(0, 1/a)$. -/
def chaplyginPressureSecondDeriv (P : ModelParams) (ρ : ℝ) : ℝ :=
  P.Γ * P.A * ρ ^ (P.Γ - 2) * ((P.Γ - 1) + 2 * P.a * ρ) / (1 - P.a * ρ) ^ (P.Γ + 2) -
    P.κ * (P.κ + 1) * P.B / ρ ^ (P.κ + 2)

theorem chaplyginPressureSecondDeriv_def (P : ModelParams) (ρ : ℝ) :
    chaplyginPressureSecondDeriv P ρ =
      P.Γ * P.A * ρ ^ (P.Γ - 2) * ((P.Γ - 1) + 2 * P.a * ρ) / (1 - P.a * ρ) ^ (P.Γ + 2) -
        P.κ * (P.κ + 1) * P.B / ρ ^ (P.κ + 2) := rfl

private lemma hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ y, f y = g y) (hd : f' = g') :
    HasDerivAt g g' x := by
  have hfun : f = g := funext hf
  exact hfun ▸ hd ▸ h

private lemma hasDerivAt_one_sub_mul (a ρ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - a * x) (-a) ρ :=
  hasDerivAt_congr_eq ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).const_mul a))
    (fun _ ↦ rfl) (by ring)

/-- Exact derivative of $p(\varrho)$ on $(0, 1/a)$. -/
theorem hasDerivAt_chaplyginPressure (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    HasDerivAt (chaplyginPressure P) (chaplyginPressureDeriv P ρ) ρ := by
  have h1m : 0 < 1 - P.a * ρ := sub_pos.mpr hρ_lt
  have h1m_ne : 1 - P.a * ρ ≠ 0 := h1m.ne'
  have hq_pos : 0 < ρ / (1 - P.a * ρ) := div_pos hρ_pos h1m
  have h_quot : HasDerivAt (fun x : ℝ ↦ x / (1 - P.a * x)) (1 / (1 - P.a * ρ) ^ 2) ρ := by
    refine hasDerivAt_congr_eq ((hasDerivAt_id ρ).div (hasDerivAt_one_sub_mul P.a ρ) h1m_ne)
      (fun _ ↦ rfl) ?_
    simp only [id_eq]
    field_simp [h1m_ne]
    ring
  have h_pow1 : HasDerivAt (fun x : ℝ ↦ (x / (1 - P.a * x)) ^ P.Γ)
      (P.Γ * (ρ / (1 - P.a * ρ)) ^ (P.Γ - 1) * (1 / (1 - P.a * ρ) ^ 2)) ρ := by
    refine hasDerivAt_congr_eq
      ((Real.hasDerivAt_rpow_const (p := P.Γ) (Or.inl hq_pos.ne')).scomp ρ h_quot)
      (fun _ ↦ rfl) ?_
    simp only [smul_eq_mul]
    ring
  have h_term1 : HasDerivAt (fun x : ℝ ↦ P.A * (x / (1 - P.a * x)) ^ P.Γ)
      (P.Γ * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 1)) ρ := by
    refine hasDerivAt_congr_eq (h_pow1.const_mul P.A) (fun _ ↦ rfl) ?_
    rw [Real.div_rpow hρ_pos.le h1m.le]
    have h1m_exp : (1 - P.a * ρ) ^ (P.Γ + 1) =
        (1 - P.a * ρ) ^ (P.Γ - 1) * (1 - P.a * ρ) ^ 2 := by
      rw [show P.Γ + 1 = (P.Γ - 1) + (2 : ℝ) by ring, Real.rpow_add h1m]
      norm_cast
    rw [h1m_exp]
    have hneG : (1 - P.a * ρ) ^ (P.Γ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1m _).ne'
    field_simp [h1m_ne, hneG]
  have h_pow2 : HasDerivAt (fun x : ℝ ↦ x ^ P.κ) (P.κ * ρ ^ (P.κ - 1)) ρ :=
    Real.hasDerivAt_rpow_const (p := P.κ) (Or.inl hρ_pos.ne')
  have h_inv2 : HasDerivAt (fun x : ℝ ↦ (x ^ P.κ)⁻¹)
      (-(P.κ * ρ ^ (P.κ - 1)) / (ρ ^ P.κ) ^ 2) ρ :=
    h_pow2.inv (Real.rpow_pos_of_pos hρ_pos P.κ).ne'
  have h_term2 : HasDerivAt (fun x : ℝ ↦ P.B / x ^ P.κ)
      (-(P.κ * P.B / ρ ^ (P.κ + 1))) ρ := by
    refine hasDerivAt_congr_eq (h_inv2.const_mul P.B)
      (fun x ↦ (div_eq_mul_inv P.B (x ^ P.κ)).symm) ?_
    have h1 : (ρ ^ P.κ) ^ 2 = ρ ^ (P.κ * 2) := by
      rw [← Real.rpow_natCast (ρ ^ P.κ) 2, ← Real.rpow_mul hρ_pos.le]; norm_cast
    have h2 : ρ ^ (P.κ + 1) * ρ ^ (P.κ - 1) = ρ ^ (P.κ * 2) := by
      rw [← Real.rpow_add hρ_pos]; ring_nf
    rw [h1]
    have hne : ρ ^ (P.κ * 2) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have hne' : ρ ^ (P.κ + 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    field_simp [hne, hne']
    calc
      -(P.B * P.κ * ρ ^ (P.κ - 1) * ρ ^ (P.κ + 1))
          = -(P.B * P.κ * (ρ ^ (P.κ + 1) * ρ ^ (P.κ - 1))) := by ring
      _ = -(P.B * P.κ * ρ ^ (P.κ * 2)) := by rw [h2]
  exact hasDerivAt_congr_eq (h_term1.sub h_term2)
    (fun _ ↦ rfl) (by simp only [chaplyginPressureDeriv, sub_neg_eq_add])

theorem deriv_chaplyginPressure (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    deriv (chaplyginPressure P) ρ = chaplyginPressureDeriv P ρ :=
  (hasDerivAt_chaplyginPressure P hρ_pos hρ_lt).deriv

/-- Exact second derivative of $p(\varrho)$ on $(0, 1/a)$. -/
theorem hasDerivAt_chaplyginPressureDeriv (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    HasDerivAt (chaplyginPressureDeriv P) (chaplyginPressureSecondDeriv P ρ) ρ := by
  have h1m : 0 < 1 - P.a * ρ := sub_pos.mpr hρ_lt
  have h1m_ne : 1 - P.a * ρ ≠ 0 := h1m.ne'
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ P.Γ * P.A * x ^ (P.Γ - 1))
      (P.Γ * P.A * ((P.Γ - 1) * ρ ^ (P.Γ - 2))) ρ :=
    hasDerivAt_congr_eq
      ((Real.hasDerivAt_rpow_const (p := P.Γ - 1) (Or.inl hρ_ne)).const_mul (P.Γ * P.A))
      (fun _ ↦ rfl) (by ring_nf)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - P.a * x) ^ (P.Γ + 1))
      ((-P.a) * ((P.Γ + 1) * (1 - P.a * ρ) ^ P.Γ)) ρ := by
    refine hasDerivAt_congr_eq
      ((Real.hasDerivAt_rpow_const (p := P.Γ + 1) (Or.inl h1m_ne)).scomp ρ
        (hasDerivAt_one_sub_mul P.a ρ))
      (fun _ ↦ rfl) ?_
    simp only [smul_eq_mul]
    ring_nf
  have h_term1 : HasDerivAt (fun x : ℝ ↦ P.Γ * P.A * x ^ (P.Γ - 1) / (1 - P.a * x) ^ (P.Γ + 1))
      (P.Γ * P.A * ρ ^ (P.Γ - 2) * ((P.Γ - 1) + 2 * P.a * ρ) / (1 - P.a * ρ) ^ (P.Γ + 2)) ρ := by
    refine hasDerivAt_congr_eq (hd1.div hd2 (Real.rpow_pos_of_pos h1m (P.Γ + 1)).ne')
      (fun _ ↦ rfl) ?_
    have hρ_split : ρ ^ (P.Γ - 1) = ρ ^ (P.Γ - 2) * ρ := by
      rw [← Real.rpow_add_one hρ_ne]; ring_nf
    have h1m_split : (1 - P.a * ρ) ^ (P.Γ + 1) = (1 - P.a * ρ) ^ P.Γ * (1 - P.a * ρ) :=
      Real.rpow_add_one h1m_ne P.Γ
    have h1m_split2 : (1 - P.a * ρ) ^ (P.Γ + 2) = (1 - P.a * ρ) ^ P.Γ * (1 - P.a * ρ) ^ 2 := by
      rw [show P.Γ + 2 = P.Γ + (2 : ℝ) by ring, Real.rpow_add h1m]
      norm_cast
    rw [hρ_split, h1m_split, h1m_split2]
    have hneG : (1 - P.a * ρ) ^ P.Γ ≠ 0 := (Real.rpow_pos_of_pos h1m P.Γ).ne'
    field_simp [h1m_ne, hneG]
    ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ (P.κ + 1)) ((P.κ + 1) * ρ ^ P.κ) ρ :=
    hasDerivAt_congr_eq (Real.hasDerivAt_rpow_const (p := P.κ + 1) (Or.inl hρ_ne))
      (fun _ ↦ rfl) (by ring_nf)
  have h_inv3 : HasDerivAt (fun x : ℝ ↦ (x ^ (P.κ + 1))⁻¹)
      (-((P.κ + 1) * ρ ^ P.κ) / (ρ ^ (P.κ + 1)) ^ 2) ρ :=
    hd3.inv (Real.rpow_pos_of_pos hρ_pos (P.κ + 1)).ne'
  have h_term2 : HasDerivAt (fun x : ℝ ↦ P.κ * P.B / x ^ (P.κ + 1))
      (-(P.κ * (P.κ + 1) * P.B / ρ ^ (P.κ + 2))) ρ := by
    refine hasDerivAt_congr_eq
      (h_inv3.const_mul (P.κ * P.B)) (fun x ↦ (div_eq_mul_inv (P.κ * P.B) (x ^ (P.κ + 1))).symm) ?_
    have h1 : (ρ ^ (P.κ + 1)) ^ 2 = ρ ^ ((P.κ + 1) * 2) := by
      rw [← Real.rpow_natCast (ρ ^ (P.κ + 1)) 2, ← Real.rpow_mul hρ_pos.le]; norm_cast
    have h2 : ρ ^ (P.κ + 2) * ρ ^ P.κ = ρ ^ ((P.κ + 1) * 2) := by
      rw [← Real.rpow_add hρ_pos]; ring_nf
    rw [h1]
    have hne1 : ρ ^ ((P.κ + 1) * 2) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have hne2 : ρ ^ (P.κ + 2) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    field_simp [hne1, hne2]
    calc
      -(P.κ * P.B * (P.κ + 1) * ρ ^ P.κ * ρ ^ (P.κ + 2))
          = -(P.κ * P.B * (P.κ + 1) * (ρ ^ (P.κ + 2) * ρ ^ P.κ)) := by ring
      _ = -(P.κ * P.B * (P.κ + 1) * ρ ^ ((P.κ + 1) * 2)) := by rw [h2]
  exact hasDerivAt_congr_eq (h_term1.add h_term2)
    (fun _ ↦ rfl) (by simp only [chaplyginPressureSecondDeriv, sub_eq_add_neg])

/-- Strict positivity $p'(\varrho) > 0$ on $(0, 1/a)$. -/
theorem chaplyginPressureDeriv_pos (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    0 < chaplyginPressureDeriv P ρ := by
  have h1m : 0 < 1 - P.a * ρ := sub_pos.mpr hρ_lt
  have ht1 : 0 < P.Γ * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 1) :=
    div_pos (mul_pos (mul_pos P.hΓ_pos P.hA) (Real.rpow_pos_of_pos hρ_pos _))
      (Real.rpow_pos_of_pos h1m _)
  have ht2 : 0 < P.κ * P.B / ρ ^ (P.κ + 1) :=
    div_pos (mul_pos P.hκ_pos P.hB) (Real.rpow_pos_of_pos hρ_pos _)
  rw [chaplyginPressureDeriv_def]
  exact add_pos ht1 ht2

/-- Continuity of $p(\varrho)$ on $(0, 1/a)$. -/
theorem continuousOn_chaplyginPressure (P : ModelParams) :
    ContinuousOn (chaplyginPressure P) (Ioo 0 (1 / P.a)) := fun _ hρ ↦
  (hasDerivAt_chaplyginPressure P hρ.1 ((P.lt_inv_a_iff).mp hρ.2)).continuousAt.continuousWithinAt

/-- Strict monotonicity of $p(\varrho)$ on $(0, 1/a)$. -/
theorem strictMonoOn_chaplyginPressure (P : ModelParams) :
    StrictMonoOn (chaplyginPressure P) (Ioo 0 (1 / P.a)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have h1m₁ : 0 < 1 - P.a * ρ₁ := sub_pos.mpr ((P.lt_inv_a_iff).mp hρ₁.2)
  have h1m₂ : 0 < 1 - P.a * ρ₂ := sub_pos.mpr ((P.lt_inv_a_iff).mp hρ₂.2)
  have hq_lt : ρ₁ / (1 - P.a * ρ₁) < ρ₂ / (1 - P.a * ρ₂) := by
    rw [div_lt_div_iff₀ h1m₁ h1m₂]
    nlinarith [P.ha]
  have ht1 : P.A * (ρ₁ / (1 - P.a * ρ₁)) ^ P.Γ < P.A * (ρ₂ / (1 - P.a * ρ₂)) ^ P.Γ :=
    mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (div_nonneg hρ₁.1.le h1m₁.le) hq_lt P.hΓ_pos) P.hA
  have hk_lt : ρ₁ ^ P.κ < ρ₂ ^ P.κ := Real.rpow_lt_rpow hρ₁.1.le hlt P.hκ_pos
  have ht2 : P.B / ρ₂ ^ P.κ < P.B / ρ₁ ^ P.κ :=
    div_lt_div_of_pos_left P.hB (Real.rpow_pos_of_pos hρ₁.1 P.κ) hk_lt
  simp only [chaplyginPressure_def]
  linarith

/-- Asymptotic limit $\lim_{\varrho \to 0^+} p(\varrho) = -\infty$. -/
theorem tendsto_chaplyginPressure_zero_atBot (P : ModelParams) :
    Tendsto (chaplyginPressure P) (𝓝[>] 0) atBot := by
  have h_inv : Tendsto (fun ρ : ℝ ↦ ρ ^ (-P.κ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr P.hκ_pos)
  have h_term2 : Tendsto (fun ρ : ℝ ↦ P.B / ρ ^ P.κ) (𝓝[>] 0) atTop := by
    refine (h_inv.const_mul_atTop P.hB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [div_eq_mul_inv, Real.rpow_neg hρ.le]
  have h_quot : Tendsto (fun ρ : ℝ ↦ ρ / (1 - P.a * ρ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ ρ / (1 - P.a * ρ)) 0 :=
      continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h_term1 : Tendsto (fun ρ : ℝ ↦ P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 P.Γ (Or.inr P.hΓ_pos.le)).tendsto.comp h_quot
    have hpow : Tendsto (fun ρ : ℝ ↦ (ρ / (1 - P.a * ρ)) ^ P.Γ) (𝓝[>] 0) (𝓝 0) := by
      change Tendsto ((fun x : ℝ ↦ x ^ P.Γ) ∘ (fun ρ : ℝ ↦ ρ / (1 - P.a * ρ))) (𝓝[>] 0) (𝓝 0)
      simpa [Real.zero_rpow P.hΓ_pos.ne'] using hc
    simpa using hpow.const_mul P.A
  have h_neg : Tendsto (fun ρ : ℝ ↦ -(P.B / ρ ^ P.κ)) (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [tendsto_atTop.1 h_term2 (-b)] with ρ hρ
    linarith
  exact (Filter.Tendsto.add_atBot h_term1 h_neg).congr fun ρ ↦
    (sub_eq_add_neg (P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ) (P.B / ρ ^ P.κ)).symm

/-- Asymptotic limit $\lim_{\varrho \to (1/a)^-} p(\varrho) = +\infty$. -/
theorem tendsto_chaplyginPressure_inv_a_atTop (P : ModelParams) :
    Tendsto (chaplyginPressure P) (𝓝[<] (1 / P.a)) atTop := by
  have h_lin : Tendsto (fun ρ : ℝ ↦ 1 - P.a * ρ) (𝓝[<] (1 / P.a)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ρ : ℝ ↦ 1 - P.a * ρ) (1 / P.a) :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      have hval : 1 - P.a * (1 / P.a) = 0 := by field_simp [P.ha.ne']; ring
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 / P.a)))
      rwa [hval] at ht
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1 / P.a)
      exact sub_pos.mpr ((P.lt_inv_a_iff).mp hρ)
  have h_inv : Tendsto (fun ρ : ℝ ↦ (1 - P.a * ρ)⁻¹) (𝓝[<] (1 / P.a)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h_lin
  have h_quot : Tendsto (fun ρ : ℝ ↦ ρ / (1 - P.a * ρ)) (𝓝[<] (1 / P.a)) atTop := by
    have h_id : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[<] (1 / P.a)) (𝓝 (1 / P.a)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop P.inv_a_pos h_id h_inv
  have h_term1 : Tendsto (fun ρ : ℝ ↦ P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ) (𝓝[<] (1 / P.a)) atTop :=
    ((tendsto_rpow_atTop P.hΓ_pos).comp h_quot).const_mul_atTop P.hA
  have h_term2 : Tendsto (fun ρ : ℝ ↦ P.B / ρ ^ P.κ) (𝓝[<] (1 / P.a))
      (𝓝 (P.B / (1 / P.a) ^ P.κ)) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ P.B / ρ ^ P.κ) (1 / P.a) :=
      continuousAt_const.div (Real.continuousAt_rpow_const (1 / P.a) P.κ (Or.inl P.inv_a_pos.ne'))
        (Real.rpow_pos_of_pos P.inv_a_pos P.κ).ne'
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.atTop_add h_term1 h_term2.neg).congr fun ρ ↦
    (sub_eq_add_neg (P.A * (ρ / (1 - P.a * ρ)) ^ P.Γ) (P.B / ρ ^ P.κ)).symm

end EquationOfState

/-! ### 3. Quasilinear Jacobian Matrix, Eigenvalues, and Eigenvectors -/

section Eigenstructure

/-- Quasilinear Jacobian matrix $B(\varrho, \upsilon) = \begin{bmatrix} \upsilon & \varrho \\
0 & \upsilon - \varrho p'(\varrho) \end{bmatrix}$ from `\eqref{p5}` and `\eqref{p2.5}`. -/
def awRascleJacobian (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v
    | 0, 1 => ρ
    | 1, 0 => 0
    | 1, 1 => v - ρ * chaplyginPressureDeriv P ρ

theorem awRascleJacobian_def (P : ModelParams) (ρ v : ℝ) :
    awRascleJacobian P ρ v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => v
      | 0, 1 => ρ
      | 1, 0 => 0
      | 1, 1 => v - ρ * chaplyginPressureDeriv P ρ := rfl

@[simp]
theorem awRascleJacobian_zero_zero (P : ModelParams) (ρ v : ℝ) :
    awRascleJacobian P ρ v 0 0 = v := rfl

@[simp]
theorem awRascleJacobian_zero_one (P : ModelParams) (ρ v : ℝ) :
    awRascleJacobian P ρ v 0 1 = ρ := rfl

@[simp]
theorem awRascleJacobian_one_zero (P : ModelParams) (ρ v : ℝ) :
    awRascleJacobian P ρ v 1 0 = 0 := rfl

@[simp]
theorem awRascleJacobian_one_one (P : ModelParams) (ρ v : ℝ) :
    awRascleJacobian P ρ v 1 1 = v - ρ * chaplyginPressureDeriv P ρ := rfl

/-- First characteristic speed $\lambda_1(\varrho, \upsilon) = \upsilon - \varrho p'(\varrho)$. -/
def charSpeedOne (P : ModelParams) (ρ v : ℝ) : ℝ :=
  v - ρ * chaplyginPressureDeriv P ρ

theorem charSpeedOne_def (P : ModelParams) (ρ v : ℝ) :
    charSpeedOne P ρ v = v - ρ * chaplyginPressureDeriv P ρ := rfl

/-- Second characteristic speed $\lambda_2(\varrho, \upsilon) = \upsilon$. -/
def charSpeedTwo (v : ℝ) : ℝ := v

theorem charSpeedTwo_def (v : ℝ) : charSpeedTwo v = v := rfl

/-- Strict hyperbolicity $\lambda_1(\varrho, \upsilon) < \lambda_2(\varrho, \upsilon)$ on
$(0, 1/a)$. -/
theorem charSpeedOne_lt_charSpeedTwo (P : ModelParams) {ρ : ℝ} (v : ℝ)
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    charSpeedOne P ρ v < charSpeedTwo v := by
  rw [charSpeedOne_def, charSpeedTwo_def]
  linarith [mul_pos hρ_pos (chaplyginPressureDeriv_pos P hρ_pos hρ_lt)]

/-- First right eigenvector $\vec{r}_1(\varrho) = (1, -p'(\varrho))^T$. -/
def rightEigvecOne (P : ModelParams) (ρ : ℝ) : Fin 2 → ℝ :=
  ![1, -chaplyginPressureDeriv P ρ]

theorem rightEigvecOne_def (P : ModelParams) (ρ : ℝ) :
    rightEigvecOne P ρ = ![1, -chaplyginPressureDeriv P ρ] := rfl

/-- Second right eigenvector $\vec{r}_2 = (1, 0)^T$. -/
def rightEigvecTwo : Fin 2 → ℝ := ![1, 0]

theorem rightEigvecTwo_def : rightEigvecTwo = ![1, 0] := rfl

/-- Eigenvalue equation $B(\varrho, \upsilon)\vec{r}_1 = \lambda_1 \vec{r}_1$. -/
theorem awRascleJacobian_mulVec_rightEigvecOne (P : ModelParams) (ρ v : ℝ) :
    (awRascleJacobian P ρ v).mulVec (rightEigvecOne P ρ) =
      charSpeedOne P ρ v • rightEigvecOne P ρ := by
  ext i
  fin_cases i <;>
    simp [awRascleJacobian, rightEigvecOne, charSpeedOne, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  ring

/-- Eigenvalue equation $B(\varrho, \upsilon)\vec{r}_2 = \lambda_2 \vec{r}_2$. -/
theorem awRascleJacobian_mulVec_rightEigvecTwo (P : ModelParams) (ρ v : ℝ) :
    (awRascleJacobian P ρ v).mulVec rightEigvecTwo =
      charSpeedTwo v • rightEigvecTwo := by
  ext i
  fin_cases i <;> simp [awRascleJacobian, rightEigvecTwo, charSpeedTwo, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Linear degeneracy $\nabla \lambda_2 \cdot \vec{r}_2 = 0$ of the second characteristic field
at every state $(\varrho, \upsilon)$. -/
theorem linear_degeneracy_two (v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ charSpeedTwo (v + s * rightEigvecTwo 1)) 0 0 := by
  simpa [charSpeedTwo, rightEigvecTwo] using hasDerivAt_const (0 : ℝ) v

/-- Directional derivative identity $\nabla \lambda_1 \cdot \vec{r}_1 =
-\frac{(\Gamma^2 + \Gamma) A \varrho^{\Gamma - 1}}{(1 - a\varrho)^{\Gamma + 2}} +
\frac{(\kappa^2 - \kappa) B}{\varrho^{\kappa + 1}}$. -/
theorem directional_deriv_charSpeedOne_eq (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    -(chaplyginPressureDeriv P ρ + ρ * chaplyginPressureSecondDeriv P ρ) -
        chaplyginPressureDeriv P ρ =
      -((P.Γ ^ 2 + P.Γ) * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 2)) +
        (P.κ ^ 2 - P.κ) * P.B / ρ ^ (P.κ + 1) := by
  have h1m : 0 < 1 - P.a * ρ := sub_pos.mpr hρ_lt
  have h1m_ne : 1 - P.a * ρ ≠ 0 := h1m.ne'
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ1 : ρ * ρ ^ (P.Γ - 2) = ρ ^ (P.Γ - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hρ_ne]; ring_nf
  have hρ2 : ρ * ρ ^ (P.κ + 1) = ρ ^ (P.κ + 2) := by
    rw [mul_comm, ← Real.rpow_add_one hρ_ne]; ring_nf
  have h1m1 : (1 - P.a * ρ) ^ (P.Γ + 2) = (1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ) := by
    rw [show P.Γ + 2 = (P.Γ + 1) + 1 by ring]
    exact Real.rpow_add_one h1m_ne (P.Γ + 1)
  have hneG : (1 - P.a * ρ) ^ (P.Γ + 1) ≠ 0 := (Real.rpow_pos_of_pos h1m _).ne'
  have hneK : ρ ^ (P.κ + 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
  have hterm1 : ρ * (P.Γ * P.A * ρ ^ (P.Γ - 2) * ((P.Γ - 1) + 2 * P.a * ρ) /
      ((1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ))) =
      P.Γ * P.A * ρ ^ (P.Γ - 1) * ((P.Γ - 1) + 2 * P.a * ρ) /
      ((1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ)) := by
    calc
      ρ * (P.Γ * P.A * ρ ^ (P.Γ - 2) * ((P.Γ - 1) + 2 * P.a * ρ) /
          ((1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ)))
          = P.Γ * P.A * (ρ * ρ ^ (P.Γ - 2)) * ((P.Γ - 1) + 2 * P.a * ρ) /
            ((1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ)) := by ring
      _ = P.Γ * P.A * ρ ^ (P.Γ - 1) * ((P.Γ - 1) + 2 * P.a * ρ) /
          ((1 - P.a * ρ) ^ (P.Γ + 1) * (1 - P.a * ρ)) := by rw [hρ1]
  have hterm2 : ρ * (P.κ * (P.κ + 1) * P.B / ρ ^ (P.κ + 2)) =
      P.κ * (P.κ + 1) * P.B / ρ ^ (P.κ + 1) := by
    rw [← hρ2]
    field_simp [hρ_ne, hneK]
  simp only [chaplyginPressureDeriv, chaplyginPressureSecondDeriv]
  rw [h1m1, mul_sub, hterm1, hterm2]
  field_simp [h1m_ne, hρ_ne, hneG, hneK]
  ring

/-- Genuine nonlinearity $\nabla \lambda_1 \cdot \vec{r}_1 < 0$ on $(0, 1/a)$. -/
theorem genuine_nonlinearity_one (P : ModelParams) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    -(chaplyginPressureDeriv P ρ + ρ * chaplyginPressureSecondDeriv P ρ) -
        chaplyginPressureDeriv P ρ < 0 := by
  rw [directional_deriv_charSpeedOne_eq P hρ_pos hρ_lt]
  have h1m : 0 < 1 - P.a * ρ := sub_pos.mpr hρ_lt
  have h1 : 0 < (P.Γ ^ 2 + P.Γ) * P.A * ρ ^ (P.Γ - 1) / (1 - P.a * ρ) ^ (P.Γ + 2) :=
    div_pos (mul_pos (mul_pos (by nlinarith [P.hΓ_pos]) P.hA) (Real.rpow_pos_of_pos hρ_pos _))
      (Real.rpow_pos_of_pos h1m _)
  have h2 : (P.κ ^ 2 - P.κ) * P.B / ρ ^ (P.κ + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [P.hκ_lo, P.hκ_hi]) P.hB.le) (Real.rpow_pos_of_pos hρ_pos _).le
  linarith

end Eigenstructure

end Papers.arxiv_2406_12318
