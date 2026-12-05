module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16483.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytical Methods and Moore's Perturbation Series (Linearly Varying Length)

This module formalizes Section 3 (`\label{sec:analytical_methods}`, `main.tex:123-235`) of
`arXiv:2408.16483`:

1. **Subsection 3.1 (`\label{sec:linear_l}`, `main.tex:129-134`)**: Linearly moving boundary
   $L(t) = L_0 + v t$, the static transformation $R(\xi) = \xi / L_0$ for $v = 0$, the auxiliary
   difference equation $(1 - v) \varphi(z + 1) - (1 + v) \varphi(z) = 2 L_0$ solved by
   $\varphi(z) = -L_0 / v + s ((1 + v) / (1 - v))^z$, and the exact logarithmic conformal
   transformation
   $$R(\xi) = 2 \frac{\ln |1 + (v / L_0) \xi|}{\ln ((1 + v) / (1 - v))}.$$
2. **Subsection 3.2 (`\label{sec:inverse_method}`, `main.tex:136-160`)**: The inverse method ODE
   $$\dot{L}(t) = \frac{R'(t - L(t)) - R'(t + L(t))}{R'(t - L(t)) + R'(t + L(t))}$$
   and the exact benchmark pair in Table 1 (`\label{tab:boundary_conditions}`, `main.tex:156`):
   $$L(t) = \frac{1}{k}
     \mathrm{arsinh}\!\left(\frac{1}{A} \mathrm{sech}(k(t - \xi_0))\right),
     \qquad R(\xi) = A \sinh(k(\xi - \xi_0)).$$
3. **Subsection 3.3 & 3.3.1 (`main.tex:161-235`)**: Moore's perturbation ansatz, the PDE
constraint, Moore's recursive
   differential sequence $\gamma_\ell$, and the complete
   inductive and analytic solution for $L(t) = L_0 + v t$, including Kaluza's identity, sign and
   boundedness of $c_\ell$, convergence of the Moore series to the exact logarithmic conformal
   transformation for $|v| < 1$, and convergence of the truncated boundary difference to $2$.
-/

public section

namespace Papers.arxiv_2408_16483

open Real MeasureTheory Set Filter Topology
open scoped BigOperators

/-! ### 1. Subsection 3.1: Linearly Moving Boundary -/

/-- Linearly moving boundary length $L(t) = L_0 + v t$ (`main.tex:130`). -/
noncomputable def linearLength (L₀ v t : ℝ) : ℝ :=
  L₀ + v * t

lemma linearLength_def (L₀ v t : ℝ) :
    linearLength L₀ v t = L₀ + v * t := by
  rfl

@[simp]
lemma linearLength_zero_vel (L₀ t : ℝ) :
    linearLength L₀ 0 t = L₀ := by
  simp [linearLength_def]

@[simp]
lemma linearLength_zero_time (L₀ v : ℝ) :
    linearLength L₀ v 0 = L₀ := by
  simp [linearLength_def]

/-- Static boundary conformal transformation $R(\xi) = \xi / L_0$ for $v = 0$ (`main.tex:130`). -/
noncomputable def staticLinearR (L₀ ξ : ℝ) : ℝ :=
  ξ / L₀

lemma staticLinearR_def (L₀ ξ : ℝ) :
    staticLinearR L₀ ξ = ξ / L₀ := by
  rfl

/-- For $v = 0$ and $L_0 \ne 0$, $R(\xi) = \xi / L_0$ satisfies the conformal boundary condition
$R(t + L_0) - R(t - L_0) = 2$ (`main.tex:130`). -/
theorem staticLinearR_satisfiesRCondition {L₀ : ℝ} (hL₀ : L₀ ≠ 0) :
    SatisfiesRCondition (staticLinearR L₀) (linearLength L₀ 0) := by
  rw [satisfiesRCondition_iff]
  intro t
  simp only [staticLinearR_def, linearLength_def, zero_mul, add_zero]
  field_simp [hL₀]
  ring

/-- Auxiliary transformation $\varphi(z) = -\frac{L_0}{v} + s \left(\frac{1 + v}{1 - v}\right)^z$
used to linearize the difference equation $t - L_0 - v t = \varphi(z)$,
$t + L_0 + v t = \varphi(z + 1)$ (`main.tex:130`). -/
noncomputable def linearAuxPhi (L₀ v s z : ℝ) : ℝ :=
  -L₀ / v + s * ((1 + v) / (1 - v)) ^ z

lemma linearAuxPhi_def (L₀ v s z : ℝ) :
    linearAuxPhi L₀ v s z = -L₀ / v + s * ((1 + v) / (1 - v)) ^ z := by
  rfl

/-- For $v \ne 0$ and $|v| < 1$, the auxiliary transformation $\varphi(z)$ satisfies the difference
equation $(1 - v) \varphi(z + 1) - (1 + v) \varphi(z) = 2 L_0$ (`main.tex:130`). -/
theorem linearAuxPhi_difference_eq {L₀ v : ℝ} (hv : v ≠ 0) (hv1 : |v| < 1) (s z : ℝ) :
    (1 - v) * linearAuxPhi L₀ v s (z + 1) - (1 + v) * linearAuxPhi L₀ v s z = 2 * L₀ := by
  have hv_bounds : -1 < v ∧ v < 1 := abs_lt.mp hv1
  have h1v_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have h1mv_ne : 1 - v ≠ 0 := ne_of_gt h1mv_pos
  have hratio_pos : 0 < (1 + v) / (1 - v) := div_pos h1v_pos h1mv_pos
  rw [linearAuxPhi_def, linearAuxPhi_def, Real.rpow_add hratio_pos z 1, Real.rpow_one]
  field_simp [hv, h1mv_ne]
  ring

/-- Exact conformal transformation $R(\xi)$ for the linearly moving boundary $L(t) = L_0 + v t$
(`\label{eq:linear_L}`, `main.tex:132`):
$$R(\xi) = 2 \frac{\ln \left|1 + \frac{v}{L_0} \xi\right|}{\ln \left(\frac{1 + v}{1 - v}\right)}.$$
-/
noncomputable def linearConformalR (L₀ v ξ : ℝ) : ℝ :=
  2 * Real.log |1 + (v / L₀) * ξ| / Real.log ((1 + v) / (1 - v))

lemma linearConformalR_def (L₀ v ξ : ℝ) :
    linearConformalR L₀ v ξ =
      2 * Real.log |1 + (v / L₀) * ξ| / Real.log ((1 + v) / (1 - v)) := by
  rfl

/-- For $L_0 \ne 0$, $v \ne 0$, $|v| < 1$, and $1 + (v / L_0) t \ne 0$, the logarithmic conformal
transformation `linearConformalR` satisfies the exact boundary difference equation
$R(t + L(t)) - R(t - L(t)) = 2$ (`\label{eq:linear_L}`, `main.tex:130-133`). -/
theorem linearConformalR_boundary_eq {L₀ v t : ℝ} (hL₀ : L₀ ≠ 0) (hv : v ≠ 0) (hv1 : |v| < 1)
    (ht : 1 + (v / L₀) * t ≠ 0) :
    linearConformalR L₀ v (t + linearLength L₀ v t) -
      linearConformalR L₀ v (t - linearLength L₀ v t) = 2 := by
  have hv_bounds : -1 < v ∧ v < 1 := abs_lt.mp hv1
  have h1v_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hplus_fac : 1 + (v / L₀) * (t + linearLength L₀ v t) =
      (1 + v) * (1 + (v / L₀) * t) := by
    rw [linearLength_def]
    field_simp [hL₀]
    ring
  have hminus_fac : 1 + (v / L₀) * (t - linearLength L₀ v t) =
      (1 - v) * (1 + (v / L₀) * t) := by
    rw [linearLength_def]
    field_simp [hL₀]
    ring
  have habs_t : |1 + (v / L₀) * t| ≠ 0 := abs_ne_zero.mpr ht
  have habs_plus : |1 + (v / L₀) * (t + linearLength L₀ v t)| =
      (1 + v) * |1 + (v / L₀) * t| := by
    rw [hplus_fac, abs_mul, abs_of_pos h1v_pos]
  have habs_minus : |1 + (v / L₀) * (t - linearLength L₀ v t)| =
      (1 - v) * |1 + (v / L₀) * t| := by
    rw [hminus_fac, abs_mul, abs_of_pos h1mv_pos]
  have hlog_ne : Real.log ((1 + v) / (1 - v)) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one (div_pos h1v_pos h1mv_pos)
    intro hEq
    have h1 : 1 + v = 1 - v := (div_eq_one_iff_eq (ne_of_gt h1mv_pos)).mp hEq
    exact hv (by linarith)
  rw [linearConformalR_def, linearConformalR_def, habs_plus, habs_minus]
  rw [Real.log_mul (ne_of_gt h1v_pos) habs_t, Real.log_mul (ne_of_gt h1mv_pos) habs_t]
  have hdiff :
      2 * (Real.log (1 + v) + Real.log |1 + (v / L₀) * t|) / Real.log ((1 + v) / (1 - v)) -
        2 * (Real.log (1 - v) + Real.log |1 + (v / L₀) * t|) / Real.log ((1 + v) / (1 - v)) =
      2 * (Real.log (1 + v) - Real.log (1 - v)) / Real.log ((1 + v) / (1 - v)) := by
    ring
  rw [hdiff, ← Real.log_div (ne_of_gt h1v_pos) (ne_of_gt h1mv_pos),
    mul_div_cancel_right₀ 2 hlog_ne]

/-- `linearConformalR` satisfies `SatisfiesRConditionOn` on the domain
$\{t \in \mathbb{R} \mid 1 + (v / L_0) t \ne 0\}$. -/
theorem linearConformalR_satisfiesRConditionOn {L₀ v : ℝ} (hL₀ : L₀ ≠ 0) (hv : v ≠ 0)
    (hv1 : |v| < 1) :
    SatisfiesRConditionOn (linearConformalR L₀ v) (linearLength L₀ v)
      {t : ℝ | 1 + (v / L₀) * t ≠ 0} := by
  rw [satisfiesRConditionOn_iff]
  intro t ht
  exact linearConformalR_boundary_eq hL₀ hv hv1 ht

/-- For $L_0 > 0$ and $0 < v < 1$, `linearConformalR L₀ v` is strictly increasing on
$(-L_0 / v, \infty)$. -/
theorem linearConformalR_strictMonoOn {L₀ v : ℝ} (hL₀ : 0 < L₀) (hv0 : 0 < v) (hv1 : v < 1) :
    StrictMonoOn (linearConformalR L₀ v) (Ioi (-L₀ / v)) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1mv_pos : 0 < 1 - v := by linarith
  have hratio_gt_one : 1 < (1 + v) / (1 - v) := by
    rw [one_lt_div h1mv_pos]
    linarith
  have hlog_pos : 0 < Real.log ((1 + v) / (1 - v)) := Real.log_pos hratio_gt_one
  have harg1 : 0 < 1 + (v / L₀) * ξ₁ := by
    have hgt : -L₀ / v < ξ₁ := hξ₁
    have hmul : (v / L₀) * (-L₀ / v) < (v / L₀) * ξ₁ :=
      mul_lt_mul_of_pos_left hgt (div_pos hv0 hL₀)
    have hcancel : (v / L₀) * (-L₀ / v) = -1 := by
      field_simp [ne_of_gt hL₀, ne_of_gt hv0]
    linarith
  have harg_lt : 1 + (v / L₀) * ξ₁ < 1 + (v / L₀) * ξ₂ := by
    have hmul : (v / L₀) * ξ₁ < (v / L₀) * ξ₂ :=
      mul_lt_mul_of_pos_left hlt (div_pos hv0 hL₀)
    linarith
  have harg2 : 0 < 1 + (v / L₀) * ξ₂ := lt_trans harg1 harg_lt
  rw [linearConformalR_def, linearConformalR_def, abs_of_pos harg1, abs_of_pos harg2]
  have hlog_lt : Real.log (1 + (v / L₀) * ξ₁) < Real.log (1 + (v / L₀) * ξ₂) :=
    Real.log_lt_log harg1 harg_lt
  exact div_lt_div_of_pos_right (by linarith) hlog_pos

/-- For $L_0 > 0$ and $-1 < v < 0$, `linearConformalR L₀ v` is strictly increasing on
$(-\infty, -L_0 / v)$. -/
theorem linearConformalR_strictMonoOn_neg {L₀ v : ℝ} (hL₀ : 0 < L₀) (hv1 : -1 < v) (hv0 : v < 0) :
    StrictMonoOn (linearConformalR L₀ v) (Iio (-L₀ / v)) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1pv_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hratio_pos : 0 < (1 + v) / (1 - v) := div_pos h1pv_pos h1mv_pos
  have hratio_lt_one : (1 + v) / (1 - v) < 1 := by
    rw [div_lt_one h1mv_pos]
    linarith
  have hlog_neg : Real.log ((1 + v) / (1 - v)) < 0 := Real.log_neg hratio_pos hratio_lt_one
  have hvL_neg : v / L₀ < 0 := div_neg_of_neg_of_pos hv0 hL₀
  have harg2 : 0 < 1 + (v / L₀) * ξ₂ := by
    have hlt2 : ξ₂ < -L₀ / v := hξ₂
    have hmul : (v / L₀) * (-L₀ / v) < (v / L₀) * ξ₂ :=
      mul_lt_mul_of_neg_left hlt2 hvL_neg
    have hcancel : (v / L₀) * (-L₀ / v) = -1 := by
      field_simp [ne_of_gt hL₀, ne_of_lt hv0]
    linarith
  have harg_gt : 1 + (v / L₀) * ξ₂ < 1 + (v / L₀) * ξ₁ := by
    have hmul : (v / L₀) * ξ₂ < (v / L₀) * ξ₁ :=
      mul_lt_mul_of_neg_left hlt hvL_neg
    linarith
  have harg1 : 0 < 1 + (v / L₀) * ξ₁ := lt_trans harg2 harg_gt
  rw [linearConformalR_def, linearConformalR_def, abs_of_pos harg1, abs_of_pos harg2]
  have hlog_gt : Real.log (1 + (v / L₀) * ξ₂) < Real.log (1 + (v / L₀) * ξ₁) :=
    Real.log_lt_log harg2 harg_gt
  rw [div_eq_mul_inv (2 * _), div_eq_mul_inv (2 * _)]
  exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr hlog_neg)

/-! ### 2. Subsection 3.2: The Inverse Method and Table 1 -/

/-- The right-hand side of the inverse-method differential equation
$\dot{L}(t) = \frac{R'(t - L) - R'(t + L)}{R'(t - L) + R'(t + L)}$
(`\label{eq:inverse_method_differential}`, `main.tex:140-142`). -/
noncomputable def inverseMethodVelocity (R : ℝ → ℝ) (L t : ℝ) : ℝ :=
  (deriv R (t - L) - deriv R (t + L)) / (deriv R (t - L) + deriv R (t + L))

lemma inverseMethodVelocity_def (R : ℝ → ℝ) (L t : ℝ) :
    inverseMethodVelocity R L t =
      (deriv R (t - L) - deriv R (t + L)) / (deriv R (t - L) + deriv R (t + L)) := by
  rfl

/-- Differentiating the conformal boundary condition $R(t + L(t)) - R(t - L(t)) = 2$ yields the
inverse-method differential equation (`\label{eq:inverse_method_differential}`, `main.tex:140-143`):
$$\dot{L}(t) = \frac{R'(t - L(t)) - R'(t + L(t))}{R'(t - L(t)) + R'(t + L(t))}.$$ -/
theorem deriv_length_eq_inverseMethodVelocity {R L : ℝ → ℝ} {t : ℝ}
    (hR : Differentiable ℝ R) (hL : DifferentiableAt ℝ L t)
    (hBC : ∀ s : ℝ, R (s + L s) - R (s - L s) = 2)
    (hdenom : deriv R (t - L t) + deriv R (t + L t) ≠ 0) :
    deriv L t = inverseMethodVelocity R (L t) t := by
  have hplus : HasDerivAt (fun s ↦ R (s + L s))
      (deriv R (t + L t) * (1 + deriv L t)) t := by
    exact (hR (t + L t)).hasDerivAt.comp t ((hasDerivAt_id' t).add hL.hasDerivAt)
  have hminus : HasDerivAt (fun s ↦ R (s - L s))
      (deriv R (t - L t) * (1 - deriv L t)) t := by
    exact (hR (t - L t)).hasDerivAt.comp t ((hasDerivAt_id' t).sub hL.hasDerivAt)
  have hdiff : HasDerivAt (fun s ↦ R (s + L s) - R (s - L s))
      (deriv R (t + L t) * (1 + deriv L t) - deriv R (t - L t) * (1 - deriv L t)) t :=
    hplus.sub hminus
  have hconst : HasDerivAt (fun s ↦ R (s + L s) - R (s - L s)) 0 t := by
    have hfun : (fun s ↦ R (s + L s) - R (s - L s)) = fun _ ↦ (2 : ℝ) := by
      ext s
      exact hBC s
    rw [hfun]
    exact hasDerivAt_const t (2 : ℝ)
  have hzero :
      deriv R (t + L t) * (1 + deriv L t) - deriv R (t - L t) * (1 - deriv L t) = 0 :=
    hdiff.unique hconst
  rw [inverseMethodVelocity_def]
  apply (eq_div_iff hdenom).mpr
  linarith

/-- Whenever $R'(t - L) > 0$ and $R'(t + L) > 0$, the inverse-method boundary velocity satisfies
$|\dot{L}(t)| < 1$ (subluminal boundary motion). -/
theorem abs_inverseMethodVelocity_lt_one {R : ℝ → ℝ} {L t : ℝ}
    (hminus : 0 < deriv R (t - L)) (hplus : 0 < deriv R (t + L)) :
    |inverseMethodVelocity R L t| < 1 := by
  rw [inverseMethodVelocity_def, abs_div, abs_of_pos (add_pos hminus hplus),
    div_lt_one (add_pos hminus hplus), abs_lt]
  constructor <;> linarith

/-- Second exact conformal transformation from Table 1 (`\label{tab:boundary_conditions}`,
`main.tex:156`):
$$R(\xi) = A \sinh(k(\xi - \xi_0)).$$ -/
noncomputable def sinhConformalR (A k ξ₀ ξ : ℝ) : ℝ :=
  A * Real.sinh (k * (ξ - ξ₀))

lemma sinhConformalR_def (A k ξ₀ ξ : ℝ) :
    sinhConformalR A k ξ₀ ξ = A * Real.sinh (k * (ξ - ξ₀)) := by
  rfl

/-- Second exact boundary length trajectory from Table 1 (`\label{tab:boundary_conditions}`,
`main.tex:156`):
$$L(t) = \frac{1}{k} \mathrm{arsinh}\!\left(\frac{1}{A}
  \left(\cosh(k(t - \xi_0))\right)^{-1}\right).$$ -/
noncomputable def sinhInverseLength (A k ξ₀ t : ℝ) : ℝ :=
  (1 / k) * Real.arsinh ((1 / A) * (Real.cosh (k * (t - ξ₀)))⁻¹)

lemma sinhInverseLength_def (A k ξ₀ t : ℝ) :
    sinhInverseLength A k ξ₀ t =
      (1 / k) * Real.arsinh ((1 / A) * (Real.cosh (k * (t - ξ₀)))⁻¹) := by
  rfl

/-- For $A > 0$ and $k > 0$, the benchmark trajectory `sinhInverseLength A k ξ₀ t` is strictly
positive for all $t \in \mathbb{R}$. -/
theorem sinhInverseLength_pos {A k : ℝ} (hA : 0 < A) (hk : 0 < k) (ξ₀ t : ℝ) :
    0 < sinhInverseLength A k ξ₀ t := by
  rw [sinhInverseLength_def]
  apply mul_pos (one_div_pos.mpr hk)
  rw [Real.arsinh_pos_iff]
  exact mul_pos (one_div_pos.mpr hA) (inv_pos.mpr (Real.cosh_pos _))

/-- For $A > 0$ and $k > 0$, `sinhConformalR A k ξ₀` is strictly increasing on $\mathbb{R}$. -/
theorem sinhConformalR_strictMono {A k : ℝ} (hA : 0 < A) (hk : 0 < k) (ξ₀ : ℝ) :
    StrictMono (sinhConformalR A k ξ₀) := by
  intro ξ₁ ξ₂ hlt
  rw [sinhConformalR_def, sinhConformalR_def]
  apply mul_lt_mul_of_pos_left _ hA
  rw [Real.sinh_lt_sinh]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt ξ₀) hk

/-- For $A > 0$ and $k > 0$, the benchmark pair (`sinhConformalR A k ξ₀`,
`sinhInverseLength A k ξ₀`) in Table 1 (`\label{tab:boundary_conditions}`, `main.tex:156`) satisfies
the exact conformal boundary condition $R(t + L(t)) - R(t - L(t)) = 2$. -/
theorem sinhConformalR_satisfiesRCondition {A k : ℝ} (hA : 0 < A) (hk : 0 < k) (ξ₀ : ℝ) :
    SatisfiesRCondition (sinhConformalR A k ξ₀) (sinhInverseLength A k ξ₀) := by
  rw [satisfiesRCondition_iff]
  intro t
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hcosh_ne : Real.cosh (k * (t - ξ₀)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  set L := sinhInverseLength A k ξ₀ t
  have hplus : k * (t + L - ξ₀) = k * (t - ξ₀) + k * L := by ring
  have hminus : k * (t - L - ξ₀) = k * (t - ξ₀) - k * L := by ring
  have hsinh_kL : Real.sinh (k * L) = (1 / A) * (Real.cosh (k * (t - ξ₀)))⁻¹ := by
    dsimp [L]
    rw [sinhInverseLength_def, ← mul_assoc, mul_one_div_cancel hk_ne, one_mul, Real.sinh_arsinh]
  rw [sinhConformalR_def, sinhConformalR_def, hplus, hminus, Real.sinh_add, Real.sinh_sub]
  have hdiff :
      A * (Real.sinh (k * (t - ξ₀)) * Real.cosh (k * L) +
          Real.cosh (k * (t - ξ₀)) * Real.sinh (k * L)) -
        A * (Real.sinh (k * (t - ξ₀)) * Real.cosh (k * L) -
          Real.cosh (k * (t - ξ₀)) * Real.sinh (k * L)) =
      2 * A * Real.cosh (k * (t - ξ₀)) * Real.sinh (k * L) := by
    ring
  rw [hdiff, hsinh_kL]
  field_simp [hA_ne, hcosh_ne]

/-! ### 3. Subsection 3.3 & 3.3.1: Moore's Perturbation Method and Linear Length -/

/-- Moore's first-order PDE constraint (`\label{eq:startmoore}`,
`main.tex:164-177`):
if $g(s, \tau) = R(\tau + s L(\tau)) - G(\tau)$ where $G'(\tau) = 1 / L(\tau)$ and $L(\tau) \ne 0$,
then
$$1 + L(\tau) \frac{\partial g}{\partial \tau}(s, \tau)
  = (s \dot{L}(\tau) + 1) \frac{\partial g}{\partial s}(s, \tau),$$
and $R(\tau + L(\tau)) - R(\tau - L(\tau)) = 2$ implies $g(1, \tau) - g(-1, \tau) = 2$. -/
theorem moore_g_pde_constraint {R L G : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {s τ : ℝ}
    (hR : Differentiable ℝ R) (hL : DifferentiableAt ℝ L τ) (hL_ne : L τ ≠ 0)
    (hG : HasDerivAt G (1 / L τ) τ)
    (hg : ∀ s' τ', g s' τ' = R (τ' + s' * L τ') - G τ') :
    1 + L τ * deriv (fun τ' ↦ g s τ') τ =
        (s * deriv L τ + 1) * deriv (fun s' ↦ g s' τ) s ∧
      (R (τ + L τ) - R (τ - L τ) = 2 → g 1 τ - g (-1) τ = 2) := by
  have hg_tau : HasDerivAt (fun τ' ↦ g s τ')
      (deriv R (τ + s * L τ) * (1 + s * deriv L τ) - 1 / L τ) τ := by
    have hfun : (fun τ' ↦ g s τ') = fun τ' ↦ R (τ' + s * L τ') - G τ' := by
      ext τ'
      exact hg s τ'
    rw [hfun]
    have hinner : HasDerivAt (fun τ' ↦ τ' + s * L τ') (1 + s * deriv L τ) τ :=
      (hasDerivAt_id' τ).add (hL.hasDerivAt.const_mul s)
    exact ((hR (τ + s * L τ)).hasDerivAt.comp τ hinner).sub hG
  have hg_s : HasDerivAt (fun s' ↦ g s' τ)
      (deriv R (τ + s * L τ) * (1 * L τ) - 0) s := by
    have hfun : (fun s' ↦ g s' τ) = fun s' ↦ R (τ + s' * L τ) - G τ := by
      ext s'
      exact hg s' τ
    rw [hfun]
    have hinner : HasDerivAt (fun s' ↦ τ + s' * L τ) (1 * L τ) s :=
      ((hasDerivAt_id' s).mul_const (L τ)).const_add τ
    have hcomp : HasDerivAt (fun s' ↦ R (τ + s' * L τ))
        (deriv R (τ + s * L τ) * (1 * L τ)) s :=
      (hR (τ + s * L τ)).hasDerivAt.comp s hinner
    exact hcomp.sub (hasDerivAt_const s (G τ))
  refine ⟨?_, ?_⟩
  · rw [hg_tau.deriv, hg_s.deriv]
    field_simp [hL_ne]
    ring
  · intro hBC
    rw [hg 1 τ, hg (-1) τ]
    have h1 : τ + 1 * L τ = τ + L τ := by ring
    have h2 : τ + (-1) * L τ = τ - L τ := by ring
    rw [h1, h2]
    linarith

/-- Moore's recursive differential sequence $\gamma_\ell(t)$ (`\label{eq:R_moore_gamma_final}`,
`main.tex:183-189`):
$$\gamma_0(t) = \frac{1}{L(t)}, \qquad
  \gamma_\ell(t) = \sum_{i = 1}^\ell \frac{-1}{(2 i + 1)!} L(t)^{2 i}
    \frac{\mathrm{d}^{2 i} \gamma_{\ell - i}}{\mathrm{d} t^{2 i}}(t) \quad (\ell > 0).$$ -/
noncomputable def mooreGamma (L : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ 1 / L t
  | ℓ + 1 => fun t ↦
      ∑ i ∈ (Finset.Icc 1 (ℓ + 1)).attach,
        (-1 : ℝ) / ((2 * i.1 + 1).factorial : ℝ) * (L t) ^ (2 * i.1) *
          iteratedDeriv (2 * i.1) (mooreGamma L (ℓ + 1 - i.1)) t
  termination_by ℓ => ℓ
  decreasing_by
    have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

@[simp]
theorem mooreGamma_zero (L : ℝ → ℝ) (t : ℝ) :
    mooreGamma L 0 t = 1 / L t := by
  rw [mooreGamma]

theorem mooreGamma_succ (L : ℝ → ℝ) (ℓ : ℕ) (t : ℝ) :
    mooreGamma L (ℓ + 1) t =
      ∑ i ∈ Finset.Icc 1 (ℓ + 1),
        (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) * (L t) ^ (2 * i) *
          iteratedDeriv (2 * i) (mooreGamma L (ℓ + 1 - i)) t := by
  rw [mooreGamma]
  exact Finset.sum_attach (Finset.Icc 1 (ℓ + 1)) fun i ↦
    (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) * (L t) ^ (2 * i) *
      iteratedDeriv (2 * i) (mooreGamma L (ℓ + 1 - i)) t

theorem mooreGamma_pos (L : ℝ → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℝ) :
    mooreGamma L ℓ t =
      ∑ i ∈ Finset.Icc 1 ℓ,
        (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) * (L t) ^ (2 * i) *
          iteratedDeriv (2 * i) (mooreGamma L (ℓ - i)) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hℓ)
  exact mooreGamma_succ L k t

/-- Moore's linear-boundary coefficient sequence $c_\ell$ (`main.tex:202-204`):
$$c_0 = 1, \qquad c_\ell = -\sum_{i = 1}^\ell \frac{c_{\ell - i}}{2 i + 1} \quad (\ell > 0).$$ -/
noncomputable def mooreLinearCoeff : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 =>
      -∑ i ∈ (Finset.Icc 1 (ℓ + 1)).attach,
        mooreLinearCoeff (ℓ + 1 - i.1) / (2 * (i.1 : ℝ) + 1)
  termination_by ℓ => ℓ
  decreasing_by
    have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

@[simp]
theorem mooreLinearCoeff_zero :
    mooreLinearCoeff 0 = 1 := by
  rw [mooreLinearCoeff]

theorem mooreLinearCoeff_succ (ℓ : ℕ) :
    mooreLinearCoeff (ℓ + 1) =
      -∑ i ∈ Finset.Icc 1 (ℓ + 1),
        mooreLinearCoeff (ℓ + 1 - i) / (2 * (i : ℝ) + 1) := by
  rw [mooreLinearCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (ℓ + 1)) fun i ↦
    mooreLinearCoeff (ℓ + 1 - i) / (2 * (i : ℝ) + 1)

theorem mooreLinearCoeff_pos {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreLinearCoeff ℓ =
      -∑ i ∈ Finset.Icc 1 ℓ,
        mooreLinearCoeff (ℓ - i) / (2 * (i : ℝ) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hℓ)
  exact mooreLinearCoeff_succ k

@[simp]
theorem mooreLinearCoeff_one :
    mooreLinearCoeff 1 = -1 / 3 := by
  rw [mooreLinearCoeff_succ 0]
  simp
  ring

/-- Open neighborhood of $t$ on which $L_0 + v t' \ne 0$. -/
private lemma eventually_linearLength_ne_zero {L₀ v t : ℝ} (ht : L₀ + v * t ≠ 0) :
    ∀ᶠ t' in 𝓝 t, L₀ + v * t' ≠ 0 := by
  have hcont : Continuous (fun t' : ℝ ↦ L₀ + v * t') :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact hcont.continuousAt.eventually_ne ht

/-- The $n$-th derivative of $t' \mapsto \frac{1}{L_0 + v t'}$ at any point $t$ with
$L_0 + v t \ne 0$ is $\frac{(-1)^n n! v^n}{(L_0 + v t)^{n + 1}}$ (`main.tex:199`). -/
theorem iteratedDeriv_inv_linearLength (L₀ v : ℝ) (n : ℕ) {t : ℝ} (ht : L₀ + v * t ≠ 0) :
    iteratedDeriv n (fun t' ↦ 1 / (L₀ + v * t')) t =
      (-1) ^ n * (n.factorial : ℝ) * v ^ n / (L₀ + v * t) ^ (n + 1) := by
  induction n generalizing t with
  | zero =>
      simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n (fun t' ↦ 1 / (L₀ + v * t')) =ᶠ[𝓝 t]
          fun t' ↦ (-1) ^ n * (n.factorial : ℝ) * v ^ n *
            ((L₀ + v * t') ^ (n + 1))⁻¹ := by
        filter_upwards [eventually_linearLength_ne_zero ht] with t' ht'
        rw [ih ht', div_eq_mul_inv]
      have hlin : HasDerivAt (fun t' ↦ L₀ + v * t') v t := by
        simpa [zero_add, mul_one] using
          ((hasDerivAt_id' t).const_mul v).const_add L₀
      have hpow : HasDerivAt (fun t' ↦ (L₀ + v * t') ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (L₀ + v * t) ^ (n + 1 - 1) * v) t :=
        hlin.pow (n + 1)
      have hpow_ne : (L₀ + v * t) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ht
      have hinv := hpow.inv hpow_ne
      have hconst_mul := hinv.const_mul ((-1) ^ n * (n.factorial : ℝ) * v ^ n)
      have hcongr :
          HasDerivAt (iteratedDeriv n (fun t' ↦ 1 / (L₀ + v * t')))
            ((-1) ^ n * (n.factorial : ℝ) * v ^ n *
              (-(((n + 1 : ℕ) : ℝ) * (L₀ + v * t) ^ (n + 1 - 1) * v) /
                ((L₀ + v * t) ^ (n + 1)) ^ 2)) t :=
        hconst_mul.congr_of_eventuallyEq heq
      rw [hcongr.deriv, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp [ht]
      ring

private lemma iteratedDeriv_const_mul_field (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x ↦ c * f x) t = c * iteratedDeriv n f t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun x ↦ c * f x) = fun x ↦ c * iteratedDeriv n f x := by
        ext x
        exact ih x
      rw [hfun, deriv_const_mul_field]

/-- Inductive closed form for Moore's functions $\gamma_\ell(t)$ in the case of a linearly varying
boundary $L(t) = L_0 + v t$ (`main.tex:197-204`):
$$\gamma_\ell(t) = c_\ell v^{2 \ell} \frac{1}{L_0 + v t}.$$ -/
theorem mooreGamma_linearLength (L₀ v : ℝ) (ℓ : ℕ) {t : ℝ} (ht : L₀ + v * t ≠ 0) :
    mooreGamma (linearLength L₀ v) ℓ t =
      mooreLinearCoeff ℓ * v ^ (2 * ℓ) * (1 / (L₀ + v * t)) := by
  induction ℓ using Nat.strong_induction_on generalizing t with
  | ind ℓ ih =>
      rcases ℓ with _ | ℓ
      · simp [mooreGamma_zero, linearLength_def]
      · rw [mooreGamma_succ]
        have hterm :
            ∀ i ∈ Finset.Icc 1 (ℓ + 1),
              (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) *
                  (linearLength L₀ v t) ^ (2 * i) *
                  iteratedDeriv (2 * i)
                    (mooreGamma (linearLength L₀ v) (ℓ + 1 - i)) t =
                -(mooreLinearCoeff (ℓ + 1 - i) / (2 * (i : ℝ) + 1)) *
                  v ^ (2 * (ℓ + 1)) * (1 / (L₀ + v * t)) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hi2 : i ≤ ℓ + 1 := (Finset.mem_Icc.mp hi).2
          have hlt : ℓ + 1 - i < ℓ + 1 := by omega
          have heq :
              mooreGamma (linearLength L₀ v) (ℓ + 1 - i) =ᶠ[𝓝 t]
                fun t' ↦ (mooreLinearCoeff (ℓ + 1 - i) * v ^ (2 * (ℓ + 1 - i))) *
                  (1 / (L₀ + v * t')) := by
            filter_upwards [eventually_linearLength_ne_zero ht] with t' ht'
            exact ih (ℓ + 1 - i) hlt ht'
          rw [(heq.iteratedDeriv (2 * i)).eq_of_nhds, iteratedDeriv_const_mul_field,
            iteratedDeriv_inv_linearLength L₀ v (2 * i) ht, linearLength_def]
          have hneg_even : (-1 : ℝ) ^ (2 * i) = 1 := by
            rw [pow_mul]
            norm_num
          have hfac : ((2 * i + 1).factorial : ℝ) =
              (2 * (i : ℝ) + 1) * ((2 * i).factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          have hpow_v : v ^ (2 * (ℓ + 1 - i)) * v ^ (2 * i) = v ^ (2 * (ℓ + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          have hfac2_ne : ((2 * i).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hodd_ne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
          have hpow_ne : (L₀ + v * t) ^ (2 * i) ≠ 0 := pow_ne_zero (2 * i) ht
          rw [hneg_even, hfac, pow_succ (L₀ + v * t) (2 * i), ← hpow_v]
          field_simp [hfac2_ne, hodd_ne, hpow_ne, ht]
        rw [Finset.sum_congr rfl hterm]
        rw [← Finset.sum_mul, ← Finset.sum_mul, mooreLinearCoeff_succ,
          ← Finset.sum_neg_distrib]

/-- The $\ell$-th integrated Moore series term
$\alpha_\ell(\xi) = \ln\left(1 + \frac{v}{L_0} \xi\right) c_\ell v^{2 \ell - 1}$
for the linearly moving boundary (`main.tex:207`). -/
noncomputable def mooreLinearAlpha (L₀ v : ℝ) (ℓ : ℕ) (ξ : ℝ) : ℝ :=
  Real.log (1 + (v / L₀) * ξ) * mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v

lemma mooreLinearAlpha_def (L₀ v : ℝ) (ℓ : ℕ) (ξ : ℝ) :
    mooreLinearAlpha L₀ v ℓ ξ =
      Real.log (1 + (v / L₀) * ξ) * mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v := by
  rfl

/-- The $n$-th order truncated Moore perturbation approximation
$R_n(\xi) = \sum_{\ell = 0}^n \alpha_\ell(\xi)$ for the linearly moving boundary
(`main.tex:206-217`). -/
noncomputable def mooreLinearTruncatedR (L₀ v : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), mooreLinearAlpha L₀ v ℓ ξ

lemma mooreLinearTruncatedR_def (L₀ v : ℝ) (n : ℕ) (ξ : ℝ) :
    mooreLinearTruncatedR L₀ v n ξ =
      ∑ ℓ ∈ Finset.range (n + 1), mooreLinearAlpha L₀ v ℓ ξ := by
  rfl

/-- Integrating $\gamma_\ell(t) = c_\ell v^{2 \ell} \frac{1}{L_0 + v t}$ from $0$ to $\xi$ yields
$\alpha_\ell(\xi) = \ln(1 + (v / L_0) \xi) c_\ell v^{2 \ell - 1}$ (`main.tex:207`). -/
theorem integral_mooreGamma_linearLength {L₀ v ξ : ℝ} (hL₀ : 0 < L₀) (hv : v ≠ 0) (ℓ : ℕ)
    (hpos : ∀ t ∈ uIcc 0 ξ, 0 < L₀ + v * t) :
    ∫ t in (0 : ℝ)..ξ, mooreGamma (linearLength L₀ v) ℓ t =
      mooreLinearAlpha L₀ v ℓ ξ := by
  have hcongr :
      EqOn (mooreGamma (linearLength L₀ v) ℓ)
        (fun t ↦ mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v *
          ((v / L₀) / (1 + (v / L₀) * t))) (uIcc 0 ξ) := by
    intro t ht
    dsimp only
    have hLt_ne : L₀ + v * t ≠ 0 := ne_of_gt (hpos t ht)
    rw [mooreGamma_linearLength L₀ v ℓ hLt_ne]
    have hL₀_ne : L₀ ≠ 0 := ne_of_gt hL₀
    have h1 : 1 + (v / L₀) * t = (L₀ + v * t) / L₀ := by
      field_simp [hL₀_ne]
    rw [h1]
    field_simp [hL₀_ne, hv, hLt_ne]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦
    mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v * Real.log (1 + (v / L₀) * t)
  have hderiv : ∀ t ∈ uIcc 0 ξ,
      HasDerivAt F
        (mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v *
          ((v / L₀) / (1 + (v / L₀) * t))) t := by
    intro t ht
    have harg_pos : 0 < 1 + (v / L₀) * t := by
      have h1 : 1 + (v / L₀) * t = (L₀ + v * t) / L₀ := by
        field_simp [ne_of_gt hL₀]
      rw [h1]
      exact div_pos (hpos t ht) hL₀
    have hinner : HasDerivAt (fun t' ↦ 1 + (v / L₀) * t') (v / L₀) t := by
      simpa [zero_add, mul_one] using
        ((hasDerivAt_id' t).const_mul (v / L₀)).const_add 1
    exact (hinner.log (ne_of_gt harg_pos)).const_mul
      (mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v)
  have hint : IntervalIntegrable
      (fun t ↦ mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v *
        ((v / L₀) / (1 + (v / L₀) * t))) volume 0 ξ := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    intro t ht
    change 1 + (v / L₀) * t ≠ 0
    have h1 : 1 + (v / L₀) * t = (L₀ + v * t) / L₀ := by
      field_simp [ne_of_gt hL₀]
    rw [h1]
    exact ne_of_gt (div_pos (hpos t ht) hL₀)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [mooreLinearAlpha_def]
  simp
  ring

/-- The truncated boundary difference identity (`\label{eq:series_coefs}`, `main.tex:215-217`):
$$R_n(t + L_0 + v t) - R_n(t - L_0 - v t)
  = \ln\!\left(\frac{1 + v}{1 - v}\right) \sum_{\ell = 0}^n c_\ell v^{2 \ell - 1}.$$ -/
theorem mooreLinearTruncatedR_boundary_eq {L₀ v t : ℝ} (hL₀ : 0 < L₀)
    (hv1 : |v| < 1) (ht : 0 < 1 + (v / L₀) * t) (n : ℕ) :
    mooreLinearTruncatedR L₀ v n (t + linearLength L₀ v t) -
      mooreLinearTruncatedR L₀ v n (t - linearLength L₀ v t) =
        Real.log ((1 + v) / (1 - v)) *
          ∑ ℓ ∈ Finset.range (n + 1), mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v := by
  have hv_bounds : -1 < v ∧ v < 1 := abs_lt.mp hv1
  have h1v_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hL₀_ne : L₀ ≠ 0 := ne_of_gt hL₀
  have hplus_fac : 1 + (v / L₀) * (t + linearLength L₀ v t) =
      (1 + v) * (1 + (v / L₀) * t) := by
    rw [linearLength_def]
    field_simp [hL₀_ne]
    ring
  have hminus_fac : 1 + (v / L₀) * (t - linearLength L₀ v t) =
      (1 - v) * (1 + (v / L₀) * t) := by
    rw [linearLength_def]
    field_simp [hL₀_ne]
    ring
  rw [mooreLinearTruncatedR_def, mooreLinearTruncatedR_def, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [mooreLinearAlpha_def, mooreLinearAlpha_def, hplus_fac, hminus_fac,
    Real.log_mul (ne_of_gt h1v_pos) (ne_of_gt ht),
    Real.log_mul (ne_of_gt h1mv_pos) (ne_of_gt ht),
    Real.log_div (ne_of_gt h1v_pos) (ne_of_gt h1mv_pos)]
  ring

/-! ### 4. Cauchy Product, Kaluza's Identity, and Convergence of Moore's Linear Series -/

/-- Cauchy-product orthogonality relation between $\frac{1}{2 i + 1}$ and $c_\ell$
(`main.tex:203-209`):
$$\sum_{i = 0}^\ell \frac{1}{2 i + 1} c_{\ell - i} = \delta_{\ell, 0}.$$ -/
theorem sum_inv_odd_mul_mooreLinearCoeff (ℓ : ℕ) :
    ∑ i ∈ Finset.range (ℓ + 1),
        (1 / (2 * (i : ℝ) + 1)) * mooreLinearCoeff (ℓ - i) =
      if ℓ = 0 then 1 else 0 := by
  rcases ℓ with _ | ℓ
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range (ℓ + 1),
            (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * mooreLinearCoeff (ℓ + 1 - (k + 1)) =
          ∑ i ∈ Finset.Icc 1 (ℓ + 1),
            mooreLinearCoeff (ℓ + 1 - i) / (2 * (i : ℝ) + 1) := by
      have hIco : Finset.Icc 1 (ℓ + 1) = Finset.Ico 1 (ℓ + 2) := rfl
      rw [hIco, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm 1 k]
      ring
    rw [hshift]
    simp only [Nat.cast_zero, mul_zero, Nat.sub_zero, mooreLinearCoeff_succ]
    ring

/-- Auxiliary reciprocal odd integer sequence $a_i = \frac{1}{2 i + 1}$. -/
private noncomputable def oddRecip (i : ℕ) : ℝ :=
  1 / (2 * (i : ℝ) + 1)

private lemma oddRecip_pos (i : ℕ) : 0 < oddRecip i := by
  rw [oddRecip]
  positivity

private lemma oddRecip_ne_zero (i : ℕ) : oddRecip i ≠ 0 :=
  ne_of_gt (oddRecip_pos i)

/-- Kaluza's identity expressing $c_{\ell + 2}$ as a positive-weight combination of
$c_1, \dots, c_{\ell + 1}$, eliminating the $c_0 = 1$ term (`main.tex:203-213`). -/
private lemma mooreLinearCoeff_kaluza (ℓ : ℕ) :
    mooreLinearCoeff (ℓ + 2) =
      ∑ i ∈ Finset.Icc 1 (ℓ + 1),
        oddRecip (i - 1) *
          (oddRecip (ℓ + 2) / oddRecip (ℓ + 1) - oddRecip i / oddRecip (i - 1)) *
          mooreLinearCoeff (ℓ + 2 - i) := by
  have h1 : mooreLinearCoeff (ℓ + 2) =
      -∑ i ∈ Finset.Icc 1 (ℓ + 2),
        oddRecip i * mooreLinearCoeff (ℓ + 2 - i) := by
    rw [mooreLinearCoeff_succ (ℓ + 1)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [oddRecip]
    ring
  have h2 : ∑ i ∈ Finset.Icc 1 (ℓ + 2),
      oddRecip (i - 1) * mooreLinearCoeff (ℓ + 2 - i) = 0 := by
    have hIco : Finset.Icc 1 (ℓ + 2) = Finset.Ico 1 (ℓ + 3) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    change ∑ k ∈ Finset.range (ℓ + 2),
      oddRecip (1 + k - 1) * mooreLinearCoeff (ℓ + 2 - (1 + k)) = 0
    have hcongr :
        (∑ k ∈ Finset.range (ℓ + 2),
          oddRecip (1 + k - 1) * mooreLinearCoeff (ℓ + 2 - (1 + k))) =
        ∑ k ∈ Finset.range (ℓ + 2),
          (1 / (2 * (k : ℝ) + 1)) * mooreLinearCoeff (ℓ + 1 - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub1 : 1 + k - 1 = k := by omega
      have hsub2 : ℓ + 2 - (1 + k) = ℓ + 1 - k := by omega
      rw [hsub1, hsub2, oddRecip]
    rw [hcongr, sum_inv_odd_mul_mooreLinearCoeff (ℓ + 1)]
    simp
  have h3 : mooreLinearCoeff (ℓ + 2) =
      (oddRecip (ℓ + 2) / oddRecip (ℓ + 1)) *
        (∑ i ∈ Finset.Icc 1 (ℓ + 2), oddRecip (i - 1) * mooreLinearCoeff (ℓ + 2 - i)) -
        ∑ i ∈ Finset.Icc 1 (ℓ + 2), oddRecip i * mooreLinearCoeff (ℓ + 2 - i) := by
    rw [h2, mul_zero, zero_sub, ← h1]
  rw [h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsplit : Finset.Icc 1 (ℓ + 2) = insert (ℓ + 2) (Finset.Icc 1 (ℓ + 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : ℓ + 2 ∉ Finset.Icc 1 (ℓ + 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotmem]
  have htop :
      oddRecip (ℓ + 2) / oddRecip (ℓ + 1) *
          (oddRecip (ℓ + 2 - 1) * mooreLinearCoeff (ℓ + 2 - (ℓ + 2))) -
        oddRecip (ℓ + 2) * mooreLinearCoeff (ℓ + 2 - (ℓ + 2)) = 0 := by
    have hsub : ℓ + 2 - 1 = ℓ + 1 := by omega
    rw [hsub]
    have hne : oddRecip (ℓ + 1) ≠ 0 := oddRecip_ne_zero (ℓ + 1)
    field_simp [hne]
    ring
  rw [htop, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : oddRecip (i - 1) ≠ 0 := oddRecip_ne_zero (i - 1)
  field_simp [hne]

/-- For every $\ell \ge 1$, the Moore coefficient $c_\ell$ is strictly negative
(`main.tex:203-213`). -/
theorem mooreLinearCoeff_neg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mooreLinearCoeff ℓ < 0 := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
      rcases ℓ with _ | _ | ℓ
      · omega
      · rw [mooreLinearCoeff_one]
        norm_num
      · rw [mooreLinearCoeff_kaluza ℓ]
        have hnonempty : (Finset.Icc 1 (ℓ + 1)).Nonempty := by
          refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        apply Finset.sum_neg _ hnonempty
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : i ≤ ℓ + 1 := (Finset.mem_Icc.mp hi).2
        have hsub_ge : 1 ≤ ℓ + 2 - i := by omega
        have hsub_lt : ℓ + 2 - i < ℓ + 2 := by omega
        have hc_neg : mooreLinearCoeff (ℓ + 2 - i) < 0 :=
          ih (ℓ + 2 - i) hsub_lt hsub_ge
        have hratio_pos :
            0 < oddRecip (ℓ + 2) / oddRecip (ℓ + 1) - oddRecip i / oddRecip (i - 1) := by
          have hi_pred : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub hi1, Nat.cast_one]
          rw [oddRecip, oddRecip, oddRecip, oddRecip, hi_pred]
          have h1 : (0 : ℝ) < 2 * ((ℓ + 2 : ℕ) : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < 2 * ((ℓ + 1 : ℕ) : ℝ) + 1 := by positivity
          have h3 : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
          have h4 : (0 : ℝ) < 2 * ((i : ℝ) - 1) + 1 := by
            have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1
            linarith
          have hdiff :
              1 / (2 * ((ℓ + 2 : ℕ) : ℝ) + 1) / (1 / (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) -
                1 / (2 * (i : ℝ) + 1) / (1 / (2 * ((i : ℝ) - 1) + 1)) =
              4 * (((ℓ + 2 : ℕ) : ℝ) - (i : ℝ)) /
                ((2 * ((ℓ + 2 : ℕ) : ℝ) + 1) * (2 * (i : ℝ) + 1)) := by
            push_cast
            field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ne_of_gt h4]
            ring
          rw [hdiff]
          have hnum : (0 : ℝ) < 4 * (((ℓ + 2 : ℕ) : ℝ) - (i : ℝ)) := by
            have : (i : ℝ) < ((ℓ + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
          exact div_pos hnum (mul_pos h1 h3)
        have hw_pos :
            0 < oddRecip (i - 1) *
              (oddRecip (ℓ + 2) / oddRecip (ℓ + 1) - oddRecip i / oddRecip (i - 1)) :=
          mul_pos (oddRecip_pos (i - 1)) hratio_pos
        exact mul_neg_of_pos_of_neg hw_pos hc_neg

/-- For every $\ell \ge 1$, $-\frac{1}{2 \ell + 1} \le c_\ell < 0$. -/
theorem mooreLinearCoeff_ge_neg_inv_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    -1 / (2 * (ℓ : ℝ) + 1) ≤ mooreLinearCoeff ℓ := by
  rcases ℓ with _ | k
  · omega
  · rw [mooreLinearCoeff_succ k]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, mooreLinearCoeff_zero]
    have hsum_nonpos :
        ∑ i ∈ Finset.Icc 1 k, mooreLinearCoeff (k + 1 - i) / (2 * (i : ℝ) + 1) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hi2 : i ≤ k := (Finset.mem_Icc.mp hi).2
      have hc_neg : mooreLinearCoeff (k + 1 - i) < 0 :=
        mooreLinearCoeff_neg (by omega)
      exact div_nonpos_of_nonpos_of_nonneg (le_of_lt hc_neg) (by positivity)
    rw [neg_div]
    linarith

/-- Every Moore linear-boundary coefficient satisfies $|c_\ell| \le 1$ (`main.tex:213`, Figure 1a).
-/
theorem abs_mooreLinearCoeff_le_one (ℓ : ℕ) :
    |mooreLinearCoeff ℓ| ≤ 1 := by
  rcases ℓ with _ | ℓ
  · simp
  · have hneg : mooreLinearCoeff (ℓ + 1) < 0 := mooreLinearCoeff_neg (by omega)
    have hge : -1 / (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) ≤ mooreLinearCoeff (ℓ + 1) :=
      mooreLinearCoeff_ge_neg_inv_odd (by omega)
    rw [abs_of_neg hneg]
    have hcast : (0 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_nonneg (ℓ + 1)
    have hdenom : (1 : ℝ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) + 1 := by linarith
    have hinv_le : 1 / (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hdenom (by positivity)
    rw [neg_div] at hge
    linarith

/-- For $|x| < 1$, the Moore power series $\sum_{\ell = 0}^\infty c_\ell x^{2 \ell}$ is absolutely
summable (`main.tex:209`). -/
theorem summable_norm_mooreLinearCoeff_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun ℓ : ℕ ↦ ‖mooreLinearCoeff ℓ * x ^ (2 * ℓ)‖) := by
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_lt_one : x ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
    (summable_geometric_of_lt_one hx2_nonneg hx2_lt_one)
  rw [Real.norm_eq_abs, abs_mul, pow_mul, abs_pow, abs_of_nonneg hx2_nonneg]
  calc
    |mooreLinearCoeff ℓ| * (x ^ 2) ^ ℓ ≤ 1 * (x ^ 2) ^ ℓ :=
      mul_le_mul_of_nonneg_right (abs_mooreLinearCoeff_le_one ℓ) (pow_nonneg hx2_nonneg ℓ)
    _ = (x ^ 2) ^ ℓ := one_mul _

/-- For $|x| < 1$, $\sum_{\ell = 0}^\infty c_\ell x^{2 \ell}$ is summable (`main.tex:209`). -/
theorem summable_mooreLinearCoeff_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun ℓ : ℕ ↦ mooreLinearCoeff ℓ * x ^ (2 * ℓ)) :=
  (summable_norm_mooreLinearCoeff_mul_pow hx).of_norm

/-- The Moore coefficient power series satisfies
$$\sum_{\ell = 0}^\infty c_\ell x^{2 \ell}
  = \frac{2 x}{\ln \left(\frac{1 + x}{1 - x}\right)}$$
for all $0 < |x| < 1$ (`main.tex:209`). -/
theorem hasSum_mooreLinearCoeff_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    HasSum (fun ℓ : ℕ ↦ mooreLinearCoeff ℓ * x ^ (2 * ℓ))
      (2 * x / Real.log ((1 + x) / (1 - x))) := by
  have hx_bounds : -1 < x ∧ x < 1 := abs_lt.mp hx1
  have h1x_pos : 0 < 1 + x := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h2x_ne : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx0
  have hlog_ne : Real.log ((1 + x) / (1 - x)) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one (div_pos h1x_pos h1mx_pos)
    intro hEq
    have h1 : 1 + x = 1 - x := (div_eq_one_iff_eq (ne_of_gt h1mx_pos)).mp hEq
    exact hx0 (by linarith)
  have hlog_series :
      HasSum (fun k : ℕ ↦ (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k))
        (Real.log ((1 + x) / (1 - x)) / (2 * x)) := by
    have hraw := (Real.hasSum_log_sub_log_of_abs_lt_one hx1).mul_left (2 * x)⁻¹
    rw [← Real.log_div (ne_of_gt h1x_pos) (ne_of_gt h1mx_pos)] at hraw
    convert hraw using 1
    · ext k
      rw [pow_succ]
      field_simp [h2x_ne]
    · ring
  have hodd_norm : Summable (fun k : ℕ ↦ ‖(1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k)‖) := by
    have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_lt_one : x ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hx2_nonneg hx2_lt_one)
    rw [Real.norm_eq_abs, abs_mul, pow_mul, abs_pow, abs_of_nonneg hx2_nonneg]
    have hcast : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle : |1 / (2 * (k : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    calc
      |1 / (2 * (k : ℝ) + 1)| * (x ^ 2) ^ k ≤ 1 * (x ^ 2) ^ k :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hx2_nonneg k)
      _ = (x ^ 2) ^ k := one_mul _
  have hcauchy :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hodd_norm
      (summable_norm_mooreLinearCoeff_mul_pow hx1)
  have hdiag :
      (fun n : ℕ ↦
        ∑ i ∈ Finset.range (n + 1),
          ((1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i)) *
            (mooreLinearCoeff (n - i) * x ^ (2 * (n - i)))) =
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
    ext n
    have hcongr :
        (∑ i ∈ Finset.range (n + 1),
          ((1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i)) *
            (mooreLinearCoeff (n - i) * x ^ (2 * (n - i)))) =
        (∑ i ∈ Finset.range (n + 1),
          (1 / (2 * (i : ℝ) + 1)) * mooreLinearCoeff (n - i)) * x ^ (2 * n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : x ^ (2 * i) * x ^ (2 * (n - i)) = x ^ (2 * n) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        ((1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i)) *
            (mooreLinearCoeff (n - i) * x ^ (2 * (n - i)))
          = ((1 / (2 * (i : ℝ) + 1)) * mooreLinearCoeff (n - i)) *
              (x ^ (2 * i) * x ^ (2 * (n - i))) := by ring
        _ = ((1 / (2 * (i : ℝ) + 1)) * mooreLinearCoeff (n - i)) * x ^ (2 * n) := by
              rw [hpow]
    rw [hcongr, sum_inv_odd_mul_mooreLinearCoeff]
    split_ifs with hn
    · subst hn
      simp
    · simp
  have htsum_ite : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [hb]
  rw [hlog_series.tsum_eq, hdiag, htsum_ite] at hcauchy
  have htsum :
      (∑' ℓ : ℕ, mooreLinearCoeff ℓ * x ^ (2 * ℓ)) =
        2 * x / Real.log ((1 + x) / (1 - x)) := by
    apply (eq_div_iff hlog_ne).mpr
    calc
      (∑' ℓ : ℕ, mooreLinearCoeff ℓ * x ^ (2 * ℓ)) * Real.log ((1 + x) / (1 - x))
        = (Real.log ((1 + x) / (1 - x)) / (2 * x)) *
            (∑' ℓ : ℕ, mooreLinearCoeff ℓ * x ^ (2 * ℓ)) * (2 * x) := by
          field_simp [h2x_ne]
      _ = 1 * (2 * x) := by rw [hcauchy]
      _ = 2 * x := one_mul _
  rw [← htsum]
  exact (summable_mooreLinearCoeff_mul_pow hx1).hasSum

/-- For $0 < |v| < 1$ and $1 + (v / L_0) \xi > 0$, Moore's perturbation series
$\sum_{\ell = 0}^\infty \alpha_\ell(\xi)$ converges to the exact logarithmic conformal
transformation `linearConformalR L₀ v ξ` (`main.tex:209-213`). -/
theorem hasSum_mooreLinearAlpha {L₀ v ξ : ℝ} (hv0 : v ≠ 0) (hv1 : |v| < 1)
    (hξ : 0 < 1 + (v / L₀) * ξ) :
    HasSum (fun ℓ : ℕ ↦ mooreLinearAlpha L₀ v ℓ ξ) (linearConformalR L₀ v ξ) := by
  have hmul :=
    (hasSum_mooreLinearCoeff_mul_pow hv0 hv1).mul_left (Real.log (1 + (v / L₀) * ξ) / v)
  convert hmul using 1
  · ext ℓ
    rw [mooreLinearAlpha_def]
    ring
  · rw [linearConformalR_def, abs_of_pos hξ]
    field_simp [hv0]

/-- As the truncation order $n \to \infty$, the truncated boundary difference
$R_n(t + L(t)) - R_n(t - L(t))$ in Eq. (14) (`\label{eq:series_coefs}`, `main.tex:215-218`)
converges to $2$. -/
theorem tendsto_mooreLinearTruncatedR_boundary_eq {L₀ v t : ℝ} (hL₀ : 0 < L₀) (hv0 : v ≠ 0)
    (hv1 : |v| < 1) (ht : 0 < 1 + (v / L₀) * t) :
    Tendsto
      (fun n : ℕ ↦
        mooreLinearTruncatedR L₀ v n (t + linearLength L₀ v t) -
          mooreLinearTruncatedR L₀ v n (t - linearLength L₀ v t))
      atTop (𝓝 2) := by
  have hv_bounds : -1 < v ∧ v < 1 := abs_lt.mp hv1
  have h1v_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hlog_ne : Real.log ((1 + v) / (1 - v)) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one (div_pos h1v_pos h1mv_pos)
    intro hEq
    have h1 : 1 + v = 1 - v := (div_eq_one_iff_eq (ne_of_gt h1mv_pos)).mp hEq
    exact hv0 (by linarith)
  have hseries :
      HasSum (fun ℓ : ℕ ↦ mooreLinearCoeff ℓ * v ^ (2 * ℓ) / v)
        (2 / Real.log ((1 + v) / (1 - v))) := by
    have hmul := (hasSum_mooreLinearCoeff_mul_pow hv0 hv1).mul_right v⁻¹
    convert hmul using 1
    · ext ℓ
      ring
    · field_simp [hv0]
  have htendsto :=
    ((hseries.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
      (Real.log ((1 + v) / (1 - v))))
  have hlim :
      Real.log ((1 + v) / (1 - v)) * (2 / Real.log ((1 + v) / (1 - v))) = 2 :=
    mul_div_cancel₀ 2 hlog_ne
  rw [hlim] at htendsto
  refine htendsto.congr fun n ↦ ?_
  dsimp [Function.comp]
  exact (mooreLinearTruncatedR_boundary_eq hL₀ hv1 ht n).symm

end Papers.arxiv_2408_16483
