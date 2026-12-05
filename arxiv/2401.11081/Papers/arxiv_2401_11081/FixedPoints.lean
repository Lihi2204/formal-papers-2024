module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2401_11081.Defs

/-!
# Fixed-Point Analysis for Aggregate Response Learning

This module establishes the algebraic and analytic theory of the scalar variance and bias
fixed-point systems for aggregate response learning from `arXiv:2401.11081v1` under standard Lean
axioms:

1. **Variance fixed-point existence, uniqueness, and Stieltjes identities**: closed-form positive
   root witnesses `varFixedPointU` and `varFixedPointV`, existence and uniqueness
   `existsUnique_isVarFixedPoint` for both $\rho > 0, \psi > 1$ and $\rho = 0, \psi > k$, the
   variance-to-companion relation `varFixedPoint_v_eq`, and the Stieltjes derivative identity
   `varFixedPoint_stieltjes_deriv_eq`.
2. **Bias fixed-point bijection and trace-to-bias identities**: interval confinement
   `nonneg_fixedPoint_mem_Ioo` for nonnegative roots when $\rho \in (0, 1]$, the rational
   bijection `isBiasFixedPoint_iff_of_isVarFixedPoint` between `IsVarFixedPoint` and
   `IsBiasFixedPoint`, existence and uniqueness `existsUnique_isBiasFixedPoint` with witness
   `biasFixedPoint`, and the trace-to-bias algebraic bridges `etaSq_trace_eq_div_v`,
   `asymptoticBiasFormula_eq_add_div_v`, and `biasKKT_etaSq_iff`.

## Main declarations

* `Papers.«arxiv-2401.11081».varFixedPoint_eq2_iff_v_eq`,
  `Papers.«arxiv-2401.11081».varFixedPointU`,
  `Papers.«arxiv-2401.11081».varFixedPointV`,
  `Papers.«arxiv-2401.11081».existsUnique_isVarFixedPoint`,
  `Papers.«arxiv-2401.11081».varFixedPoint_v_eq`,
  `Papers.«arxiv-2401.11081».varFixedPoint_stieltjes_deriv_eq`
* `Papers.«arxiv-2401.11081».nonneg_fixedPoint_mem_Ioo`,
  `Papers.«arxiv-2401.11081».isBiasFixedPoint_iff_of_isVarFixedPoint`,
  `Papers.«arxiv-2401.11081».biasFixedPoint`,
  `Papers.«arxiv-2401.11081».existsUnique_isBiasFixedPoint`,
  `Papers.«arxiv-2401.11081».etaSq_trace_eq_div_v`,
  `Papers.«arxiv-2401.11081».asymptoticBiasFormula_eq_add_div_v`,
  `Papers.«arxiv-2401.11081».biasKKT_etaSq_iff`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  `\label{thm:main}`, `\label{eq:bias}`, `\label{eq:var}`.
* `main_thm_proof.tex`:
  `\label{lem:bias}`, `\label{lem:var}`.
-/

public section

namespace Papers.arxiv_2401_11081

/-! ### Variance fixed-point algebra, existence, and uniqueness -/

section VarianceFixedPoint

/-- Any solution $(v, u)$ of `IsVarFixedPoint ψ k ρ v u` with $k > 0$ and $\rho \ge 0$ forces
$\psi > 0$. -/
theorem isVarFixedPoint_psi_pos {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) : 0 < ψ := by
  rw [isVarFixedPoint_iff] at h
  rcases h with ⟨hu, heq1, -⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hu1 : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  have hfac_pos : 0 < 1 / (1 + u) + ρ * ((k : ℝ) - 1) / (ρ + u) := by
    have hnonneg : 0 ≤ ρ * ((k : ℝ) - 1) / (ρ + u) :=
      div_nonneg (mul_nonneg hρ (by linarith)) hρu.le
    have hinv : 0 < 1 / (1 + u) := one_div_pos.mpr hu1
    linarith
  have hmul : ψ * (1 / (1 + u) + ρ * ((k : ℝ) - 1) / (ρ + u)) = (k : ℝ) := by
    calc
      ψ * (1 / (1 + u) + ρ * ((k : ℝ) - 1) / (ρ + u)) =
          ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) := by ring
      _ = (k : ℝ) := heq1
  nlinarith

/-- Given the first variance fixed-point equation in $u > 0$, the second variance fixed-point
equation holds if and only if
$v = u \bigl(1 + \frac{\rho (k - 1) (1 + u)^2}{(\rho + u)^2}\bigr)$. -/
theorem varFixedPoint_eq2_iff_v_eq {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hu : 0 < u)
    (heq1 : ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ)) :
    ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = (k : ℝ) ↔
      v = u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2) := by
  have hψ : 0 < ψ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hu1 : 0 < 1 + u := by linarith
    have hρu : 0 < ρ + u := by linarith
    have hfac : 0 < 1 / (1 + u) + ρ * ((k : ℝ) - 1) / (ρ + u) := by
      have hnonneg : 0 ≤ ρ * ((k : ℝ) - 1) / (ρ + u) :=
        div_nonneg (mul_nonneg hρ (by linarith)) hρu.le
      have hinv : 0 < 1 / (1 + u) := one_div_pos.mpr hu1
      linarith
    have hmul : ψ * (1 / (1 + u) + ρ * ((k : ℝ) - 1) / (ρ + u)) = (k : ℝ) := by
      linear_combination heq1
    nlinarith
  have hu1 : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  have hdiff :
      ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 -
          (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u)) =
        ψ / (1 + u) ^ 2 *
          (v - u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2)) := by
    field_simp
    ring
  constructor
  · intro heq2
    have hzero :
        ψ / (1 + u) ^ 2 *
          (v - u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2)) = 0 := by
      rw [← hdiff, heq2, heq1, sub_self]
    have hcoef_ne : ψ / (1 + u) ^ 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hzero with hbad | hv
    · exact absurd hbad hcoef_ne
    · exact sub_eq_zero.mp hv
  · intro hv
    have hzero :
        ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 -
          (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u)) = 0 := by
      rw [hdiff, hv, sub_self, mul_zero]
    linarith

/-- Explicit algebraic formula expressing $v$ in terms of $u$ for any variance fixed point
$(v, u)$: $v = u \bigl(1 + \frac{\rho (k - 1) (1 + u)^2}{(\rho + u)^2}\bigr)$. -/
theorem varFixedPoint_v_eq {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    v = u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2) := by
  rw [isVarFixedPoint_iff] at h
  exact (varFixedPoint_eq2_iff_v_eq hk hρ h.1 h.2.1).mp h.2.2

/-- For any variance fixed point $(v, u)$ with $k > 0$ and $\rho \ge 0$, $u \le v$ and $v > 0$. -/
theorem varFixedPoint_u_le_v {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) : u ≤ v := by
  have hv := varFixedPoint_v_eq h hk hρ
  rw [isVarFixedPoint_iff] at h
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu : 0 < u := h.1
  have hρu : 0 < ρ + u := by linarith
  have hterm : 0 ≤ ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2 := by
    refine div_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (mul_nonneg hρ (by linarith)) (sq_nonneg _)
  rw [hv]
  nlinarith

/-- Strict positivity $v > 0$ for any variance fixed point $(v, u)$ with $k > 0$ and
$\rho \ge 0$. -/
theorem varFixedPoint_v_pos {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) : 0 < v := by
  have hle := varFixedPoint_u_le_v h hk hρ
  rw [isVarFixedPoint_iff] at h
  linarith [h.1]

/-- Stieltjes-transform derivative identity for any variance fixed point $(v, u)$:
$u^2 - \psi \bigl(\frac{1}{k} (\frac{u}{1 + u})^2 +
\frac{k - 1}{k} (\frac{\rho u}{\rho + u})^2\bigr) = \frac{u^2 \psi v}{k (1 + u)^2}$. -/
theorem varFixedPoint_stieltjes_deriv_eq {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    u ^ 2 -
        ψ * ((1 / (k : ℝ)) * (u / (1 + u)) ^ 2 +
          (((k : ℝ) - 1) / (k : ℝ)) * (ρ * u / (ρ + u)) ^ 2) =
      u ^ 2 * ψ * v / ((k : ℝ) * (1 + u) ^ 2) := by
  rw [isVarFixedPoint_iff] at h
  rcases h with ⟨hu, -, heq2⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu1 : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  have hkey :
      u ^ 2 -
          ψ * ((1 / (k : ℝ)) * (u / (1 + u)) ^ 2 +
            (((k : ℝ) - 1) / (k : ℝ)) * (ρ * u / (ρ + u)) ^ 2) -
        u ^ 2 * ψ * v / ((k : ℝ) * (1 + u) ^ 2) =
      u ^ 2 / (k : ℝ) *
        ((k : ℝ) -
          (ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2)) := by
    field_simp
    ring
  have hsub :
      u ^ 2 -
          ψ * ((1 / (k : ℝ)) * (u / (1 + u)) ^ 2 +
            (((k : ℝ) - 1) / (k : ℝ)) * (ρ * u / (ρ + u)) ^ 2) -
        u ^ 2 * ψ * v / ((k : ℝ) * (1 + u) ^ 2) = 0 := by
    rw [hkey, heq2, sub_self, mul_zero]
  exact sub_eq_zero.mp hsub

/-- Strict positivity of the Stieltjes derivative denominator at any variance fixed point
$(v, u)$ with $k > 0$ and $\rho \ge 0$. -/
theorem varFixedPoint_stieltjes_deriv_pos {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    0 <
      u ^ 2 -
        ψ * ((1 / (k : ℝ)) * (u / (1 + u)) ^ 2 +
          (((k : ℝ) - 1) / (k : ℝ)) * (ρ * u / (ρ + u)) ^ 2) := by
  have hψ : 0 < ψ := isVarFixedPoint_psi_pos h hk hρ
  have hv : 0 < v := varFixedPoint_v_pos h hk hρ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [varFixedPoint_stieltjes_deriv_eq h hk hρ]
  rw [isVarFixedPoint_iff] at h
  have hu : 0 < u := h.1
  have hu1 : 0 < 1 + u := by linarith
  positivity

/-- Reciprocal of the Stieltjes derivative identity at any variance fixed point $(v, u)$. -/
theorem varFixedPoint_stieltjes_deriv_inv_eq {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (h : IsVarFixedPoint ψ k ρ v u) (hk : 0 < k) (hρ : 0 ≤ ρ) :
    (u ^ 2 -
        ψ * ((1 / (k : ℝ)) * (u / (1 + u)) ^ 2 +
          (((k : ℝ) - 1) / (k : ℝ)) * (ρ * u / (ρ + u)) ^ 2))⁻¹ =
      (k : ℝ) * (1 + u) ^ 2 / (u ^ 2 * ψ * v) := by
  rw [varFixedPoint_stieltjes_deriv_eq h hk hρ, inv_div]

/-- Closed-form positive companion root $u_*(\psi, k, \rho)$ of the variance fixed-point
quadratic
$k u^2 + \bigl(k (1 + \rho) - \psi (1 + \rho (k - 1))\bigr) u + k \rho (1 - \psi) = 0$. -/
noncomputable def varFixedPointU (ψ : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  let b := (k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))
  (-b + Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1))) / (2 * (k : ℝ))

lemma varFixedPointU_def (ψ : ℝ) (k : ℕ) (ρ : ℝ) :
    varFixedPointU ψ k ρ =
      (-(((k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1)))) +
          Real.sqrt
            (((k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))) ^ 2 +
              4 * (k : ℝ) ^ 2 * ρ * (ψ - 1))) /
        (2 * (k : ℝ)) := by rfl

/-- Closed-form variance fixed-point parameter $v_*(\psi, k, \rho)$ associated with
`varFixedPointU ψ k ρ`. -/
noncomputable def varFixedPointV (ψ : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  let u := varFixedPointU ψ k ρ
  u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2)

lemma varFixedPointV_def (ψ : ℝ) (k : ℕ) (ρ : ℝ) :
    varFixedPointV ψ k ρ =
      varFixedPointU ψ k ρ *
        (1 +
          ρ * ((k : ℝ) - 1) * (1 + varFixedPointU ψ k ρ) ^ 2 /
            (ρ + varFixedPointU ψ k ρ) ^ 2) := by rfl

private lemma varFixedPoint_quad_iff {ψ : ℝ} {k : ℕ} {ρ u : ℝ}
    (hu : 0 < u) (hρ : 0 ≤ ρ) :
    ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) ↔
      (k : ℝ) * u ^ 2 +
          ((k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))) * u +
          (k : ℝ) * ρ * (1 - ψ) =
        0 := by
  have hu1 : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  have hident :
      (1 + u) * (ρ + u) *
          ((k : ℝ) - (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u))) =
        (k : ℝ) * u ^ 2 +
          ((k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))) * u +
          (k : ℝ) * ρ * (1 - ψ) := by
    field_simp
    ring
  constructor
  · intro heq
    rw [← hident, heq, sub_self, mul_zero]
  · intro hquad
    have hprod :
        (1 + u) * (ρ + u) *
          ((k : ℝ) - (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u))) = 0 := by
      rw [hident, hquad]
    have hne : (1 + u) * (ρ + u) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hprod with hbad | hdiff
    · exact absurd hbad hne
    · linarith

/-- Strict positivity $u_*(\psi, k, \rho) > 0$ whenever $k > 0$ and either $\rho > 0, \psi > 1$
or $\rho = 0, \psi > k$. -/
theorem varFixedPointU_pos {ψ : ℝ} {k : ℕ} {ρ : ℝ} (hk : 0 < k)
    (hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    0 < varFixedPointU ψ k ρ := by
  rw [varFixedPointU_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set b : ℝ := (k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))
  rcases hreg with ⟨hρ, hψ⟩ | ⟨rfl, hψ⟩
  · have hdisc_gt : b ^ 2 < b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by
      have hterm : 0 < 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by
        have hψ1 : 0 < ψ - 1 := by linarith
        positivity
      linarith
    have hdisc_nonneg : 0 ≤ b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) :=
      le_trans (sq_nonneg b) hdisc_gt.le
    have hsqrt_gt : b < Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1)) := by
      by_contra hle
      push Not at hle
      have hsqrt_nonneg := Real.sqrt_nonneg (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1))
      have hsq_le :
          Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1)) ^ 2 ≤ b ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt hdisc_nonneg] at hsq_le
      linarith
    exact div_pos (by linarith) (by positivity)
  · have hb : b = (k : ℝ) - ψ := by
      simp [b]
    have hb_neg : b < 0 := by linarith
    have hsqrt : Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * 0 * (ψ - 1)) = -b := by
      have hzero : b ^ 2 + 4 * (k : ℝ) ^ 2 * 0 * (ψ - 1) = (-b) ^ 2 := by ring
      rw [hzero, Real.sqrt_sq (by linarith)]
    rw [hsqrt]
    exact div_pos (by linarith) (by positivity)

/-- The closed-form witnesses `(varFixedPointV ψ k ρ, varFixedPointU ψ k ρ)` satisfy
`IsVarFixedPoint ψ k ρ`. -/
theorem varFixedPoint_spec {ψ : ℝ} {k : ℕ} {ρ : ℝ} (hk : 0 < k)
    (hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    IsVarFixedPoint ψ k ρ (varFixedPointV ψ k ρ) (varFixedPointU ψ k ρ) := by
  have hu_pos : 0 < varFixedPointU ψ k ρ := varFixedPointU_pos hk hreg
  have hρ_nonneg : 0 ≤ ρ := by
    rcases hreg with ⟨hρ, -⟩ | ⟨rfl, -⟩
    · exact hρ.le
    · exact le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set b : ℝ := (k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))
  have hdisc_nonneg : 0 ≤ b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by
    have h4 : 0 ≤ 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by
      rcases hreg with ⟨hρ, hψ⟩ | ⟨rfl, -⟩
      · have hψ1 : 0 < ψ - 1 := by linarith
        positivity
      · simp
    linarith [sq_nonneg b]
  have hquad :
      (k : ℝ) * varFixedPointU ψ k ρ ^ 2 + b * varFixedPointU ψ k ρ +
        (k : ℝ) * ρ * (1 - ψ) = 0 := by
    rw [varFixedPointU_def]
    set s := Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1))
    change (k : ℝ) * ((-b + s) / (2 * (k : ℝ))) ^ 2 +
      b * ((-b + s) / (2 * (k : ℝ))) +
      (k : ℝ) * ρ * (1 - ψ) = 0
    have hsq : s ^ 2 = b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) :=
      Real.sq_sqrt hdisc_nonneg
    field_simp
    linear_combination hsq
  have heq1 :
      ψ / (1 + varFixedPointU ψ k ρ) +
        ρ * ψ * ((k : ℝ) - 1) / (ρ + varFixedPointU ψ k ρ) = (k : ℝ) :=
    (varFixedPoint_quad_iff hu_pos hρ_nonneg).mpr hquad
  have heq2 :
      ψ * (1 + varFixedPointV ψ k ρ) / (1 + varFixedPointU ψ k ρ) ^ 2 +
        ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + varFixedPointU ψ k ρ) ^ 2 = (k : ℝ) :=
    (varFixedPoint_eq2_iff_v_eq hk hρ_nonneg hu_pos heq1).mpr (varFixedPointV_def ψ k ρ)
  rw [isVarFixedPoint_iff]
  exact ⟨hu_pos, heq1, heq2⟩

/-- Strict positivity $v_*(\psi, k, \rho) > 0$ whenever $k > 0$ and either $\rho > 0, \psi > 1$
or $\rho = 0, \psi > k$. -/
theorem varFixedPointV_pos {ψ : ℝ} {k : ℕ} {ρ : ℝ} (hk : 0 < k)
    (hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    0 < varFixedPointV ψ k ρ := by
  have hρ_nonneg : 0 ≤ ρ := by
    rcases hreg with ⟨hρ, -⟩ | ⟨rfl, -⟩
    · exact hρ.le
    · exact le_rfl
  exact varFixedPoint_v_pos (varFixedPoint_spec hk hreg) hk hρ_nonneg

/-- Uniqueness of the variance fixed point: any $(v, u)$ satisfying `IsVarFixedPoint ψ k ρ v u`
coincides with `(varFixedPointV ψ k ρ, varFixedPointU ψ k ρ)`. -/
theorem varFixedPoint_unique {ψ : ℝ} {k : ℕ} {ρ v u : ℝ} (hk : 0 < k)
    (hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (h : IsVarFixedPoint ψ k ρ v u) :
    v = varFixedPointV ψ k ρ ∧ u = varFixedPointU ψ k ρ := by
  have hρ_nonneg : 0 ≤ ρ := by
    rcases hreg with ⟨hρ, -⟩ | ⟨rfl, -⟩
    · exact hρ.le
    · exact le_rfl
  have hv_form : v = u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2) :=
    varFixedPoint_v_eq h hk hρ_nonneg
  rw [isVarFixedPoint_iff] at h
  rcases h with ⟨hu, heq1, -⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set b : ℝ := (k : ℝ) * (1 + ρ) - ψ * (1 + ρ * ((k : ℝ) - 1))
  have hquad_u : (k : ℝ) * u ^ 2 + b * u + (k : ℝ) * ρ * (1 - ψ) = 0 :=
    (varFixedPoint_quad_iff hu hρ_nonneg).mp heq1
  have hspec := varFixedPoint_spec hk hreg
  rw [isVarFixedPoint_iff] at hspec
  have hquad_u0 :
      (k : ℝ) * varFixedPointU ψ k ρ ^ 2 + b * varFixedPointU ψ k ρ +
        (k : ℝ) * ρ * (1 - ψ) = 0 :=
    (varFixedPoint_quad_iff hspec.1 hρ_nonneg).mp hspec.2.1
  have hu_eq : u = varFixedPointU ψ k ρ := by
    set s := Real.sqrt (b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1))
    set u₂ := (-b - s) / (2 * (k : ℝ))
    have hu₂_nonpos : u₂ ≤ 0 := by
      rcases hreg with ⟨hρ, hψ⟩ | ⟨rfl, hψ⟩
      · have hdisc_gt : b ^ 2 < b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by
          have hψ1 : 0 < ψ - 1 := by linarith
          have hterm : 0 < 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) := by positivity
          linarith
        have hdisc_nonneg : 0 ≤ b ^ 2 + 4 * (k : ℝ) ^ 2 * ρ * (ψ - 1) :=
          le_trans (sq_nonneg b) hdisc_gt.le
        have hs_ge : -b ≤ s := by
          by_contra hlt
          push Not at hlt
          have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
          have hsq_le : s ^ 2 ≤ b ^ 2 := by nlinarith
          rw [Real.sq_sqrt hdisc_nonneg] at hsq_le
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      · have hb : b = (k : ℝ) - ψ := by simp [b]
        have hs_eq : s = -b := by
          have hzero : b ^ 2 + 4 * (k : ℝ) ^ 2 * 0 * (ψ - 1) = (-b) ^ 2 := by ring
          dsimp [s]
          rw [hzero, Real.sqrt_sq (by linarith)]
        have hu₂_zero : u₂ = 0 := by
          dsimp [u₂]
          rw [hs_eq]
          ring
        linarith
    have hsum : varFixedPointU ψ k ρ + u₂ = -b / (k : ℝ) := by
      rw [varFixedPointU_def]
      dsimp [u₂, s, b]
      field_simp
      ring
    have hdiff_quad :
        (u - varFixedPointU ψ k ρ) * ((k : ℝ) * (u + varFixedPointU ψ k ρ) + b) = 0 := by
      linear_combination hquad_u - hquad_u0
    rcases mul_eq_zero.mp hdiff_quad with hzero | hother
    · exact sub_eq_zero.mp hzero
    · exfalso
      have hb_eq : b = -(k : ℝ) * (varFixedPointU ψ k ρ + u₂) := by
        field_simp at hsum
        linarith
      rw [hb_eq] at hother
      have hlin : (k : ℝ) * (u - u₂) = 0 := by linear_combination hother
      have hu_pos_diff : 0 < (k : ℝ) * (u - u₂) := mul_pos hk_pos (by linarith)
      linarith
  refine ⟨?_, hu_eq⟩
  rw [hv_form, hu_eq, varFixedPointV_def]

/-- Existence and uniqueness of the variance fixed point $(v_*, u_*)$ whenever $k > 0$ and either
$\rho > 0, \psi > 1$ or $\rho = 0, \psi > k$. -/
theorem existsUnique_isVarFixedPoint {ψ : ℝ} {k : ℕ} {ρ : ℝ} (hk : 0 < k)
    (hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    ∃! vu : ℝ × ℝ, IsVarFixedPoint ψ k ρ vu.1 vu.2 := by
  refine ⟨(varFixedPointV ψ k ρ, varFixedPointU ψ k ρ), varFixedPoint_spec hk hreg, ?_⟩
  rintro ⟨v, u⟩ hvu
  obtain ⟨hv, hu⟩ := varFixedPoint_unique hk hreg hvu
  exact Prod.ext hv hu

end VarianceFixedPoint

/-! ### Bias fixed-point confinement, bijection, and trace-to-bias identities -/

section BiasFixedPoint

/-- Every nonnegative root $\alpha \notin \{0, 1\}$ of
$\rho + \frac{\psi}{k (1 - \alpha)} - 1 = \frac{\psi}{k \alpha} \rho (k - 1)$ with $k > 1$,
$0 < \rho \le 1$, and $\psi > 0$ lies strictly inside $(0, 1)$. -/
theorem nonneg_fixedPoint_mem_Ioo {ψ : ℝ} {k : ℕ} {ρ α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 0 < ψ)
    (hα0 : 0 ≤ α) (hne0 : α ≠ 0) (hne1 : α ≠ 1)
    (heq : ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1)) :
    0 < α ∧ α < 1 := by
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 hne0.symm
  refine ⟨hα_pos, ?_⟩
  by_contra hge
  push Not at hge
  have hgt : 1 < α := lt_of_le_of_ne hge hne1.symm
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdenom_neg : (k : ℝ) * (1 - α) < 0 := mul_neg_of_pos_of_neg hk_pos (by linarith)
  have hlhs_neg : ρ + ψ / ((k : ℝ) * (1 - α)) - 1 < 0 := by
    have hdiv_neg : ψ / ((k : ℝ) * (1 - α)) < 0 := div_neg_of_pos_of_neg hψ hdenom_neg
    linarith
  have hrhs_pos : 0 < ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1) := by
    have hk_sub : 0 < (k : ℝ) - 1 := by linarith
    positivity
  linarith

/-- Forward rational parametrization mapping any variance fixed point $(v, u)$ (for $k > 1$,
$\rho > 0$, $\psi > 1$) to the bias fixed point $\alpha = 1 - \frac{\psi}{k (1 + u)} \in (0, 1)$
together with the companion identities $1 + u = \frac{\psi}{k (1 - \alpha)}$ and
$\rho + u = \frac{\rho \psi (k - 1)}{k \alpha}$. -/
theorem isBiasFixedPoint_of_isVarFixedPoint {ψ : ℝ} {k : ℕ} {ρ v u : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (hvu : IsVarFixedPoint ψ k ρ v u) :
    let α := 1 - ψ / ((k : ℝ) * (1 + u))
    IsBiasFixedPoint ψ k ρ α ∧
      1 + u = ψ / ((k : ℝ) * (1 - α)) ∧
      ρ + u = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := by
  dsimp only
  rw [isVarFixedPoint_iff] at hvu
  rcases hvu with ⟨hu, heq1, -⟩
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hψ_pos : 0 < ψ := by linarith
  have hu1 : 0 < 1 + u := by linarith
  have hρu : 0 < ρ + u := by linarith
  set α := 1 - ψ / ((k : ℝ) * (1 + u))
  have h1_sub_α : 1 - α = ψ / ((k : ℝ) * (1 + u)) := by ring
  have hα_eq : α = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u)) := by
    have hdiv : ψ / ((k : ℝ) * (1 + u)) + ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u)) = 1 := by
      have hmul :
          (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u)) / (k : ℝ) =
            (k : ℝ) / (k : ℝ) :=
        congrArg (· / (k : ℝ)) heq1
      rw [div_self hk_pos.ne'] at hmul
      calc
        ψ / ((k : ℝ) * (1 + u)) + ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * (ρ + u)) =
            (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u)) / (k : ℝ) := by
          field_simp
        _ = 1 := hmul
    linarith
  have hα_pos : 0 < α := by
    rw [hα_eq]
    positivity
  have hα_lt1 : α < 1 := by
    have h1_sub_pos : 0 < 1 - α := by
      rw [h1_sub_α]
      positivity
    linarith
  have hu1_eq : 1 + u = ψ / ((k : ℝ) * (1 - α)) := by
    rw [h1_sub_α]
    field_simp
  have hρu_eq : ρ + u = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := by
    have hα_ne : α ≠ 0 := hα_pos.ne'
    rw [hα_eq] at hα_ne ⊢
    field_simp
  refine ⟨?_, hu1_eq, hρu_eq⟩
  rw [isBiasFixedPoint_iff]
  refine ⟨hα_pos, hα_lt1, ?_⟩
  have hdiff : ρ + (1 + u) - 1 = ρ + u := by ring
  calc
    ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ρ + (1 + u) - 1 := by rw [← hu1_eq]
    _ = ρ + u := hdiff
    _ = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := hρu_eq
    _ = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1) := by ring

/-- Exact bijection characterizing `IsBiasFixedPoint ψ k ρ α` in terms of any variance fixed point
$(v, u)$ via $\alpha = 1 - \frac{\psi}{k (1 + u)}$ when $k > 1$, $\rho > 0$, and $\psi > 1$. -/
theorem isBiasFixedPoint_iff_of_isVarFixedPoint {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (hvu : IsVarFixedPoint ψ k ρ v u) :
    IsBiasFixedPoint ψ k ρ α ↔ α = 1 - ψ / ((k : ℝ) * (1 + u)) := by
  constructor
  · intro hα
    rw [isBiasFixedPoint_iff] at hα
    rcases hα with ⟨hα_pos, hα_lt1, heq⟩
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_sub : 0 < (k : ℝ) - 1 := by linarith
    have hψ_pos : 0 < ψ := by linarith
    have h1_sub_pos : 0 < 1 - α := by linarith
    set u' : ℝ := ψ / ((k : ℝ) * (1 - α)) - 1
    have hu'1 : 1 + u' = ψ / ((k : ℝ) * (1 - α)) := by ring
    have hu'1_pos : 0 < 1 + u' := by
      rw [hu'1]
      positivity
    have hρu' : ρ + u' = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := by
      calc
        ρ + u' = ρ + ψ / ((k : ℝ) * (1 - α)) - 1 := by
          dsimp [u']
          ring
        _ = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1) := heq
        _ = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := by ring
    have hρu'_pos : 0 < ρ + u' := by
      rw [hρu']
      positivity
    have heq1' : ψ / (1 + u') + ρ * ψ * ((k : ℝ) - 1) / (ρ + u') = (k : ℝ) := by
      have hterm1 : ψ / (1 + u') = (k : ℝ) * (1 - α) := by
        rw [hu'1]
        field_simp
      have hterm2 : ρ * ψ * ((k : ℝ) - 1) / (ρ + u') = (k : ℝ) * α := by
        rw [hρu']
        field_simp
      rw [hterm1, hterm2]
      ring
    have hu'_pos : 0 < u' := by
      by_contra hle
      push Not at hle
      have hbound1 : ψ ≤ ψ / (1 + u') := by
        rw [le_div_iff₀ hu'1_pos]
        nlinarith
      have hbound2 : ψ * ((k : ℝ) - 1) ≤ ρ * ψ * ((k : ℝ) - 1) / (ρ + u') := by
        rw [le_div_iff₀ hρu'_pos]
        have hmul_pos : 0 < ψ * ((k : ℝ) - 1) := by positivity
        nlinarith
      have hgt : (k : ℝ) < ψ + ψ * ((k : ℝ) - 1) := by
        have hsum : ψ + ψ * ((k : ℝ) - 1) = ψ * (k : ℝ) := by ring
        nlinarith
      linarith
    set v' : ℝ := u' * (1 + ρ * ((k : ℝ) - 1) * (1 + u') ^ 2 / (ρ + u') ^ 2)
    have hvu' : IsVarFixedPoint ψ k ρ v' u' := by
      rw [isVarFixedPoint_iff]
      exact ⟨hu'_pos, heq1', (varFixedPoint_eq2_iff_v_eq (by omega) hρ.le hu'_pos heq1').mpr rfl⟩
    have hu_eq : u' = u := by
      have hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) := Or.inl ⟨hρ, hψ⟩
      have hu1_uniq := (varFixedPoint_unique (by omega) hreg hvu').2
      have hu2_uniq := (varFixedPoint_unique (by omega) hreg hvu).2
      exact hu1_uniq.trans hu2_uniq.symm
    have h1u : 1 + u = ψ / ((k : ℝ) * (1 - α)) := by rw [← hu_eq, hu'1]
    have h1_sub : 1 - α = ψ / ((k : ℝ) * (1 + u)) := by
      have hu1_pos' : 0 < 1 + u := by linarith
      field_simp at h1u ⊢
      linarith
    linarith
  · rintro rfl
    exact (isBiasFixedPoint_of_isVarFixedPoint hk hρ hψ hvu).1

/-- Companion identities $1 + u = \frac{\psi}{k (1 - \alpha)}$ and
$\rho + u = \frac{\rho \psi (k - 1)}{k \alpha}$ linking any variance fixed point $(v, u)$ and bias
fixed point $\alpha$. -/
theorem fixedPoints_u_relations {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    1 + u = ψ / ((k : ℝ) * (1 - α)) ∧
      ρ + u = ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α) := by
  have hα_eq : α = 1 - ψ / ((k : ℝ) * (1 + u)) :=
    (isBiasFixedPoint_iff_of_isVarFixedPoint hk hρ hψ hvu).mp hα
  subst hα_eq
  exact (isBiasFixedPoint_of_isVarFixedPoint hk hρ hψ hvu).2

/-- Closed-form bias fixed point $\alpha_*(\psi, k, \rho) = 1 - \frac{\psi}{k (1 + u_*)}$. -/
noncomputable def biasFixedPoint (ψ : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  1 - ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ))

lemma biasFixedPoint_def (ψ : ℝ) (k : ℕ) (ρ : ℝ) :
    biasFixedPoint ψ k ρ = 1 - ψ / ((k : ℝ) * (1 + varFixedPointU ψ k ρ)) := by rfl

/-- `biasFixedPoint ψ k ρ` satisfies `IsBiasFixedPoint ψ k ρ` for $k > 1$, $\rho > 0$, and
$\psi > 1$. -/
theorem biasFixedPoint_spec {ψ : ℝ} {k : ℕ} {ρ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) :
    IsBiasFixedPoint ψ k ρ (biasFixedPoint ψ k ρ) := by
  have hvu := varFixedPoint_spec (by omega : 0 < k) (Or.inl ⟨hρ, hψ⟩)
  exact (isBiasFixedPoint_of_isVarFixedPoint hk hρ hψ hvu).1

/-- Strict positivity $0 < \alpha_*(\psi, k, \rho)$ for $k > 1$, $\rho > 0$, and $\psi > 1$. -/
theorem biasFixedPoint_pos {ψ : ℝ} {k : ℕ} {ρ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) :
    0 < biasFixedPoint ψ k ρ := by
  have h := biasFixedPoint_spec hk hρ hψ
  rw [isBiasFixedPoint_iff] at h
  exact h.1

/-- Upper bound $\alpha_*(\psi, k, \rho) < 1$ for $k > 1$, $\rho > 0$, and $\psi > 1$. -/
theorem biasFixedPoint_lt_one {ψ : ℝ} {k : ℕ} {ρ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) :
    biasFixedPoint ψ k ρ < 1 := by
  have h := biasFixedPoint_spec hk hρ hψ
  rw [isBiasFixedPoint_iff] at h
  exact h.2.1

/-- Uniqueness of the bias fixed point: any $\alpha$ satisfying `IsBiasFixedPoint ψ k ρ α` equals
`biasFixedPoint ψ k ρ`. -/
theorem biasFixedPoint_unique {ψ : ℝ} {k : ℕ} {ρ α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (hα : IsBiasFixedPoint ψ k ρ α) :
    α = biasFixedPoint ψ k ρ := by
  have hvu := varFixedPoint_spec (by omega : 0 < k) (Or.inl ⟨hρ, hψ⟩)
  exact (isBiasFixedPoint_iff_of_isVarFixedPoint hk hρ hψ hvu).mp hα

/-- Existence and uniqueness of $\alpha_* \in (0, 1)$ satisfying `IsBiasFixedPoint ψ k ρ α_*` for
$k > 1$, $\rho > 0$, and $\psi > 1$. -/
theorem existsUnique_isBiasFixedPoint {ψ : ℝ} {k : ℕ} {ρ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) :
    ∃! α : ℝ, IsBiasFixedPoint ψ k ρ α :=
  ⟨biasFixedPoint ψ k ρ, biasFixedPoint_spec hk hρ hψ,
    fun _ hα ↦ biasFixedPoint_unique hk hρ hψ hα⟩

/-- When $0 < \rho \le 1$, $k > 1$, and $\psi > 1$, `biasFixedPoint ψ k ρ` is the unique root over
all nonnegative $\alpha \notin \{0, 1\}$ of the bias fixed-point equation. -/
theorem existsUnique_nonneg_biasFixedPoint {ψ : ℝ} {k : ℕ} {ρ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ) :
    ∃! α : ℝ,
      0 ≤ α ∧ α ≠ 0 ∧ α ≠ 1 ∧
        ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1) := by
  have hspec := biasFixedPoint_spec hk hρ hψ
  rw [isBiasFixedPoint_iff] at hspec
  rcases hspec with ⟨hpos, hlt1, heq⟩
  refine ⟨biasFixedPoint ψ k ρ, ⟨hpos.le, hpos.ne', hlt1.ne, heq⟩, ?_⟩
  rintro α ⟨hα0, hne0, hne1, hαeq⟩
  have hIoo := nonneg_fixedPoint_mem_Ioo hk hρ hρ1 (by linarith) hα0 hne0 hne1 hαeq
  exact biasFixedPoint_unique hk hρ hψ
    (isBiasFixedPoint_iff ψ k ρ α |>.mpr ⟨hIoo.1, hIoo.2, hαeq⟩)

/-- Trace-to-variance algebraic identity showing
$\frac{\alpha^2}{v} + \rho (1 - \alpha)^2 (\frac{1}{u} - \frac{1}{v}) =
\frac{k \alpha^2}{(k - 1) v}$ for any variance fixed point $(v, u)$ and bias fixed point
$\alpha$. -/
theorem etaSq_trace_eq_div_v {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    α ^ 2 / v + ρ * (1 - α) ^ 2 * (1 / u - 1 / v) =
      (k : ℝ) * α ^ 2 / (((k : ℝ) - 1) * v) := by
  obtain ⟨hu1_eq, hρu_eq⟩ := fixedPoints_u_relations hk hρ hψ hvu hα
  have hv_eq := varFixedPoint_v_eq hvu (by omega) hρ.le
  have hv_pos : 0 < v := varFixedPoint_v_pos hvu (by omega) hρ.le
  rw [isVarFixedPoint_iff] at hvu
  rw [isBiasFixedPoint_iff] at hα
  rcases hvu with ⟨hu_pos, -, -⟩
  rcases hα with ⟨hα_pos, hα_lt1, -⟩
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have h1_sub_pos : 0 < 1 - α := by linarith
  have hu1_pos : 0 < 1 + u := by linarith
  have hρu_pos : 0 < ρ + u := by linarith
  have hψ_pos : 0 < ψ := by linarith
  have hprod1 : (k : ℝ) * (1 - α) * (1 + u) = ψ := by
    field_simp at hu1_eq
    linarith
  have hprod2 : (k : ℝ) * α * (ρ + u) = ρ * ψ * ((k : ℝ) - 1) := by
    field_simp at hρu_eq
    linarith
  have hratio' : ρ * ((k : ℝ) - 1) * (1 + u) * (1 - α) = α * (ρ + u) := by
    have hcross :
        (k : ℝ) * (ρ * ((k : ℝ) - 1) * (1 + u) * (1 - α) - α * (ρ + u)) = 0 := by
      linear_combination ρ * ((k : ℝ) - 1) * hprod1 - hprod2
    rcases mul_eq_zero.mp hcross with hbad | hok
    · exact absurd hbad hk_pos.ne'
    · exact sub_eq_zero.mp hok
  have hinv_diff : 1 / u - 1 / v = ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (v * (ρ + u) ^ 2) := by
    have hv_sub : v - u = u * (ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2) := by
      linear_combination hv_eq
    calc
      1 / u - 1 / v = (v - u) / (u * v) := by field_simp
      _ = u * (ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2) / (u * v) := by rw [hv_sub]
      _ = ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (v * (ρ + u) ^ 2) := by
        field_simp
  rw [hinv_diff]
  have hsecond :
      ρ * (1 - α) ^ 2 * (ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (v * (ρ + u) ^ 2)) =
        α ^ 2 / (((k : ℝ) - 1) * v) := by
    have hsq :
        (ρ * ((k : ℝ) - 1) * (1 + u) * (1 - α)) ^ 2 = (α * (ρ + u)) ^ 2 :=
      congrArg (· ^ 2) hratio'
    field_simp
    linear_combination hsq
  rw [hsecond]
  field_simp
  ring

/-- The denominator in `asymptoticBiasFormula ψ k α` simplifies to $\frac{(k - 1) v}{k}$ for any
variance fixed point $(v, u)$ and bias fixed point $\alpha$. -/
theorem asymptoticBiasFormula_denom_eq {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    (((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) -
        (α / (1 - α)) ^ 2 * (1 / (k : ℝ)) -
        ((k : ℝ) - 1) / (k : ℝ) =
      ((k : ℝ) - 1) * v / (k : ℝ) := by
  obtain ⟨hu1_eq, hρu_eq⟩ := fixedPoints_u_relations hk hρ hψ hvu hα
  rw [isVarFixedPoint_iff] at hvu
  rw [isBiasFixedPoint_iff] at hα
  rcases hvu with ⟨hu_pos, -, heq2⟩
  rcases hα with ⟨hα_pos, hα_lt1, -⟩
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have h1_sub_pos : 0 < 1 - α := by linarith
  have hu1_pos : 0 < 1 + u := by linarith
  have hρu_pos : 0 < ρ + u := by linarith
  have hψ_pos : 0 < ψ := by linarith
  have h1_sub_inv : 1 / ((k : ℝ) * (1 - α)) = (1 + u) / ψ := by
    rw [hu1_eq]
    field_simp
  have hterm1 :
      (((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) =
        ((k : ℝ) - 1) * (1 + u) ^ 2 / ψ := by
    calc
      (((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) =
          ((k : ℝ) - 1) * ψ * (1 / ((k : ℝ) * (1 - α))) ^ 2 := by
        field_simp
      _ = ((k : ℝ) - 1) * ψ * ((1 + u) / ψ) ^ 2 := by rw [h1_sub_inv]
      _ = ((k : ℝ) - 1) * (1 + u) ^ 2 / ψ := by field_simp
  have hquot : α / (1 - α) = ρ * ((k : ℝ) - 1) * (1 + u) / (ρ + u) := by
    have hprod1 : (k : ℝ) * (1 - α) * (1 + u) = ψ := by
      field_simp at hu1_eq
      linarith
    have hprod2 : (k : ℝ) * α * (ρ + u) = ρ * ψ * ((k : ℝ) - 1) := by
      field_simp at hρu_eq
      linarith
    have hcross :
        (k : ℝ) * (α * (ρ + u) - ρ * ((k : ℝ) - 1) * (1 + u) * (1 - α)) = 0 := by
      linear_combination hprod2 - ρ * ((k : ℝ) - 1) * hprod1
    have heq_cross : α * (ρ + u) = ρ * ((k : ℝ) - 1) * (1 + u) * (1 - α) := by
      rcases mul_eq_zero.mp hcross with hbad | hok
      · exact absurd hbad hk_pos.ne'
      · exact sub_eq_zero.mp hok
    field_simp
    linear_combination heq_cross
  rw [hterm1, hquot]
  have hv_from_eq2 :
      (k : ℝ) - ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = ψ * (1 + v) / (1 + u) ^ 2 := by
    linarith
  calc
    ((k : ℝ) - 1) * (1 + u) ^ 2 / ψ -
        (ρ * ((k : ℝ) - 1) * (1 + u) / (ρ + u)) ^ 2 * (1 / (k : ℝ)) -
        ((k : ℝ) - 1) / (k : ℝ) =
      ((k : ℝ) - 1) / (k : ℝ) *
        ((1 + u) ^ 2 / ψ * ((k : ℝ) - ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2) - 1) := by
      field_simp
    _ = ((k : ℝ) - 1) / (k : ℝ) * ((1 + u) ^ 2 / ψ * (ψ * (1 + v) / (1 + u) ^ 2) - 1) := by
      rw [hv_from_eq2]
    _ = ((k : ℝ) - 1) * v / (k : ℝ) := by
      field_simp
      ring

/-- Strict positivity of the denominator in `asymptoticBiasFormula ψ k α` at the bias fixed point
$\alpha$. -/
theorem asymptoticBiasFormula_denom_pos {ψ : ℝ} {k : ℕ} {ρ α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (hα : IsBiasFixedPoint ψ k ρ α) :
    0 <
      (((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) -
        (α / (1 - α)) ^ 2 * (1 / (k : ℝ)) -
        ((k : ℝ) - 1) / (k : ℝ) := by
  have hvu := varFixedPoint_spec (by omega : 0 < k) (Or.inl ⟨hρ, hψ⟩)
  have hv_pos := varFixedPoint_v_pos hvu (by omega) hρ.le
  rw [asymptoticBiasFormula_denom_eq hk hρ hψ hvu hα]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  positivity

/-- Compact variance-parametrized form of `asymptoticBiasFormula ψ k α`:
$\mathrm{asymptoticBiasFormula}(\psi, k, \alpha) = \alpha^2 + \frac{k \alpha^2}{(k - 1) v}$. -/
theorem asymptoticBiasFormula_eq_add_div_v {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    asymptoticBiasFormula ψ k α = α ^ 2 + (k : ℝ) * α ^ 2 / (((k : ℝ) - 1) * v) := by
  rw [asymptoticBiasFormula_def, asymptoticBiasFormula_denom_eq hk hρ hψ hvu hα]
  have hv_pos : 0 < v := varFixedPoint_v_pos hvu (by omega) hρ.le
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  field_simp

/-- Trace decomposition form of `asymptoticBiasFormula ψ k α`:
$\mathrm{asymptoticBiasFormula}(\psi, k, \alpha) = \alpha^2 +
\bigl(\frac{\alpha^2}{v} + \rho (1 - \alpha)^2 (\frac{1}{u} - \frac{1}{v})\bigr)$. -/
theorem asymptoticBiasFormula_eq_add_trace {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    asymptoticBiasFormula ψ k α =
      α ^ 2 + (α ^ 2 / v + ρ * (1 - α) ^ 2 * (1 / u - 1 / v)) := by
  rw [etaSq_trace_eq_div_v hk hρ hψ hvu hα, asymptoticBiasFormula_eq_add_div_v hk hρ hψ hvu hα]

/-- Equivalence between the bias KKT linear equation for $\eta_*^2$ and the closed form
$\eta_*^2 = \frac{k \alpha^2}{(k - 1) v}$. -/
theorem biasKKT_etaSq_iff {ψ : ℝ} {k : ℕ} {ρ v u α ηSq : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    ηSq + (k : ℝ) * α ^ 2 / ((k : ℝ) - 1) +
        ηSq * α ^ 2 / ((1 - α) ^ 2 * ((k : ℝ) - 1)) =
      (ψ / (k : ℝ)) * (ηSq / (1 - α) ^ 2) ↔
      ηSq = (k : ℝ) * α ^ 2 / (((k : ℝ) - 1) * v) := by
  have hdenom := asymptoticBiasFormula_denom_eq hk hρ hψ hvu hα
  have hv_pos : 0 < v := varFixedPoint_v_pos hvu (by omega) hρ.le
  rw [isBiasFixedPoint_iff] at hα
  have h1_sub_pos : 0 < 1 - α := by linarith [hα.2.1]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hlin :
      (ψ / (k : ℝ)) * (ηSq / (1 - α) ^ 2) -
          (ηSq + ηSq * α ^ 2 / ((1 - α) ^ 2 * ((k : ℝ) - 1))) =
        ηSq * ((k : ℝ) / ((k : ℝ) - 1)) *
          ((((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) -
            (α / (1 - α)) ^ 2 * (1 / (k : ℝ)) -
            ((k : ℝ) - 1) / (k : ℝ)) := by
    field_simp
    ring
  rw [hdenom] at hlin
  have hlin' :
      (ψ / (k : ℝ)) * (ηSq / (1 - α) ^ 2) -
          (ηSq + ηSq * α ^ 2 / ((1 - α) ^ 2 * ((k : ℝ) - 1))) =
        ηSq * v := by
    rw [hlin]
    field_simp
  constructor
  · intro heq
    have hmul : ηSq * v = (k : ℝ) * α ^ 2 / ((k : ℝ) - 1) := by linarith
    field_simp at hmul ⊢
    linarith
  · intro hη
    have hmul : ηSq * v = (k : ℝ) * α ^ 2 / ((k : ℝ) - 1) := by
      rw [hη]
      field_simp
    linarith

/-- Direct verification of the bias KKT equation at
$\eta_*^2 = \frac{k \alpha^2}{(k - 1) v}$. -/
theorem biasKKT_etaSq_eq {ψ : ℝ} {k : ℕ} {ρ v u α : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ)
    (hvu : IsVarFixedPoint ψ k ρ v u) (hα : IsBiasFixedPoint ψ k ρ α) :
    let ηSq := (k : ℝ) * α ^ 2 / (((k : ℝ) - 1) * v)
    ηSq + (k : ℝ) * α ^ 2 / ((k : ℝ) - 1) +
        ηSq * α ^ 2 / ((1 - α) ^ 2 * ((k : ℝ) - 1)) =
      (ψ / (k : ℝ)) * (ηSq / (1 - α) ^ 2) :=
  (biasKKT_etaSq_iff hk hρ hψ hvu hα).mpr rfl

end BiasFixedPoint

end Papers.arxiv_2401_11081
