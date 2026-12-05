module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Leeuw, "Majorizing Stress Formula
   Two", arXiv:2407.18313, https://arxiv.org/abs/2407.18313. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.18313/README.md.
-/

public import Papers.arxiv_2407_18313.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dinkelbach Fractional Programming and Majorization Algorithm for Stress Formula Two

Formalization of Section 4 (`\label{majorization}`) of `arXiv:2407.18313`:
* Dinkelbach's fractional-programming auxiliary function `\omega(X, Y)`,
  Lemma `\ref{lem:dinkelbach}`, and the Rayleigh-quotient illustration.
* The repaired trace identity `\omega(X, Y) = \eta^2(\Delta) + (1 - \sigma_2(Y))\mathrm{tr}(X^T V X)
  - 2\,\mathrm{tr}(X^T B(X) X) + \sigma_2(Y)\,\mathrm{tr}(X^T M(X) X)` (Equation `(14)`).
* The classical SMACOF inequality `\mathrm{tr}(X^T B(X) X) \ge \mathrm{tr}(X^T B(Y) Y)`
  (Lemma `\ref{lem:smacof}`, Equation `(15)`) and the repaired stress-two Cauchy–Schwarz inequality
  `\mathrm{tr}(X^T M(X) X) \le \mathrm{tr}(X^T M(Y) X)` (Lemma `\ref{lem:neweq}`, Equation `(17)`).
* The majorizing quadratic `\xi(X, Y)`, positive semidefiniteness of
  `U(Y) = (1 - \sigma_2(Y)) V + \sigma_2(Y) M(Y)` for `\sigma_2(Y) \le 1`, unconditional range
  inclusion `\mathrm{range}(B(Y)) \subseteq \mathrm{range}(U(Y))` for `\sigma_2(Y) < 1`, the
  SMACOF-2 update `X^{(k+1)} = U(X^{(k)})^+ B(X^{(k)}) X^{(k)}`
  (`\eqref{eq:update}`, Equation `(20)`),
  one-step descent, multi-step convergence, and the repaired emergency line search
  (`\eqref{eq:emergency}`, Equation `(24)`).

## Main declarations

* `omega`, `omega_self`, `dinkelbach_lt_of_omega_lt`, `dinkelbach_le_of_omega_le`: Dinkelbach's
  auxiliary function `(12)` and Lemma `\ref{lem:dinkelbach}` (`(13)`).
* `omega_eq_trace_form`: repaired trace representation `(14)`.
* `trace_matB_self_ge`, `trace_matM_self_le`: Lemmas `\ref{lem:smacof}` (`(15)`) and
  `\ref{lem:neweq}` (`(17)`).
* `xi`, `omega_le_xi`, `xi_self_eq_omega_self`, `matU`, `posSemidef_matU_of_sigma2_le_one`,
  `matU_mul_pinv_mul_matB_eq_of_sigma2_lt_one`, `smacof2Step`, `xi_sub_xi_smacof2Step`,
  `sigma2_smacof2Step_le`, `smacof2Iter`, `antitone_sigma2_smacof2Iter`,
  `tendsto_sigma2_smacof2Iter`: Theorem `\ref{thm:main}` (`(20)`–`(23)`).
* `xi_add_smul_eq`, `emergencyStepScale`, `xi_add_emergencyStepScale_le_zero`: repaired emergency
  line search `(24)`.

## Source correspondence

* Equations `(12)`–`(13)` (`\label{eq:omegadef}`, `\label{eq:dinkelbach}`) and Lemma
  `\ref{lem:dinkelbach}`: `omega`, `omega_self`, `dinkelbach_lt_of_omega_lt`,
  `dinkelbach_le_of_omega_le`.
* Equation `(14)` (`\label{eq:omegasimple}`): `omega_eq_trace_form`.
* Lemma `\ref{lem:smacof}` (`(15)`–`(16)`): `trace_matB_self_ge`.
* Lemma `\ref{lem:neweq}` (`(17)`–`(19)`): `trace_matM_self_le`.
* Theorem `\ref{thm:main}` (`(20)`–`(23)`): `smacof2Step`, `xi`, `omega_le_xi`,
  `xi_sub_xi_smacof2Step`, `sigma2_smacof2Step_le`, `smacof2Iter`, `antitone_sigma2_smacof2Iter`,
  `tendsto_sigma2_smacof2Iter`, `posSemidef_matU_of_sigma2_le_one`.
* Equation `(24)` (`\label{eq:emergency}`): `xi_add_smul_eq`, `emergencyStepScale`,
  `xi_add_emergencyStepScale_le_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18313

open Matrix Finset Filter Topology

/-! ### 1. Dinkelbach Auxiliary Function and Lemma `\ref{lem:dinkelbach}` -/

/-- Dinkelbach fractional-programming difference
`\omega(X, Y) = \sigma_R(X) - \sigma_2(Y)\,\eta_2^2(X)`. -/
noncomputable def omega {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  rawStress W Delta X - sigma2 W Delta Y * eta2Sq W X

theorem omega_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    omega W Delta X Y = rawStress W Delta X - sigma2 W Delta Y * eta2Sq W X := rfl

/-- On the diagonal, `\omega(Y, Y) = 0` whenever `\eta_2^2(Y) \ne 0`. -/
theorem omega_self {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    {Y : Matrix (Fin n) (Fin p) ℝ} (heta : eta2Sq W Y ≠ 0) :
    omega W Delta Y Y = 0 := by
  rw [omega_def, sigma2_def, div_mul_cancel₀ _ heta, sub_self]

/-- Strict Dinkelbach descent criterion: if `\eta_2^2(X) > 0` and `\omega(X, Y) < 0`,
then `\sigma_2(X) < \sigma_2(Y)`. -/
theorem dinkelbach_lt_of_omega_lt {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    {X Y : Matrix (Fin n) (Fin p) ℝ} (heta : 0 < eta2Sq W X)
    (hω : omega W Delta X Y < 0) :
    sigma2 W Delta X < sigma2 W Delta Y := by
  rw [omega_def, sub_lt_zero] at hω
  rw [sigma2_def, div_lt_iff₀ heta]
  exact hω

/-- Non-strict Dinkelbach descent criterion: if `\eta_2^2(X) > 0` and `\omega(X, Y) \le 0`,
then `\sigma_2(X) \le \sigma_2(Y)`. -/
theorem dinkelbach_le_of_omega_le {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    {X Y : Matrix (Fin n) (Fin p) ℝ} (heta : 0 < eta2Sq W X)
    (hω : omega W Delta X Y ≤ 0) :
    sigma2 W Delta X ≤ sigma2 W Delta Y := by
  rw [omega_def, sub_nonpos] at hω
  rw [sigma2_def, div_le_iff₀ heta]
  exact hω

/-- Rayleigh quotient `f(x) = (x^T A x) / (x^T x)` of a symmetric matrix `A`. -/
noncomputable def rayleighQuotient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x)

/-- Dinkelbach difference `g(x, y) = x^T A x - f(y) x^T x` for the Rayleigh quotient. -/
noncomputable def dinkelbachRayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) - rayleighQuotient A y * (x ⬝ᵥ x)

/-- Strict Rayleigh-quotient descent: `g(x, y) < 0` implies `f(x) < f(y)` whenever `x^T x > 0`. -/
theorem rayleighQuotient_lt_of_dinkelbachRayleigh_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x y : Fin n → ℝ} (hx : 0 < x ⬝ᵥ x) (hg : dinkelbachRayleigh A x y < 0) :
    rayleighQuotient A x < rayleighQuotient A y := by
  rw [dinkelbachRayleigh, sub_lt_zero] at hg
  rw [rayleighQuotient, div_lt_iff₀ hx]
  exact hg

/-- Quadratic trace representation of the Dinkelbach auxiliary function:
`\omega(X, Y) = \eta^2(\Delta) + (1 - \sigma_2(Y))\,\mathrm{tr}(X^T V X)
- 2\,\mathrm{tr}(X^T B(X) X) + \sigma_2(Y)\,\mathrm{tr}(X^T M(X) X)`. -/
theorem omega_eq_trace_form {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    omega W Delta X Y =
      etaDeltaSq W Delta + (1 - sigma2 W Delta Y) * (Xᵀ * matV W * X).trace -
        2 * (Xᵀ * matB W Delta X * X).trace +
        sigma2 W Delta Y * (Xᵀ * matM W X * X).trace := by
  rw [omega_def, rawStress_eq_trace_form, eta2Sq_eq_eta1Sq_sub_dbar_sq hsum,
    ← trace_transpose_mul_matV_mul_eq_eta1Sq, ← trace_transpose_mul_matM_mul_eq_dbar_sq]
  ring

/-! ### 2. Majorization Inequalities (Lemmas `\ref{lem:smacof}` and `\ref{lem:neweq}`) -/

private lemma inner_rowDiff_le_pairDist_mul {n p : ℕ} (i j : Fin n)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    (∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s)) ≤
      pairDist i j X * pairDist i j Y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s : Fin p ↦ X i s - X j s)
    (fun s : Fin p ↦ Y i s - Y j s)
  rw [← pairDist_sq i j X, ← pairDist_sq i j Y] at hcs
  have hrhs : pairDist i j X ^ 2 * pairDist i j Y ^ 2 = (pairDist i j X * pairDist i j Y) ^ 2 := by
    ring
  rw [hrhs] at hcs
  by_cases hsum : (∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s)) ≤ 0
  · exact hsum.trans (mul_nonneg (pairDist_nonneg i j X) (pairDist_nonneg i j Y))
  · push Not at hsum
    have hmul_nonneg : 0 ≤ pairDist i j X * pairDist i j Y :=
      mul_nonneg (pairDist_nonneg i j X) (pairDist_nonneg i j Y)
    nlinarith

/-- SMACOF majorization inequality for `B`: for all `X` and `Y` with non-negative weights and
dissimilarities, `\mathrm{tr}(X^T B(Y) Y) \le \mathrm{tr}(X^T B(X) X)`, with equality if
`X = Y`. -/
theorem trace_matB_self_ge {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * matB W Delta Y * Y).trace ≤ (Xᵀ * matB W Delta X * X).trace := by
  rw [trace_transpose_mul_matB_mul_eq]
  simp only [matB_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, trace_transpose_mul_basisLaplacian_mul]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  split_ifs with hd
  · have hcs := inner_rowDiff_le_pairDist_mul i j X Y
    have hdiv : (∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s)) / pairDist i j Y ≤
        pairDist i j X := by
      rw [div_le_iff₀ hd]
      exact hcs
    calc W i j * (Delta i j / pairDist i j Y) *
            ∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s)
        = (W i j * Delta i j) *
            ((∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s)) / pairDist i j Y) := by ring
      _ ≤ (W i j * Delta i j) * pairDist i j X :=
          mul_le_mul_of_nonneg_left hdiv (mul_nonneg (hW i j) (hDelta i j))
  · rw [zero_mul]
    exact mul_nonneg (mul_nonneg (hW i j) (hDelta i j)) (pairDist_nonneg i j X)

/-- Stress-two Cauchy–Schwarz majorization inequality for `M`: if `d_{ij}(Y) > 0` whenever
`w_{ij} > 0` and `d_{ij}(X) > 0`, then `\mathrm{tr}(X^T M(X) X) \le \mathrm{tr}(X^T M(Y) X)`. -/
theorem trace_matM_self_le {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {X Y : Matrix (Fin n) (Fin p) ℝ}
    (hsupp : ∀ i j, j < i → 0 < W i j → 0 < pairDist i j X → 0 < pairDist i j Y) :
    (Xᵀ * matM W X * X).trace ≤ (Xᵀ * matM W Y * X).trace := by
  rw [trace_transpose_mul_matM_mul_eq_dbar_sq]
  simp only [matM_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum, ← pairDist_sq_eq_trace_basisLaplacian]
  let S : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ).filter fun q : Fin n × Fin n ↦ q.2 < q.1 ∧ 0 < pairDist q.1 q.2 Y
  have hsum_eq : ∀ f : Fin n → Fin n → ℝ,
      (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        if 0 < pairDist i j Y then f i j else 0) =
      ∑ q ∈ S, f q.1 q.2 := fun f ↦ by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.sum_product]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i <;> by_cases hd : 0 < pairDist i j Y <;> simp [hji, hd]
  have hdbarX : dbar W X =
      ∑ q ∈ S, Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 X *
        (Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 Y) := by
    have h1 : dbar W X = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        if 0 < pairDist i j Y then W i j * pairDist i j X else 0 := by
      rw [dbar_def]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
      have hji : j < i := (mem_filter.mp hj).2
      split_ifs with hd
      · rfl
      · have hW0 : W i j = 0 ∨ pairDist i j X = 0 := by
          by_contra hne
          push Not at hne
          have hWp : 0 < W i j := lt_of_le_of_ne (hW i j) (Ne.symm hne.1)
          have hXp : 0 < pairDist i j X := lt_of_le_of_ne (pairDist_nonneg i j X) (Ne.symm hne.2)
          exact hd (hsupp i j hji hWp hXp)
        rcases hW0 with hw0 | hx0
        · simp [hw0]
        · simp [hx0]
    rw [h1, hsum_eq]
    refine sum_congr rfl fun q hq ↦ ?_
    have hdY : 0 < pairDist q.1 q.2 Y := (mem_filter.mp hq).2.2
    have hsq : Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) ^ 2 =
        W q.1 q.2 / pairDist q.1 q.2 Y :=
      Real.sq_sqrt (div_nonneg (hW q.1 q.2) hdY.le)
    calc W q.1 q.2 * pairDist q.1 q.2 X
        = (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 X * pairDist q.1 q.2 Y := by
            field_simp [hdY.ne']
      _ = Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) ^ 2 *
            pairDist q.1 q.2 X * pairDist q.1 q.2 Y := by rw [hsq]
      _ = Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 X *
            (Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 Y) := by ring
  have hterm1 : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      (if 0 < pairDist i j Y then W i j / pairDist i j Y else 0) * pairDist i j X ^ 2) =
      ∑ q ∈ S, (Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 X) ^ 2 := by
    have hite : ∀ i (j : Fin n),
        (if 0 < pairDist i j Y then W i j / pairDist i j Y else 0) * pairDist i j X ^ 2 =
        if 0 < pairDist i j Y then (W i j / pairDist i j Y) * pairDist i j X ^ 2 else 0 :=
      fun i j ↦ by split_ifs <;> simp
    simp_rw [hite]
    rw [hsum_eq]
    refine sum_congr rfl fun q hq ↦ ?_
    have hdY : 0 < pairDist q.1 q.2 Y := (mem_filter.mp hq).2.2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hW q.1 q.2) hdY.le)]
  have hterm2 : dbar W Y =
      ∑ q ∈ S, (Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 Y) ^ 2 := by
    have h1 : dbar W Y = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        if 0 < pairDist i j Y then W i j * pairDist i j Y else 0 := by
      rw [dbar_def]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      split_ifs with hd
      · rfl
      · have hd0 : pairDist i j Y = 0 := le_antisymm (le_of_not_gt hd) (pairDist_nonneg i j Y)
        simp [hd0]
    rw [h1, hsum_eq]
    refine sum_congr rfl fun q hq ↦ ?_
    have hdY : 0 < pairDist q.1 q.2 Y := (mem_filter.mp hq).2.2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hW q.1 q.2) hdY.le)]
    field_simp [hdY.ne']
  rw [hdbarX, hterm1, hterm2, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq S
    (fun q ↦ Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 X)
    (fun q ↦ Real.sqrt (W q.1 q.2 / pairDist q.1 q.2 Y) * pairDist q.1 q.2 Y)

/-! ### 3. Majorizing Quadratic `\xi(X, Y)`, SMACOF-2 Update, and Theorem `\ref{thm:main}` -/

/-- Majorizing quadratic function:
`\xi(X, Y) = \eta^2(\Delta) + (1 - \sigma_2(Y))\,\mathrm{tr}(X^T V X)
- 2\,\mathrm{tr}(X^T B(Y) Y) + \sigma_2(Y)\,\mathrm{tr}(X^T M(Y) X)`. -/
noncomputable def xi {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  etaDeltaSq W Delta + (1 - sigma2 W Delta Y) * (Xᵀ * matV W * X).trace -
    2 * (Xᵀ * matB W Delta Y * Y).trace +
    sigma2 W Delta Y * (Xᵀ * matM W Y * X).trace

theorem xi_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    xi W Delta X Y =
      etaDeltaSq W Delta + (1 - sigma2 W Delta Y) * (Xᵀ * matV W * X).trace -
        2 * (Xᵀ * matB W Delta Y * Y).trace +
        sigma2 W Delta Y * (Xᵀ * matM W Y * X).trace := rfl

/-- Majorization dominance `\omega(X, Y) \le \xi(X, Y)` whenever `d_{ij}(Y) > 0` on
`w_{ij} > 0, d_{ij}(X) > 0`. -/
theorem omega_le_xi {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X Y : Matrix (Fin n) (Fin p) ℝ}
    (hsupp : ∀ i j, j < i → 0 < W i j → 0 < pairDist i j X → 0 < pairDist i j Y) :
    omega W Delta X Y ≤ xi W Delta X Y := by
  rw [omega_eq_trace_form hsum, xi_def]
  have hB := trace_matB_self_ge hW hDelta X Y
  have hM := trace_matM_self_le hW hsupp
  have hs2 : 0 ≤ sigma2 W Delta Y := sigma2_nonneg hW Delta Y
  have hMs : sigma2 W Delta Y * (Xᵀ * matM W X * X).trace ≤
      sigma2 W Delta Y * (Xᵀ * matM W Y * X).trace :=
    mul_le_mul_of_nonneg_left hM hs2
  linarith

/-- Majorization tangency at `X = Y`: `\xi(Y, Y) = \omega(Y, Y)`. -/
theorem xi_self_eq_omega_self {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    xi W Delta Y Y = omega W Delta Y Y := by
  rw [xi_def, omega_eq_trace_form hsum]

/-- Quadratic coefficient matrix `U(Y) = (1 - \sigma_2(Y)) V + \sigma_2(Y) M(Y)` in
`\xi(\cdot, Y)`. -/
noncomputable def matU {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - sigma2 W Delta Y) • matV W + sigma2 W Delta Y • matM W Y

theorem matU_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    matU W Delta Y = (1 - sigma2 W Delta Y) • matV W + sigma2 W Delta Y • matM W Y := rfl

@[simp] theorem transpose_matU {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    (matU W Delta Y)ᵀ = matU W Delta Y := by
  simp [matU_def, transpose_add, transpose_smul]

@[simp] theorem matU_mulVec_const {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) :
    matU W Delta Y *ᵥ (fun _ ↦ c) = 0 := by
  simp [matU_def, add_mulVec, smul_mulVec]

/-- Whenever `\sigma_2(Y) \le 1`, the quadratic coefficient matrix `U(Y)` is positive
semidefinite. -/
theorem posSemidef_matU_of_sigma2_le_one {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {Y : Matrix (Fin n) (Fin p) ℝ}
    (hs2 : sigma2 W Delta Y ≤ 1) :
    (matU W Delta Y).PosSemidef := by
  rw [matU_def]
  exact ((posSemidef_matV hW).smul (sub_nonneg.mpr hs2)).add
    ((posSemidef_matM hW Y).smul (sigma2_nonneg hW Delta Y))

/-- Quadratic trace form of `\xi(X, Y)`:
`\xi(X, Y) = \eta^2(\Delta) + \mathrm{tr}(X^T U(Y) X) - 2\,\mathrm{tr}(X^T B(Y) Y)`. -/
theorem xi_eq_matU_trace {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    xi W Delta X Y =
      etaDeltaSq W Delta + (Xᵀ * matU W Delta Y * X).trace -
        2 * (Xᵀ * matB W Delta Y * Y).trace := by
  rw [xi_def, matU_def, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Unconditional range inclusion without graph connectedness: when `\sigma_2(Y) < 1`,
`\ker(U(Y)) \subseteq \ker(B(Y))`, hence `U(Y) U(Y)^+ B(Y) = B(Y)`. -/
theorem matU_mul_pinv_mul_matB_eq_of_sigma2_lt_one {n p : ℕ}
    {W Delta : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {Y : Matrix (Fin n) (Fin p) ℝ} (hs2 : sigma2 W Delta Y < 1) :
    matU W Delta Y * Matrix.pinv (matU W Delta Y) * matB W Delta Y = matB W Delta Y := by
  let U := matU W Delta Y
  let B := matB W Delta Y
  have hker : ∀ x : Fin n → ℝ, U *ᵥ x = 0 → B *ᵥ x = 0 := by
    intro x hUx
    have hq0 : x ⬝ᵥ (U *ᵥ x) = 0 := by rw [hUx, dotProduct_zero]
    have hq_split : x ⬝ᵥ (U *ᵥ x) =
        (1 - sigma2 W Delta Y) * (x ⬝ᵥ (matV W *ᵥ x)) +
          sigma2 W Delta Y * (x ⬝ᵥ (matM W Y *ᵥ x)) := by
      simp [U, matU_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ x ⬝ᵥ (matV W *ᵥ x) := by
      simpa [star_trivial] using (posSemidef_matV hW).dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ sigma2 W Delta Y * (x ⬝ᵥ (matM W Y *ᵥ x)) :=
      mul_nonneg (sigma2_nonneg hW Delta Y)
        (by simpa [star_trivial] using (posSemidef_matM hW Y).dotProduct_mulVec_nonneg x)
    have hc_pos : 0 < 1 - sigma2 W Delta Y := sub_pos.mpr hs2
    have hVx0 : x ⬝ᵥ (matV W *ᵥ x) = 0 := by
      by_contra hne
      have hpos : 0 < (1 - sigma2 W Delta Y) * (x ⬝ᵥ (matV W *ᵥ x)) :=
        mul_pos hc_pos (lt_of_le_of_ne h1 (Ne.symm hne))
      linarith
    have hVdot : x ⬝ᵥ (matV W *ᵥ x) =
        ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (x i - x j) ^ 2 := by
      simp only [matV_def, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      have hA : x ⬝ᵥ (basisLaplacian i j *ᵥ x) = (x i - x j) ^ 2 := by
        simp [dotProduct, mulVec, basisLaplacian_apply, mul_sub, sub_mul, sum_sub_distrib,
          sum_ite_eq']
        ring
      rw [hA]
    rw [hVdot] at hVx0
    have hpair : ∀ i : Fin n, ∀ j ∈ univ.filter (· < i), W i j * (x i - x j) ^ 2 = 0 := by
      intro i j hj
      have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        sum_nonneg fun b _ ↦ mul_nonneg (hW a b) (sq_nonneg _))).mp hVx0 i (mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
        mul_nonneg (hW i b) (sq_nonneg _))).mp houter j hj
    simp only [B, matB_def, Matrix.sum_mulVec, smul_mulVec]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ ?_
    have hp := hpair i j hj
    rcases mul_eq_zero.mp hp with hw0 | hxsq0
    · split_ifs <;> simp [hw0]
    · have hxij : x i = x j := sub_eq_zero.mp (sq_eq_zero_iff.mp hxsq0)
      have hAx : basisLaplacian i j *ᵥ x = 0 := by
        rw [basisLaplacian_def, vecMulVec_mulVec]
        have hdot : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ x = 0 := by
          simp [sub_dotProduct, hxij]
        rw [hdot]
        simp
      rw [hAx, smul_zero]
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - U * Matrix.pinv U
  have hP_symm : Pᵀ = P := by
    have hUP_symm : (U * Matrix.pinv U)ᵀ = U * Matrix.pinv U := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv U).eq
    dsimp [P]
    rw [transpose_sub, transpose_one, hUP_symm]
  have hP_idemp : P * P = P := by
    calc P * P = (1 - U * Matrix.pinv U) * (1 - U * Matrix.pinv U) := rfl
      _ = 1 - U * Matrix.pinv U - U * Matrix.pinv U +
            (U * Matrix.pinv U * U) * Matrix.pinv U := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            ← Matrix.mul_assoc]
          abel
      _ = 1 - U * Matrix.pinv U - U * Matrix.pinv U + U * Matrix.pinv U := by
          rw [mul_pinv_mul_self]
      _ = P := by dsimp [P]; abel
  have hPU : P * U = 0 := by
    calc P * U = (1 - U * Matrix.pinv U) * U := rfl
      _ = 1 * U - (U * Matrix.pinv U) * U := Matrix.sub_mul 1 (U * Matrix.pinv U) U
      _ = U - U := by rw [Matrix.one_mul, mul_pinv_mul_self]
      _ = 0 := sub_self U
  have hUP : U * P = 0 := by
    calc U * P = Uᵀ * Pᵀ := by rw [transpose_matU, hP_symm]
      _ = (P * U)ᵀ := (transpose_mul P U).symm
      _ = 0 := by rw [hPU, transpose_zero]
  have hBP_zero : B * P = 0 := by
    ext i j
    have hcol : (B * P) *ᵥ (Pi.single j 1) = 0 := by
      have hUv : U *ᵥ (P *ᵥ Pi.single j 1) = 0 := by
        rw [Matrix.mulVec_mulVec, hUP, zero_mulVec]
      have hBv : B *ᵥ (P *ᵥ Pi.single j 1) = 0 := hker _ hUv
      rw [← Matrix.mulVec_mulVec]
      exact hBv
    simpa [mulVec_single] using congrFun hcol i
  have hPB_zero : P * B = 0 := by
    calc P * B = Pᵀ * Bᵀ := by rw [hP_symm, transpose_matB]
      _ = (B * P)ᵀ := (transpose_mul B P).symm
      _ = 0 := by rw [hBP_zero, transpose_zero]
  have hsub : B - (U * Matrix.pinv U) * B = 0 := by
    calc B - (U * Matrix.pinv U) * B = (1 - U * Matrix.pinv U) * B := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P * B := rfl
      _ = 0 := hPB_zero
  exact (sub_eq_zero.mp hsub).symm

/-- SMACOF-2 majorization update:
`X^{(k+1)} = ((1 - \sigma_2(X^{(k)})) V + \sigma_2(X^{(k)}) M(X^{(k)}))^+ B(X^{(k)}) X^{(k)}`. -/
noncomputable def smacof2Step {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.pinv (matU W Delta Y) * matB W Delta Y * Y

theorem smacof2Step_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    smacof2Step W Delta Y = Matrix.pinv (matU W Delta Y) * matB W Delta Y * Y := rfl

/-- Exact quadratic drop `\xi(Y, Y) - \xi(X^+, Y) = \mathrm{tr}((X^+ - Y)^T U(Y) (X^+ - Y))`
for the SMACOF-2 update `X^+ = \mathrm{smacof2Step}\ W\ \Delta\ Y`. -/
theorem xi_sub_xi_smacof2Step {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ)
    (hrange : matU W Delta Y * Matrix.pinv (matU W Delta Y) * (matB W Delta Y * Y) =
      matB W Delta Y * Y) :
    let Xplus := smacof2Step W Delta Y
    xi W Delta Y Y - xi W Delta Xplus Y = ((Xplus - Y)ᵀ * matU W Delta Y * (Xplus - Y)).trace := by
  intro Xplus
  set U := matU W Delta Y
  set C := matB W Delta Y * Y
  have hUsymm : Uᵀ = U := transpose_matU W Delta Y
  have hUX : U * Xplus = C := by
    calc U * Xplus = U * Matrix.pinv U * (matB W Delta Y * Y) := by
          dsimp [Xplus, smacof2Step_def, U]
          simp only [Matrix.mul_assoc]
      _ = C := hrange
  have hcross1 : (Yᵀ * U * Xplus).trace = (Xplusᵀ * U * Y).trace := by
    calc (Yᵀ * U * Xplus).trace = ((Yᵀ * U * Xplus)ᵀ).trace := (trace_transpose _).symm
      _ = (Xplusᵀ * Uᵀ * Y).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (Xplusᵀ * U * Y).trace := by rw [hUsymm]
  have hquad : ((Xplus - Y)ᵀ * U * (Xplus - Y)).trace =
      (Xplusᵀ * U * Xplus).trace - 2 * (Xplusᵀ * U * Y).trace + (Yᵀ * U * Y).trace := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, hcross1]
    ring
  have hC1 : (Xplusᵀ * U * Xplus).trace = (Xplusᵀ * C).trace := by
    rw [Matrix.mul_assoc, hUX]
  have hC2 : (Xplusᵀ * U * Y).trace = (Yᵀ * C).trace := by
    rw [← hcross1, Matrix.mul_assoc, hUX]
  rw [xi_eq_matU_trace, xi_eq_matU_trace, hquad, hC1, hC2]
  simp only [C, Matrix.mul_assoc]
  ring

/-- One-step SMACOF-2 majorization descent: if `\eta_2^2(Y) > 0`, `\sigma_2(Y) \le 1`,
`U(Y) U(Y)^+ B(Y) Y = B(Y) Y` (automatic when `\sigma_2(Y) < 1`), `\eta_2^2(X^+) > 0`, and
`d_{ij}(Y) > 0` whenever `w_{ij} > 0` and `d_{ij}(X^+) > 0`, then
`\sigma_2(X^+) \le \sigma_2(Y)`. -/
theorem sigma2_smacof2Step_le {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {Y : Matrix (Fin n) (Fin p) ℝ}
    (hetaY : 0 < eta2Sq W Y) (hs2Y : sigma2 W Delta Y ≤ 1)
    (hrange : matU W Delta Y * Matrix.pinv (matU W Delta Y) * (matB W Delta Y * Y) =
      matB W Delta Y * Y)
    (hetaX : 0 < eta2Sq W (smacof2Step W Delta Y))
    (hsupp : ∀ i j, j < i → 0 < W i j →
      0 < pairDist i j (smacof2Step W Delta Y) → 0 < pairDist i j Y) :
    sigma2 W Delta (smacof2Step W Delta Y) ≤ sigma2 W Delta Y := by
  let Xplus := smacof2Step W Delta Y
  have hUpsd : (matU W Delta Y).PosSemidef := posSemidef_matU_of_sigma2_le_one hW hs2Y
  have hdrop := xi_sub_xi_smacof2Step W Delta Y hrange
  have hq_nonneg : 0 ≤ ((Xplus - Y)ᵀ * matU W Delta Y * (Xplus - Y)).trace := by
    have hmul : ((Xplus - Y)ᵀ * matU W Delta Y * (Xplus - Y)).PosSemidef :=
      hUpsd.conjTranspose_mul_mul_same (Xplus - Y)
    simpa [RCLike.re_to_real] using hmul.trace_nonneg
  have hxi_le : xi W Delta Xplus Y ≤ 0 := by
    have hself : xi W Delta Y Y = 0 := by
      rw [xi_self_eq_omega_self hsum, omega_self W Delta hetaY.ne']
    linarith
  have hω_le : omega W Delta Xplus Y ≤ 0 := (omega_le_xi hW hDelta hsum hsupp).trans hxi_le
  exact dinkelbach_le_of_omega_le hetaX hω_le

/-- Iterated SMACOF-2 sequence `X^{(k)}`. -/
noncomputable def smacof2Iter {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X0 : Matrix (Fin n) (Fin p) ℝ) : ℕ → Matrix (Fin n) (Fin p) ℝ
  | 0 => X0
  | k + 1 => smacof2Step W Delta (smacof2Iter W Delta X0 k)

@[simp] theorem smacof2Iter_zero {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X0 : Matrix (Fin n) (Fin p) ℝ) :
    smacof2Iter W Delta X0 0 = X0 := rfl

@[simp] theorem smacof2Iter_succ {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X0 : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    smacof2Iter W Delta X0 (k + 1) = smacof2Step W Delta (smacof2Iter W Delta X0 k) := rfl

/-- Regular-domain invariant for a SMACOF-2 iterate `X`: `\eta_2^2(X) > 0`, `d_{ij}(X) > 0` on all
positive-weight pairs `w_{ij} > 0`, and `U(X) U(X)^+ B(X) X = B(X) X`. -/
def IsAdmissibleSMACOF2State {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  0 < eta2Sq W X ∧
    (∀ i j, j < i → 0 < W i j → 0 < pairDist i j X) ∧
    matU W Delta X * Matrix.pinv (matU W Delta X) * (matB W Delta X * X) = matB W Delta X * X

/-- Monotone descent of `\sigma_2(X^{(k)})` along SMACOF-2 iterates starting from
`\sigma_2(X^{(0)}) \le 1` when every iterate satisfies `IsAdmissibleSMACOF2State`. -/
theorem antitone_sigma2_smacof2Iter {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X0 : Matrix (Fin n) (Fin p) ℝ} (hs2_0 : sigma2 W Delta X0 ≤ 1)
    (hadm : ∀ k, IsAdmissibleSMACOF2State W Delta (smacof2Iter W Delta X0 k)) :
    Antitone (fun k ↦ sigma2 W Delta (smacof2Iter W Delta X0 k)) := by
  have hstep : ∀ k, sigma2 W Delta (smacof2Iter W Delta X0 (k + 1)) ≤
      sigma2 W Delta (smacof2Iter W Delta X0 k) ∧
      sigma2 W Delta (smacof2Iter W Delta X0 (k + 1)) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      have hle := sigma2_smacof2Step_le hW hDelta hsum (hadm 0).1 hs2_0 (hadm 0).2.2 (hadm 1).1
        (fun i j hji hw _ ↦ (hadm 0).2.1 i j hji hw)
      exact ⟨hle, hle.trans hs2_0⟩
    | succ k ih =>
      have hle := sigma2_smacof2Step_le hW hDelta hsum (hadm (k + 1)).1 ih.2 (hadm (k + 1)).2.2
        (hadm (k + 2)).1 (fun i j hji hw _ ↦ (hadm (k + 1)).2.1 i j hji hw)
      exact ⟨hle, hle.trans ih.2⟩
  exact antitone_nat_of_succ_le fun k ↦ (hstep k).1

/-- Convergence of the stress-two sequence `\sigma_2(X^{(k)})` to its greatest lower bound as
`k \to \infty`. -/
theorem tendsto_sigma2_smacof2Iter {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X0 : Matrix (Fin n) (Fin p) ℝ} (hs2_0 : sigma2 W Delta X0 ≤ 1)
    (hadm : ∀ k, IsAdmissibleSMACOF2State W Delta (smacof2Iter W Delta X0 k)) :
    Tendsto (fun k ↦ sigma2 W Delta (smacof2Iter W Delta X0 k)) atTop
      (𝓝 (⨅ k, sigma2 W Delta (smacof2Iter W Delta X0 k))) := by
  refine tendsto_atTop_ciInf (antitone_sigma2_smacof2Iter hW hDelta hsum hs2_0 hadm) ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact sigma2_nonneg hW Delta _

/-! ### 4. Repaired Emergency Direction Line Search (Equation `(24)`) -/

/-- Exact quadratic expansion of `\xi(X + \alpha Y, X)` along a search direction `Y`:
`\xi(X + \alpha Y, X) = \xi(X, X) + 2 \alpha\,\mathrm{tr}(Y^T (U(X) X - B(X) X))
+ \alpha^2\,\mathrm{tr}(Y^T U(X) Y)`. -/
theorem xi_add_smul_eq {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) :
    xi W Delta (X + α • Y) X =
      xi W Delta X X + 2 * α * (Yᵀ * (matU W Delta X * X - matB W Delta X * X)).trace +
        α ^ 2 * (Yᵀ * matU W Delta X * Y).trace := by
  set U := matU W Delta X
  set C := matB W Delta X * X
  have hUsymm : Uᵀ = U := transpose_matU W Delta X
  have hcross : (Yᵀ * U * X).trace = (Xᵀ * U * Y).trace := by
    calc (Yᵀ * U * X).trace = ((Yᵀ * U * X)ᵀ).trace := (trace_transpose _).symm
      _ = (Xᵀ * Uᵀ * Y).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (Xᵀ * U * Y).trace := by rw [hUsymm]
  have h1 : ((X + α • Y)ᵀ * U * (X + α • Y)).trace =
      (Xᵀ * U * X).trace + 2 * α * (Yᵀ * U * X).trace + α ^ 2 * (Yᵀ * U * Y).trace := by
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, hcross]
    ring
  have h2 : ((X + α • Y)ᵀ * matB W Delta X * X).trace =
      (Xᵀ * C).trace + α * (Yᵀ * C).trace := by
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add,
      trace_smul, smul_eq_mul, C, Matrix.mul_assoc]
  have h3 : (Yᵀ * (U * X - C)).trace = (Yᵀ * U * X).trace - (Yᵀ * C).trace := by
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
  rw [xi_eq_matU_trace, xi_eq_matU_trace, h1, h2, h3]
  simp only [C, Matrix.mul_assoc]
  ring

/-- Optimal emergency step size
`\alpha^* = -\mathrm{tr}(Y^T (U(X) X - B(X) X)) / \mathrm{tr}(Y^T U(X) Y)` when
`\mathrm{tr}(Y^T U(X) Y) > 0`. -/
noncomputable def emergencyStepScale {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  -(Yᵀ * (matU W Delta X * X - matB W Delta X * X)).trace / (Yᵀ * matU W Delta X * Y).trace

/-- Global quadratic optimality of the emergency step: whenever `Y` is a direction with strict
positive curvature `\mathrm{tr}(Y^T U(X) Y) > 0`,
`\alpha^* = \mathrm{emergencyStepScale}\ W\ \Delta\ X\ Y` globally minimizes
`\alpha \mapsto \xi(X + \alpha Y, X)` and satisfies `\xi(X + \alpha^* Y, X) \le \xi(X, X)`. -/
theorem xi_add_emergencyStepScale_le_zero {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    {X Y : Matrix (Fin n) (Fin p) ℝ}
    (hcurv : 0 < (Yᵀ * matU W Delta X * Y).trace) (α : ℝ) :
    xi W Delta (X + emergencyStepScale W Delta X Y • Y) X ≤ xi W Delta (X + α • Y) X ∧
      xi W Delta (X + emergencyStepScale W Delta X Y • Y) X ≤ xi W Delta X X := by
  rw [xi_add_smul_eq, xi_add_smul_eq]
  set a := (Yᵀ * matU W Delta X * Y).trace
  set b := (Yᵀ * (matU W Delta X * X - matB W Delta X * X)).trace
  set αstar := emergencyStepScale W Delta X Y
  have hαstar : αstar * a = -b := div_mul_cancel₀ (-b) hcurv.ne'
  have hval : 2 * αstar * b + αstar ^ 2 * a = -(b ^ 2 / a) := by
    calc 2 * αstar * b + αstar ^ 2 * a = αstar * (2 * b + αstar * a) := by ring
      _ = αstar * (2 * b + (-b)) := by rw [hαstar]
      _ = (-b / a) * b := by dsimp [αstar, emergencyStepScale]; ring
      _ = -(b ^ 2 / a) := by ring
  constructor
  · have hsq : 0 ≤ (α * a + b) ^ 2 / a := div_nonneg (sq_nonneg _) hcurv.le
    have hdiff : (2 * α * b + α ^ 2 * a) - -(b ^ 2 / a) = (α * a + b) ^ 2 / a := by
      field_simp [hcurv.ne']
      ring
    linarith
  · have hsq : 0 ≤ b ^ 2 / a := div_nonneg (sq_nonneg _) hcurv.le
    rw [add_assoc (xi W Delta X X), hval]
    linarith

end Papers.arxiv_2407_18313
