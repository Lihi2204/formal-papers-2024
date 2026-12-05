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

public import Papers.arxiv_2408_16483.AnalyticalMethods
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Exponentially Decreasing Boundary: Moore Coefficients, Rescaling Erratum, and Generating Series

This module formalizes the setup, coefficient recurrences, rescaling erratum, and asymptotic
approximation analysis of Section 3.3.2 (`\label{sec:moore_coefs_convergence}`,
`main.tex:236-269`) of `arXiv:2408.16483` (*A Novel Interpolation-Based Method for Solving the
One-Dimensional Wave Equation on a Domain with a Moving Boundary* by Michiel Lassuyt, Emma
Vancayseele, Wouter Deleersnyder, David Dudal, Sebbe Stouten, and Koen Van Den Abeele):

1. **Exponentially decreasing boundary $L(t) = e^{-k t}$ (`main.tex:238`)**:
   - Real-analyticity on $\mathbb{R}$ (`AnalyticOnNhd ℝ (expLength k) Set.univ`), positivity,
     and subluminal speed $|\dot{L}(t)| < 1$ for $0 < k < 1$ and $t \ge 0$.
2. **Inductive closed form for $\gamma_\ell(t)$ (`main.tex:238-241`)**:
   - $\gamma_\ell(t) = c_\ell k^{2\ell} e^{(1 - 2\ell) k t}$, where $c_0 = 1$ and
     $c_\ell = -\sum_{i = 1}^\ell \frac{(2\ell - 2i - 1)^{2i}}{(2i + 1)!} c_{\ell - i}$.
3. **Rescaled coefficients $\tilde{c}_\ell$ and initial-value erratum (`main.tex:242-245`)**:
   - Defining $c_\ell = (-1)^\ell (2\ell - 1)^{2\ell - 1} \tilde{c}_\ell$ for all $\ell \ge 0$
     uniquely forces $\tilde{c}_0 = -1$ (rather than $\tilde{c}_0 = 1$ as written in
     `main.tex:242`), under which Eq. (15) holds for all
     $\ell \ge 1$.
   - Explicit counterexample theorems refuting the literal $\tilde{c}_0 = 1$ claim at $\ell = 0$
     and $\ell = 1$.
4. **Asymptotic approximation and $\frac{\pi z}{\sin(\pi z)}$ generating series (`main.tex:246`)**:
   - Limit $\left(\frac{2\ell - 2i - 1}{2\ell - 1}\right)^{2\ell - 1} \to e^{-2i}$ as
     $\ell \to \infty$ for fixed $i \ge 1$.
   - The approximated sequence $d_\ell$ (with $d_0 = 1$ and factor $e^{-2i}$) satisfies
     $d_\ell (\pi e)^{2\ell} = 2 \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2\ell}}$ for $\ell \ge 1$,
     has exact generating function $\sum_{\ell=0}^\infty d_\ell (\pi e)^{2\ell} z^{2\ell} =
     \frac{\pi z}{\sin(\pi z)}$ for $0 < |z| < 1$, and its terms converge to $0$ for $|x| < 1$
     and fail to converge to $0$ for $|x| \ge 1$ (in particular $|x| > 1$).
5. **Integrated Moore series terms $\alpha_\ell(\xi)$ and truncations $R_n(\xi)$
   (`main.tex:262-269`)**:
   - $\alpha_\ell(\xi) = \int_0^\xi \gamma_\ell(t)\,dt = (-1)^{\ell - 1} (2\ell - 1)^{2\ell - 2}
     k^{2\ell - 1} \tilde{c}_\ell (e^{(1 - 2\ell) k \xi} - 1)$ for all $\ell \ge 1$.

## Main declarations

- `Papers.arxiv_2408_16483.expLength`, `Papers.arxiv_2408_16483.expLength_analyticOnNhd`,
  `Papers.arxiv_2408_16483.abs_deriv_expLength_lt_one`: exponential boundary properties.
- `Papers.arxiv_2408_16483.mooreExpCoeff`, `Papers.arxiv_2408_16483.mooreGamma_expLength`:
  exact Moore recursion for $L(t) = e^{-k t}$.
- `Papers.arxiv_2408_16483.mooreExpTildeCoeff`,
  `Papers.arxiv_2408_16483.mooreExpTildeCoeff_rec`,
  `Papers.arxiv_2408_16483.mooreExpTildeCoeff_paper_init_counterexample`: rescaled recurrence
  Eq. (15) and erratum disproof/repair.
- `Papers.arxiv_2408_16483.mooreExpApproxCoeff`, `Papers.arxiv_2408_16483.cscBeta`,
  `Papers.arxiv_2408_16483.hasSum_mooreExpApprox_eq_pi_div_sin`,
  `Papers.arxiv_2408_16483.tendsto_mooreExpApprox_term_zero`,
  `Papers.arxiv_2408_16483.not_tendsto_mooreExpApprox_term_zero`: asymptotic generating series
  and convergence/divergence dichotomy.
- `Papers.arxiv_2408_16483.mooreExpAlpha`, `Papers.arxiv_2408_16483.mooreExpTruncatedR`,
  `Papers.arxiv_2408_16483.integral_mooreGamma_expLength`: integrated Moore terms.

## Source correspondence

- `\label{sec:moore_coefs_convergence}` (`main.tex:236-270`)
- `\label{eq:c_tilde_expression}` (`main.tex:243-245`)
- `\label{eq:R_alpha_series}` (`main.tex:267-269`)

## Formalization Notes

- At `main.tex:242-245`, the rescaling $c_\ell = (-1)^\ell (2\ell - 1)^{2\ell - 1} \tilde{c}_\ell$
  with $c_0 = 1$ requires $\tilde{c}_0 = -1$ (since $(-1)^0 (-1)^{-1} = -1$), not $\tilde{c}_0 = 1$.
  Both the counterexample to $\tilde{c}_0 = 1$ and the sharp repair $\tilde{c}_0 = -1$ are proved
  below and recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_16483

open Real MeasureTheory Set Filter Topology
open scoped BigOperators

/-! ### 1. Exponentially Decreasing Boundary $L(t) = e^{-k t}$ -/

/-- Exponentially decreasing boundary length $L(t) = e^{-k t}$ (`main.tex:238`). -/
noncomputable def expLength (k t : ℝ) : ℝ :=
  Real.exp (-k * t)

lemma expLength_def (k t : ℝ) :
    expLength k t = Real.exp (-k * t) := by
  rfl

/-- The exponential boundary length is strictly positive everywhere. -/
theorem expLength_pos (k t : ℝ) :
    0 < expLength k t := by
  rw [expLength_def]
  exact Real.exp_pos _

/-- The exponential boundary $L(t) = e^{-k t}$ is real-analytic everywhere on $\mathbb{R}$
(`main.tex:238`). -/
theorem expLength_analyticOnNhd (k : ℝ) :
    AnalyticOnNhd ℝ (expLength k) Set.univ := by
  intro t _
  have hfun : expLength k = fun t' : ℝ ↦ Real.exp (-k * t') := by
    ext t'
    exact expLength_def k t'
  have hlin : AnalyticAt ℝ (fun t' : ℝ ↦ -k * t') t :=
    analyticAt_const.mul analyticAt_id
  rw [hfun]
  exact hlin.rexp

/-- Derivative $\dot{L}(t) = -k e^{-k t}$ of the exponential boundary (`main.tex:238`). -/
theorem deriv_expLength (k t : ℝ) :
    deriv (expLength k) t = -k * Real.exp (-k * t) := by
  have hfun : expLength k = fun t' : ℝ ↦ Real.exp (-k * t') := by
    ext t'
    exact expLength_def k t'
  have hlin : HasDerivAt (fun t' : ℝ ↦ -k * t') (-k) t := by
    simpa [mul_one] using (hasDerivAt_id' t).const_mul (-k)
  rw [hfun, hlin.exp.deriv]
  ring

/-- For $0 < k < 1$ and $t \ge 0$, the boundary speed satisfies $|\dot{L}(t)| < 1$
(`main.tex:238`). -/
theorem abs_deriv_expLength_lt_one {k t : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 0 ≤ t) :
    |deriv (expLength k) t| < 1 := by
  rw [deriv_expLength, abs_mul, abs_neg, abs_of_pos hk0, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-k * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith

/-! ### 2. Exact Moore Coefficients $c_\ell$ and Inductive Formula for $\gamma_\ell(t)$ -/

/-- Moore's exponential-boundary coefficient sequence $c_\ell$ (`main.tex:240`):
$$c_0 = 1, \qquad
  c_\ell = -\sum_{i = 1}^\ell \frac{(2 \ell - 2 i - 1)^{2 i}}{(2 i + 1)!} c_{\ell - i}
  \quad (\ell > 0).$$ -/
noncomputable def mooreExpCoeff : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 =>
      -∑ i ∈ (Finset.Icc 1 (ℓ + 1)).attach,
        ((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i.1 : ℝ) - 1) ^ (2 * i.1) /
          ((2 * i.1 + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i.1)
  termination_by ℓ => ℓ
  decreasing_by
    have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

@[simp]
theorem mooreExpCoeff_zero :
    mooreExpCoeff 0 = 1 := by
  rw [mooreExpCoeff]

theorem mooreExpCoeff_succ (ℓ : ℕ) :
    mooreExpCoeff (ℓ + 1) =
      -∑ i ∈ Finset.Icc 1 (ℓ + 1),
        ((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
          ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i) := by
  rw [mooreExpCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (ℓ + 1)) fun i ↦
    ((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
      ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i)

theorem mooreExpCoeff_pos_rec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreExpCoeff ℓ =
      -∑ i ∈ Finset.Icc 1 ℓ,
        ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
          ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hℓ)
  exact mooreExpCoeff_succ m

@[simp]
theorem mooreExpCoeff_one :
    mooreExpCoeff 1 = -1 / 6 := by
  rw [mooreExpCoeff_succ 0]
  simp [Nat.factorial]
  ring

private lemma iteratedDeriv_const_mul_exp (c a : ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun t' : ℝ ↦ c * Real.exp (a * t')) t =
      c * a ^ n * Real.exp (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun t' : ℝ ↦ c * Real.exp (a * t')) =
          fun t' : ℝ ↦ c * a ^ n * Real.exp (a * t') := by
        ext t'
        exact ih t'
      rw [hfun]
      have hlin : HasDerivAt (fun t' : ℝ ↦ a * t') a t := by
        simpa [mul_one] using (hasDerivAt_id' t).const_mul a
      have hexp : HasDerivAt (fun t' : ℝ ↦ c * a ^ n * Real.exp (a * t'))
          (c * a ^ n * (Real.exp (a * t) * a)) t :=
        hlin.exp.const_mul (c * a ^ n)
      rw [hexp.deriv, pow_succ]
      ring

/-- Inductive closed form for Moore's functions $\gamma_\ell(t)$ for $L(t) = e^{-k t}$
(`main.tex:238-241`):
$$\gamma_\ell(t) = c_\ell k^{2 \ell} e^{(1 - 2 \ell) k t}.$$ -/
theorem mooreGamma_expLength (k : ℝ) (ℓ : ℕ) (t : ℝ) :
    mooreGamma (expLength k) ℓ t =
      mooreExpCoeff ℓ * k ^ (2 * ℓ) * Real.exp ((1 - 2 * (ℓ : ℝ)) * k * t) := by
  induction ℓ using Nat.strong_induction_on generalizing t with
  | ind ℓ ih =>
      rcases ℓ with _ | ℓ
      · simp [mooreGamma_zero, expLength_def, Real.exp_neg]
      · rw [mooreGamma_succ]
        have hterm :
            ∀ i ∈ Finset.Icc 1 (ℓ + 1),
              (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) * (expLength k t) ^ (2 * i) *
                  iteratedDeriv (2 * i) (mooreGamma (expLength k) (ℓ + 1 - i)) t =
                -(((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
                    ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i)) *
                  k ^ (2 * (ℓ + 1)) * Real.exp ((1 - 2 * ((ℓ + 1 : ℕ) : ℝ)) * k * t) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hi2 : i ≤ ℓ + 1 := (Finset.mem_Icc.mp hi).2
          have hlt : ℓ + 1 - i < ℓ + 1 := by omega
          have hfun : mooreGamma (expLength k) (ℓ + 1 - i) =
              fun t' : ℝ ↦ (mooreExpCoeff (ℓ + 1 - i) * k ^ (2 * (ℓ + 1 - i))) *
                Real.exp (((1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ)) * k) * t') := by
            ext t'
            simpa [mul_assoc] using ih (ℓ + 1 - i) hlt t'
          rw [hfun, iteratedDeriv_const_mul_exp, expLength_def, ← Real.exp_nat_mul]
          have hcast : ((ℓ + 1 - i : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) - (i : ℝ) :=
            Nat.cast_sub hi2
          have hsign : (1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ)) ^ (2 * i) =
              (2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) := by
            have heq : 1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ) =
                -(2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) := by
              rw [hcast]
              ring
            rw [heq, Even.neg_pow (even_two_mul i)]
          have hpow_k : k ^ (2 * (ℓ + 1 - i)) * k ^ (2 * i) = k ^ (2 * (ℓ + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          have hexp_mul :
              Real.exp ((2 * i : ℕ) * (-k * t)) *
                  Real.exp ((1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ)) * k * t) =
                Real.exp ((1 - 2 * ((ℓ + 1 : ℕ) : ℝ)) * k * t) := by
            rw [← Real.exp_add]
            congr 1
            rw [hcast]
            push_cast
            ring
          rw [mul_pow, hsign]
          calc
            (-1 : ℝ) / ((2 * i + 1).factorial : ℝ) * Real.exp ((2 * i : ℕ) * (-k * t)) *
                (mooreExpCoeff (ℓ + 1 - i) * k ^ (2 * (ℓ + 1 - i)) *
                  ((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) * k ^ (2 * i)) *
                  Real.exp ((1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ)) * k * t))
              = -(((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
                    ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i)) *
                  (k ^ (2 * (ℓ + 1 - i)) * k ^ (2 * i)) *
                  (Real.exp ((2 * i : ℕ) * (-k * t)) *
                    Real.exp ((1 - 2 * ((ℓ + 1 - i : ℕ) : ℝ)) * k * t)) := by
                ring
            _ = -(((2 * ((ℓ + 1 : ℕ) : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) /
                    ((2 * i + 1).factorial : ℝ)) * mooreExpCoeff (ℓ + 1 - i)) *
                  k ^ (2 * (ℓ + 1)) * Real.exp ((1 - 2 * ((ℓ + 1 : ℕ) : ℝ)) * k * t) := by
                rw [hpow_k, hexp_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_neg_distrib, mooreExpCoeff_succ]

/-! ### 3. Rescaled Coefficients $\tilde{c}_\ell$ and Initial-Value Erratum (`main.tex:242-245`) -/

/-- Rescaled exponential Moore coefficients $\tilde{c}_\ell$ defined by
$c_\ell = (-1)^\ell (2 \ell - 1)^{2 \ell - 1} \tilde{c}_\ell$ for all $\ell \ge 0$
(`main.tex:242-245`). At $\ell = 0$, $(-1)^0 (-1)^{-1} = -1$ forces $\tilde{c}_0 = -1$. -/
noncomputable def mooreExpTildeCoeff (ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ ℓ * mooreExpCoeff ℓ / ((2 * (ℓ : ℝ) - 1) ^ ((2 * (ℓ : ℤ) - 1) : ℤ))

lemma mooreExpTildeCoeff_def (ℓ : ℕ) :
    mooreExpTildeCoeff ℓ =
      (-1 : ℝ) ^ ℓ * mooreExpCoeff ℓ / ((2 * (ℓ : ℝ) - 1) ^ ((2 * (ℓ : ℤ) - 1) : ℤ)) := by
  rfl

private lemma two_mul_sub_one_ne_zero (ℓ : ℕ) :
    (2 * (ℓ : ℝ) - 1) ≠ 0 := by
  rcases ℓ with _ | ℓ
  · norm_num
  · have h : (0 : ℝ) < 2 * ((ℓ + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    exact ne_of_gt h

/-- Exact initial value $\tilde{c}_0 = -1$ forced by $c_0 = (-1)^0 (-1)^{-1} \tilde{c}_0 = 1$. -/
@[simp]
theorem mooreExpTildeCoeff_zero :
    mooreExpTildeCoeff 0 = -1 := by
  rw [mooreExpTildeCoeff_def, mooreExpCoeff_zero]
  norm_num

@[simp]
theorem mooreExpTildeCoeff_one :
    mooreExpTildeCoeff 1 = 1 / 6 := by
  rw [mooreExpTildeCoeff_def, mooreExpCoeff_one]
  norm_num

/-- Exact rescaling relation $c_\ell = (-1)^\ell (2 \ell - 1)^{2 \ell - 1} \tilde{c}_\ell$
for all $\ell \in \mathbb{N}$ (`main.tex:242`). -/
theorem mooreExpCoeff_eq_tilde (ℓ : ℕ) :
    mooreExpCoeff ℓ =
      (-1 : ℝ) ^ ℓ * (2 * (ℓ : ℝ) - 1) ^ ((2 * (ℓ : ℤ) - 1) : ℤ) * mooreExpTildeCoeff ℓ := by
  have hbase : (2 * (ℓ : ℝ) - 1) ^ ((2 * (ℓ : ℤ) - 1) : ℤ) ≠ 0 :=
    zpow_ne_zero _ (two_mul_sub_one_ne_zero ℓ)
  rw [mooreExpTildeCoeff_def]
  have hsq : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]
    norm_num
  field_simp [hbase]
  linear_combination -mooreExpCoeff ℓ * hsq

/-- For $\ell \ge 1$, the rescaling relation uses the natural-number exponent $2 \ell - 1$. -/
theorem mooreExpCoeff_eq_tilde_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreExpCoeff ℓ =
      (-1 : ℝ) ^ ℓ * (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) * mooreExpTildeCoeff ℓ := by
  have hexp : ((2 * (ℓ : ℤ) - 1) : ℤ) = ((2 * ℓ - 1 : ℕ) : ℤ) := by omega
  rw [mooreExpCoeff_eq_tilde ℓ, hexp, zpow_natCast]

/-- Exact recurrence Eq. (15) (`\label{eq:c_tilde_expression}`, `main.tex:243-245`) satisfied by
$\tilde{c}_\ell$ for all $\ell \ge 1$ under the corrected initial value $\tilde{c}_0 = -1$:
$$\tilde{c}_\ell = \sum_{i = 1}^\ell
  \left(\frac{2 \ell - 2 i - 1}{2 \ell - 1}\right)^{2 \ell - 1}
  \frac{(-1)^{i + 1}}{(2 i + 1)!} \tilde{c}_{\ell - i}.$$ -/
theorem mooreExpTildeCoeff_rec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreExpTildeCoeff ℓ =
      ∑ i ∈ Finset.Icc 1 ℓ,
        ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) / (2 * (ℓ : ℝ) - 1)) ^ (2 * ℓ - 1) *
          ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
          mooreExpTildeCoeff (ℓ - i) := by
  have hexp_ℓ : ((2 * (ℓ : ℤ) - 1) : ℤ) = ((2 * ℓ - 1 : ℕ) : ℤ) := by omega
  rw [mooreExpTildeCoeff_def, hexp_ℓ, zpow_natCast, mooreExpCoeff_pos_rec hℓ]
  rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
  have hcast : ((ℓ - i : ℕ) : ℝ) = (ℓ : ℝ) - (i : ℝ) := Nat.cast_sub hi2
  have hnum : (2 * ((ℓ - i : ℕ) : ℝ) - 1) = (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) := by
    rw [hcast]
    ring
  have hnum_ne : (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ≠ 0 := by
    rw [← hnum]
    exact two_mul_sub_one_ne_zero (ℓ - i)
  have hpow_comb :
      (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) *
          (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ ((2 * ((ℓ - i : ℕ) : ℤ) - 1) : ℤ) =
        (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * ℓ - 1) := by
    rw [← zpow_natCast _ (2 * i), ← zpow_add₀ hnum_ne]
    have he : ((2 * i : ℕ) : ℤ) + (2 * ((ℓ - i : ℕ) : ℤ) - 1) = ((2 * ℓ - 1 : ℕ) : ℤ) := by
      omega
    rw [he, zpow_natCast]
  have hsign : -((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ - i)) = (-1 : ℝ) ^ (i + 1) := by
    have hsplit : ℓ = (ℓ - i) + i := (Nat.sub_add_cancel hi2).symm
    have hsq : (-1 : ℝ) ^ (ℓ - i) * (-1 : ℝ) ^ (ℓ - i) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      -((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ - i))
        = -((-1 : ℝ) ^ ((ℓ - i) + i) * (-1 : ℝ) ^ (ℓ - i)) := by rw [← hsplit]
      _ = -(((-1 : ℝ) ^ (ℓ - i) * (-1 : ℝ) ^ (ℓ - i)) * (-1 : ℝ) ^ i) := by
          rw [pow_add]; ring
      _ = -((-1 : ℝ) ^ i) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
  rw [mooreExpCoeff_eq_tilde (ℓ - i), hnum, div_pow, ← neg_div]
  calc
    -((-1 : ℝ) ^ ℓ *
        ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) / ((2 * i + 1).factorial : ℝ) *
          ((-1 : ℝ) ^ (ℓ - i) *
            (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ ((2 * ((ℓ - i : ℕ) : ℤ) - 1) : ℤ) *
            mooreExpTildeCoeff (ℓ - i)))) /
        (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1)
      = ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * i) *
            (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ ((2 * ((ℓ - i : ℕ) : ℤ) - 1) : ℤ)) /
          (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) *
          (-((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ - i)) / ((2 * i + 1).factorial : ℝ)) *
          mooreExpTildeCoeff (ℓ - i) := by
        ring
    _ = (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) ^ (2 * ℓ - 1) / (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) *
          ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
          mooreExpTildeCoeff (ℓ - i) := by
        rw [hpow_comb, hsign]

/-- **Erratum disproof (`main.tex:242`)**: The literal rescaling relation
$c_\ell = (-1)^\ell (2 \ell - 1)^{2 \ell - 1} \tilde{c}_\ell$ at $\ell = 0$ with $c_0 = 1$
cannot hold with $\tilde{c}_0 = 1$. -/
theorem mooreExpTildeCoeff_zero_ne_one :
    ¬ (mooreExpCoeff 0 = (-1 : ℝ) ^ (0 : ℕ) * (2 * (0 : ℝ) - 1) ^ ((-1 : ℤ)) * (1 : ℝ)) := by
  rw [mooreExpCoeff_zero]
  norm_num

/-- **Erratum disproof (`main.tex:242-245`)**: No sequence $\tilde{c}$ satisfies both
$\tilde{c}_0 = 1$, Eq. (15) at $\ell = 1$, and $c_1 = (-1)^1 (2 \cdot 1 - 1)^1 \tilde{c}_1$. -/
theorem mooreExpTildeCoeff_paper_init_counterexample :
    ¬ ∃ ct : ℕ → ℝ,
        ct 0 = 1 ∧
        ct 1 = ((2 * (1 : ℝ) - 2 * (1 : ℝ) - 1) / (2 * (1 : ℝ) - 1)) ^ 1 *
            ((-1 : ℝ) ^ (1 + 1) / ((2 * 1 + 1).factorial : ℝ)) * ct 0 ∧
        mooreExpCoeff 1 = (-1 : ℝ) ^ 1 * (2 * (1 : ℝ) - 1) ^ 1 * ct 1 := by
  rintro ⟨ct, h0, h1, hc1⟩
  rw [h0] at h1
  rw [h1, mooreExpCoeff_one] at hc1
  norm_num [Nat.factorial] at hc1

/-! ### 4. Asymptotic Approximation and $\frac{\pi z}{\sin(\pi z)}$ Generating Series -/

/-- Limit of the finite-$\ell$ weight in Eq. (15) (`main.tex:246`): for every fixed $i \ge 0$,
$$\lim_{\ell \to \infty} \left(\frac{2 \ell - 2 i - 1}{2 \ell - 1}\right)^{2 \ell - 1}
  = e^{-2 i}.$$ -/
theorem tendsto_mooreWeight_exp (i : ℕ) :
    Tendsto
      (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) / (2 * (ℓ : ℝ) - 1)) ^ (2 * ℓ - 1))
      atTop (𝓝 (Real.exp (-2 * (i : ℝ)))) := by
  rcases eq_or_ne i 0 with rfl | hi
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ _
    have hne : (2 * (ℓ : ℝ) - 1) ≠ 0 := two_mul_sub_one_ne_zero ℓ
    simp only [Nat.cast_zero, mul_zero, sub_zero, div_self hne, one_pow, Real.exp_zero]
  · have hlog_slope :
        Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + t)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
      simpa [smul_eq_mul, Real.log_one, sub_zero, inv_one] using hd
    have harg_zero :
        Tendsto (fun ℓ : ℕ ↦ (-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hden : Tendsto (fun ℓ : ℕ ↦ 2 * (ℓ : ℝ) - 1) atTop atTop :=
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds)
        exact tendsto_const_nhds.div_atTop hden
      · filter_upwards [eventually_ge_atTop 1] with ℓ _
        exact div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hi))
          (two_mul_sub_one_ne_zero ℓ)
    have hmul :
        Tendsto
          (fun ℓ : ℕ ↦ -2 * (i : ℝ) *
            (((-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1))⁻¹ *
              Real.log (1 + (-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1))))
          atTop (𝓝 (-2 * (i : ℝ))) := by
      simpa [mul_one, Function.comp_def] using (hlog_slope.comp harg_zero).const_mul (-2 * (i : ℝ))
    have hexp_lim :
        Tendsto
          (fun ℓ : ℕ ↦
            Real.exp ((2 * (ℓ : ℝ) - 1) *
              Real.log (1 + (-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1))))
          atTop (𝓝 (Real.exp (-2 * (i : ℝ)))) := by
      have harg_lim :
          Tendsto
            (fun ℓ : ℕ ↦
              (2 * (ℓ : ℝ) - 1) * Real.log (1 + (-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1)))
            atTop (𝓝 (-2 * (i : ℝ))) := by
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with ℓ _
        have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
        have hne : (2 * (ℓ : ℝ) - 1) ≠ 0 := two_mul_sub_one_ne_zero ℓ
        field_simp [hi_ne, hne]
      exact (Real.continuous_exp.continuousAt.tendsto).comp harg_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with ℓ hℓ
    have hpos_den : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      linarith
    have hpos_num : (0 : ℝ) < 2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hratio :
        1 + (-2 * (i : ℝ)) / (2 * (ℓ : ℝ) - 1) =
          (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) / (2 * (ℓ : ℝ) - 1) := by
      field_simp [ne_of_gt hpos_den]
      ring
    have hratio_pos : 0 < (2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) / (2 * (ℓ : ℝ) - 1) :=
      div_pos hpos_num hpos_den
    have hcast : ((2 * ℓ - 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 1 := by
      have : 1 ≤ 2 * ℓ := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    have hexp_pow := Real.exp_nat_mul
      (Real.log ((2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1) / (2 * (ℓ : ℝ) - 1))) (2 * ℓ - 1)
    rw [hcast] at hexp_pow
    rw [hratio, hexp_pow, Real.exp_log hratio_pos]

/-- Normalized Taylor coefficients $b_\ell$ of $\frac{x}{\sin x} = \sum_{\ell = 0}^\infty
b_\ell x^{2 \ell}$, defined recursively by $b_0 = 1$ and
$b_\ell = \sum_{i = 1}^\ell \frac{(-1)^{i + 1}}{(2 i + 1)!} b_{\ell - i}$ (`main.tex:246`). -/
noncomputable def cscTaylorCoeff : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 =>
      ∑ i ∈ (Finset.Icc 1 (ℓ + 1)).attach,
        ((-1 : ℝ) ^ (i.1 + 1) / ((2 * i.1 + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ + 1 - i.1)
  termination_by ℓ => ℓ
  decreasing_by
    have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

@[simp]
theorem cscTaylorCoeff_zero :
    cscTaylorCoeff 0 = 1 := by
  rw [cscTaylorCoeff]

theorem cscTaylorCoeff_succ (ℓ : ℕ) :
    cscTaylorCoeff (ℓ + 1) =
      ∑ i ∈ Finset.Icc 1 (ℓ + 1),
        ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ + 1 - i) := by
  rw [cscTaylorCoeff]
  exact Finset.sum_attach (Finset.Icc 1 (ℓ + 1)) fun i ↦
    ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ + 1 - i)

/-- Orthogonality relation $\sum_{i = 0}^\ell \frac{(-1)^i}{(2 i + 1)!} b_{\ell - i} =
\delta_{\ell, 0}$. -/
theorem sum_sinCoeff_mul_cscTaylorCoeff (ℓ : ℕ) :
    ∑ i ∈ Finset.range (ℓ + 1),
        ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ - i) =
      if ℓ = 0 then 1 else 0 := by
  rcases ℓ with _ | ℓ
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range (ℓ + 1),
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) *
              cscTaylorCoeff (ℓ + 1 - (k + 1)) =
          -∑ i ∈ Finset.Icc 1 (ℓ + 1),
            ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
              cscTaylorCoeff (ℓ + 1 - i) := by
      have hIco : Finset.Icc 1 (ℓ + 1) = Finset.Ico 1 (ℓ + 2) := rfl
      rw [hIco, Finset.sum_Ico_eq_sum_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm 1 k, pow_succ (-1 : ℝ) (k + 1)]
      ring
    rw [hshift, ← cscTaylorCoeff_succ ℓ]
    simp

/-- Approximated sequence $d_\ell$ obtained by replacing
$\left(\frac{2\ell - 2i - 1}{2\ell - 1}\right)^{2\ell - 1}$ with $e^{-2i}$ in Eq. (15) with
$d_0 = 1$ (`main.tex:246`). -/
noncomputable def mooreExpApproxCoeff (ℓ : ℕ) : ℝ :=
  cscTaylorCoeff ℓ * Real.exp (-2 * (ℓ : ℝ))

lemma mooreExpApproxCoeff_def (ℓ : ℕ) :
    mooreExpApproxCoeff ℓ = cscTaylorCoeff ℓ * Real.exp (-2 * (ℓ : ℝ)) := by
  rfl

@[simp]
theorem mooreExpApproxCoeff_zero :
    mooreExpApproxCoeff 0 = 1 := by
  simp [mooreExpApproxCoeff_def]

/-- The approximated sequence $d_\ell$ satisfies the exact replaced recurrence (`main.tex:246`):
$$d_\ell = \sum_{i = 1}^\ell e^{-2 i} \frac{(-1)^{i + 1}}{(2 i + 1)!} d_{\ell - i}.$$ -/
theorem mooreExpApproxCoeff_succ (ℓ : ℕ) :
    mooreExpApproxCoeff (ℓ + 1) =
      ∑ i ∈ Finset.Icc 1 (ℓ + 1),
        Real.exp (-2 * (i : ℝ)) * ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
          mooreExpApproxCoeff (ℓ + 1 - i) := by
  rw [mooreExpApproxCoeff_def, cscTaylorCoeff_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : i ≤ ℓ + 1 := (Finset.mem_Icc.mp hi).2
  have hcast : ((ℓ + 1 - i : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) - (i : ℝ) := Nat.cast_sub hi2
  rw [mooreExpApproxCoeff_def]
  have hexp : Real.exp (-2 * (i : ℝ)) * Real.exp (-2 * ((ℓ + 1 - i : ℕ) : ℝ)) =
      Real.exp (-2 * ((ℓ + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hcast]
    ring
  calc
    (-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (ℓ + 1 - i) *
        Real.exp (-2 * ((ℓ + 1 : ℕ) : ℝ))
      = (-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (ℓ + 1 - i) *
          (Real.exp (-2 * (i : ℝ)) * Real.exp (-2 * ((ℓ + 1 - i : ℕ) : ℝ))) := by
        rw [hexp]
    _ = Real.exp (-2 * (i : ℝ)) * ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
          (cscTaylorCoeff (ℓ + 1 - i) * Real.exp (-2 * ((ℓ + 1 - i : ℕ) : ℝ))) := by
        ring

/-- Rescaled generating-series coefficients $\beta_\ell = d_\ell (\pi e)^{2\ell}
= b_\ell \pi^{2\ell}$ of $\frac{\pi z}{\sin(\pi z)}$ (`main.tex:246`). -/
noncomputable def cscBeta (ℓ : ℕ) : ℝ :=
  cscTaylorCoeff ℓ * Real.pi ^ (2 * ℓ)

lemma cscBeta_def (ℓ : ℕ) :
    cscBeta ℓ = cscTaylorCoeff ℓ * Real.pi ^ (2 * ℓ) := by
  rfl

@[simp]
theorem cscBeta_zero :
    cscBeta 0 = 1 := by
  simp [cscBeta_def]

/-- Exact equality $d_\ell (\pi e)^{2\ell} = \beta_\ell$. -/
theorem mooreExpApproxCoeff_mul_pi_exp_pow (ℓ : ℕ) :
    mooreExpApproxCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) = cscBeta ℓ := by
  rw [mooreExpApproxCoeff_def, cscBeta_def, mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp (-2 * (ℓ : ℝ)) * Real.exp (((2 * ℓ : ℕ) : ℝ) * 1) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero
    push_cast
    ring
  calc
    cscTaylorCoeff ℓ * Real.exp (-2 * (ℓ : ℝ)) *
        (Real.pi ^ (2 * ℓ) * Real.exp (((2 * ℓ : ℕ) : ℝ) * 1))
      = cscTaylorCoeff ℓ * Real.pi ^ (2 * ℓ) *
          (Real.exp (-2 * (ℓ : ℝ)) * Real.exp (((2 * ℓ : ℕ) : ℝ) * 1)) := by
        ring
    _ = cscTaylorCoeff ℓ * Real.pi ^ (2 * ℓ) := by
        rw [hexp, mul_one]

/-- Exact identification of $b_\ell$ via the Bernoulli polynomial evaluated at $1/2$:
$$b_\ell = \frac{(-1)^\ell 2^{2 \ell} B_{2 \ell}(1/2)}{(2 \ell)!}.$$ -/
private lemma cscTaylorCoeff_eq_bernoulliFun_half (ℓ : ℕ) :
    cscTaylorCoeff ℓ =
      (-1 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * bernoulliFun (2 * ℓ) (2⁻¹ : ℝ) /
        ((2 * ℓ).factorial : ℝ) := by
  let B : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦
      Polynomial.aeval ((2 : ℚ)⁻¹) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
  let S : PowerSeries ℚ :=
    PowerSeries.rescale ((2 : ℚ)⁻¹) (PowerSeries.exp ℚ) -
      PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ)
  have hgen : B * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X * PowerSeries.rescale ((2 : ℚ)⁻¹) (PowerSeries.exp ℚ) :=
    Polynomial.bernoulli_generating_function ((2 : ℚ)⁻¹)
  have hexp_inv :
      PowerSeries.rescale ((2 : ℚ)⁻¹) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    simp [PowerSeries.rescale_zero]
  have hsinh : B * S = PowerSeries.X := by
    have hmul := congrArg (· * PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ)) hgen
    have hdiff :
        (PowerSeries.exp ℚ - 1) * PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ) = S := by
      rw [sub_mul, one_mul]
      change PowerSeries.exp ℚ * PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ) -
          PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ) =
        PowerSeries.rescale ((2 : ℚ)⁻¹) (PowerSeries.exp ℚ) -
          PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ)
      congr 1
      have hsum := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (1 : ℚ) (-(2 : ℚ)⁻¹)
      have h12 : (1 : ℚ) + -(2 : ℚ)⁻¹ = (2 : ℚ)⁻¹ := by norm_num
      rw [h12] at hsum
      simpa using hsum
    rw [mul_assoc, hdiff, mul_assoc, hexp_inv, mul_one] at hmul
    exact hmul
  have horth : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ (m - i) * (2 : ℝ) ^ (2 * (m - i)) *
              bernoulliFun (2 * (m - i)) (2⁻¹ : ℝ) / ((2 * (m - i)).factorial : ℝ)) =
        if m = 0 then 1 else 0 := by
    intro m
    have hcoeff := congrArg (PowerSeries.coeff (2 * m + 1)) hsinh
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at hcoeff
    have hBcoeff : ∀ k : ℕ,
        ((PowerSeries.coeff k B : ℚ) : ℝ) =
          bernoulliFun k (2⁻¹ : ℝ) / (k.factorial : ℝ) := by
      intro k
      have hq : PowerSeries.coeff k B =
          (1 / (k.factorial : ℚ)) * (Polynomial.bernoulli k).eval ((2 : ℚ)⁻¹) := by
        simp only [B, PowerSeries.coeff_mk, map_smul, smul_eq_mul]
        congr 1
      rw [hq]
      have heval :
          (((Polynomial.bernoulli k).eval ((2 : ℚ)⁻¹) : ℚ) : ℝ) = bernoulliFun k (2⁻¹ : ℝ) := by
        change algebraMap ℚ ℝ ((Polynomial.bernoulli k).eval₂ (RingHom.id ℚ) ((2 : ℚ)⁻¹)) =
          Polynomial.eval (2⁻¹ : ℝ) (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli k))
        rw [Polynomial.eval_map]
        simpa using (Polynomial.hom_eval₂ (Polynomial.bernoulli k) (RingHom.id ℚ)
          (algebraMap ℚ ℝ) ((2 : ℚ)⁻¹))
      push_cast
      rw [heval]
      ring
    have hScoeff : ∀ k : ℕ,
        ((PowerSeries.coeff k S : ℚ) : ℝ) =
          if k % 2 = 1 then 1 / ((2 : ℝ) ^ (k - 1) * (k.factorial : ℝ)) else 0 := by
      intro k
      change ((PowerSeries.coeff k
          (PowerSeries.rescale ((2 : ℚ)⁻¹) (PowerSeries.exp ℚ) -
            PowerSeries.rescale (-(2 : ℚ)⁻¹) (PowerSeries.exp ℚ)) : ℚ) : ℝ) = _
      rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hmod : (2 * j) % 2 ≠ 1 := by omega
        simp only [hmod, ↓reduceIte]
        have hev : (-(2 : ℚ)⁻¹) ^ (2 * j) = ((2 : ℚ)⁻¹) ^ (2 * j) :=
          Even.neg_pow (even_two_mul j) _
        rw [hev]
        simp
      · have hmod : (2 * j + 1) % 2 = 1 := by omega
        simp only [hmod, ↓reduceIte, Nat.add_sub_cancel]
        have hodd : (-(2 : ℚ)⁻¹) ^ (2 * j + 1) = -(((2 : ℚ)⁻¹) ^ (2 * j + 1)) :=
          Odd.neg_pow ⟨j, rfl⟩ _
        rw [hodd]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        push_cast
        rw [inv_pow, pow_succ (2 : ℝ) (2 * j)]
        field_simp
        ring
    have hcoeffR :
        ∑ p ∈ Finset.antidiagonal (2 * m + 1),
          ((PowerSeries.coeff p.1 B : ℚ) : ℝ) * ((PowerSeries.coeff p.2 S : ℚ) : ℝ) =
          if m = 0 then 1 else 0 := by
      have hcast := congrArg (fun q : ℚ ↦ (q : ℝ)) hcoeff
      push_cast at hcast
      convert hcast using 1
      by_cases hm : m = 0
      · subst hm; simp
      · simp [hm]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeffR
    have hswap :
        (∑ k ∈ Finset.range (2 * m + 2),
          ((PowerSeries.coeff k B : ℚ) : ℝ) *
            ((PowerSeries.coeff (2 * m + 1 - k) S : ℚ) : ℝ)) =
        ∑ k ∈ Finset.range (2 * m + 2),
          ((PowerSeries.coeff (2 * m + 1 - k) B : ℚ) : ℝ) *
            ((PowerSeries.coeff k S : ℚ) : ℝ) := by
      have hrefl := Finset.sum_range_reflect
        (fun k ↦ ((PowerSeries.coeff (2 * m + 1 - k) B : ℚ) : ℝ) *
          ((PowerSeries.coeff k S : ℚ) : ℝ))
        (2 * m + 2)
      rw [← hrefl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : 2 * m + 2 - 1 - k = 2 * m + 1 - k := by omega
      have h2 : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
      rw [h1, h2]
    have hodd_sum : ∀ N : ℕ, ∀ f : ℕ → ℝ,
        (∀ j, f (2 * j) = 0) →
        ∑ k ∈ Finset.range (2 * N), f k = ∑ i ∈ Finset.range N, f (2 * i + 1) := by
      intro N f hf
      induction N with
      | zero => simp
      | succ N ih =>
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, hf N, add_zero,
            Finset.sum_range_succ]
    have hsplit_sum :
        (∑ k ∈ Finset.range (2 * m + 2),
          ((PowerSeries.coeff (2 * m + 1 - k) B : ℚ) : ℝ) *
            ((PowerSeries.coeff k S : ℚ) : ℝ)) =
        ∑ i ∈ Finset.range (m + 1),
          (bernoulliFun (2 * (m - i)) (2⁻¹ : ℝ) / ((2 * (m - i)).factorial : ℝ)) *
            (1 / ((2 : ℝ) ^ (2 * i) * ((2 * i + 1).factorial : ℝ))) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, hodd_sum (m + 1)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : 2 * m + 1 - (2 * i + 1) = 2 * (m - i) := by omega
        rw [hsub, hBcoeff, hScoeff]
        simp
      · intro j
        rw [hScoeff]
        simp
    have hcoeffR' :
        ∑ i ∈ Finset.range (m + 1),
          (bernoulliFun (2 * (m - i)) (2⁻¹ : ℝ) / ((2 * (m - i)).factorial : ℝ)) *
            (1 / ((2 : ℝ) ^ (2 * i) * ((2 * i + 1).factorial : ℝ))) =
          if m = 0 then 1 else 0 := by
      rw [← hsplit_sum, ← hswap]
      exact hcoeffR
    have hmul_side := congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) * x) hcoeffR'
    rw [Finset.mul_sum] at hmul_side
    have hlhs :
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ m * (2 : ℝ) ^ (2 * m) *
            ((bernoulliFun (2 * (m - i)) (2⁻¹ : ℝ) / ((2 * (m - i)).factorial : ℝ)) *
              (1 / ((2 : ℝ) ^ (2 * i) * ((2 * i + 1).factorial : ℝ))))) =
        ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ (m - i) * (2 : ℝ) ^ (2 * (m - i)) *
              bernoulliFun (2 * (m - i)) (2⁻¹ : ℝ) / ((2 * (m - i)).factorial : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (m - i) := by
        rw [← pow_add, add_comm, Nat.sub_add_cancel hi_le]
      have hpow2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * i) * (2 : ℝ) ^ (2 * (m - i)) := by
        rw [← pow_add]
        congr 1
        omega
      have h2ne : (2 : ℝ) ^ (2 * i) ≠ 0 := by positivity
      rw [hsign, hpow2]
      field_simp [h2ne]
    rw [hlhs] at hmul_side
    rw [hmul_side]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
      have h1 := sum_sinCoeff_mul_cscTaylorCoeff ℓ
      have h2 := horth ℓ
      have heq :
          ∑ i ∈ Finset.range (ℓ + 1),
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ - i) =
            ∑ i ∈ Finset.range (ℓ + 1),
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) *
                ((-1 : ℝ) ^ (ℓ - i) * (2 : ℝ) ^ (2 * (ℓ - i)) *
                  bernoulliFun (2 * (ℓ - i)) (2⁻¹ : ℝ) / ((2 * (ℓ - i)).factorial : ℝ)) :=
        h1.trans h2.symm
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
      have htail :
          ∑ k ∈ Finset.range ℓ,
              ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) *
                cscTaylorCoeff (ℓ - (k + 1)) =
            ∑ k ∈ Finset.range ℓ,
              ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ)) *
                ((-1 : ℝ) ^ (ℓ - (k + 1)) * (2 : ℝ) ^ (2 * (ℓ - (k + 1))) *
                  bernoulliFun (2 * (ℓ - (k + 1))) (2⁻¹ : ℝ) /
                  ((2 * (ℓ - (k + 1))).factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : ℓ - (k + 1) < ℓ := by
          have := Finset.mem_range.mp hk
          omega
        rw [ih (ℓ - (k + 1)) hlt]
      rw [htail] at heq
      simp only [pow_zero, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one,
        one_mul, Nat.sub_zero] at heq
      linarith

private lemma summable_two_div_affine_pow {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : ℕ) (ha : 0 < a) :
    Summable (fun m : ℕ ↦ 2 / ((a * m + b : ℕ) : ℝ) ^ (2 * ℓ)) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (2 * ℓ))) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hinj : Function.Injective (fun m : ℕ ↦ a * m + b) := by
    intro x y hxy
    have h1 : a * x = a * y := Nat.add_right_cancel hxy
    exact Nat.eq_of_mul_eq_mul_left ha h1
  have hcomp := (hnat.comp_injective hinj).mul_left 2
  refine hcomp.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- Exact Dirichlet eta series representation for $\beta_\ell$ ($\ell \ge 1$):
$$\beta_\ell = 2 \sum_{n = 1}^\infty \frac{(-1)^{n - 1}}{n^{2 \ell}}.$$ -/
theorem hasSum_cscBeta {ℓ : ℕ} (hℓ : 0 < ℓ) :
    HasSum (fun n : ℕ ↦ 2 * (-1 : ℝ) ^ (n + 1) / ((n : ℝ) ^ (2 * ℓ))) (cscBeta ℓ) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos (ne_of_gt hℓ)
    (x := (2⁻¹ : ℝ)) (by norm_num : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1)
  have hscaled := hcos.mul_left (-2 : ℝ)
  have hterm :
      (fun n : ℕ ↦ -2 * (1 / (n : ℝ) ^ (2 * ℓ) * Real.cos (2 * Real.pi * (n : ℝ) * 2⁻¹))) =
        fun n : ℕ ↦ 2 * (-1 : ℝ) ^ (n + 1) / ((n : ℝ) ^ (2 * ℓ)) := by
    ext n
    have harg : 2 * Real.pi * (n : ℝ) * 2⁻¹ = (n : ℝ) * Real.pi := by ring
    rw [harg, Real.cos_nat_mul_pi, pow_succ]
    ring
  rw [hterm] at hscaled
  convert hscaled using 1
  rw [cscBeta_def, cscTaylorCoeff_eq_bernoulliFun_half ℓ]
  have hbf :
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * ℓ))).eval (2⁻¹ : ℝ) =
        bernoulliFun (2 * ℓ) (2⁻¹ : ℝ) := rfl
  rw [hbf, mul_pow, pow_succ (-1 : ℝ) ℓ]
  ring

/-- Paired positive-term series representation of $\beta_\ell$ ($\ell \ge 1$):
$$\beta_\ell = \sum_{m = 0}^\infty 2 \left(\frac{1}{(2 m + 1)^{2 \ell}}
  - \frac{1}{(2 m + 2)^{2 \ell}}\right).$$ -/
theorem hasSum_cscBeta_paired {ℓ : ℕ} (hℓ : 0 < ℓ) :
    HasSum
      (fun m : ℕ ↦
        2 * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) - 1 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)))
      (cscBeta ℓ) := by
  have hsum := hasSum_cscBeta hℓ
  have hdrop : HasSum (fun n : ℕ ↦ 2 * (-1 : ℝ) ^ (n + 2) / ((n + 1 : ℕ) : ℝ) ^ (2 * ℓ))
      (cscBeta ℓ) := by
    have h2ℓ : 2 * ℓ ≠ 0 := by omega
    have hshifted := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      2 * (-1 : ℝ) ^ (n + 1) / ((n : ℝ) ^ (2 * ℓ))) 1).mpr hsum
    simpa [zero_pow h2ℓ, add_assoc] using hshifted
  have h1 : Summable (fun m : ℕ ↦ 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ)) :=
    summable_two_div_affine_pow hℓ 2 1 (by omega)
  have h2 : Summable (fun m : ℕ ↦ 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) :=
    summable_two_div_affine_pow hℓ 2 2 (by omega)
  have hpair := h1.hasSum.sub h2.hasSum
  have heq_sum :
      (∑' m : ℕ, 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ)) -
        (∑' m : ℕ, 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) = cscBeta ℓ := by
    have hsplit2 := HasSum.even_add_odd
      (f := fun n : ℕ ↦ 2 * (-1 : ℝ) ^ (n + 2) / ((n + 1 : ℕ) : ℝ) ^ (2 * ℓ))
      (by
        refine h1.hasSum.congr_fun fun m ↦ ?_
        rw [Even.neg_one_pow ⟨m + 1, by omega⟩, mul_one])
      (by
        refine h2.hasSum.neg.congr_fun fun m ↦ ?_
        rw [Odd.neg_one_pow ⟨m + 1, by omega⟩]
        have : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        rw [this]
        ring)
    have hu := hsplit2.unique hdrop
    linarith
  rw [heq_sum] at hpair
  refine hpair.congr_fun fun m ↦ ?_
  ring

/-- Lower bound $\frac{3}{2} \le \beta_\ell$ for all $\ell \ge 1$. -/
theorem cscBeta_ge_three_halves {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (3 : ℝ) / 2 ≤ cscBeta ℓ := by
  have hsum := hasSum_cscBeta_paired hℓ
  have hnonneg : ∀ m : ℕ,
      0 ≤ 2 * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) -
        1 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) := by
    intro m
    have hle : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) ≤ ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ) := by
      gcongr
      omega
    have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) := by positivity
    have hinv := one_div_le_one_div_of_le hpos hle
    linarith
  have hterm0 :
      2 * (1 / ((2 * 0 + 1 : ℕ) : ℝ) ^ (2 * ℓ) - 1 / ((2 * 0 + 2 : ℕ) : ℝ) ^ (2 * ℓ)) ≤
        cscBeta ℓ := by
    simpa using sum_le_hasSum ({0} : Finset ℕ) (fun m _ ↦ hnonneg m) hsum
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have : 2 ≤ 2 * ℓ := by omega
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) this
  have hinv : 1 / (2 : ℝ) ^ (2 * ℓ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) h2pow
  simp only [mul_zero, zero_add, Nat.cast_one, one_pow, div_one, Nat.cast_ofNat] at hterm0
  linarith

/-- Strict positivity $0 < \beta_\ell$ for all $\ell \in \mathbb{N}$. -/
theorem cscBeta_pos (ℓ : ℕ) :
    0 < cscBeta ℓ := by
  rcases ℓ with _ | ℓ
  · simp
  · linarith [cscBeta_ge_three_halves (Nat.succ_pos ℓ)]

/-- Upper bound $\beta_\ell \le 2$ for all $\ell \in \mathbb{N}$. -/
theorem cscBeta_le_two (ℓ : ℕ) :
    cscBeta ℓ ≤ 2 := by
  rcases ℓ with _ | ℓ
  · norm_num
  · have hℓ : 0 < ℓ + 1 := Nat.succ_pos ℓ
    have h1' : Summable (fun m : ℕ ↦ 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) :=
      summable_two_div_affine_pow hℓ 2 1 (by omega)
    have h1 : Summable (fun m : ℕ ↦ 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) :=
      summable_two_div_affine_pow hℓ 2 2 (by omega)
    have h2 : Summable (fun m : ℕ ↦ 2 / ((2 * m + 3 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) :=
      summable_two_div_affine_pow hℓ 2 3 (by omega)
    have hpair := hasSum_cscBeta_paired hℓ
    have hshift :
        (∑' m : ℕ, 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) =
          2 + ∑' m : ℕ, 2 / ((2 * m + 3 : ℕ) : ℝ) ^ (2 * (ℓ + 1)) := by
      rw [h1'.tsum_eq_zero_add]
      simp only [mul_zero, zero_add, Nat.cast_one, one_pow, div_one]
      congr 1
    have htsum : cscBeta (ℓ + 1) =
        (∑' m : ℕ, 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) -
          (∑' m : ℕ, 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) := by
      rw [← hpair.tsum_eq, ← h1'.tsum_sub h1]
      congr 1; ext m; ring
    rw [htsum, hshift]
    have hle :
        (∑' m : ℕ, 2 / ((2 * m + 3 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) ≤
          (∑' m : ℕ, 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * (ℓ + 1))) := by
      refine h2.tsum_le_tsum (fun m ↦ ?_) h1
      gcongr
      norm_num
    linarith

/-- Sharp two-sided bound on $\beta_\ell$ for $\ell \ge 1$:
$2 (1 - 4^{-\ell}) \le \beta_\ell \le 2 (1 - 4^{-\ell} + 9^{-\ell})$. -/
theorem cscBeta_bounds {ℓ : ℕ} (hℓ : 0 < ℓ) :
    2 * (1 - (1 / 4 : ℝ) ^ ℓ) ≤ cscBeta ℓ ∧
      cscBeta ℓ ≤ 2 * (1 - (1 / 4 : ℝ) ^ ℓ + (1 / 9 : ℝ) ^ ℓ) := by
  have h1' : Summable (fun m : ℕ ↦ 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ)) :=
    summable_two_div_affine_pow hℓ 2 1 (by omega)
  have h2' : Summable (fun m : ℕ ↦ 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) :=
    summable_two_div_affine_pow hℓ 2 2 (by omega)
  have hpair := hasSum_cscBeta_paired hℓ
  have h4pow : ((2 : ℝ) ^ (2 * ℓ))⁻¹ = (1 / 4 : ℝ) ^ ℓ := by
    rw [one_div, inv_pow, pow_mul]
    norm_num
  have h9pow : ((3 : ℝ) ^ (2 * ℓ))⁻¹ = (1 / 9 : ℝ) ^ ℓ := by
    rw [one_div, inv_pow, pow_mul]
    norm_num
  constructor
  · have hnonneg : ∀ m : ℕ,
        0 ≤ 2 * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) -
          1 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) := by
      intro m
      have hle : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ) ≤ ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ) := by
        gcongr; omega
      have hinv := one_div_le_one_div_of_le (by positivity) hle
      linarith
    have h0 := sum_le_hasSum ({0} : Finset ℕ) (fun m _ ↦ hnonneg m) hpair
    simp only [Finset.sum_singleton, mul_zero, zero_add, Nat.cast_one, one_pow,
      Nat.cast_ofNat, one_div, inv_one] at h0
    rw [h4pow] at h0
    exact h0
  · have htsum : cscBeta ℓ =
        (∑' m : ℕ, 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ)) -
          (∑' m : ℕ, 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) := by
      rw [← hpair.tsum_eq, ← h1'.tsum_sub h2']
      congr 1; ext m; ring
    have hs1 : (∑' m : ℕ, 2 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * ℓ)) =
        2 + 2 / (3 : ℝ) ^ (2 * ℓ) +
          ∑' m : ℕ, 2 / ((2 * m + 5 : ℕ) : ℝ) ^ (2 * ℓ) := by
      rw [h1'.tsum_eq_zero_add]
      have h1_shift : Summable (fun m : ℕ ↦ 2 / ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ (2 * ℓ)) :=
        h1'.comp_injective Nat.succ_injective
      rw [h1_shift.tsum_eq_zero_add]
      simp only [mul_zero, zero_add, Nat.cast_one, one_pow, div_one]
      have h3 : ((2 * (0 + 1) + 1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
      rw [h3, ← add_assoc]
      congr 1
    have hs2 : (∑' m : ℕ, 2 / ((2 * m + 2 : ℕ) : ℝ) ^ (2 * ℓ)) =
        2 / (2 : ℝ) ^ (2 * ℓ) +
          ∑' m : ℕ, 2 / ((2 * m + 4 : ℕ) : ℝ) ^ (2 * ℓ) := by
      rw [h2'.tsum_eq_zero_add]
      simp only [mul_zero, zero_add, Nat.cast_ofNat]
      congr 1
    have h5s : Summable (fun m : ℕ ↦ 2 / ((2 * m + 5 : ℕ) : ℝ) ^ (2 * ℓ)) :=
      summable_two_div_affine_pow hℓ 2 5 (by omega)
    have h4s : Summable (fun m : ℕ ↦ 2 / ((2 * m + 4 : ℕ) : ℝ) ^ (2 * ℓ)) :=
      summable_two_div_affine_pow hℓ 2 4 (by omega)
    have hle :
        (∑' m : ℕ, 2 / ((2 * m + 5 : ℕ) : ℝ) ^ (2 * ℓ)) ≤
          (∑' m : ℕ, 2 / ((2 * m + 4 : ℕ) : ℝ) ^ (2 * ℓ)) := by
      refine h5s.tsum_le_tsum (fun m ↦ ?_) h4s
      gcongr
      norm_num
    rw [htsum, hs1, hs2]
    have h4eq : 2 / (2 : ℝ) ^ (2 * ℓ) = 2 * (1 / 4 : ℝ) ^ ℓ := by
      rw [div_eq_mul_inv, h4pow]
    have h9eq : 2 / (3 : ℝ) ^ (2 * ℓ) = 2 * (1 / 9 : ℝ) ^ ℓ := by
      rw [div_eq_mul_inv, h9pow]
    linarith

/-- Strict monotonicity and exponential increment decay of $\beta_m$:
for all $m \ge 1$, $0 < \beta_{m + 1} - \beta_m \le 2 \cdot 4^{-m}$. -/
theorem cscBeta_succ_sub_bounds {m : ℕ} (hm : 0 < m) :
    0 < cscBeta (m + 1) - cscBeta m ∧
      cscBeta (m + 1) - cscBeta m ≤ 2 * (1 / 4 : ℝ) ^ m := by
  have hm_lo := (cscBeta_bounds hm).1
  have hm_hi := (cscBeta_bounds hm).2
  have hm1_lo : 2 * (1 - (1 / 4 : ℝ) ^ (m + 1)) ≤ cscBeta (m + 1) :=
    (cscBeta_bounds (Nat.succ_pos m)).1
  have hm1_hi : cscBeta (m + 1) ≤ 2 * (1 - (1 / 4 : ℝ) ^ (m + 1) + (1 / 9 : ℝ) ^ (m + 1)) :=
    (cscBeta_bounds (Nat.succ_pos m)).2
  constructor
  · have hpow9 : (1 / 9 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ m * (1 / 2) := by
      have h1 : (1 / 9 : ℝ) ^ m ≤ (1 / 8 : ℝ) ^ m := by
        gcongr; norm_num
      have h2 : (1 / 8 : ℝ) ^ m = (1 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      have h3 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      rw [pow_one] at h3
      have h4pos : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
      calc
        (1 / 9 : ℝ) ^ m ≤ (1 / 8 : ℝ) ^ m := h1
        _ = (1 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := h2
        _ ≤ (1 / 4 : ℝ) ^ m * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h3 h4pos
    have hpow4 : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ m * (1 / 4) := pow_succ _ _
    have hpos4 : 0 < (1 / 4 : ℝ) ^ m := by positivity
    linarith
  · have hpow4 : (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ m * (1 / 4) := pow_succ _ _
    have hpow9 : (1 / 9 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m * (1 / 4) := by
      have hle : (1 / 9 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
        gcongr; norm_num
      linarith
    linarith

/-- Monotonicity $\beta_m \le \beta_{m + 1}$ for all $m \in \mathbb{N}$. -/
theorem cscBeta_le_succ (m : ℕ) :
    cscBeta m ≤ cscBeta (m + 1) := by
  rcases m with _ | m
  · rw [cscBeta_zero]
    linarith [cscBeta_ge_three_halves (Nat.succ_pos 0)]
  · linarith [(cscBeta_succ_sub_bounds (Nat.succ_pos m)).1]

/-- Exact generating function identity (`main.tex:246`): for every real $z$ with $0 < |z| < 1$,
$$\sum_{\ell = 0}^\infty d_\ell (\pi e)^{2 \ell} z^{2 \ell} = \frac{\pi z}{\sin(\pi z)}.$$ -/
theorem hasSum_mooreExpApprox_eq_pi_div_sin {z : ℝ} (hz0 : z ≠ 0) (hz1 : |z| < 1) :
    HasSum
      (fun ℓ : ℕ ↦ mooreExpApproxCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * z ^ (2 * ℓ))
      (Real.pi * z / Real.sin (Real.pi * z)) := by
  have hz2_lt : z ^ 2 < 1 := by
    have : |z| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg z]
    simpa [sq_abs] using this
  have hsum_beta : Summable (fun ℓ : ℕ ↦ cscBeta ℓ * z ^ (2 * ℓ)) := by
    refine Summable.of_nonneg_of_le
      (fun ℓ ↦ mul_nonneg (le_of_lt (cscBeta_pos ℓ)) (Even.pow_nonneg (even_two_mul ℓ) z))
      (fun ℓ ↦ ?_) ((summable_geometric_of_lt_one (sq_nonneg z) hz2_lt).mul_left 2)
    have hpow : z ^ (2 * ℓ) = (z ^ 2) ^ ℓ := pow_mul z 2 ℓ
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (cscBeta_le_two ℓ) (by positivity)
  have hsum_sin :
      HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * (Real.pi * z) ^ (2 * i))
        (Real.sin (Real.pi * z) / (Real.pi * z)) := by
    have hpz_ne : Real.pi * z ≠ 0 := mul_ne_zero Real.pi_ne_zero hz0
    have hsin := Real.hasSum_sin (Real.pi * z)
    have hdiv := hsin.div_const (Real.pi * z)
    refine hdiv.congr_fun fun i ↦ ?_
    rw [pow_succ]
    field_simp [hpz_ne]
  have hsum_sin_norm :
      Summable (fun i : ℕ ↦
        ‖(-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * (Real.pi * z) ^ (2 * i)‖) := by
    have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := by
      intro a b hab
      dsimp only at hab
      omega
    have hexp := (Real.summable_pow_div_factorial (|Real.pi * z|)).comp_injective hinj
    have hdiv := hexp.div_const (|Real.pi * z|)
    have hpz_pos : 0 < |Real.pi * z| := abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hz0)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdiv
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      Function.comp_apply, pow_succ]
    field_simp [ne_of_gt hpz_pos]
    exact le_abs_self _
  have hsum_beta_norm : Summable (fun ℓ : ℕ ↦ ‖cscBeta ℓ * z ^ (2 * ℓ)‖) := by
    refine hsum_beta.congr fun ℓ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (cscBeta_pos ℓ))
      (Even.pow_nonneg (even_two_mul ℓ) z))]
  have hprod := hasSum_sum_range_mul_of_summable_norm hsum_sin_norm hsum_beta_norm
  have hprod_eval :
      (fun ℓ : ℕ ↦ ∑ i ∈ Finset.range (ℓ + 1),
          ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * (Real.pi * z) ^ (2 * i)) *
            (cscBeta (ℓ - i) * z ^ (2 * (ℓ - i)))) =
        fun ℓ : ℕ ↦ if ℓ = 0 then (1 : ℝ) else 0 := by
    ext ℓ
    have hfac :
        (∑ i ∈ Finset.range (ℓ + 1),
          ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * (Real.pi * z) ^ (2 * i)) *
            (cscBeta (ℓ - i) * z ^ (2 * (ℓ - i)))) =
        (Real.pi * z) ^ (2 * ℓ) *
          ∑ i ∈ Finset.range (ℓ + 1),
            ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (ℓ - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [cscBeta_def, mul_pow, mul_pow]
      have hpi : Real.pi ^ (2 * i) * Real.pi ^ (2 * (ℓ - i)) = Real.pi ^ (2 * ℓ) := by
        rw [← pow_add]; congr 1; omega
      have hz : z ^ (2 * i) * z ^ (2 * (ℓ - i)) = z ^ (2 * ℓ) := by
        rw [← pow_add]; congr 1; omega
      calc
        (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * (Real.pi ^ (2 * i) * z ^ (2 * i)) *
            (cscTaylorCoeff (ℓ - i) * Real.pi ^ (2 * (ℓ - i)) * z ^ (2 * (ℓ - i)))
          = (Real.pi ^ (2 * i) * Real.pi ^ (2 * (ℓ - i))) *
              (z ^ (2 * i) * z ^ (2 * (ℓ - i))) *
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (ℓ - i)) := by
            ring
        _ = Real.pi ^ (2 * ℓ) * z ^ (2 * ℓ) *
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (ℓ - i)) := by
            rw [hpi, hz]
    rw [hfac, sum_sinCoeff_mul_cscTaylorCoeff ℓ]
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp
    · simp [hℓ]
  rw [hprod_eval, hsum_sin.tsum_eq] at hprod
  have h1 : (Real.sin (Real.pi * z) / (Real.pi * z)) *
      (∑' ℓ : ℕ, cscBeta ℓ * z ^ (2 * ℓ)) = 1 :=
    hprod.unique (hasSum_ite_eq 0 (1 : ℝ))
  have hsin_ne : Real.sin (Real.pi * z) ≠ 0 := by
    intro hzero
    rw [Real.sin_eq_zero_iff] at hzero
    obtain ⟨n, hn⟩ := hzero
    have hnz : (n : ℝ) = z := mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))
    have habs_n : |(n : ℝ)| < 1 := by rw [hnz]; exact hz1
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast habs_n
      rw [abs_lt] at this
      omega
    exact hz0 (by rw [← hnz, hn0]; simp)
  have htsum_eq :
      (∑' ℓ : ℕ, cscBeta ℓ * z ^ (2 * ℓ)) = Real.pi * z / Real.sin (Real.pi * z) := by
    have hpz_ne : Real.pi * z ≠ 0 := mul_ne_zero Real.pi_ne_zero hz0
    field_simp [hpz_ne, hsin_ne] at h1 ⊢
    linarith
  have hres := hsum_beta.hasSum
  rw [htsum_eq] at hres
  refine hres.congr_fun fun ℓ ↦ ?_
  rw [mooreExpApproxCoeff_mul_pi_exp_pow]

/-- In the asymptotic approximation, $d_\ell (\pi e)^{2\ell} x^{2\ell} \to 0$ for all $|x| < 1$
(`main.tex:246`). -/
theorem tendsto_mooreExpApprox_term_zero {x : ℝ} (hx : |x| < 1) :
    Tendsto
      (fun ℓ : ℕ ↦ mooreExpApproxCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * x ^ (2 * ℓ))
      atTop (𝓝 0) := by
  have hx2 : x ^ 2 < 1 := by
    have : |x| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg x]
    simpa [sq_abs] using this
  have hgeom : Tendsto (fun ℓ : ℕ ↦ 2 * (x ^ 2) ^ ℓ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) hx2).const_mul (2 : ℝ)
  refine squeeze_zero (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) hgeom
  · rw [mooreExpApproxCoeff_mul_pi_exp_pow]
    exact mul_nonneg (le_of_lt (cscBeta_pos ℓ)) (Even.pow_nonneg (even_two_mul ℓ) x)
  · rw [mooreExpApproxCoeff_mul_pi_exp_pow, pow_mul]
    exact mul_le_mul_of_nonneg_right (cscBeta_le_two ℓ) (by positivity)

/-- In the asymptotic approximation, $d_\ell (\pi e)^{2\ell} x^{2\ell}$ does not converge to $0$
for any $|x| \ge 1$ (in particular $|x| > 1$, `main.tex:246`). -/
theorem not_tendsto_mooreExpApprox_term_zero {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ Tendsto
        (fun ℓ : ℕ ↦ mooreExpApproxCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * x ^ (2 * ℓ))
        atTop (𝓝 0) := by
  intro htend
  have h1 : ∀ ℓ ≥ 1, (3 : ℝ) / 2 ≤
      mooreExpApproxCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * x ^ (2 * ℓ) := by
    intro ℓ hℓ
    rw [mooreExpApproxCoeff_mul_pi_exp_pow]
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := by nlinarith
      simpa [sq_abs] using this
    have hpow : (1 : ℝ) ≤ x ^ (2 * ℓ) := by
      rw [pow_mul]
      exact one_le_pow₀ hx2
    have hb := cscBeta_ge_three_halves hℓ
    nlinarith
  have hle : (3 : ℝ) / 2 ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨1, h1⟩)
  linarith

/-! ### 5. Integrated Moore Series Terms $\alpha_\ell(\xi)$ and Truncations $R_n(\xi)$ -/

/-- The $\ell$-th integrated Moore series term (`main.tex:264`):
$$\alpha_\ell(\xi) = \int_0^\xi c_\ell k^{2 \ell} e^{(1 - 2 \ell) k t}\,dt
  = c_\ell \frac{k^{2 \ell - 1}}{1 - 2 \ell} \left(e^{(1 - 2 \ell) k \xi} - 1\right).$$ -/
noncomputable def mooreExpAlpha (k : ℝ) (ℓ : ℕ) (ξ : ℝ) : ℝ :=
  mooreExpCoeff ℓ * k ^ (2 * ℓ) *
    ((Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) - 1) / ((1 - 2 * (ℓ : ℝ)) * k))

lemma mooreExpAlpha_def (k : ℝ) (ℓ : ℕ) (ξ : ℝ) :
    mooreExpAlpha k ℓ ξ =
      mooreExpCoeff ℓ * k ^ (2 * ℓ) *
        ((Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) - 1) / ((1 - 2 * (ℓ : ℝ)) * k)) := by
  rfl

/-- The $n$-th order truncated Moore series $R_n(\xi) = \sum_{\ell = 0}^n \alpha_\ell(\xi)$
for the exponential boundary (`\label{eq:R_alpha_series}`, `main.tex:267-269`). -/
noncomputable def mooreExpTruncatedR (k : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), mooreExpAlpha k ℓ ξ

lemma mooreExpTruncatedR_def (k : ℝ) (n : ℕ) (ξ : ℝ) :
    mooreExpTruncatedR k n ξ =
      ∑ ℓ ∈ Finset.range (n + 1), mooreExpAlpha k ℓ ξ := by
  rfl

/-- Exact integration identity (`main.tex:264`): for $k \ne 0$,
$$\int_0^\xi \gamma_\ell(t)\,dt = \alpha_\ell(\xi).$$ -/
theorem integral_mooreGamma_expLength {k : ℝ} (hk : k ≠ 0) (ℓ : ℕ) (ξ : ℝ) :
    ∫ t in (0 : ℝ)..ξ, mooreGamma (expLength k) ℓ t = mooreExpAlpha k ℓ ξ := by
  have hfun : mooreGamma (expLength k) ℓ =
      fun t : ℝ ↦ mooreExpCoeff ℓ * k ^ (2 * ℓ) *
        Real.exp ((1 - 2 * (ℓ : ℝ)) * k * t) := by
    ext t
    exact mooreGamma_expLength k ℓ t
  rw [hfun]
  set a : ℝ := (1 - 2 * (ℓ : ℝ)) * k
  have ha_ne : a ≠ 0 := by
    have h1 : (1 - 2 * (ℓ : ℝ)) ≠ 0 := by
      have := two_mul_sub_one_ne_zero ℓ
      intro h; apply this; linarith
    exact mul_ne_zero h1 hk
  let F : ℝ → ℝ := fun t ↦ mooreExpCoeff ℓ * k ^ (2 * ℓ) * (Real.exp (a * t) / a)
  have hderiv : ∀ t ∈ uIcc 0 ξ,
      HasDerivAt F (mooreExpCoeff ℓ * k ^ (2 * ℓ) * Real.exp (a * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun t' : ℝ ↦ a * t') a t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul a
    have hexp : HasDerivAt (fun t' : ℝ ↦ Real.exp (a * t') / a) (Real.exp (a * t)) t := by
      simpa [mul_div_cancel_right₀ _ ha_ne] using hlin.exp.div_const a
    exact hexp.const_mul (mooreExpCoeff ℓ * k ^ (2 * ℓ))
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ mooreExpCoeff ℓ * k ^ (2 * ℓ) * Real.exp (a * t)) volume 0 ξ := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mooreExpAlpha_def]
  simp only [mul_zero, Real.exp_zero, a]
  ring

/-- Expression of $\alpha_\ell(\xi)$ in terms of $\tilde{c}_\ell$ for $\ell \ge 1$
(`main.tex:264`):
$$\alpha_\ell(\xi) = (-1)^{\ell - 1} (2 \ell - 1)^{2 \ell - 2} k^{2 \ell - 1} \tilde{c}_\ell
  \left(e^{(1 - 2 \ell) k \xi} - 1\right).$$ -/
theorem mooreExpAlpha_eq_tilde {k : ℝ} (hk : k ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ) (ξ : ℝ) :
    mooreExpAlpha k ℓ ξ =
      (-1 : ℝ) ^ (ℓ - 1) * (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) *
        mooreExpTildeCoeff ℓ * (Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) - 1) := by
  rw [mooreExpAlpha_def, mooreExpCoeff_eq_tilde_of_pos hℓ]
  have hbase_ne : (2 * (ℓ : ℝ) - 1) ≠ 0 := two_mul_sub_one_ne_zero ℓ
  have h1 : 1 - 2 * (ℓ : ℝ) = -(2 * (ℓ : ℝ) - 1) := by ring
  have hpow1 : (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) =
      (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * (2 * (ℓ : ℝ) - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have hpowk : k ^ (2 * ℓ) = k ^ (2 * ℓ - 1) * k := by
    rw [← pow_succ]
    congr 1
    omega
  have hsign : -((-1 : ℝ) ^ ℓ) = (-1 : ℝ) ^ (ℓ - 1) := by
    have hsplit : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ).symm
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  rw [h1, hpow1, hpowk]
  field_simp [hbase_ne, hk]
  rw [← hsign]
  ring

end Papers.arxiv_2408_16483
