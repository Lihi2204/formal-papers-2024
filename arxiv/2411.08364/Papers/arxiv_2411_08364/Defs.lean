module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Meromorphic.Counting.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Definitions for Approximations of a Class of $L$-Functions

This module defines the general Dirichlet-series and Gamma-factor approximation framework of
Roy and You (`arXiv:2411.08364`, Section 1), the concrete Riemann zeta specialization
$\tilde{Z}_N(s)$, the multiplicity-weighted $a$-value counting functions $N_a(T, U)$,
$N_{a,\varepsilon}(T, U)$, and $N_{a,0}(T, U)$ built on `TauCeti.zeroCount`, and the basic
algebraic, symmetry, conjugation, reflection, and analyticity properties used throughout the
paper.

## Main declarations

 * `Papers.arxiv_2411_08364.GeneralDirichletSeries`: parameters of a general Dirichlet series
  $F(s) = \sum_{n=1}^\infty a_n \lambda_n^{-s}$ together with a Gamma-factor
  $\Omega(s) = \prod_{i=1}^k \Gamma(\alpha_i s + \beta_i)$, scale $\lambda > 0$, and symmetry
  center $\delta \in \mathbb{R}$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.Ω`, `GeneralDirichletSeries.G`,
  `GeneralDirichletSeries.F`, `GeneralDirichletSeries.zetaApprox`, `GeneralDirichletSeries.h`:
  the Gamma product, ratio $G(s)$, partial Dirichlet sum $F_N(s)$, approximation
  $\zeta_N(s) = F_N(s) + G(s) F_N(\delta - s)$, and shifted function $h_N(s) = \zeta_N(s) - a$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.shift`, `GeneralDirichletSeries.conj`: the
  $a$-shifted and coefficient-conjugated series corresponding to $F_N^*$, $\zeta_N^*$ and
  $F_N^\dagger$, $\zeta_N^\dagger$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.aValueCount`,
  `GeneralDirichletSeries.aValueStripCount`, `GeneralDirichletSeries.aValueCriticalCount`:
  multiplicity-weighted counts $N_a(T, U)$, $N_{a,\varepsilon}(T, U)$, and $N_{a,0}(T, U)$ in the
  upper half-plane.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.psiShift`: the corrected linear shift $\Psi$
  in the $a$-value counting asymptotic.
* `Papers.arxiv_2411_08364.riemannChi`, `Papers.arxiv_2411_08364.zetaTilde`,
  `Papers.arxiv_2411_08364.riemannZetaSeries`: specialization to the Riemann zeta
  approximation $\tilde{Z}_N(s)$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Section 1):
* `\eqref{def:F}`, `\eqref{def:zetN}`, `\eqref{def:Del}`: `GeneralDirichletSeries`,
  `GeneralDirichletSeries.F`, `GeneralDirichletSeries.G`, `GeneralDirichletSeries.zetaApprox`
* `\eqref{hNdef}`, `\eqref{Reflection}`: `GeneralDirichletSeries.h`,
  `GeneralDirichletSeries.shift`, `GeneralDirichletSeries.h_reflection`
* Section 1 ($\tilde{Z}_N(s)$ and $\chi(s)$): `riemannChi`, `zetaTilde`, `riemannZetaSeries`

## Formalization Notes

See `README.md#formalization-notes` for the sign correction in `psiShift` when $a_1 = 0$ and
the standing $N \ge 2$ requirement.
-/

public section

open Complex Filter Set Topology

namespace Papers.arxiv_2411_08364

/-- A general Dirichlet series $F(s) = \sum_{n=1}^{\infty} a_n \lambda_n^{-s}$ with
$\lambda_1 = 1 < \lambda_2 < \cdots$, $a_2 \neq 0$, $a_3 \neq 0$, polynomial growth of $|a_n|$
and $\lambda_n$, absolute convergence in some half-plane, and a functional-equation Gamma-factor
$\Omega(s) = \prod_{i=1}^k \Gamma(\alpha_i s + \beta_i)$ ($k \ge 1$, $\alpha_i > 0$,
$\beta_i \in \mathbb{R}$) with scale $\lambda > 0$ and reflection center $\delta \in \mathbb{R}$. -/
structure GeneralDirichletSeries where
  /-- Dirichlet series coefficients $a_n$ (1-indexed: $n \ge 1$). -/
  a : ℕ → ℂ
  /-- Strictly increasing real frequencies $\lambda_n$ (1-indexed: $\lambda_1 = 1$). -/
  lam : ℕ → ℝ
  /-- Normalization of the leading frequency $\lambda_1 = 1$. -/
  lam_one : lam 1 = 1
  /-- Frequencies $\lambda_n$ are strictly increasing for $n \ge 1$. -/
  lam_strictMono : StrictMonoOn lam (Set.Ici 1)
  /-- Non-vanishing of the first non-constant term $a_2 \neq 0$. -/
  a_two_ne_zero : a 2 ≠ 0
  /-- Non-vanishing of the second non-constant term $a_3 \neq 0$. -/
  a_three_ne_zero : a 3 ≠ 0
  /-- Absolute convergence of $\sum_{n=1}^{\infty} a_n \lambda_n^{-s}$ in some half-plane. -/
  exists_absConv : ∃ σ₀ : ℝ, Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * (lam (n + 1)) ^ (-σ₀))
  /-- Polynomial upper bound on $|a_n|$. -/
  a_poly_growth : ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ d
  /-- Polynomial upper bound on $\lambda_n$. -/
  lam_poly_growth : ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → lam n ≤ C * (n : ℝ) ^ d
  /-- Real center $\delta$ of the functional equation $s \mapsto \delta - s$. -/
  δ : ℝ
  /-- Positive base $\lambda > 0$ in $G(s) = \lambda^{2s-\delta}\Omega(\delta-s)/\Omega(s)$. -/
  lamFactor : ℝ
  /-- Positivity of $\lambda$. -/
  lamFactor_pos : 0 < lamFactor
  /-- Number $k \ge 1$ of Gamma factors in $\Omega(s)$. -/
  k : ℕ
  /-- Positivity of $k$. -/
  k_pos : 0 < k
  /-- Positive slopes $\alpha_i > 0$ in $\Gamma(\alpha_i s + \beta_i)$. -/
  α : Fin k → ℝ
  /-- Positivity of each $\alpha_i$. -/
  α_pos : ∀ i : Fin k, 0 < α i
  /-- Real shifts $\beta_i \in \mathbb{R}$ in $\Gamma(\alpha_i s + \beta_i)$. -/
  β : Fin k → ℝ

namespace GeneralDirichletSeries

variable (d : GeneralDirichletSeries)

/-- Frequency monotonicity helper: $\lambda_n \ge 1$ for all $n \ge 1$. -/
theorem one_le_lam {n : ℕ} (hn : 1 ≤ n) : 1 ≤ d.lam n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [d.lam_one]
  · exact (d.lam_one ▸ d.lam_strictMono (Set.mem_Ici.mpr le_rfl) hn hlt).le

/-- Frequency positivity helper: $\lambda_n > 0$ for all $n \ge 1$. -/
theorem lam_pos {n : ℕ} (hn : 1 ≤ n) : 0 < d.lam n :=
  lt_of_lt_of_le zero_lt_one (d.one_le_lam hn)

/-- Strict inequality $1 < \lambda_2$. -/
theorem one_lt_lam_two : 1 < d.lam 2 := by
  simpa [d.lam_one] using d.lam_strictMono (Set.mem_Ici.mpr le_rfl) (by norm_num : (1 : ℕ) ≤ 2)
    (by norm_num : (1 : ℕ) < 2)

/-- Strict inequality $\lambda_2 < \lambda_3$. -/
theorem lam_two_lt_lam_three : d.lam 2 < d.lam 3 :=
  d.lam_strictMono (by norm_num : (1 : ℕ) ≤ 2) (by norm_num : (1 : ℕ) ≤ 3)
    (by norm_num : (2 : ℕ) < 3)

/-- Positivity of $\log \lambda_2$. -/
theorem log_lam_two_pos : 0 < Real.log (d.lam 2) :=
  Real.log_pos d.one_lt_lam_two

/-- The sum $A = \sum_{i=1}^k \alpha_i$. -/
def A : ℝ := ∑ i : Fin d.k, d.α i

/-- Definition unfolding lemma for `GeneralDirichletSeries.A`. -/
theorem A_def : d.A = ∑ i : Fin d.k, d.α i := by rfl

/-- Positivity of $A = \sum_{i=1}^k \alpha_i$. -/
theorem A_pos : 0 < d.A := by
  rw [A_def]
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  exact Finset.sum_pos (fun i _ ↦ d.α_pos i) Finset.univ_nonempty

/-- The constant $B = \sum_{i=1}^k (\alpha_i \log \alpha_i - \alpha_i)$. -/
noncomputable def B : ℝ := ∑ i : Fin d.k, (d.α i * Real.log (d.α i) - d.α i)

/-- Definition unfolding lemma for `GeneralDirichletSeries.B`. -/
theorem B_def : d.B = ∑ i : Fin d.k, (d.α i * Real.log (d.α i) - d.α i) := by rfl

/-- The Gamma-product factor $\Omega(s) = \prod_{i=1}^k \Gamma(\alpha_i s + \beta_i)$. -/
noncomputable def Ω (s : ℂ) : ℂ :=
  ∏ i : Fin d.k, Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ))

/-- Definition unfolding lemma for `GeneralDirichletSeries.Ω`. -/
theorem Ω_def (s : ℂ) :
    d.Ω s = ∏ i : Fin d.k, Complex.Gamma ((d.α i : ℂ) * s + (d.β i : ℂ)) := by rfl

/-- Functional-equation ratio $G(s) = \lambda^{2s - \delta} \Omega(\delta - s) / \Omega(s)$. -/
noncomputable def G (s : ℂ) : ℂ :=
  (d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) * (d.Ω ((d.δ : ℂ) - s) / d.Ω s)

/-- Definition unfolding lemma for `GeneralDirichletSeries.G`. -/
theorem G_def (s : ℂ) :
    d.G s = (d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) * (d.Ω ((d.δ : ℂ) - s) / d.Ω s) := by rfl

/-- The truncated Dirichlet polynomial $F_N(s) = \sum_{n=1}^N a_n \lambda_n^{-s}$. -/
noncomputable def F (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, d.a n * (d.lam n : ℂ) ^ (-s)

/-- Definition unfolding lemma for `GeneralDirichletSeries.F`. -/
theorem F_def (N : ℕ) (s : ℂ) :
    d.F N s = ∑ n ∈ Finset.Icc 1 N, d.a n * (d.lam n : ℂ) ^ (-s) := by rfl

/-- The $L$-function approximation $\zeta_N(s) = F_N(s) + G(s) F_N(\delta - s)$. -/
noncomputable def zetaApprox (N : ℕ) (s : ℂ) : ℂ :=
  d.F N s + d.G s * d.F N ((d.δ : ℂ) - s)

/-- Definition unfolding lemma for `GeneralDirichletSeries.zetaApprox`. -/
theorem zetaApprox_def (N : ℕ) (s : ℂ) :
    d.zetaApprox N s = d.F N s + d.G s * d.F N ((d.δ : ℂ) - s) := by rfl

/-- The $a$-shifted function $h_N(s) = \zeta_N(s) - a$. -/
noncomputable def h (N : ℕ) (a : ℂ) (s : ℂ) : ℂ :=
  d.zetaApprox N s - a

/-- Definition unfolding lemma for `GeneralDirichletSeries.h`. -/
theorem h_def (N : ℕ) (a : ℂ) (s : ℂ) :
    d.h N a s = d.zetaApprox N s - a := by rfl

/-- Predicate expressing that all Dirichlet coefficients $a_n$ ($n \ge 1$) are real. -/
def IsRealCoeff : Prop :=
  ∀ n : ℕ, 1 ≤ n → (d.a n).im = 0

/-- Characterization lemma for `GeneralDirichletSeries.IsRealCoeff`. -/
theorem isRealCoeff_iff :
    d.IsRealCoeff ↔ ∀ n : ℕ, 1 ≤ n → (d.a n).im = 0 := by rfl

/-- The linear shift $\Psi$ in the $a$-value counting formula (repaired when $a_1 = 0$):
$2\Psi = -(\mathbf{1}_{a = a_1} + \mathbf{1}_{a_1 = 0}) \log \lambda_2$. -/
noncomputable def psiShift (a : ℂ) : ℝ :=
  -((if a = d.a 1 then Real.log (d.lam 2) else 0) +
    (if d.a 1 = 0 then Real.log (d.lam 2) else 0)) / 2

/-- Definition unfolding lemma for `GeneralDirichletSeries.psiShift`. -/
theorem psiShift_def (a : ℂ) :
    d.psiShift a =
      -((if a = d.a 1 then Real.log (d.lam 2) else 0) +
        (if d.a 1 = 0 then Real.log (d.lam 2) else 0)) / 2 := by rfl

/-- Total count $N_a(T, U)$ of $a$-values of $\zeta_N(s)$ (with multiplicity) in the horizontal
strip $T < \mathrm{Im}(s) < T + U$ of the upper half-plane. -/
noncomputable def aValueCount (N : ℕ) (a : ℂ) (T U : ℝ) : ℕ :=
  TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} {s : ℂ | T < s.im ∧ s.im < T + U}

/-- Definition unfolding lemma for `GeneralDirichletSeries.aValueCount`. -/
theorem aValueCount_def (N : ℕ) (a : ℂ) (T U : ℝ) :
    d.aValueCount N a T U =
      TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} {s : ℂ | T < s.im ∧ s.im < T + U} := by rfl

/-- Count $N_{a,\varepsilon}(T, U)$ of $a$-values of $\zeta_N(s)$ (with multiplicity) within
$|\mathrm{Re}(s) - \delta/2| < \varepsilon$ and $T < \mathrm{Im}(s) < T + U$. -/
noncomputable def aValueStripCount (N : ℕ) (a : ℂ) (ε T U : ℝ) : ℕ :=
  TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
    {s : ℂ | |s.re - d.δ / 2| < ε ∧ T < s.im ∧ s.im < T + U}

/-- Definition unfolding lemma for `GeneralDirichletSeries.aValueStripCount`. -/
theorem aValueStripCount_def (N : ℕ) (a : ℂ) (ε T U : ℝ) :
    d.aValueStripCount N a ε T U =
      TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
        {s : ℂ | |s.re - d.δ / 2| < ε ∧ T < s.im ∧ s.im < T + U} := by rfl

/-- Count $N_{a,0}(T, U)$ of $a$-values of $\zeta_N(s)$ (with multiplicity) on the critical line
segment $\mathrm{Re}(s) = \delta/2$, $T < \mathrm{Im}(s) < T + U$. -/
noncomputable def aValueCriticalCount (N : ℕ) (a : ℂ) (T U : ℝ) : ℕ :=
  TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
    {s : ℂ | s.re = d.δ / 2 ∧ T < s.im ∧ s.im < T + U}

/-- Definition unfolding lemma for `GeneralDirichletSeries.aValueCriticalCount`. -/
theorem aValueCriticalCount_def (N : ℕ) (a : ℂ) (T U : ℝ) :
    d.aValueCriticalCount N a T U =
      TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
        {s : ℂ | s.re = d.δ / 2 ∧ T < s.im ∧ s.im < T + U} := by rfl

/-- Shifted Dirichlet series $F^*(s) = F(s) - a$ obtained by replacing $a_1$ by $a_1 - a$. -/
noncomputable def shift (a : ℂ) : GeneralDirichletSeries where
  a n := if n = 1 then d.a 1 - a else d.a n
  lam := d.lam
  lam_one := d.lam_one
  lam_strictMono := d.lam_strictMono
  a_two_ne_zero := by simpa using d.a_two_ne_zero
  a_three_ne_zero := by simpa using d.a_three_ne_zero
  exists_absConv := by
    obtain ⟨σ₀, hsum⟩ := d.exists_absConv
    refine ⟨σ₀, ?_⟩
    have hdiff : (fun n : ℕ ↦ ‖(if n + 1 = 1 then d.a 1 - a else d.a (n + 1))‖ *
        (d.lam (n + 1)) ^ (-σ₀)) =ᶠ[cofinite]
        (fun n : ℕ ↦ ‖d.a (n + 1)‖ * (d.lam (n + 1)) ^ (-σ₀)) := by
      refine Filter.eventually_cofinite.mpr ?_
      refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
      rw [Set.mem_singleton_iff]
      rcases n with _ | m
      · rfl
      · exact False.elim (hn rfl)
    exact (summable_congr_cofinite hdiff).mpr hsum
  a_poly_growth := by
    obtain ⟨C, exp, hC, hexp, hbd⟩ := d.a_poly_growth
    refine ⟨C + ‖a‖, exp, by positivity, hexp, fun n hn ↦ ?_⟩
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one]
      have h1bd := hbd 1 le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1bd
      calc ‖d.a 1 - a‖ ≤ ‖d.a 1‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ C + ‖a‖ := by linarith
    · simp only [h1, ↓reduceIte]
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ exp :=
        Real.one_le_rpow (by exact_mod_cast hn) hexp
      have hnbd := hbd n hn
      have ha_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
      nlinarith
  lam_poly_growth := d.lam_poly_growth
  δ := d.δ
  lamFactor := d.lamFactor
  lamFactor_pos := d.lamFactor_pos
  k := d.k
  k_pos := d.k_pos
  α := d.α
  α_pos := d.α_pos
  β := d.β

/-- Coefficient-conjugated Dirichlet series $F^\dagger(s) = \sum_{n=1}^\infty \overline{a_n}
\lambda_n^{-s}$. -/
noncomputable def conj : GeneralDirichletSeries where
  a n := starRingEnd ℂ (d.a n)
  lam := d.lam
  lam_one := d.lam_one
  lam_strictMono := d.lam_strictMono
  a_two_ne_zero := by simpa using d.a_two_ne_zero
  a_three_ne_zero := by simpa using d.a_three_ne_zero
  exists_absConv := by
    obtain ⟨σ₀, hsum⟩ := d.exists_absConv
    exact ⟨σ₀, by simpa only [Complex.norm_conj] using hsum⟩
  a_poly_growth := by
    obtain ⟨C, exp, hC, hexp, hbd⟩ := d.a_poly_growth
    exact ⟨C, exp, hC, hexp, fun n hn ↦ by simpa only [Complex.norm_conj] using hbd n hn⟩
  lam_poly_growth := d.lam_poly_growth
  δ := d.δ
  lamFactor := d.lamFactor
  lamFactor_pos := d.lamFactor_pos
  k := d.k
  k_pos := d.k_pos
  α := d.α
  α_pos := d.α_pos
  β := d.β

/-- Leading coefficient of `d.shift a`: $a_1^* = a_1 - a$. -/
@[simp]
theorem shift_a_one (a : ℂ) : (d.shift a).a 1 = d.a 1 - a := by simp [shift]

/-- Non-leading coefficients of `d.shift a` ($n \neq 1$) agree with `d.a n`. -/
@[simp]
theorem shift_a_of_ne_one (a : ℂ) {n : ℕ} (hn : n ≠ 1) : (d.shift a).a n = d.a n := by
  simp [shift, hn]

/-- Frequencies of `d.shift a` agree with `d.lam`. -/
@[simp]
theorem shift_lam (a : ℂ) : (d.shift a).lam = d.lam := by rfl

/-- Reflection center of `d.shift a` agrees with `d.δ`. -/
@[simp]
theorem shift_δ (a : ℂ) : (d.shift a).δ = d.δ := by rfl

/-- Constant $A$ of `d.shift a` agrees with `d.A`. -/
@[simp]
theorem shift_A (a : ℂ) : (d.shift a).A = d.A := by rfl

/-- Constant $B$ of `d.shift a` agrees with `d.B`. -/
@[simp]
theorem shift_B (a : ℂ) : (d.shift a).B = d.B := by rfl

/-- Ratio $G(s)$ of `d.shift a` agrees with `d.G s`. -/
@[simp]
theorem shift_G (a : ℂ) (s : ℂ) : (d.shift a).G s = d.G s := by rfl

/-- Coefficients of `d.conj` are complex conjugates of `d.a`. -/
@[simp]
theorem conj_a (n : ℕ) : d.conj.a n = starRingEnd ℂ (d.a n) := by rfl

/-- Frequencies of `d.conj` agree with `d.lam`. -/
@[simp]
theorem conj_lam : d.conj.lam = d.lam := by rfl

/-- Reflection center of `d.conj` agrees with `d.δ`. -/
@[simp]
theorem conj_δ : d.conj.δ = d.δ := by rfl

/-- Constant $A$ of `d.conj` agrees with `d.A`. -/
@[simp]
theorem conj_A : d.conj.A = d.A := by rfl

/-- Constant $B$ of `d.conj` agrees with `d.B`. -/
@[simp]
theorem conj_B : d.conj.B = d.B := by rfl

/-- Ratio $G(s)$ of `d.conj` agrees with `d.G s`. -/
@[simp]
theorem conj_G (s : ℂ) : d.conj.G s = d.G s := by rfl

/-- For $N \ge 1$, the shifted partial sum satisfies $F_N^*(s) = F_N(s) - a$. -/
theorem shift_F {N : ℕ} (hN : 1 ≤ N) (a s : ℂ) :
    (d.shift a).F N s = d.F N s - a := by
  rw [F_def, F_def]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1]
  have hrest : ∑ x ∈ (Finset.Icc 1 N).erase 1, (d.shift a).a x * (d.lam x : ℂ) ^ (-s) =
      ∑ x ∈ (Finset.Icc 1 N).erase 1, d.a x * (d.lam x : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [shift_a_of_ne_one d a (Finset.ne_of_mem_erase hx)]
  rw [shift_lam, hrest, shift_a_one, d.lam_one, Complex.ofReal_one, Complex.one_cpow, mul_one,
    mul_one]
  ring

/-- Non-vanishing of $\Omega(s)$ whenever $\mathrm{Im}(s) \neq 0$. -/
theorem Ω_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : d.Ω s ≠ 0 := by
  rw [Ω_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero fun m hEq ↦ ?_
  have him := congrArg Complex.im hEq
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_im, natCast_im,
    neg_zero] at him
  exact (mul_ne_zero (d.α_pos i).ne' hs) him

/-- Non-vanishing of $G(s)$ whenever $\mathrm{Im}(s) \neq 0$. -/
theorem G_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : d.G s ≠ 0 := by
  rw [G_def]
  refine mul_ne_zero ?_ (div_ne_zero ?_ (d.Ω_ne_zero_of_im_ne_zero hs))
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne'))
  · refine d.Ω_ne_zero_of_im_ne_zero ?_
    simp [hs]

/-- Functional identity $G(s) G(\delta - s) = 1$ for $\mathrm{Im}(s) \neq 0$. -/
theorem G_mul_G_sub {s : ℂ} (hs : s.im ≠ 0) : d.G s * d.G ((d.δ : ℂ) - s) = 1 := by
  rw [G_def, G_def]
  have h1 : d.Ω s ≠ 0 := d.Ω_ne_zero_of_im_ne_zero hs
  have h2 : d.Ω ((d.δ : ℂ) - s) ≠ 0 := d.Ω_ne_zero_of_im_ne_zero (by simp [hs])
  have hsub : (d.δ : ℂ) - ((d.δ : ℂ) - s) = s := by ring
  rw [hsub]
  have hpow : (d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) *
      (d.lamFactor : ℂ) ^ (2 * ((d.δ : ℂ) - s) - (d.δ : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne')]
    have hexp : (2 * s - (d.δ : ℂ)) + (2 * ((d.δ : ℂ) - s) - (d.δ : ℂ)) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  calc (d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) * (d.Ω ((d.δ : ℂ) - s) / d.Ω s) *
        ((d.lamFactor : ℂ) ^ (2 * ((d.δ : ℂ) - s) - (d.δ : ℂ)) * (d.Ω s / d.Ω ((d.δ : ℂ) - s)))
      = ((d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) *
          (d.lamFactor : ℂ) ^ (2 * ((d.δ : ℂ) - s) - (d.δ : ℂ))) *
        ((d.Ω ((d.δ : ℂ) - s) / d.Ω s) * (d.Ω s / d.Ω ((d.δ : ℂ) - s))) := by ring
    _ = 1 * 1 := by rw [hpow]; field_simp [h1, h2]
    _ = 1 := one_mul 1

/-- Functional equation $\zeta_N(s) = G(s) \zeta_N(\delta - s)$ for $\mathrm{Im}(s) \neq 0$. -/
theorem zetaApprox_functional_eq {N : ℕ} {s : ℂ} (hs : s.im ≠ 0) :
    d.zetaApprox N s = d.G s * d.zetaApprox N ((d.δ : ℂ) - s) := by
  rw [zetaApprox_def, zetaApprox_def]
  have hsub : (d.δ : ℂ) - ((d.δ : ℂ) - s) = s := by ring
  rw [hsub, mul_add, ← mul_assoc, d.G_mul_G_sub hs, one_mul, add_comm]

/-- Reflection identity $h_N(s) = G(s) (\zeta_N^*(\delta - s) + a)$ (`\eqref{Reflection}`) for
$N \ge 1$ and $\mathrm{Im}(s) \neq 0$. -/
theorem h_reflection {N : ℕ} (hN : 1 ≤ N) (a : ℂ) {s : ℂ} (hs : s.im ≠ 0) :
    d.h N a s = d.G s * ((d.shift a).zetaApprox N ((d.δ : ℂ) - s) + a) := by
  rw [h_def, zetaApprox_def, zetaApprox_def, shift_G, shift_δ,
    shift_F d hN a ((d.δ : ℂ) - s), show (d.δ : ℂ) - ((d.δ : ℂ) - s) = s by ring,
    shift_F d hN a s]
  have hGG := d.G_mul_G_sub hs
  calc d.F N s + d.G s * d.F N ((d.δ : ℂ) - s) - a
      = d.G s * (d.F N ((d.δ : ℂ) - s) - a + a) +
          (d.G s * d.G ((d.δ : ℂ) - s)) * (d.F N s - a) := by
          rw [hGG, one_mul]; ring
    _ = d.G s * (d.F N ((d.δ : ℂ) - s) - a + d.G ((d.δ : ℂ) - s) * (d.F N s - a) + a) := by ring

/-- Conjugation symmetry $\Omega(\bar{s}) = \overline{\Omega(s)}$. -/
theorem Ω_conj (s : ℂ) : d.Ω (starRingEnd ℂ s) = starRingEnd ℂ (d.Ω s) := by
  rw [Ω_def, Ω_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Complex.Gamma_conj]
  simp [map_add, map_mul]

/-- Conjugation symmetry $G(\bar{s}) = \overline{G(s)}$. -/
theorem G_conj (s : ℂ) : d.G (starRingEnd ℂ s) = starRingEnd ℂ (d.G s) := by
  rw [G_def, G_def, map_mul, map_div₀, ← d.Ω_conj, ← d.Ω_conj]
  have hsub : starRingEnd ℂ ((d.δ : ℂ) - s) = (d.δ : ℂ) - starRingEnd ℂ s := by
    simp [map_sub]
  rw [hsub]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log d.lamFactor_pos.le]
  simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal]

/-- On the critical line $\sigma = \delta/2$ ($t \neq 0$), $|G(\delta/2 + it)| = 1$. -/
theorem norm_G_critical_line {t : ℝ} (ht : t ≠ 0) :
    ‖d.G ((d.δ / 2 : ℝ) + (t : ℂ) * I)‖ = 1 := by
  set s : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs : s.im ≠ 0 := by simp [s, ht]
  have hbar : (d.δ : ℂ) - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, Complex.conj_re]; ring
    · simp only [s, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, zero_sub, Complex.conj_im]
  have hprod : d.G s * starRingEnd ℂ (d.G s) = 1 := by
    rw [← d.G_conj, ← hbar, d.G_mul_G_sub hs]
  have hnorm : ‖d.G s‖ ^ 2 = 1 := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) hprod
    rw [norm_mul, Complex.norm_conj, norm_one, ← sq] at h1
    exact h1
  nlinarith [norm_nonneg (d.G s)]

/-- Conjugation identity $F_N^\dagger(\bar{s}) = \overline{F_N(s)}$. -/
theorem F_conj (N : ℕ) (s : ℂ) :
    d.conj.F N (starRingEnd ℂ s) = starRingEnd ℂ (d.F N s) := by
  rw [F_def, F_def, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [conj_a, conj_lam, map_mul]
  congr 1
  have hpos : 0 < d.lam n := d.lam_pos (Finset.mem_Icc.mp hn).1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hpos.le]
  simp

/-- When all coefficients $a_n$ are real, $F_N(\bar{s}) = \overline{F_N(s)}$. -/
theorem F_conj_of_isRealCoeff (hreal : d.IsRealCoeff) (N : ℕ) (s : ℂ) :
    d.F N (starRingEnd ℂ s) = starRingEnd ℂ (d.F N s) := by
  rw [← d.F_conj N s, F_def, F_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have him := hreal n (Finset.mem_Icc.mp hn).1
  rw [conj_a, conj_lam, Complex.conj_eq_iff_im.mpr him]

/-- Conjugation identity $\zeta_N^\dagger(\bar{s}) = \overline{\zeta_N(s)}$. -/
theorem zetaApprox_conj (N : ℕ) (s : ℂ) :
    d.conj.zetaApprox N (starRingEnd ℂ s) = starRingEnd ℂ (d.zetaApprox N s) := by
  rw [zetaApprox_def, zetaApprox_def, map_add, map_mul, conj_G, conj_δ,
    ← d.G_conj, ← d.F_conj, ← d.F_conj]
  have hsub : starRingEnd ℂ ((d.δ : ℂ) - s) = (d.δ : ℂ) - starRingEnd ℂ s := by
    simp [map_sub]
  rw [hsub]

/-- Analyticity of $F_N$ everywhere on $\mathbb{C}$. -/
theorem analyticOnNhd_F (N : ℕ) : AnalyticOnNhd ℂ (d.F N) Set.univ := by
  have hdiff : Differentiable ℂ (d.F N) := by
    intro z
    have hfun : d.F N = fun w ↦ ∑ n ∈ Finset.Icc 1 N, d.a n * (d.lam n : ℂ) ^ (-w) := by
      ext w; exact d.F_def N w
    rw [hfun]
    refine DifferentiableAt.fun_sum fun n hn ↦ ?_
    have hpos : 0 < d.lam n := d.lam_pos (Finset.mem_Icc.mp hn).1
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (d.lam n : ℂ) ^ (-w)) z :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg)
        (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
    exact hcpow.const_mul (d.a n)
  exact fun s _ ↦ hdiff.analyticAt s

/-- Analyticity of $\Omega$ at every point with $\mathrm{Im}(s) \neq 0$. -/
theorem analyticAt_Ω_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ d.Ω s := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hfun : d.Ω = fun w ↦ ∏ i : Fin d.k, Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ)) := by
    ext w; exact d.Ω_def w
  rw [hfun]
  have hfac : ∀ i : Fin d.k, AnalyticAt ℂ
      (fun w : ℂ ↦ Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ))) s := by
    intro i
    have hdiff : DifferentiableOn ℂ
        (fun w : ℂ ↦ Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ))) {z : ℂ | z.im ≠ 0} := by
      intro z hz
      have harg : ∀ m : ℕ, (d.α i : ℂ) * z + (d.β i : ℂ) ≠ -(m : ℂ) := fun m hEq ↦ by
        have him := congrArg Complex.im hEq
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_im, natCast_im,
          neg_zero] at him
        exact (mul_ne_zero (d.α_pos i).ne' hz) him
      exact ((Complex.differentiableAt_Gamma _ harg).comp z
        ((differentiableAt_id.const_mul _).add (differentiableAt_const _))).differentiableWithinAt
    exact hdiff.analyticAt (hopen.mem_nhds hs)
  classical
  have hprod : ∀ S : Finset (Fin d.k),
      AnalyticAt ℂ (fun w : ℂ ↦ ∏ i ∈ S, Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ))) s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
    | insert a S ha ih =>
        have heq : (fun w : ℂ ↦ ∏ i ∈ insert a S, Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ))) =
            fun w ↦ Complex.Gamma ((d.α a : ℂ) * w + (d.β a : ℂ)) *
              ∏ i ∈ S, Complex.Gamma ((d.α i : ℂ) * w + (d.β i : ℂ)) := by
          ext w; exact Finset.prod_insert ha
        rw [heq]
        exact (hfac a).mul ih
  exact hprod Finset.univ

/-- Analyticity of $G$ at every point with $\mathrm{Im}(s) \neq 0$. -/
theorem analyticAt_G_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ d.G s := by
  have hfun : d.G = fun w ↦ (d.lamFactor : ℂ) ^ (2 * w - (d.δ : ℂ)) *
      (d.Ω ((d.δ : ℂ) - w) / d.Ω w) := by
    ext w; exact d.G_def w
  rw [hfun]
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (d.lamFactor : ℂ) ^ (2 * w - (d.δ : ℂ))) s := by
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ (d.lamFactor : ℂ) ^ (2 * w - (d.δ : ℂ))) := fun z ↦
      DifferentiableAt.const_cpow
        ((differentiableAt_id.const_mul 2).sub (differentiableAt_const _))
        (Or.inl (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne'))
    exact hdiff.analyticAt s
  have hΩ1 : AnalyticAt ℂ (fun w ↦ d.Ω ((d.δ : ℂ) - w)) s := by
    have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ (d.δ : ℂ) - w) s :=
      analyticAt_const.sub analyticAt_id
    exact (d.analyticAt_Ω_of_im_ne_zero (by simp [hs])).comp hsub_an
  have hΩ2 : AnalyticAt ℂ d.Ω s := d.analyticAt_Ω_of_im_ne_zero hs
  exact hpow.mul (hΩ1.div hΩ2 (d.Ω_ne_zero_of_im_ne_zero hs))

/-- Analyticity of $\zeta_N$ at every point with $\mathrm{Im}(s) \neq 0$. -/
theorem analyticAt_zetaApprox_of_im_ne_zero (N : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ (d.zetaApprox N) s := by
  have hfun : d.zetaApprox N = fun w ↦ d.F N w + d.G w * d.F N ((d.δ : ℂ) - w) := by
    ext w; exact d.zetaApprox_def N w
  rw [hfun]
  have hF1 : AnalyticAt ℂ (d.F N) s := d.analyticOnNhd_F N s (Set.mem_univ _)
  have hF2 : AnalyticAt ℂ (fun w ↦ d.F N ((d.δ : ℂ) - w)) s :=
    (d.analyticOnNhd_F N _ (Set.mem_univ _)).comp (analyticAt_const.sub analyticAt_id)
  exact hF1.add ((d.analyticAt_G_of_im_ne_zero hs).mul hF2)

/-- Analyticity of $h_N(s) = \zeta_N(s) - a$ on the open upper half-plane. -/
theorem analyticOnNhd_h_upperHalfPlane (N : ℕ) (a : ℂ) :
    AnalyticOnNhd ℂ (d.h N a) {s : ℂ | 0 < s.im} := fun s hs ↦ by
  have hfun : d.h N a = fun w ↦ d.zetaApprox N w - a := by ext w; exact d.h_def N a w
  rw [hfun]
  exact (d.analyticAt_zetaApprox_of_im_ne_zero N hs.ne').sub analyticAt_const

end GeneralDirichletSeries

/-- The functional-equation ratio $\chi(s) = \pi^{s - 1/2} \Gamma((1-s)/2) / \Gamma(s/2)$
of the Riemann zeta function. -/
noncomputable def riemannChi (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s - 1 / 2) * (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2))

/-- Definition unfolding lemma for `riemannChi`. -/
theorem riemannChi_def (s : ℂ) :
    riemannChi s =
      (Real.pi : ℂ) ^ (s - 1 / 2) * (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)) := by
  rfl

/-- The Gonek--Montgomery approximation $\tilde{Z}_N(s) = \sum_{n=1}^N n^{-s} +
\chi(s) \sum_{n=1}^N n^{-(1-s)}$ of the Riemann zeta function. -/
noncomputable def zetaTilde (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
    riemannChi s * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s)))

/-- Definition unfolding lemma for `zetaTilde`. -/
theorem zetaTilde_def (N : ℕ) (s : ℂ) :
    zetaTilde N s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        riemannChi s * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s))) := by rfl

/-- The `GeneralDirichletSeries` instance corresponding to the Riemann zeta function and its
Gonek--Montgomery approximations $\tilde{Z}_N(s)$: $a_n = 1$, $\lambda_n = n$, $\delta = 1$,
$\lambda = \sqrt{\pi}$, $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$. -/
noncomputable def riemannZetaSeries : GeneralDirichletSeries where
  a _ := 1
  lam n := (n : ℝ)
  lam_one := by norm_num
  lam_strictMono := fun _ _ _ _ hlt ↦ Nat.cast_lt.mpr hlt
  a_two_ne_zero := one_ne_zero
  a_three_ne_zero := one_ne_zero
  exists_absConv := by
    refine ⟨2, ?_⟩
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num))
    refine h.congr fun n ↦ ?_
    simp only [norm_one, one_mul, Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  a_poly_growth := ⟨1, 0, zero_lt_one, le_rfl, fun _ _ ↦ by simp⟩
  lam_poly_growth := ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ ↦ by simp⟩
  δ := 1
  lamFactor := Real.sqrt Real.pi
  lamFactor_pos := Real.sqrt_pos.mpr Real.pi_pos
  k := 1
  k_pos := zero_lt_one
  α _ := 1 / 2
  α_pos _ := by norm_num
  β _ := 0

/-- Constant $A = 1/2$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_A : riemannZetaSeries.A = 1 / 2 := by
  simp [GeneralDirichletSeries.A_def, riemannZetaSeries]

/-- Constant $B = \frac{1}{2}\log\frac{1}{2} - \frac{1}{2}$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_B :
    riemannZetaSeries.B = (1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2 := by
  simp [GeneralDirichletSeries.B_def, riemannZetaSeries]

/-- Reflection center $\delta = 1$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_δ : riemannZetaSeries.δ = 1 := by rfl

/-- Coefficients $a_n = 1$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_a (n : ℕ) : riemannZetaSeries.a n = 1 := by rfl

/-- Frequencies $\lambda_n = n$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_lam (n : ℕ) : riemannZetaSeries.lam n = (n : ℝ) := by rfl

/-- Scale $\lambda = \sqrt{\pi}$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_lamFactor :
    riemannZetaSeries.lamFactor = Real.sqrt Real.pi := by rfl

/-- Number of Gamma factors $k = 1$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_k : riemannZetaSeries.k = 1 := by rfl

/-- Gamma scale parameter $\alpha_i = 1/2$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_α (i : Fin riemannZetaSeries.k) :
    riemannZetaSeries.α i = 1 / 2 := by rfl

/-- Gamma shift parameter $\beta_i = 0$ for `riemannZetaSeries`. -/
@[simp]
theorem riemannZetaSeries_β (i : Fin riemannZetaSeries.k) :
    riemannZetaSeries.β i = 0 := by rfl

/-- Product over `Fin riemannZetaSeries.k` collapses to the unique index `⟨0, _⟩`. -/
theorem prod_riemannZetaSeries_k {M : Type*} [CommMonoid M]
    (f : Fin riemannZetaSeries.k → M) :
    ∏ i : Fin riemannZetaSeries.k, f i = f ⟨0, riemannZetaSeries.k_pos⟩ :=
  Finset.prod_eq_single ⟨0, riemannZetaSeries.k_pos⟩
    (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; have := riemannZetaSeries_k; omega)) hi)
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)

/-- On `riemannZetaSeries`, $\Omega(w) = \Gamma(w / 2)$. -/
theorem riemannZetaSeries_Ω (w : ℂ) : riemannZetaSeries.Ω w = Complex.Gamma (w / 2) := by
  rw [GeneralDirichletSeries.Ω_def, prod_riemannZetaSeries_k, riemannZetaSeries_α,
    riemannZetaSeries_β]
  congr 1
  push_cast
  ring

/-- The Riemann zeta series has real coefficients. -/
theorem riemannZetaSeries_isRealCoeff : riemannZetaSeries.IsRealCoeff := by
  intro _ _; simp [riemannZetaSeries]

/-- On `riemannZetaSeries`, $G(s)$ coincides identically with $\chi(s)$. -/
theorem riemannZetaSeries_G_eq (s : ℂ) : riemannZetaSeries.G s = riemannChi s := by
  rw [GeneralDirichletSeries.G_def, riemannChi_def, riemannZetaSeries_Ω, riemannZetaSeries_Ω,
    riemannZetaSeries_lamFactor, riemannZetaSeries_δ, Complex.ofReal_one]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  rw [Complex.cpow_def_of_ne_zero hsqrt, Complex.cpow_def_of_ne_zero hpi_ne,
    ← Complex.ofReal_log (Real.sqrt_nonneg _), ← Complex.ofReal_log hpi.le,
    Real.log_sqrt hpi.le]
  congr 1
  push_cast
  ring

/-- On `riemannZetaSeries`, $\zeta_N(s)$ coincides identically with $\tilde{Z}_N(s)$. -/
theorem riemannZetaSeries_zetaApprox_eq (N : ℕ) (s : ℂ) :
    riemannZetaSeries.zetaApprox N s = zetaTilde N s := by
  rw [GeneralDirichletSeries.zetaApprox_def, zetaTilde_def, riemannZetaSeries_G_eq]
  simp [GeneralDirichletSeries.F_def, riemannZetaSeries]

/-- The functional equation of `riemannZeta` in terms of `riemannChi`:
$\zeta(s) = \chi(s)\zeta(1 - s)$ for all $s \in \mathbb{C}$ with $\mathrm{Im}(s) \neq 0$. -/
theorem riemannZeta_eq_riemannChi_mul {s : ℂ} (hs : s.im ≠ 0) :
    riemannZeta s = riemannChi s * riemannZeta (1 - s) := by
  have hs0 : s ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have h1s0 : 1 - s ≠ 0 := fun h0 ↦ hs (by
    have h := congrArg Complex.im h0
    simp only [sub_im, one_im, zero_sub, zero_im, neg_eq_zero] at h
    exact h)
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero h1s0,
    completedRiemannZeta_one_sub, Gammaℝ_def, Gammaℝ_def, riemannChi_def]
  have hG1 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero fun m hEq ↦ by
    have him := congrArg Complex.im hEq
    simp only [div_ofNat_im, neg_im, natCast_im, neg_zero] at him
    exact hs (by linarith)
  have hG2 : Complex.Gamma ((1 - s) / 2) ≠ 0 := Complex.Gamma_ne_zero fun m hEq ↦ by
    have him := congrArg Complex.im hEq
    simp only [div_ofNat_im, sub_im, one_im, zero_sub, neg_im, natCast_im, neg_zero] at him
    exact hs (by linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hp1 : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hp2 : (Real.pi : ℂ) ^ (-(1 - s) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hpow : (Real.pi : ℂ) ^ (s - 1 / 2) * ((Real.pi : ℂ) ^ (-(1 - s) / 2))⁻¹ =
      ((Real.pi : ℂ) ^ (-s / 2))⁻¹ := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hpi]
    congr 1; ring
  calc completedRiemannZeta s / ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2))
      = completedRiemannZeta s * ((Real.pi : ℂ) ^ (-s / 2))⁻¹ * (Complex.Gamma (s / 2))⁻¹ := by
          field_simp [hp1, hG1]
    _ = completedRiemannZeta s *
          ((Real.pi : ℂ) ^ (s - 1 / 2) * ((Real.pi : ℂ) ^ (-(1 - s) / 2))⁻¹) *
          (Complex.Gamma (s / 2))⁻¹ := by rw [hpow]
    _ = (Real.pi : ℂ) ^ (s - 1 / 2) * (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)) *
          (completedRiemannZeta s / ((Real.pi : ℂ) ^ (-(1 - s) / 2) *
            Complex.Gamma ((1 - s) / 2))) := by
          field_simp [hp2, hG1, hG2]

end Papers.arxiv_2411_08364
