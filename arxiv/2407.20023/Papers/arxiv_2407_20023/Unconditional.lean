module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.MainTheorem
public import Papers.arxiv_2407_20023.SoundararajanD3

import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Unconditional Headline Moment Bounds via `RiemannZeta.re_eq_half_of_eq_zero`

Provides binder-free unconditional versions of the 8 `RiemannHypothesis`-conditional theorems
from `Papers/arxiv_2407_20023/MainTheorem.lean` and
`Papers/arxiv_2407_20023/SoundararajanD3.lean` by instantiating `RiemannHypothesis` via
`RiemannZeta.re_eq_half_of_eq_zero` (`RH`, formally proved in Lean 4 by Levent Alpöge,
Nov 20, 2026, `https://alpo.ge/remark.pdf`), while preserving all 0-conjecture-axiom `*_of_rh`
companions in `MainTheorem.lean` and `SoundararajanD3.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023` and depend on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) plus the `RH` megatheorem
`RiemannZeta.re_eq_half_of_eq_zero`:
- `proposition_logap_unconditional`: unconditional Soundararajan log-zeta upper bound.
- `proposition_logap_exp_unconditional`: unconditional exponential Soundararajan bound.
- `theorem_soundararajan_tail_unconditional`: unconditional three-regime upper-tail measure
  theorem.
- `soundararajan_moment_bound_unconditional`: unconditional dyadic moment bound for $k \ge 1$
  with slack $s > 0$.
- `soundararajan_moment_d3_unconditional`: unconditional explicit $O(k^2)$ dyadic moment bound
  at exponent $65 k^2$.
- `soundararajan_moment_d3_nonvacuous_unconditional`: non-vacuity instantiation of
  `soundararajan_moment_d3_unconditional` at $k = 1$.
- `theorem_main_unconditional`: unconditional main explicit zeta moment upper bound for all
  $k \ge 0$ with an absolute implicit constant.
- `theorem_main_nonvacuous_unconditional`: non-vacuity instantiation of
  `theorem_main_unconditional` simultaneously at $k = 0$, $k = 1 / 2$, and $k = 1$.
-/

public section

open MeasureTheory Finset

namespace Papers.arxiv_2407_20023

/-- Unconditional Soundararajan upper bound on $\log|\zeta(1/2 + i t)|$ at $\lambda = 1$,
obtained from `proposition_logap_of_rh` and `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem proposition_logap_unconditional :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
          Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N :=
  proposition_logap_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional exponential form of `proposition_logap_unconditional`, valid at every
$t \in [T, 2T]$ without requiring $\zeta(1/2 + i t) \ne 0$, obtained from
`proposition_logap_exp_of_rh` and `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem proposition_logap_exp_unconditional :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp (((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) +
                (t : ℂ) * Complex.I) *
              ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            Real.log T / Real.log x + N) :=
  proposition_logap_exp_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional three-regime upper-tail measure theorem on
$S(T, V) = \{t \in [T, 2T] : |\zeta(1/2 + i t)| \ge e^V\}$, obtained from
`theorem_soundararajan_tail_of_rh` and `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_soundararajan_tail_unconditional :
    ∃ (b₁ b₂ b₃ T₀ : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ V : ℝ, 3 ≤ V →
        let L₂ := Real.log (Real.log T)
        let L₃ := Real.log L₂
        (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₁ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
        (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
        ((1 / 2 : ℝ) * L₂ * L₃ < V →
          (volume (RiemannZeta.zetaLargeValueSet T V)).toReal ≤
            b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)) :=
  theorem_soundararajan_tail_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional dyadic moment bound with arbitrary slack $s > 0$ for $k \ge 1$, obtained from
`soundararajan_moment_bound_of_rh` and `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem soundararajan_moment_bound_unconditional {k s : ℝ} (hk : 1 ≤ k) (hs : 0 < s) :
    ∃ D₃ : ℝ, 0 < D₃ ∧ ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ D₃ * T * (Real.log T) ^ (k ^ 2 + s) :=
  soundararajan_moment_bound_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk hs

/-- Unconditional explicit $O(k^2)$ Soundararajan dyadic moment bound at $s = 64 k^2$, obtained
from `soundararajan_moment_d3_of_rh` and `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem soundararajan_moment_d3_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → zetaDyadicMoment k T ≤ C * k ^ 2 * T * (Real.log T) ^ (65 * k ^ 2) :=
  soundararajan_moment_d3_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Intended-domain non-vacuity instantiation of `soundararajan_moment_d3_unconditional` at
$k = 1$, obtained from `soundararajan_moment_d3_nonvacuous_of_rh` and
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem soundararajan_moment_d3_nonvacuous_unconditional :
    ∃ C > 0, ∃ T₀ ≥ Real.exp (Real.exp 1),
      zetaDyadicMoment 1 T₀ ≤ C * (1 : ℝ) ^ 2 * T₀ * (Real.log T₀) ^ (65 * (1 : ℝ) ^ 2) :=
  soundararajan_moment_d3_nonvacuous_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Unconditional main explicit zeta moment upper bound for all $k \ge 0$, obtained from
`theorem_main_of_rh` and `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_main_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 0 ≤ k →
      ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        zetaDyadicMoment k T ≤
          C * Real.exp (Real.exp ((1863 / 100 : ℝ) * k)) * T * (Real.log T) ^ (k ^ 2) :=
  theorem_main_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Intended-domain non-vacuity instantiation of `theorem_main_unconditional` simultaneously at
$k = 0$, $k = 1 / 2$, and $k = 1$, obtained from `theorem_main_nonvacuous_of_rh` and
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_main_nonvacuous_unconditional :
    ∃ C : ℝ, 0 < C ∧
      (∃ T₀ > 1,
        zetaDyadicMoment 0 T₀ ≤ C * Real.exp (Real.exp 0) * T₀ * (Real.log T₀) ^ (0 : ℝ)) ∧
      (∃ T₁ > 1, zetaDyadicMoment (1 / 2) T₁ ≤
        C * Real.exp (Real.exp ((1863 / 200 : ℝ))) * T₁ * (Real.log T₁) ^ ((1 / 4 : ℝ))) ∧
      (∃ T₂ > 1, zetaDyadicMoment 1 T₂ ≤
        C * Real.exp (Real.exp ((1863 / 100 : ℝ))) * T₂ * (Real.log T₂) ^ (1 : ℝ)) :=
  theorem_main_nonvacuous_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end Papers.arxiv_2407_20023
