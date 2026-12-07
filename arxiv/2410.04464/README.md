# Probabilistic Degenerate Bernstein Polynomials (`arXiv:2410.04464`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Jinyu Wang, Yuankui Ma, Taekyun Kim, and Dae San Kim, *Probabilistic degenerate Bernstein polynomials*, `arXiv:2410.04464` (`main.tex`).

### 1. Index Typo in Theorem 2.6 (`main.tex`, lines 315 and 321)

- **Source location**: `main.tex`, Section 2, derivation lines 313–315 and statement of Theorem 2.6 (lines 318–322, specifically line 321).
- **Note**: In the proof of Theorem 2.6, the series expansion of $\frac{1}{k!}(E[e_\lambda^Y(t)] - 1)^k E[e_\lambda^Y(t)]^{1 - x - kx}$ yields
  $$\sum_{j=0}^{\infty} \binom{k+j}{j} \binom{1-x-kx}{j} j! \sum_{m=k+j}^{\infty} \genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda} \frac{t^m}{m!}$$
  (lines 313–314), with lower index $k + j$ in the probabilistic degenerate Stirling number of the second kind. On the next line (line 315) and in the statement of Theorem 2.6 (line 321), the lower index is printed with a fixed $1$ in place of $j$, reading $\genfrac{\{}{\}}{0pt}{}{m}{k+1}_{Y,\lambda}$ instead of $\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$.
- **Counterexample**: Taking the deterministic random variable $Y = 1$ (`id` under `Measure.dirac 1`), $n = 1$, $k = 1$, $\lambda = 0$, and $x = 1/2$, the left-hand side is $B_{1,1}^1(1/2 \mid 0) = 1/2$. On the printed right-hand side, the outer sum reduces to $m = 1$ and the inner sum to $j = 0$, where the Stirling factor evaluates to $\genfrac{\{}{\}}{0pt}{}{1}{1 + 1}_{1,0} = \genfrac{\{}{\}}{0pt}{}{1}{2} = 0$, giving $0 \ne 1/2$.
- **Lean formalization**:
  - Counterexample to the printed formula: `Papers.arxiv_2410_04464.theorem_2_6_printed_counterexample` in [`MainTheorems.lean`](Papers/arxiv_2410_04464/MainTheorems.lean).
  - Amended theorem with $\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$: `Papers.arxiv_2410_04464.theorem_2_6_repaired` in [`MainTheorems.lean`](Papers/arxiv_2410_04464/MainTheorems.lean).

## Source & Attribution

- **Title**: *Probabilistic degenerate Bernstein polynomials*
- **Author(s)**: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04464 (`arXiv:2410.04464v1`); arXiv math.NT, math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, generating-function identities, classical limits, and Theorems 2.1–2.11 of *Probabilistic degenerate Bernstein polynomials* (`arXiv:2410.04464`, `main.tex`). All theorems are proved in Lean 4 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms.

Because the paper's formal generating-function identities rely on the moment generating function $E[e^{tY}]$ of a real-valued random variable $Y : \Omega \to \mathbb{R}$ on a probability space $(\Omega, P)$ admitting all moments, general theorems for arbitrary $Y$ take the standard analytic regularity hypothesis `(0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)` where formal power-series identities are linked back to expectations via analyticity of `ProbabilityTheory.complexMGF` (specifically in `degMgfSeries_eq_subst_degLogSeries`, `theorem_2_4`, and `tendsto_probDegBernsteinPoly_zero`); identities stated directly on the formal series coefficients hold unconditionally for any probability measure `P` once the series definitions are in place. Theorems 2.2 and 2.6 also include the non-degeneracy side condition `k = 0 ∨ ∫ ω, Y ω ∂P ≠ 0` required to invert the formal power series $(E[e_\lambda^Y(t)] - 1)^k$ starting at degree $k$. Similarly, Theorems 2.4 and 2.5 (`theorem_2_4` and `theorem_2_5`) include the explicit nonzero-denominator guard `degFallingFactorial x lam k ≠ 0`, making explicit the implicit non-vanishing condition for division by $\binom{x}{k}_\lambda = (x)_{k,\lambda} / k!$.

One statement discrepancy in Theorem 2.6 of the source preprint (a printed index $k + 1$ in place of $k + j$) is documented with a compiling counterexample and proved in amended form; see `## Formalization Notes`.

## Module Structure & Source Mapping

| Source Location (`main.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2410_04464`) |
|:--- |:--- |:--- |
| Section 1, eqs. `(1)`–`(10)` (lines 94–154) | [`DegeneratePrelims.lean`](Papers/arxiv_2410_04464/DegeneratePrelims.lean) | `degFallingFactorial`, `degBinomial`, `degExpSeries`, `degLogSeries`, `degStirlingSecond`, `degBellPoly`, `degBernsteinPoly`, `degStirlingSecondSeries_eq_inv_factorial_smul_pow`, `degBellSeries_eq_subst_exp`, `degBernsteinSeries_eq` |
| Section 1, eqs. `(6)`–`(13)` (lines 118–166) | [`ProbabilisticMGF.lean`](Papers/arxiv_2410_04464/ProbabilisticMGF.lean) | `mgfSeries`, `degMgfSeries`, `degMgfSeries_eq_subst_degLogSeries`, `hasSum_mgf_of_zero_mem_interior_integrableExpSet`, `degMgfSeries_dirac_one`, `degMgfSeries_poisson`, `degMgfSeries_bernoulli`, `degMgfSeries_binomial` |
| Section 1, eqs. `(11)`–`(17)` & Section 2, eqs. `(18)`–`(22)` (lines 155–226) | [`ProbabilisticPolynomials.lean`](Papers/arxiv_2410_04464/ProbabilisticPolynomials.lean) | `powSeriesOneAdd`, `probDegStirlingSecond`, `probDegBellPoly`, `probDegBernoulliPolyOrder`, `probDegEulerPoly`, `probDegEulerNum`, `probDegBernsteinPoly`, `probDegBernsteinSeries_eq`, `probDegBernsteinPoly_dirac_one` |
| Section 2, Theorems 2.1–2.7 (lines 228–337) | [`MainTheorems.lean`](Papers/arxiv_2410_04464/MainTheorems.lean) | `theorem_2_1`, `theorem_2_2`, `theorem_2_3`, `theorem_2_4`, `theorem_2_5`, `theorem_2_6_repaired`, `theorem_2_6_printed_counterexample`, `theorem_2_7` |
| Section 2, Classical Limit & Theorems 2.8–2.11 (lines 217, 355–416) | [`Specializations.lean`](Papers/arxiv_2410_04464/Specializations.lean) | `probBernsteinPoly`, `tendsto_probDegBernsteinPoly_zero`, `theorem_2_8`, `theorem_2_9`, `theorem_2_10`, `theorem_2_11`, `exists_nondegenerate_probDegBernstein_witness` |
| Top-level re-export module | [`../arxiv_2410_04464.lean`](Papers/arxiv_2410_04464/) | Re-exports all modules above |
