# On statistical independence and density independence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record statement discrepancies and endpoint normalization conditions in `main.tex` (`arXiv:2411.02357v1`) identified during formalization, together with their verified Lean 4 counterparts in `Papers/arxiv_2411_02357/`.

### 1. Interval Density in Weyl's Uniform Distribution Criterion

- **Source location**: Section 2 (`main.tex`, lines 146–148).
- **Note**: The preprint states that a sequence $\{v(n)\}$ in $[0, 1]$ is uniformly distributed modulo $1$ if for each subinterval $I \subseteq [0, 1]$, $v^{-1}(I)$ has asymptotic density $d(v^{-1}(I)) = 1$. Assigning density $1$ to every subinterval is impossible whenever two subintervals are disjoint (for example $[0, 1/3]$ and $[2/3, 1]$).
- **Formalization**:
  - `not_exists_forall_Icc_hasKappaDensity_id_one` (`SelectiveDensity.lean`) proves that no sequence $v : \mathbb{N} \to [0, 1]$ can assign asymptotic density $1$ to $v^{-1}([c, d])$ for all $0 \le c < d \le 1$.
  - `isEquidistributedModOne_iff_hasKappaDensity_id_Ico` (`SelectiveDensity.lean`) formalizes Weyl's criterion on $[0, 1)$ with asymptotic density equal to the interval length $d - c$.

### 2. Right-Endpoint Normalization in the Weyl and Product-Integral Formulas

- **Source location**: Section 2, Equations `\label{wk}` and `\label{produktintegral}` (`main.tex`, lines 166–168 and 197–204).
- **Note**: For a sequence $v(n) \in [a, b]$, the $\kappa$-distribution function is defined via the open lower ray $F(x) = d_\kappa(v^{-1}((-\infty, x)))$. Consequently, $F(b) = 1 - d_\kappa(v^{-1}(\{b\}))$ omits any asymptotic mass of $v$ at the right endpoint $b$, so $\int_a^b f(x)\,dF(x)$ can disagree with $\lim_{N \to \infty} k_N^{-1} \sum_{n=1}^{k_N} f(v(n))$ when $F(b) < 1$.
- **Formalization**:
  - `rightEndpointAtomSeq` (`Benchmarks.lean`) gives an alternating sequence in $[0, 1]$ with half its mass at $1$, so $F(1) = 1/2 < 1$ and $\int_0^1 1\,dF(x) = 1/2 \ne 1$ (`not_tendsto_empAvg_const_one_rightEndpointAtomSeq`, `not_tendsto_seqMarginalProd_const_one_rightEndpointAtomSeq`).
  - `tendsto_seqAvg_of_isKappaMeasurableSeq` and `tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral` (`Equivalence.lean`) include the normalization hypothesis $F(b) = 1$, which holds automatically whenever $b > \sup_{n \ge 1} v(n)$ (`tendsto_seqAvg_of_isKappaMeasurableSeq_of_lt_upper`).

### 3. Left-Open vs. Half-Open Intervals and Upper-Endpoint Continuity in $\kappa$-Independence

- **Source location**: Section 2, Equation `\label{kappai}` (`main.tex`, lines 175–183).
- **Note**:
  1. Line 176 writes $v_1^{-1}((a, x_1)) \cap \dots \cap v_m^{-1}((a, x_m))$ with open intervals $(a, x_i)$, whereas Equation `\label{kappai}` (line 180) writes $v_1^{-1}([a, x_1)) \cap \dots \cap v_m^{-1}([a, x_m))$ with half-open intervals $[a, x_i)$. When a sequence attains the lower endpoint $a$, $(a, x_i)$ omits the mass at $a$ and disagrees with $F_i(x_i) = d_\kappa(v_i^{-1}((-\infty, x_i)))$.
  2. Restricting test points $x_i$ in Equation `\label{kappai}` to a fixed interval $[a, b]$ with $\sup_{n \ge 1} v_i(n) = b$ allows $F_i$ to jump from $0$ to $1$ at $b$ even when $v_i(n) \in (a, b)$ for all $n$, making compact-interval $\kappa$-independence hold vacuously along every $\kappa$ while statistical independence fails.
- **Formalization**:
  - `not_hasKappaDensity_Ioo_const_left_endpoint` (`SelectiveDensity.lean`) verifies the discrepancy for open $(0, x_i)$ on the constant sequence $v \equiv 0$, while `IsKappaIndependent.isKappaIndependentOn` (`SelectiveDensity.lean`) proves the identity on $[a, x_i)$.
  - `boundaryApproachSeq` (`Benchmarks.lean`) exhibits a bounded triple in $(0, 1)$ satisfying `IsKappaIndependentOn 0 1 k` for every strictly increasing $\kappa$ while failing both `IsKappaIndependent id` and `IsStatisticallyIndependent`.
  - `isKappaIndependentOn_iff_isKappaIndependent` (`SelectiveDensity.lean`) proves equivalence between compact-interval and global $\kappa$-independence whenever $b > \sup_{n \ge 1} v_i(n)$, and `isStatisticallyIndependent_iff_forall_isKappaIndependent` (`Equivalence.lean`) states Theorem 1 using `IsKappaIndependent`.

### 4. Non-Strict Inequality in Continuous Indicator Sandwiching

- **Source location**: Section 3, Equation `\label{chinerovnost}` (`main.tex`, line 216).
- **Note**: In the proof of `(i) => (ii)` of Theorem 1, the preprint writes $0 \le f_i < \mathcal{X}_{[a, x_i)} < \overline{f}_i$, which cannot hold at points outside $[a, x_i)$ where $\mathcal{X}_{[a, x_i)} = 0$.
- **Formalization**: `exists_continuous_sandwich_indicator_Ico` (`Equivalence.lean`) constructs continuous piecewise-linear approximants satisfying the non-strict inequalities $0 \le f_{\mathrm{lo}, i} \le \mathcal{X}_{[a, x_i)} \le f_{\mathrm{hi}, i} \le 1$.

## Source & Attribution

- **Title**: *On statistical independence and density independence*
- **Author(s)**: Milan Pasteka
- **Copyright**: Copyright © 2024 Milan Pasteka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02357 (`arXiv:2411.02357v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Milan Paštéka's paper *"On statistical independence and density independence"* (`arXiv:2411.02357v1`).

The paper characterizes Rauzy's **statistical independence** of bounded real sequences $v_1, \dots, v_m$—defined by the vanishing of
$$\Delta_N(f_1, \dots, f_m) - \delta_N(f_1, \dots, f_m) = \frac{1}{N}\sum_{n=1}^N \prod_{i=1}^m f_i(v_i(n)) - \prod_{i=1}^m \frac{1}{N}\sum_{n=1}^N f_i(v_i(n)) \xrightarrow{N \to \infty} 0$$
for all continuous observables $f_1, \dots, f_m$—as **$\kappa$-independence** with respect to every strictly increasing index sequence $\kappa = (k_N)_{N \ge 1}$ along which each $v_i$ is $\kappa$-measurable.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_02357`:

- [`SelectiveDensity.lean`](Papers/arxiv_2411_02357/SelectiveDensity.lean):
  - Multilinear empirical forms `seqJointAvg` ($\Delta_N$) and `seqMarginalProd` ($\delta_N$), coordinatewise multilinearity, monotonicity on nonnegative tuples, indicator-preimage intersection identity (`seqJointAvg_indicator_eq`), `IsStatisticallyIndependent`, and reduction to strictly positive continuous functions (`isStatisticallyIndependent_of_pos_continuous`).
  - Selective $\kappa$-density `HasKappaDensity`, $\kappa$-measurable sets `IsKappaMeasurableSet`, totalized density `kappaDensity`, bridge to asymptotic natural density at $\kappa = \mathrm{id}$ (`hasKappaDensity_id_iff_hasAsymptoticDensity`), Weyl's interval-density criterion for uniform distribution mod $1$ (`isEquidistributedModOne_iff_hasKappaDensity_id_Ico`), and the set algebra of $\mathcal{D}_\kappa$.
  - $\kappa$-measurable sequences `IsKappaMeasurableSeq`, $\kappa$-distribution functions `kappaDistFun`, Helly's selection principle for finite sequence tuples (`exists_strictMono_subseq_isKappaMeasurableSeq`, `exists_strictMono_isKappaMeasurableSeq`), and $\kappa$-independence (`IsKappaIndependent`, `IsKappaIndependentOn`).
- [`Equivalence.lean`](Papers/arxiv_2411_02357/Equivalence.lean):
  - Section 2 Riemann–Stieltjes Weyl criterion for bounded $\kappa$-measurable sequences (`tendsto_seqAvg_of_isKappaMeasurableSeq`, `tendsto_seqAvg_of_isKappaMeasurableSeq_of_lt_upper`) and the marginal integral-product limit (`tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral`).
  - Section 3, Theorem 1 `(i) => (ii)`: continuous piecewise-linear indicator sandwiching (`exists_continuous_sandwich_indicator_Ico`), empirical sandwich inequalities (`seqJointAvg_sandwich_indicator_Ico`, `seqMarginalProd_sandwich_indicator_Ico`), and `isKappaIndependent_of_isStatisticallyIndependent`.
  - Section 3, Theorem 1 `(ii) => (i)` and full equivalence: step-function expectation limit at continuity nodes (`tendsto_seqJointAvg_step_of_isKappaIndependent`), simultaneous nonnegative step-function sandwiching, subsequence convergence (`tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent`), and the main theorem `isStatisticallyIndependent_iff_forall_isKappaIndependent`.
- [`Benchmarks.lean`](Papers/arxiv_2411_02357/Benchmarks.lean):
  - Concrete sequence families illustrating intended-domain non-vacuity (`periodFourSeq`, `dyadicIndepSeq`) and endpoint sharpness (`rightEndpointAtomSeq`, `boundaryApproachSeq`).
- `## Formalization Notes`:
  - Statement discrepancies and endpoint normalization notes identified in `main.tex` (`arXiv:2411.02357v1`).

## Building

```bash
lake build
```
