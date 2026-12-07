# Non-monotone dependence modeling with copulas: an application to the volume-return relationship (`arXiv:2403.15862v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, and theorems in Manfred
Marvin Marchione and Fabio Baione, *"Non-monotone dependence modeling with copulas: an
application to the volume-return relationship"* (`arXiv:2403.15862v1`, March 2024).

## Formalization Notes

The notes below record minor statement discrepancies identified in the compiled LaTeX source
(`MarchioneBaione_-_Arxiv.tex`, `arXiv:2403.15862v1`) during
formalization in Lean 4 under standard Lean axioms.

1. **Reversed Fréchet–Hoeffding inequality signs (Section 2, `MarchioneBaione_-_Arxiv.tex` line 106)**
   - **Source text**: Every copula $\mathrm{C}$ is stated to satisfy
     $\min(u, v) \le \mathrm{C}(u, v) \le \max(u + v - 1, 0)$ for all $u, v \in [0, 1]$.
   - **Note**: Both inequality signs are reversed. The standard Fréchet–Hoeffding bounds
     are $W(u, v) = \max(u + v - 1, 0) \le \mathrm{C}(u, v) \le \min(u, v) = M(u, v)$.
   - **Formalization and counterexample**: The true bounds are given by `Copula.frechetLower_le`
     and `Copula.le_frechetUpper`. For `C = Copula.indep` at $(u, v) = (1/2, 1/2)$,
     $\mathrm{C}(1/2, 1/2) = 1/4$, whereas $\min(1/2, 1/2) = 1/2 > 1/4$ and
     $\max(1/2 + 1/2 - 1, 0) = 0 < 1/4$ (`Papers.arxiv_2403_15862.indep_half_violates_reversed_frechet`
     in `Papers/arxiv_2403_15862/ParametricFamiliesAndEstimation.lean`).

2. **Pointwise value at $x = \delta$ in the Scarsini–Venetoulias iterative composition (Section 3, `MarchioneBaione_-_Arxiv.tex` lines 215–220)**
   - **Source text**: Defining $g_j(x) = g_j^+(x)$ for $x > f_j(0)$ and $g_j(x) = g_j^-(x)$ for
     $x \le f_j(0)$ ($j = 1, 2, 3$), the paper states that $g_1 \circ g_2 \circ g_3$ coincides
     with the Scarsini–Venetoulias piecewise-linear function (Equation (1)) on
     $[0, 1]$.
   - **Note**: For $0 < \beta < \gamma < \delta < \epsilon < \zeta < 1$, the composition
     $g_1 \circ g_2 \circ g_3$ agrees with `scarsiniPiecewiseLinear β γ δ ε ζ` everywhere on
     $(0, 1) \setminus \{\delta\}$ (and hence almost everywhere under the uniform distribution),
     but at the single point $x = \delta$ one has $g_3(\delta) = g_3^-(\delta) = 0$, $g_2(0) = 1$,
     and $(g_1 \circ g_2 \circ g_3)(\delta) = 0 \ne 1 - \zeta + \beta = g_{\mathrm{SV}}(\delta)$.
   - **Formalization and counterexample**: `nonMonotoneMPF_scarsini_comp` and
     `nonMonotoneMPF_scarsini_comp_ae` establish the agreement on $(0, 1) \setminus \{\delta\}$ and
     almost everywhere, while `nonMonotoneMPF_scarsini_comp_at_delta` records the exact value at
     $x = \delta$ (`Papers/arxiv_2403_15862/NonMonotoneCopula.lean`).

3. **Tent map vs. sawtooth doubling map in the second composition example (Section 3, `MarchioneBaione_-_Arxiv.tex` lines 220–221)**
   - **Source text**: Setting $f_1(v) = \max(1, v)$ and $f_2(v) = \frac{1 + v}{2}$, the paper
     states that $g_1 \circ g_2$ coincides with the doubling transformation (Equation (2),
     $g(v) = 2v$ on $[0, 1/2]$ and $2v - 1$ on $(1/2, 1]$).
   - **Note**: Since $g_1(y) = 1 - y$ on $[0, 1]$ and $g_2(x) = 1 - 2x$ for $x < 1/2$
     while $g_2(x) = 2x - 1$ for $x \ge 1/2$, the composition $(g_1 \circ g_2)(x)$ equals $2x$
     on $[0, 1/2]$ and $2 - 2x$ on $(1/2, 1)$ (the symmetric tent map), rather than $2x - 1$ on
     $(1/2, 1)$.
   - **Formalization and counterexample**: `nonMonotoneMPF_doubling_comp` proves the exact tent-map
     formula on $(0, 1)$, and `nonMonotoneMPF_doubling_comp_two_thirds_ne_doublingMap` verifies
     at $x = 2/3$ that $(g_1 \circ g_2)(2/3) = 2/3 \ne 1/3 = \mathrm{doublingMap}(2/3)$
     (`Papers/arxiv_2403_15862/NonMonotoneCopula.lean`).

4. **Strict positivity $a > 0, c > 0$ in the power generator constraint (Section 5, `MarchioneBaione_-_Arxiv.tex` line 267)**
   - **Source text**: For $f_3(v; a, c) = \left(\frac{v + c}{1 + c}\right)^a$, the constraints are
     stated as $a \ge 0$, $c \ge 0$, $a \le 1 + c$, and
     $\left(\frac{c}{1 + c}\right)^{a - 1} \le \frac{1 + c}{a}$.
   - **Note**: Division by $a$ in $(1 + c) / a$ requires $a > 0$, and when $0 < a < 1$
     the boundary value $c = 0$ yields $f_3(v; a, 0) = v^a$, whose slope near $v = 0$ exceeds $1$
     (so $v \mapsto f_3(v) - v$ is not antitone on $[0, 1]$).
   - **Formalization and counterexample**: `isNonMonotoneGenerator_paramGen3` proves admissibility
     for $a > 0, c > 0$ (with boundary cases $a = 0$ and $a = 1, c \ge 0$ handled in
     `isNonMonotoneGenerator_paramGen3_zero` and `isNonMonotoneGenerator_paramGen3_one`), and
     `not_isNonMonotoneGenerator_paramGen3_half_zero` proves that $f_3(v; 1/2, 0) = \sqrt{v}$
     violates the slope condition at $v_1 = 0, v_2 = 1/4$
     (`Papers/arxiv_2403_15862/ParametricFamiliesAndEstimation.lean`).

## Source & Attribution

- **Title**: *Non-monotone dependence modeling with copulas: an application to the volume-return relationship*
- **Author(s)**: Manfred Marvin Marchione, Fabio Baione
- **Copyright**: Copyright © 2024 Manfred Marvin Marchione, Fabio Baione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15862 (`arXiv:2403.15862v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions, theorems, and counterexamples are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_15862` on
canonical bivariate copula and probability-measure carriers (`ProbabilityTheory.Copula`,
`ProbabilityTheory.IsCopula`, `ProbabilityTheory.sklarCopula`,
`ProbabilityTheory.unitUniformMeasure`, `ProbabilityTheory.Copula.measure`).

This formalization covers all mathematical statements and constructions in Sections 2–5 of
`MarchioneBaione_-_Arxiv.tex` (`arXiv:2403.15862v1`):

- **Section 2 (`MonotoneAndMeasurePreserving.lean`)**: Fréchet–Hoeffding bounds and joint CDFs of
  strictly monotone transformations (Theorem 1), uniqueness of strictly
  monotone uniform measure-preserving maps (`g(u) = u` and `g(u) = 1 - u`), copula transformation
  by uniform measure-preserving maps (`transformSecondCopula`) and graph concentration under
  `Copula.frechetUpper`, the Scarsini–Venetoulias six-piece linear transformation
  (Equation (1), measure preservation, continuity for distinct parameters, and
  discontinuity at the degenerate boundary), and the doubling map (Equation (2)).
- **Section 3 (`NonMonotoneCopula.lean`)**: the non-monotone copula construction
  `Q(u, v) = C(u, f(v)) - C(u, f(v) - v)` (Theorem 2, Equations (3)–(4)),
  the piecewise pseudo-inverse measure-preserving function `g` (Equation (5)) and
  probability representation (Equation (6)), the trivial cases `f(0) ∈ {0, 1}`, the three
  Figure 4 generator examples, and iterative composition decompositions.
- **Sections 4–5 (`ParametricFamiliesAndEstimation.lean`)**: the bivariate copula density formula
  (Equation (8)) and its differentiation derivation and nonnegativity, sample log-likelihood,
  AIC and BIC model selection criteria (`AIC < BIC` for `n ≥ 8`, `k > 0`), daily percentage
  returns, empirical CDF and pseudo-observations in `(0, 1)`, admissibility proofs for the three
  parametric generator families `f₁, f₂, f₃` (plus specialization `f₂(v; 0, c/(1+c)) = f₁(v; c)`),
  the three-parameter Tawn copula (Equation (9)), its Gumbel specialization at `ψ₁ = ψ₂ = 1`,
  and the `90°`-rotated Tawn type 1 copula (Equation (10)).

Empirical QQQ equity price/volume dataset summaries and numerical maximum-likelihood / AIC / BIC
table evaluations reported in Section 5 (`Tables 1–3`) are empirical data-fitting results rather
than mathematical theorems and are outside the theorem scope. Minor compiled-source statement
discrepancies and their Lean counterexamples are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2403_15862.lean` — root module re-exporting all formalization leaves.
- `Papers/arxiv_2403_15862/MonotoneAndMeasurePreserving.lean` — Section 2 results.
- `Papers/arxiv_2403_15862/NonMonotoneCopula.lean` — Section 3 results.
- `Papers/arxiv_2403_15862/ParametricFamiliesAndEstimation.lean` — Sections 4–5 results.
- `## Formalization Notes` — compiled-source discrepancies and formal counterexamples.
