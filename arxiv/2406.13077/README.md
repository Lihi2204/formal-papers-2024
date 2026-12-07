# `arxiv-2406.13077`: An Extension of Gauss's Arithmetic-Geometric Mean (AGM) to Three Variables Iteration Scheme

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Kiyoshi Sogo, *An extension of Gauss's arithmetic-geometric mean (AGM) to three variables iteration scheme* (`arXiv:2406.13077v1`, main.tex).

## Source & Attribution

- **Title**: *An extension of Gauss's arithmetic-geometric mean (AGM) to three variables iteration scheme*
- **Author(s)**: Kiyoshi Sogo
- **Copyright**: Copyright © 2024 Kiyoshi Sogo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13077 (`arXiv:2406.13077v1`, `arXiv:2406.13077v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate identities, and theorems in Sections 1–3 of the compiled preprint (`main.tex` lines 1–464) are formalized inside `namespace Papers.arxiv_2406_13077` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem` dependencies, and zero conditional conjecture hypotheses:

- **Section 1 (Introduction)**: Gauss's two-variable AGM recurrence `(a_{n+1}, b_{n+1}) = ((a_n + b_n)/2, √(a_n b_n))` and limit `gaussAgm` bridged to `NNReal.agmSequences` and `NNReal.agm`, strict monotone sandwich and convergence, functional equation, Gauss's hypergeometric integral identity for `ordinaryHypergeometric (1/2) (1/2) 1 κ`, Euler's integral and power-series representations of `₂F₁(α, β, γ; κ)`, Newton's binomial series, and the extended two-parameter integral `extendedGaussIntegral κ λ`.
- **Section 2.1 (Iteration rule)**: trigonometric substitution `u = sin²θ` (`sogoTrigIntegral_eq_extendedGaussIntegral`), parameters `(ξ, η)` and `(κ, λ)` with Vieta identities and strict bounds `0 < λ < κ < 1`, reduction of `extendedGaussIntegral` to Legendre's complete elliptic integral `TauCeti.Real.legendreK`, Landen's transformation, trigonometric angle parametrization `(α, ε)` and half-angle tangent identities, the three-variable recurrence `sogoStep` / `sogoIter` reducing to Gauss's AGM at `c₀ = 0`, multi-step domain preservation under `a₀ > b₀ > c₀ > 0` and `a₀ > b₀ + c₀`, multi-step Landen integral invariance, strict monotone convergence `(a_n, b_n, c_n) → (M(a₀, b₀, c₀), M(a₀, b₀, c₀), 0)`, and rigorous quantitative bounds (`< 10⁻⁶`) for the example `(a₀, b₀, c₀) = (1, 1/2, 1/5)` (corresponding to the illustrative floating-point Python script in the Appendix).
- **Section 2.2 (Appell's hypergeometric function) & Section 3 (Summary)**: identification of `extendedGaussIntegral κ λ` with Appell's two-variable hypergeometric function `Hypergeometric.appellF1 (1/2) (1/2) (1/2) 1 κ λ` (developed in [`PaperLib/Analysis/SpecialFunctions/Hypergeometric/AppellF1.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/AppellF1.lean)), Picard's Euler integral and double power series for `F₁`, Appell's system of second-order linear partial differential equations, diagonal evaluation at `y = x`, general reduction of `F₁(α, {β, β'}, γ; x, y)` to `₂F₁` when `γ = β + β'` (both via power series and via the Möbius integral substitution `v = (1 - y) u / (1 - y u)`), and the four-fold main equality chain of Section 3 (`sogo_three_variable_agm_summary`).

## Module Map

| File | Description |
|:--- |:--- |
| [`Papers/arxiv_2406_13077.lean`](Papers/arxiv_2406_13077/) | Umbrella module re-exporting all paper modules |
| [`Papers/arxiv_2406_13077/Defs.lean`](Papers/arxiv_2406_13077/Defs.lean) | Gauss AGM review, `₂F₁` & Newton series, Sogo parameters `(ξ, η, κ, λ)`, `sogoStep` / `sogoIter`, `c₀ = 0` reduction, and domain preservation |
| [`Papers/arxiv_2406_13077/EllipticLanden.lean`](Papers/arxiv_2406_13077/EllipticLanden.lean) | Trigonometric integral substitution, reduction to `legendreK`, Landen transformation, `(α, ε)` angle parametrization, and integral invariance |
| [`Papers/arxiv_2406_13077/Dynamics.lean`](Papers/arxiv_2406_13077/Dynamics.lean) | Strict monotonicity of `a_n` and `b_n`, convergence to `(sogoMean a₀ b₀ c₀, sogoMean a₀ b₀ c₀, 0)`, functional equations, and `(1, 1/2, 1/5)` bounds |
| [`Papers/arxiv_2406_13077/Summary.lean`](Papers/arxiv_2406_13077/Summary.lean) | Limit–integral theorem, Appell `F₁` representations, PDEs, `γ = β + β'` reductions to `₂F₁`, and Section 3 main theorem |
| `## Formalization Notes` | Statement discrepancies (`None.`) |
