# Integrating High-Dimensional Functions Deterministically (`arXiv:2402.08232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Gamarnik and Devin Smedira, *Integrating High-Dimensional Functions Deterministically* (`arXiv:2402.08232v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Discretization Resolution Guard in the Riemann Sum Lower Bound (`sections/integrals_arxiv.tex:3-11`, Lemma 7)**:
   - **Compiled statement**: Lemma 7 states that for any hypergraph potential $f(\mathbf{y}) = \prod_{e \in E} \Phi_e(\mathbf{y}_e)$ (Eq. `(0)`) with differentiable edge potentials satisfying Eq. `(2)` and $\|\nabla \Phi_e(\mathbf{x})\|_2 \leq k c_e$ on $[0, 1]^n$,
     $$\left(1 - \frac{\sqrt{n}\,k}{N}\right)^{|E|} \leq \frac{\int \mathbf{1}(\mathbf{y} \in [0, 1]^n) f(\mathbf{y})\,d\lambda}{Z(G) / N^n} \leq \left(1 + \frac{\sqrt{n}\,k}{N}\right)^{|E|},$$
     without explicitly requiring $\sqrt{n}\,k \leq N$.
   - **Note**: In the proof (`sections/integrals_arxiv.tex:25-28`), raising the pointwise lower bound $\Phi_e(\mathbf{y}') \geq \Phi_e(\mathbf{y})\left(1 - \frac{\sqrt{n}\,k}{N}\right)$ across $|E|$ edges uses monotonicity of $t \mapsto t^{|E|}$ on $t \geq 0$, which requires $1 - \frac{\sqrt{n}\,k}{N} \geq 0$ (i.e., $\sqrt{n}\,k \leq N$). When $N < \sqrt{n}\,k$ and $|E| \geq 2$ is even, $1 - \frac{\sqrt{n}\,k}{N} < 0$ can make the left-hand side strictly larger than the true integral-to-Riemann-sum ratio.
   - **Counterexample and formalization**: In `Papers/arxiv_2402_08232/Counterexamples.lean`, `riemannSum_approx_lower_counterexample` constructs the connected `2`-uniform complete hypergraph $K_4$ on `Fin 4` ($n = 4$, $|E| = 6$, $\Delta = 3$, $\eta = 3$) with non-constant differentiable linear edge potentials $\Phi_e(z) = 1 + \frac{1}{100}\sum_{u \in e} z_u$, $c_e = 1$, $\delta = \frac{1}{100}$, multi-point grid resolution $N = 2$, and gradient bound parameter $k = 3$. This instance satisfies all standing and local hypotheses of the paper — including Eq. `(2)` (`PotentialBounds H Φ c (1 / 100) 3 3`) and $\|\nabla \Phi_e\|_2 = \frac{\sqrt{2}}{100} \leq 3 = k c_e$ — yet $(1 - \sqrt{n}\,k / N)^{|E|} = (1 - 2 \cdot 3 / 2)^6 = (-2)^6 = 64 > (1.02)^6 \geq \int_{[0, 1]^4} f(\mathbf{y})\,d\lambda / (Z(K_4)/2^4)$. In `Papers/arxiv_2402_08232/RiemannApprox.lean`, `riemannSum_approx_lower` proves the sharp bound under the explicit hypothesis `hN : Real.sqrt (Fintype.card V) * k ≤ N`, which holds at the main-theorem grid choice `chosenGridSize H k` (`chosenGridSize_spec`).

## Source & Attribution

- **Title**: *Integrating High-Dimensional Functions Deterministically*
- **Author(s)**: David Gamarnik, Devin Smedira
- **Copyright**: Copyright © 2024 David Gamarnik, Devin Smedira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08232 (`arXiv:2402.08232v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all compiled sections (`sections/definitions.tex`, `sections/preliminaries.tex`, `sections/correlation.tex`, `sections/algorithm_arxiv.tex`, `sections/integrals_arxiv.tex`) of `main_arxiv.tex` (`arXiv:2402.08232v1`) on canonical `Mathlib` and `TauCeti` carriers (`Hypergraph`, `EuclideanSpace`, `MeasureTheory.volume`, `TauCeti.unitInterval`, `Asymptotics.IsBigO`).

- **Hypergraph potential & recursive decomposition (`Model.lean`)**: Separable edge potentials `f(y) = ∏_{e ∈ E} Φ_e(y_e)`, multiplicative correlation-decay potential bounds `PotentialBounds`, constrained discrete partition functions `Z(H, β)`, sequential marginal probabilities `x(H, v ← m, β)`, the telescoping product formula (Eq. (4)), and Proposition 2 (`marginalProb_eq_recursionMap`) expressing marginals via the local recursion map `g_m` on `H \ {v}`.
- **Correlation decay & uniform lower bound (`CorrelationDecay.lean`)**: Fréchet differentiability of `g_m`, coordinate partial derivative bounds (Eq. (8)), Theorem 3 (`l1Norm_grad_recursionMap_le`: `‖∇ g_m‖₁ ≤ 1 - δ`), mean-value Lipschitz contraction on `IsMarginalVec` (`abs_recursionMap_sub_le`), and Lemma 5 (`recursionMap_lower_bound_of_isConnected`: `g_m(x) ≥ 1 / (√2 N)`).
- **Riemann sum approximation (`RiemannApprox.lean`)**: Unit-cube Lebesgue integral `unitCubeIntegral`, identification with the product integral over `V → unitInterval`, exact equality between the left-endpoint step integral and `Z(H) / N^n`, multiplicative `(1 ± √n k / N)^|E|` approximation bounds (Lemma 7, with the sharp `√n k ≤ N` lower-bound guard), and deterministic grid resolution `chosenGridSize` achieving `1 ± 1 / n` relative error.
- **Deterministic algorithms & complexity (`Algorithm.lean`)**: Recursive marginal estimator `approxProb` (Algorithm 1), inductive `(1 - δ)^d` error bound and `O(N^{η d})` recursive call and operation bounds (`approxProbCalls_le_two_mul_pow`, `approxProbOps_le_twelve_mul_pow`, `approxProbOps_isBigO_pow`; Lemma 4), sequential partition function estimator `approxZ` (Algorithm 2), logarithmic depth `chosenDepth`, and Theorem 6 (`approxZ_relative_error` and `approxZOps_chosenDepth_le_rpow`: `1 ± O(1 / n)` accuracy in `N^{O(η log(Nn))}` operations).
- **Main theorem (`MainTheorem.lean`)**: Deterministic integral estimator `approxIntegral` achieving `1 - 2 / n ≤ Ṽ / I ≤ 1 + 5 / n` (`main_result`, `main_result_relative_error`, `main_result_relative_error_isBigO`) in `n^{quasiPolyConst k δ Δ η * log n}` (`n^{O(log n)}`) operations (`main_result_quasipolynomial_bound`, `main_result_quasipolynomial_isBigO`), proving Theorem 1.
- **Witnesses & counterexamples (`Counterexamples.lean`)**: Non-constant connected `K₄` (`Δ = 3, η = 3`) witness jointly satisfying and instantiating all hypotheses of Theorem 1, verification of the `1.0479` degree-three threshold from the abstract, and a compiling counterexample (`riemannSum_approx_lower_counterexample`) on connected `K₄` at multi-point grid resolution `N = 2` showing the necessity of `√n k ≤ N` in Lemma 7's lower bound.

## Module Map

| Module | Source correspondence (`arXiv:2402.08232v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_08232.lean` | Umbrella export | Re-exports all six submodules |
| `Papers/arxiv_2402_08232/Model.lean` | Section 2 (Eqs. (0)–(4)), Section 3 (Eqs. (5)–(6), Proposition 2) | `hypergraphPotential`, `PotentialBounds`, `partitionFun`, `marginalProb`, `partitionFun_eq_zero_eval_mul_prod_inv`, `recursionMap`, `marginalProb_eq_recursionMap` |
| `Papers/arxiv_2402_08232/CorrelationDecay.lean` | Section 4 (Eqs. (7)–(8), Theorem 3), Section 5 (Lemma 5) | `localDenominator_lower_bound`, `hasFDerivAt_recursionMap`, `abs_partialDeriv_recursionMap_le`, `l1Norm_grad_recursionMap_le`, `abs_recursionMap_sub_le`, `recursionMap_lower_bound_of_isConnected` |
| `Papers/arxiv_2402_08232/RiemannApprox.lean` | Section 6 (Lemma 7) | `unitCubeIntegral`, `integral_cellStep_eq_partitionFun_div`, `riemannSum_approx_upper`, `riemannSum_approx_lower`, `chosenGridSize`, `riemannSum_chosenGridSize_bounds` |
| `Papers/arxiv_2402_08232/Algorithm.lean` | Section 5 (Algorithms 1–2, Lemma 4, Theorem 6) | `approxProb`, `abs_approxProb_sub_marginalProb_le`, `approxProbOps_le_twelve_mul_pow`, `approxProbOps_isBigO_pow`, `approxZ`, `chosenDepth`, `approxZ_relative_error`, `approxZOps_chosenDepth_le_rpow` |
| `Papers/arxiv_2402_08232/MainTheorem.lean` | Section 2 (Theorem 1), Section 6 | `approxIntegral`, `main_result`, `main_result_relative_error`, `main_result_relative_error_isBigO`, `main_result_quasipolynomial_bound`, `main_result_quasipolynomial_isBigO` |
| `Papers/arxiv_2402_08232/Counterexamples.lean` | Abstract, Section 2, Section 6 (Lemma 7) | `exists_nonconstant_main_result_witness`, `delta_three_threshold_gt`, `exists_delta_of_ratio_le_10479`, `riemannSum_approx_lower_counterexample` |
