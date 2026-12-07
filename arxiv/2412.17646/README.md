# Rate of Model Collapse in Recursive Training (`arXiv:2412.17646v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and
algorithms in *Rate of Model Collapse in Recursive Training* (`arXiv:2412.17646v1`, 2024) by
Ananda Theertha Suresh, Andrew Thangaraj, and Aditya Nanda Kishore Khandavally, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of *Rate of Model Collapse in Recursive Training*
(`arXiv:2412.17646v1`, `content_arxiv.tex`).

1. **Missing boundedness hypothesis in Lemma `lem:upper_lambda` (`content_arxiv.tex:465-473`)**

   - **Source statement**: For any `j ≥ 1` and `λ ≥ 0`,
     `∑_{i=0}^n C(n, i) (λ / n)^i (1 - λ / n)^{n - i} exp(-i g_j) ≤ exp(-λ g_{j+1})`.
   - **Note**: Unlike Lemma `lem:lower_lambda` (`content_arxiv.tex:486`), the hypotheses
     `1 ≤ n` and `λ ≤ n` are omitted. In the proof (`content_arxiv.tex:480`), the step
     `(1 - λ g_{j+1} / n)^n ≤ exp(-λ g_{j+1})` requires `1 - λ g_{j+1} / n ≥ 0`, which can fail
     when `λ > n` (and when `n = 0`). For `n = 2`, `j = 1`, `λ = 10`, the right-hand side is
     `exp(-10 g_2) < 1`, whereas the binomial sum equals `(1 - 5 g_2)^2 > 1` (since
     `g_2 = 1 - exp(-1) > 1/2`).
   - **Counterexample & repair (`IteratedExp.lean`)**:
     `Papers.arxiv_2412_17646.exists_counterexample_lemma_upper_lambda_unbounded` constructs the
     witness `n = 2, j = 1, λ = 10`, and `Papers.arxiv_2412_17646.lemma_upper_lambda` proves the
     inequality under `1 ≤ n` and `0 ≤ λ ≤ n`, which suffices for all downstream applications in
     `th:discrete_main` (`λ = i ≤ n` and `λ = n p_0 ≤ n`).

2. **Missing minus sign in Appendix B.3 Corollary (`content_arxiv.tex:667-673`)**

   - **Source statement**: For discrete distribution recursive training under `Poisson(n)` sampling,
     `\mathbb{E}[\mathrm{uniq}_k] = ∑_{i=1}^m (1 - \exp(n · θ_{0,i} · g_k))`.
   - **Note**: The minus sign inside the exponential is omitted on line `670`. Since
     `n ≥ 1`, `g_k > 0`, and `∑_{i=1}^m θ_{0,i} = 1`, every term satisfies `1 - exp(n θ_{0,i} g_k) ≤ 0`
     with at least one strictly negative term, making the literal formula strictly negative while
     `\mathbb{E}[\mathrm{uniq}_k] > 0`.
   - **Counterexample & repair (`DiscreteMultinomial.lean`)**:
     `Papers.arxiv_2412_17646.poisson_discrete_unnegated_formula_lt_zero_and_ne` and
     `Papers.arxiv_2412_17646.exists_counterexample_poisson_discrete_unnegated` demonstrate the
     failure for any probability simplex element (and explicitly for `m = 2`, `θ_0 = (1/2, 1/2)`,
     `n = 1`, `k = 1`). `Papers.arxiv_2412_17646.corollary_poisson_discrete_uniq_eq` proves the
     amended identity `∑_{i=1}^m (1 - exp(-n · θ_{0,i} · g_k))`.

3. **Lower-bound scope of the fixed `a = 50` branch in Algorithm 1 (`alg:approx`,
   `content_arxiv.tex:877-878`) vs. Equation `(5)` (`eq:gmmvarbnd`, `content_arxiv.tex:327-330`)**

   - **Source statement**: Algorithm 1 sets `a ← 50` whenever `σ̂_∞^2 ≤ (1 + κ) μ̂_0^2`, and
     Equation `(5)` (`eq:gmmvarbnd`) writes `S_k^2 ≤ σ̂_{a,ML}^2 ≤ (1 + κ) S_k^2`.
   - **Note**: Setting `a = 50` preserves the upper bound `σ̂_{a,ML}^2 ≤ (1 + κ) S_k^2` needed
     for Theorem `thm:gmm`, but Lemma `lem:jointmlapprox` requires `2 σ̂_∞^2 / S_k^2 ≤ a` for the
     lower bound `S_k^2 ≤ σ̂_{a,ML}^2`. Whenever `S_k^2 < (2 / 50) σ̂_∞^2` (and simultaneously
     `σ̂_∞^2 ≤ (1 + κ) μ̂_0^2` for small `n`), Algorithm 1 selects `a = 50` and produces
     `σ̂_{a,ML}^2 < S_k^2`.
   - **Counterexample & verification (`GaussianMixtureApproxML.lean`)**:
     `Papers.arxiv_2412_17646.approxJointMLVar_lt_gmmAbsVariance_counterexample` constructs the
     witness `n = 4`, `x = ![99, 99, 101, 101]` (`μ̂_0 = 100`, `σ̂_∞^2 = 10001`, `S_k^2 = 1`,
     `κ(4) = exp(1/120) - 1 ≥ 1/120`, so `a = 50` and `σ̂_{a,ML}^2 = 500050 / 520002 < 1`), while
     `Papers.arxiv_2412_17646.approxJointMLVar_le_mul_gmmAbsVariance` proves that the upper bound
     `σ̂_{a,ML}^2 ≤ (1 + κ) S_k^2` holds unconditionally for all `n ≥ 3` and `x`.

## Source & Attribution

- **Title**: *Rate of Model Collapse in Recursive Training*
- **Author(s)**: Ananda Theertha Suresh, Andrew Thangaraj, Aditya Nanda Kishore Khandavally
- **Copyright**: Copyright © 2024 Ananda Theertha Suresh, Andrew Thangaraj, Aditya Nanda Kishore Khandavally (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17646 (`arXiv:2412.17646v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- All mathematical results, intermediate lemmas, algorithms, and proofs in the compiled source
  `arXiv:2412.17646v1` (`arxiv_submission.tex` / `content_arxiv.tex`) are formalized in
  `namespace Papers.arxiv_2412_17646` under standard Lean axioms.
- Empirical simulation figures and experimental plots from the paper (`Figures 1–12` and empirical
  Wikitext-2 / Zipfian / Monte Carlo simulation runs) are outside the scope of theorem proving and
  are not formalized as empirical data claims.
- Three statement discrepancies discovered in the compiled source (missing boundedness hypothesis
  `λ ≤ n` in Lemma `lem:upper_lambda`, an omitted minus sign in Corollary 2 of Appendix B.3, and
  the lower-bound scope of the fixed `a = 50` branch in Algorithm 1 relative to Lemma
  `lem:jointmlapprox`) are documented with compiling counterexamples and amended statements in
  `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2412.17646.lean` — Root export module importing all formalization leaves.
- `Papers/arxiv-2412.17646/RecursiveTraining.lean` — General recursive training Markov kernel and
  path law, martingale convergence of unbiased parameter functionals, and formal model-collapse
  definitions (Definition 1).
- `Papers/arxiv-2412.17646/IteratedExp.lean` — Iterated exponential sequence `gSeq`, two-sided
  exponential and harmonic bounds (`lem:a_bound`, `lem:poisson1`), squared-sum bound `≤ 3`, and
  binomial-exponential inductive step bounds (`lem:upper_lambda`, `lem:lower_lambda`).
- `Papers/arxiv-2412.17646/PoissonBernoulli.lean` — Poisson recursive training model (`thm:poisson`,
  martingale property, almost sure collapse, sample complexity), Bernoulli recursive training model
  (`th:discrete_main` including the tight `0.5` small-`p0` upper bound and `1 - p0` symmetry),
  absorption probabilities (`sec:bernoulliabsorption`), and intermediate-state bounds (`sec:seddick`).
- `Papers/arxiv-2412.17646/Gaussian.lean` — Gaussian recursive training model via Cochran's theorem,
  fractional chi-squared moments, Gurland's Gamma ratio inequality, Gamma tail bound, exponential
  collapse rate (`thm:Gaussian`), biased ML remark, union bound, almost sure collapse of `Σ_k` and
  convergence of `M_k`, and sample complexity.
- `Papers/arxiv-2412.17646/DiscreteMultinomial.lean` — Discrete distributions over finite alphabets
  under multinomial sampling (`sec:discrete_main`, Corollary 1 on `uniq_k`) and Poissonized
  sampling (`sec:poisson_discrete`, amended Corollary 2 and counterexample).
- `Papers/arxiv-2412.17646/GaussianMixtureML.lean` — Symmetric two-component Gaussian mixture model,
  sample statistics, log-likelihood stationary equations (`lem:gmmjointml`), and exact joint ML
  single-variable reduction (`lem:jointmlsolution`).
- `Papers/arxiv-2412.17646/GaussianMixtureApproxML.lean` — Approximate joint ML estimator, unique
  intersection characterization and variance sandwich bounds (`lem:jointmlapprox`), adaptive
  Algorithm 1 (`alg:approx`), and fixed `a = 50` lower-bound counterexample.
- `Papers/arxiv-2412.17646/GaussianMixtureCollapse.lean` — GMM recursive training Markov chain,
  energy martingale `M_k ^ 2 + Σ_k ^ 2`, symmetry reduction to `|N(μ, σ^2)|`, one-step contraction
  of `E[Σ_k]`, exponential collapse rate (`thm:gmm`), almost sure collapse `Σ_k → 0`, almost sure
  convergence of `M_k`, and sample complexity.
