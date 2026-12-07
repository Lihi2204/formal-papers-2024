# Convergence of Nonmonotone Proximal Gradient Methods under the Kurdyka–Łojasiewicz Property without a Global Lipschitz Assumption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Christian Kanzow and Leo Lehmann's preprint
`arXiv:2411.12376` (`convergence_theory_nonmonotone_prox_gradient2.tex`, dated
November 18, 2024; source metadata does not record a separate `vN` revision tag).

## Formalization Notes

Source analyzed: `convergence_theory_nonmonotone_prox_gradient2.tex`
(compiled body ending at line 1349 `\end{document}`, dated November 18, 2024; source metadata
records `arXiv:2411.12376` without a separate `vN` revision tag). All commented draft remarks in
the `.tex` source are outside the compiled paper and are not cited here.

### 1. Boundary Condition `β ≤ 1` in Lemma 2.2 (`Lem:Aragon` (a))

- **Source location**: `convergence_theory_nonmonotone_prox_gradient2.tex`, lines 442–460
  (Lemma 2.2, label `Lem:Aragon`, citing Lemma 1 of Aragón Artacho et al., 2018).
- **Note**: Part (a) assumes only `β > 0` and `α ∈ (0, 1]`, and concludes that
  `{s_k}` converges linearly to `0` with rate `1 - 1 / β`. Under the paper's own definition of
  Q-linear convergence (lines 320–326), a linear rate constant must lie in `(0, 1)`. When
  `0 < β ≤ 1`, one instead has `1 - 1 / β ≤ 0 ∉ (0, 1)`, and any non-negative decreasing sequence
  satisfying `s_k ^ α ≤ β (s_k - s_{k+1})` and `s_k ≤ 1` hits `0` in finitely many steps rather than
  satisfying `s_{k+1} ≤ c s_k` with `c ∈ (0, 1)`.
- **Lean counterexample**: `Papers.arxiv_2411_12376.not_lemma_aragon_part_a_unrestricted` in
  [Definitions.lean](Papers/arxiv_2411_12376/Definitions.lean), taking `s 0 = 4`, `s (k + 1) = 0`, `α = 1 / 2`, and
  `β = 1 / 2`.
- **Amended formalization**:
  - `Papers.arxiv_2411_12376.lemma_aragon_part_a_of_one_lt` (`1 < β` yields
    `Optimization.ConvergesQLinearlyTo s 0 (1 - 1 / β)` with `1 - 1 / β ∈ (0, 1)`).
  - `Papers.arxiv_2411_12376.lemma_aragon_part_a_of_le_one` (`β ≤ 1` yields finite termination
    `∃ k₀, ∀ k ≥ k₀, s k = 0`).
  - Downstream in `RatesAndExamples.lean` (`rVal_aragon_recursion`), the paper's constant `β`
    explicitly satisfies `1 < β` because `p_min ∈ (0, 1]` and `σ > 0`, so only the `1 < β` branch
    occurs in `convergenceRate_part_a`.

### 2. Strict `ε > 0` Incompatible with Infinite Sequences Having Cluster Points

- **Source location**: `convergence_theory_nonmonotone_prox_gradient2.tex`, lines 544–575
  (Algorithm 3.2, label `Alg:NonmonotoneProxPoint`, and the following paragraph).
- **Note**: Line 1 of Algorithm 3.2 (`Alg:NonmonotoneProxPoint`) requires `ε > 0`,
  while the convergence theory assumes the practical stopping test on line 5,
  `‖(1 / γ_k) (x^{k+1} - x^k) - f'(x^{k+1}) + f'(x^k)‖ ≤ ε`, never holds so that the algorithm
  generates an infinite sequence `{x^k}`. However, under Assumption 3.1 (`genas`), if
  `0 < ε` and `{x^k}` admits any accumulation point `x^*`, then Lemma 3.3 (`Lem:KnownProperties`)
  (d) yields `‖x^{k+1} - x^k‖ → 0`, Lemma 4.1 (`lemma:bs`) bounds `γ_k ≥ γ_lb > 0`
  near `x^*`, and local Lipschitz continuity of `f'` bounds `‖f'(x^{k+1}) - f'(x^k)‖` on a compact
  ball around `x^*`. Along a subsequence converging to `x^*`, the line-5 residual therefore tends to
  `0` and eventually drops at or below `ε`, contradicting non-termination.
- **Lean counterexample**:
  `Papers.arxiv_2411_12376.not_isNonmonotoneProxGradSeq_of_eps_pos_of_mapClusterPt` in
  [BasicProperties.lean](Papers/arxiv_2411_12376/BasicProperties.lean), showing under `IsStandingAssumption` that `0 < prm.eps`
  and `MapClusterPt xStar atTop tr.x` jointly imply `False`.
- **Amended formalization**: `Papers.arxiv_2411_12376.IsNonmonotoneProxGradParams` in
  [Definitions.lean](Papers/arxiv_2411_12376/Definitions.lean) relaxes `0 < prm.eps` to `0 ≤ prm.eps`, allowing `ε = 0`
  for the infinite-sequence convergence theory (as exercised by both 2D constrained witnesses in
  [Witnesses.lean](Papers/arxiv_2411_12376/Witnesses.lean)). Notice that when `tr.x` has no cluster points, `0 < prm.eps` is
  still possible for infinite traces (see `not_genProjGrad_bounded_below_of_locallyLipschitz_and_kl`
  with `prm.eps = 1 / 2`).

### 3. Missing Hypotheses in Example 4.7 (`Ex:GenProjGrad`)

- **Source location**: `convergence_theory_nonmonotone_prox_gradient2.tex`, lines 1288–1316
  (Example 4.7, label `Ex:GenProjGrad`, specifically lines 1307–1310).
- **Note**: Example 4.7 (`Ex:GenProjGrad`) states that for a nonempty closed set
  `S ⊆ X` and a `C¹` function `f`, if `f` satisfies Assumption 3.1 (`genas` (c), `f'` locally
  Lipschitz), and in particular if `f` further satisfies the Kurdyka–Łojasiewicz property, then the
  paper's convergence results apply to the constrained problem `f + δ_S`. Two hypotheses are needed:
  1. Assumption 3.1 (`genas` (a), `f` bounded below on `S`) is omitted from the example text:
     without it, `(f = id, S = Set.univ)` on `ℝ` satisfies all stated assumptions (`f` is `C¹` with
     globally Lipschitz derivative, satisfies the KL property everywhere, and `S` is nonempty and
     closed), yet Algorithm 3.2 (`Alg:NonmonotoneProxPoint`) with `prm.eps = 1 / 2 > 0`, `γ_k = 1`,
     and `p_k = 1` produces the divergent trace `x^k = -k`, `R_k = -k → -∞` with no cluster point.
  2. The KL property must hold for the composite function `ψ = f + δ_S` at `x^*`, not merely for the
     smooth objective `f` alone: even when `IsStandingAssumption f (charIndicator S)` holds in full
     and `f` has the KL property everywhere, `f + δ_S` can fail `HasKLPropertyAt` at an M-stationary
     cluster point `x^* ∈ S`.
- **Lean counterexamples**: in [RatesAndExamples.lean](Papers/arxiv_2411_12376/RatesAndExamples.lean),
  - `Papers.arxiv_2411_12376.not_genProjGrad_bounded_below_of_locallyLipschitz_and_kl`
    (witnessing `(f = id, S = Set.univ, prm.eps = 1 / 2, x^k = -k)`).
  - `Papers.arxiv_2411_12376.not_hasKLPropertyAt_compositeObj_of_hasKLPropertyAt_smooth`
    (witnessing `(f = id, S = {0} ∪ {1 / (n + 1) | n : ℕ}, x^* = 0)`, where `0 ∈ ∂(f + δ_S)(x_n)`
    at every isolated point `x_n = 1 / (n + 1)` arbitrarily close to `0`).
- **Amended formalization**: `Papers.arxiv_2411_12376.generalizedProjGrad_globConv`,
  `Papers.arxiv_2411_12376.generalizedProjGrad_convergence`, and
  `Papers.arxiv_2411_12376.generalizedProjGrad_convergenceRate` in
  [RatesAndExamples.lean](Papers/arxiv_2411_12376/RatesAndExamples.lean), explicitly assuming `∃ cLb, ∀ x ∈ S, cLb ≤ f x`
  and placing `HasKLPropertyAt` / `HasKLDesingularizerAt` on
  `compositeObj f (VariationalAnalysis.charIndicator S)`.

## Source & Attribution

- **Title**: *Convergence of Nonmonotone Proximal Gradient Methods under the Kurdyka-Lojasiewicz Property without a Global Lipschitz Assumption*
- **Author(s)**: Christian Kanzow, Leo Lehmann
- **Copyright**: Copyright © 2024 Christian Kanzow, Leo Lehmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12376 (`arXiv:2411.12376v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, formal counterexamples, and concrete witnesses in
`Papers/arxiv_2411_12376/` are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Every formalizable mathematical definition, assumption, algorithm specification,
lemma, theorem, and example in the compiled preprint (Sections 2–4, stopping at
`\end{document}` and excluding commented draft remarks) is formalized over
finite-dimensional real Hilbert spaces (`InnerProductSpace ℝ X`, with
`CompleteSpace X` for variational calculus and `FiniteDimensional ℝ X` where
local compactness of closed balls is used). Three mathematical discrepancies in
the preprint are documented with compiling Lean counterexamples and sharp
amended formulations in `## Formalization Notes`:

1. **Aragón Artacho et al. (2018) recursion lemma (Lemma 2.2, `Lem:Aragon` (a))**:
   split into `1 < β` (Q-linear convergence at rate `1 - 1 / β ∈ (0, 1)`) and
   `β ≤ 1` (finite termination at `0`).
2. **Non-termination stopping tolerance (Algorithm 3.2, `Alg:NonmonotoneProxPoint`)**:
   relaxed from `ε > 0` to `0 ≤ ε` (`IsNonmonotoneProxGradParams`) for the
   infinite-sequence convergence theory, since `0 < ε` precludes infinite
   traces with cluster points under Assumption 3.1 (`genas`).
3. **Generalized nonmonotone projected gradient method (Example 4.7, `Ex:GenProjGrad`)**:
   repaired by reinstating boundedness from below of `f` on `S` (Assumption 3.1,
   `genas` (a)) and placing the Kurdyka–Łojasiewicz property on the
   composite objective `ψ = f + δ_S` rather than on `f` alone.

## Module Structure and Source Mapping

| Module | Preprint correspondence | Key contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2411_12376.lean](Papers/arxiv_2411_12376/) | Full paper umbrella | Re-exports all modules of the formalization |
| [Definitions.lean](Papers/arxiv_2411_12376/Definitions.lean) | Sections 1–3 (`Eq:ComOpt`, `Sec:Background`, `def:klproperty`, `Lem:Aragon`, `genas`, `Alg:NonmonotoneProxPoint`) | Q-/R-linear convergence (`IsRootTestRLin`, root-test equivalence), M-stationarity, composite sum rule (`eq:sumrule`), KL desingularizers and power-law desingularizers, Aragón recursion disproof and repaired branches, `IsCompositeProblem`, `IsStandingAssumption`, `ProxGradParams`, `ProxGradTrace`, `IsNonmonotoneProxGradParams`, `IsNonmonotoneProxGradSeq` |
| [BasicProperties.lean](Papers/arxiv_2411_12376/BasicProperties.lean) | Sections 3–4 (`Eq:k-subproblem`, `Eq:ProxIteration`, `Lem:KnownProperties`, `lemma:bs`, `Thm:GlobConv`) | Subproblem/prox equivalence, compact Lipschitz characterization, prox-boundedness threshold `⊤`, nonemptiness and quantitative step bounds, Lemma 3.3 (`Lem:KnownProperties` (a)–(d)), Lemma 4.1 (`lemma:bs`) stepsize lower bound on balls, `ε > 0` infinite-cluster impossibility, and Theorem 3.4 (`Thm:GlobConv`) |
| [Convergence.lean](Papers/arxiv_2411_12376/Convergence.lean) | Section 4 (`Lem:alpha`, `distbound`, `lemma:lemmaxi`, `thm:convergence`) | Auxiliary window indices and energy increments, localization radius (`Lem:alpha`), subgradient norm bound (`distbound`), block-sum KL recursion (`lemma:lemmaxi`), and full-sequence convergence (`convergence_of_hasKLPropertyAt`, `convergence_of_subseq_hasKLPropertyAt`) |
| [RatesAndExamples.lean](Papers/arxiv_2411_12376/RatesAndExamples.lean) | Section 4 (`thm:convergencerate`, `Ex:GenProjGrad`) | Power-law KL convergence rates for both linear (`κ ∈ [1/2, 1)`) and polynomial (`κ ∈ (0, 1/2)`) regimes, indicator/projection characterization via `nearestPts`, repaired projected-gradient theorems, and Note 3 counterexamples |
| [Witnesses.lean](Papers/arxiv_2411_12376/Witnesses.lean) | Intended-domain witnesses (`Ex:GenProjGrad`, `thm:convergencerate`) | Nondegenerate constrained `ℝ²` non-globally-Lipschitz realizations (`‖x‖⁴ / 4 + ‖x‖² / 2` with `κ = 1 / 2` and `‖x‖⁴ / 4` with `κ = 1 / 4` over the nonnegative quadrant cone) exercising both convergence-rate regimes |
