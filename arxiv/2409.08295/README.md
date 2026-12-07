# Higher-Order Definition of Causality by Optimally Conditioned Transfer Entropy (`arXiv:2409.08295v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Higher order definition of causality by optimally conditioned transfer entropy*
- **Author(s)**: Jakub Kořenek, Pavel Sanda, Jaroslav Hlinka
- **Copyright**: Copyright © 2025 Jakub Kořenek, Pavel Sanda, Jaroslav Hlinka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08295 (`arXiv:2409.08295v2`); DOI: https://doi.org/10.1103/PhysRevE.111.L042302; Phys. Rev. E 111, L042302 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization translates into Lean 4 (`v4.36.0`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all mathematical definitions, structural propositions, and analytical examples in Kořenek, Sanda, and Hlinka (`arXiv:2409.08295v2`, `Phys. Rev. E` 111, L042302, 2025):

- **Optimally Conditioned Transfer Entropy (OCTE) & Directed Causal Hypergraphs** (`main.tex` lines 106, 124–134, 188–201):
  Given candidate source variables $\mathbf{X} = \{X_1, \ldots, X_n\}$ and target $Y$ on a probability space, a subset $\mathbf{X}_I \subseteq \mathbf{X}$ has an unaccountable causal effect on $Y$ iff $I(\mathbf{X}_I; Y \mid \mathbf{X}_S) > 0$ for every conditioning subset $S \subseteq \{1, \ldots, n\} \setminus I$, equivalently iff
  $$\mathrm{OCTE}_{\mathbf{X}_I \to Y} = \min_{S \subseteq \{1, \ldots, n\} \setminus I} I(\mathbf{X}_I; Y \mid \mathbf{X}_S) > 0.$$
  This defines both the full directed causal hypergraph $(V, E)$ and its minimal (irreducible) higher-order subhypergraph.
- **Structural Properties, Partial Information Decomposition & Interventional Causality** (`main.tex` lines 152, 203–210, 278–286, 350–352):
  - Upper bounds $\mathrm{OCTE}_{\mathbf{X}_I \to Y} \le \mathrm{TE}_{\mathbf{X}_I \to Y}$ and $\mathrm{OCTE}_{\mathbf{X}_I \to Y} \le I(\mathbf{X}_I; Y)$.
  - Conditional mutual information chain rule and monotonicity $\mathbf{X}_I \subseteq \mathbf{X}_J \implies \mathrm{OCTE}_{\mathbf{X}_I \to Y} \le \mathrm{OCTE}_{\mathbf{X}_J \to Y}$, guaranteeing upward closure of causal sets and existence of minimal causal sets.
  - Markov-chain mediation filtering ($I(\mathbf{X}_I; Y \mid X_m) = 0 \implies \mathrm{OCTE}_{\mathbf{X}_I \to Y} = 0$) and exact characterization of additive single-cause systems $Y = X_1 + \mathcal{E}_Y$.
  - Construction of three-variable Williams–Beer partial information decomposition $(U_1, U_2, R, S)$ from univariate OCTE values, together with a proof that naively setting synergy to $\mathrm{OCTE}_{\{X_1, X_2\} \to Y}$ violates the total-information identity whenever $I(X_1; Y) > 0$ or $I(X_2; Y) > 0$.
  - Higher-order interventional direct causal effect across all fixed conditioning subsets $\mathbf{S} \subseteq \mathbf{X} \setminus \mathbf{X}_I$, separating $\{X_1, X_2\}$ from singletons in $Y = \mathrm{XOR}(X_1, X_2)$.
- **Canonical Analytical Systems** (`main.tex` lines 103–108, 140–187, 216–276):
  - Binary and $k$-ary uniform Bernoulli parity systems, where every proper source subset has zero mutual information and zero OCTE while pairwise transfer entropy is $1\text{ bit}$ ($\log 2\text{ nats}$) and the full source set is the unique minimal causal hyperedge.
  - Asymmetric Bernoulli XOR family and all three parameter regimes of Table I: $p_A$ ($\mathrm{Be}(0.5), \mathrm{Be}(0.5)$), $p_B$ ($\mathrm{Be}(0.5), \mathrm{Be}(0.8)$), and $p_C$ ($\mathrm{Be}(0.7), \mathrm{Be}(0.8)$), with closed-form `Real.binEntropy` expressions and certified rational bounds matching the reported bit values.
  - Multi-variable hybrid XOR and mediator system (`\label{eq:XORsAndIndir}`, $2 \le p < n$), proving $I(X_1; Y) > 0$, $\mathrm{TE}_{X_1 \to Y} > 0$, $I(X_1; Y \mid \{X_{p+1}, \ldots, X_n\}) = 0$, $I(X_1; Y \mid S) > 0$ for every other subset $S \subseteq \mathbf{X} \setminus \{X_1\}$, $\mathrm{OCTE}_{\{X_1\} \to Y} = 0$, and positive OCTE for every XOR pair $\{X_1, X_k\}$ ($2 \le k \le p$) and mediator $\{X_m\}$ ($p+1 \le m \le n$).

*Scope note on Section IV*: The numerical simulation outputs in Section IV (`0.46`, `0.56`, `0.04` bits) arise from empirical biophysical NEURON simulations of the Gidon et al. (2020) compartmental model rather than mathematical theorems; the underlying Markov-chain mediation mechanism $(X_1, X_2) \to \tilde{Y} \to \tilde{Z}$ is formalized structurally in `CausalTheory.lean`.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2409_08295.lean` | Umbrella module re-exporting all formalization components. |
| `Papers/arxiv_2409_08295/Defs.lean` | Definitions of `multivariateTE`, `pairwiseTE`, `octe`, `HasCausalEffect`, `IsMinimalCausalSet`, `DirectedHypergraph`, `octeReal`, `octeBits`, `octePID`, `WilliamsBeerPID`, and `HasInterventionalDirectCausalEffect`. |
| `Papers/arxiv_2409_08295/CausalTheory.lean` | General theorems on OCTE bounds, monotonicity, minimal causal hyperedges, mediation filtering, single-cause systems, Williams–Beer PID, and interventional causality. |
| `Papers/arxiv_2409_08295/BernoulliXOR.lean` | Uniform $k$-ary parity theorems and closed-form / certified numerical analysis of the asymmetric Bernoulli XOR family (Table I). |
| `Papers/arxiv_2409_08295/XORsAndIndirect.lean` | Complete characterization of conditional mutual information and OCTE in the $n$-variable hybrid XOR + indirect mediator system. |
