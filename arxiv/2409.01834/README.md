# Nonlinear PageRank Problem for Local Graph Partitioning (`arXiv:2409.01834`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Costy Kodsi and Dimosthenis Pasadakis, *Nonlinear PageRank Problem for Local Graph Partitioning* (`arXiv:2409.01834`), carried out unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Mutual Inconsistency of Reference-Set Conditions in Proposition 4.5 (`npr.tex:181–277`)

- **Source location**: `npr.tex`, Section 4, Proposition 4.5, lines 181–202 (`arXiv:2409.01834`).
- **Note**: Proposition 4.5 considers a simple, connected, unweighted graph $\mathcal{G} = (\mathcal{V}, \mathcal{E}, w)$ with $\mathcal{E} \neq \emptyset$ and asks for a proper subset $\mathcal{F} \subsetneq \mathcal{V}$ containing the starting vertex $s$ such that simultaneously:
  1. $|\partial(\mathcal{F})|$ is a maximum (among subsets of $\mathcal{V}$), and
  2. no edge of $\partial(\mathcal{F})$ includes $s$.

  On every simple connected graph with $\mathcal{E} \neq \emptyset$, these two conditions are mutually inconsistent: since $\mathcal{G}$ is connected and has at least one edge, $\deg(s) \geq 1$. When $s \in \mathcal{F}$ and no boundary edge in $\partial(\mathcal{F})$ is incident to $s$, all neighbors of $s$ belong to $\mathcal{F}$, so removing $s$ from $\mathcal{F}$ preserves every edge of $\partial(\mathcal{F})$ while adding all $\deg(s)$ edges incident to $s$:
  $$|\partial(\mathcal{F} \setminus \{s\})| = |\partial(\mathcal{F})| + \deg(s) > |\partial(\mathcal{F})|.$$
  In addition, line 188 writes $(B x^0)(v) + \zeta \leq 1$ for $v \in \mathcal{V}$, whereas $B x^0 \in \mathbb{R}^{|\mathcal{E}|}$ is indexed by edges and the proof (lines 205 and 263) uses $((B x^0)_e)^2 + \zeta < 1$ on edges $e \in \mathcal{E}$ together with the comparison bound $|\partial(\mathcal{S}_*^\epsilon)| \leq |\partial(\mathcal{F})|$.
- **Formal counterexample**:
  - `Papers.arxiv_2409_01834.card_edgeBoundary_erase_start_eq` and `Papers.arxiv_2409_01834.not_max_card_edgeBoundary_of_not_incident` in `Papers/arxiv_2409_01834/PerturbedConductance.lean` prove the cut-size identity and general impossibility for every connected graph with $\mathcal{E} \neq \emptyset$.
  - `Papers.arxiv_2409_01834.counterexample_prop4_5_fin_three` instantiates this on the 3-vertex path graph $P_3$ (`SimpleGraph (Fin 3)` with edges $\{0, 1\}$ and $\{1, 2\}$ and starting vertex $s = 0$), showing that the only proper subset $\mathcal{F}$ containing $0$ whose boundary avoids $0$ is $\mathcal{F} = \{0, 1\}$ with $|\partial(\mathcal{F})| = 1 < 2 = |\partial(\{0, 2\})|$, whereas replacing maximality with $|\partial(\mathcal{S}_*^\epsilon)| \leq |\partial(\mathcal{F})|$ makes all hypotheses jointly satisfiable.
- **Formalized statement**: `Papers.arxiv_2409_01834.perturbed_npr_conductance_lt` (and its small-$\epsilon$ corollary `Papers.arxiv_2409_01834.perturbed_npr_conductance_lt_of_small_eps`) replaces the global cut-maximality assumption on $\mathcal{F}$ with the inequality $|\partial(\mathcal{S}_*^\epsilon)| \leq |\partial(\mathcal{F})|$ used in `npr.tex:263` and assumes $((B x^0)_e)^2 + \zeta < 1$ for every edge $e \in \mathcal{E}$, recovering the conductance inequality $\Phi(\mathcal{S}_*^\epsilon) < \frac{1}{\varepsilon (1 + \sigma)^2} \Phi(\mathcal{F})$.

## Source & Attribution

- **Title**: *Nonlinear PageRank Problem for Local Graph Partitioning*
- **Author(s)**: Costy Kodsi, Dimosthenis Pasadakis
- **Copyright**: Copyright © 2025 Costy Kodsi, Dimosthenis Pasadakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01834 (`arXiv:2409.01834v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, propositions, corollaries, and proof arguments across Sections 2–6 of `arXiv:2409.01834`, stated on canonical `SimpleGraph`, `ElectricalNetwork.ResistorNetwork`, `Matrix`, and `EuclideanSpace` carriers:

- **Section 2 (`prelim.tex`)** — `Papers/arxiv_2409_01834/GraphConductance.lean` and `Papers/arxiv_2409_01834/Preliminaries.lean`: weighted graphs, vertex degrees, subset volume, edge boundary, cut weight, conductance (`Φ(S)`), nonincreasing vertex orderings, sweep sets, and unconditional existence of minimum-conductance sweep sets; adjacency, degree, random-walk transition, oriented incidence (`B`), and diagonal edge-weight (`C`) matrices; `L = D - A = Bᵀ C B`; rank `n - 1` for `B` (Proposition 2.1) and `L` (Proposition 2.2); full-column-rank pseudoinverse formula `Y⁺ = (Yᵀ Y)⁻¹ Yᵀ` and idempotent projector identity `(Y⁺ Y)⁺ = Y⁺ Y` (Proposition 2.3).
- **Section 3 (`pr.tex`)** — `Papers/arxiv_2409_01834/PageRank.lean`: equivalence of the eigenvector PageRank problem (eigenvector PageRank formulation), `(I - α Pᵀ) x = (1 - α) r`, and `(β I + L D⁻¹) x = β r` (linear PageRank system) with `β = (1 - α) / α`; invertibility and entrywise nonnegativity of `T⁻¹` (Proposition 3.1) via strict diagonal dominance; strict componentwise upper bound `x(v) < 1` and unit mass `∑ v, x(v) = 1` (Proposition 3.2); complement cut-weight bound `x[Fᶜ] < w(∂(F)) / β` (Proposition 3.3).
- **Section 4 (`npr.tex`)** — `Papers/arxiv_2409_01834/NonlinearPageRank.lean` and `Papers/arxiv_2409_01834/PerturbedConductance.lean`: Fréchet and partial derivatives of `‖B x‖_p^p` for `p ∈ (1, ∞)` (Proposition 4.1); regularized Nonlinear PageRank operator `T B⁺ (((B x)^∘2 + ζ q)^∘((p - 2)/2) ⊙ B x)`; incidence pseudoinverse projector `I - B⁺ B = (1 / n) Q` (Proposition 4.2); exact `p = 2` minimal Euclidean least-squares solution `x₀ = c - (1 / n) q` (Proposition 4.3); second-order perturbation expansion `x(ε) = x₀ + ε x₁ + O(ε²)` (Proposition 4.4 and the Perturbed Nonlinear PageRank equation); perturbed projector kernel/rank, closed-form pseudoinverse, and the repaired conductance comparison bound for Proposition 4.5 (`npr.tex:181`, see `## Formalization Notes`).
- **Sections 5 & 6 (`numerics.tex`, `exp.tex`)** — `Papers/arxiv_2409_01834/LevenbergMarquardt.lean`: least-squares merit function `ψ(x) = (1/2) ‖g(x)‖₂²` (nonlinear system of equations and merit-minimization formulation); Jacobian `J(x) = -T B⁺ K(x) B` (Proposition 5.1) and merit gradient `∇ψ(x) = J(x)ᵀ g(x)`; `C¹` smoothness and local Lipschitz continuity of `J` (Corollary 1); kernel `ker J(x) = ker B` and rank `n - 1` (Corollary 2); symmetry and positive definiteness of `H = Jᵀ J + λ I` (Proposition 5.2); quadratic model minimizer `x_t = x_c - H_c⁻¹ J(x_c)ᵀ g(x_c)` (trial-step equation) and nonnegativity of predicted reduction; full column rank `n - 1` of the column-reduced Jacobian `J̃` and positive definiteness of `H̃_c` for all `λ_c ≥ 0`; balanced `F`-score (balanced `F`-score definition) bounds and experimental edge-weight positivity.

## Module Index

- [`Papers/arxiv_2409_01834.lean`](Papers/arxiv_2409_01834/) — root module exporting all formalization files in `namespace Papers.arxiv_2409_01834`.
- [`Papers/arxiv_2409_01834/GraphConductance.lean`](Papers/arxiv_2409_01834/GraphConductance.lean) — weighted graphs, conductance, and sweep-cut partitions.
- [`Papers/arxiv_2409_01834/Preliminaries.lean`](Papers/arxiv_2409_01834/Preliminaries.lean) — graph matrices, incidence/Laplacian rank, and Moore–Penrose identities.
- [`Papers/arxiv_2409_01834/PageRank.lean`](Papers/arxiv_2409_01834/PageRank.lean) — linear PageRank formulations, `T⁻¹ ≥ 0`, and cut-weight bounds.
- [`Papers/arxiv_2409_01834/NonlinearPageRank.lean`](Papers/arxiv_2409_01834/NonlinearPageRank.lean) — `p`-norm gradient, `p = 2` equivalence, and perturbation expansion.
- [`Papers/arxiv_2409_01834/PerturbedConductance.lean`](Papers/arxiv_2409_01834/PerturbedConductance.lean) — amended Proposition 4.5 conductance bound and `P₃` counterexample.
- [`Papers/arxiv_2409_01834/LevenbergMarquardt.lean`](Papers/arxiv_2409_01834/LevenbergMarquardt.lean) — Levenberg–Marquardt derivatives, rank analysis, reduced Jacobian, and `F`-score.
- `## Formalization Notes` — source discrepancies documented with formal counterexamples and amended statements.
