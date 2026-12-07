# A Novel Approach to Graph Distinction Through GENEOs and Permutants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all mathematical definitions, propositions, theorems, and algorithmic procedures in Giovanni Bocchi, Massimo Ferri, and Patrizio Frosini, *"A novel approach to graph distinction through GENEOs and permutants"* (`arXiv:2406.08045v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Vertex-induced embedding requirement in the Subgraph Permutant (`def:SGP`, `eqn:SGP`, `sections/methods.tex:70` vs. `sections/methods.tex:83, 101`)**:
   - **Compiled statement**: Display equation `eqn:SGP` (`sections/methods.tex:70`) writes
     $$H^\varphi_\Lambda = \{h \in \mathcal{Y} \mid \forall \{w_i, w_j\} \in Y,\, \varphi(h(\{w_i, w_j\})) = 1 \iff \psi_0(\{w_i, w_j\}) = 1\},$$
     where $\mathcal{Y}$ is introduced on line 66 as the set of injective functions $h \colon Y \to X$, without explicitly displaying in `eqn:SGP` that $h$ must be induced by an injective vertex map $\iota \colon V_\Lambda \hookrightarrow V_\Gamma$. The prose immediately following `eqn:SGP` (`sections/methods.tex:83`) and the proof of Proposition `prop:SGPop` (`sections/methods.tex:101`, which states that for $|V_\Lambda| \ge 3$ each $h \in H^\varphi_\Lambda$ corresponds uniquely to a subgraph isomorphism) rely on $h$ being vertex-induced.
   - **Counterexample to the literal edge-map formula**: If `eqn:SGP` is read literally over all injective edge maps $h \colon Y \to X$, then for $\Lambda = K_3$ ($|V_\Lambda| = 3$, $|E_\Lambda| = 3$) and $\Gamma = K_{2,3}$ ($|V_\Gamma| = 5$, $|E_\Gamma| = 6$), we have $\hat{C} = 5!/2! = 60$ and $\Gamma$ contains no triangle ($|H^\varphi_\Lambda| = 0$), whereas there are $6 \times 5 \times 4 = 120 > 60$ injective maps from $E_\Lambda$ into $E_\Gamma$ (each preserving the adjacency indicator), violating the upper bound $|H^\varphi_\Lambda| \le \hat{C}$ (`sections/methods.tex:136`) and the non-expansiveness inequality in `prop:SGPop`. This counterexample is formalized in `literalEdgeMapPermutant_counterexample` (`Papers/arxiv-2406.08045/SubgraphPermutants.lean`).
   - **Formalization resolution**: Following `sections/methods.tex:83, 101`, `subgraphPermutant` (`Papers/arxiv-2406.08045/SubgraphPermutants.lean`) defines $H^\varphi_\Lambda$ as the image under `embToEdgeMap` of strict (induced-subgraph) embeddings $\iota \colon \Lambda \hookrightarrow_g \Gamma$.

2. **Terminology in Proposition `prop:SGPop` (`sections/methods.tex:114`)**:
   - Proposition `prop:SGPop` (`sections/methods.tex:114`) refers to $F_\Lambda$ as a *"linear GENEO"*. Because the domain $\Phi = \{0, 1\}^X$ is a subset of binary indicator functions rather than a real vector space (and $F_\Lambda$ depends nonlinearly on $\varphi$ through the permutant set $H^\varphi_\Lambda$), the formal statement in `subgraphGeneo_isGeneo` (`Papers/arxiv-2406.08045/SubgraphPermutants.lean`) establishes the exact GENEO axioms (`IsGeneo`: image in $\Psi = [0, 1]^Y$, $G$-invariance, and $L^\infty$ non-expansiveness).

## Source & Attribution

- **Title**: *A novel approach to graph distinction through GENEOs and permutants*
- **Author(s)**: Giovanni Bocchi, Massimo Ferri, Patrizio Frosini
- **Copyright**: Copyright © 2024 Giovanni Bocchi, Massimo Ferri, Patrizio Frosini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08045 (`arXiv:2406.08045v1`); DOI: https://doi.org/10.1038/s41598-025-90152-7; Sci Rep 15, 6259 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions (`def:geneo`, `def:genperm`, `def:natdist`, `def:SGP`, `def:diffop`), propositions (`prop:geneogenperm`, `prop:SGN`, `prop:SGPop`, difference-operator GENEO proposition, and Subgraph GENEO Network proposition), Theorem 1 (`thm:iso`), classification accuracy (`eqn:acc`), and Forward Selection (`alg:forw`) are formalized and proved in `Papers.arxiv_2406_08045` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical benchmark timings, random-graph sampling statistics, and experimental plots (`Figure 4`, `Figure 5`, `Table 1` in `sections/methods.tex:250-293` and `sections/results.tex`) are non-theorem experimental evaluations and are not claimed as formal theorems, while the underlying $r$-regular graph model, classification accuracy formula, greedy selection algorithm, and concrete $2$-regular graph distinction examples are formalized in `DifferenceNetwork.lean`.

## Module Map

- [`Papers/arxiv-2406.08045.lean`](Papers/arxiv_2406_08045/): Umbrella import module exporting all declarations in `Papers.arxiv_2406_08045`.
- [`Papers/arxiv-2406.08045/Defs.lean`](Papers/arxiv_2406_08045/Defs.lean):
  - `IsGeneo`: Group Equivariant Non-Expansive Operator (`def:geneo`).
  - `IsGeneo.id`, `IsGeneo.comp`, `supNormObserver_isGeneo`, `IsGeneo.finsetSup`: identity, composition, supremum-norm observer, and finite maximum closure of GENEOs.
  - `IsPermutant`: generalized permutant with respect to a group homomorphism (`def:genperm`).
  - `permutantOperator`, `permutantOperator_isGeneo`: GENEO induced by a non-empty permutant (`prop:geneogenperm`, `eqn:geneogenperm`).
  - `naturalPseudoDist` and metric-space properties (`def:natdist`, `eqn:natsdist`).
- [`Papers/arxiv-2406.08045/SubgraphPermutants.lean`](Papers/arxiv_2406_08045/SubgraphPermutants.lean):
  - `EdgeDomain`, `graphAdjacency`, `binaryGraphSpace`, `unitIntervalSpace`, `graphIsoGroup`: representation of simple graphs on `V` as `{0, 1}`-valued functions on off-diagonal vertex pairs.
  - `naturalPseudoDist_graphAdjacency_eq_zero_iff`, `naturalPseudoDist_graphAdjacency_eq_one_iff`: dichotomy `d_G(φ₁, φ₂) ∈ {0, 1}` characterizing graph isomorphism (`sections/methods.tex:54-59`).
  - `embToEdgeMap`, `subgraphPermutant`, `subgraphPermutant_isPermutant`: Subgraph Permutant `H^φ_Λ` induced by strict subgraph embeddings `Λ ↪g Γ` (`def:SGP`, `eqn:SGP`, `prop:SGN`).
  - `normConst`, `subgraphCountInComplete_mul_aut_card`, `subgraphPermutant_card_le`, `subgraphPermutant_card_eq_emb`: orbit-stabilizer identity `Ĉ = n_Λ |G_Λ| = N! / (N - k)!`, upper bound `|H^φ_Λ| ≤ Ĉ`, and bijection with `Λ ↪g Γ` for `|W| ≥ 3`.
  - `subgraphGeneo`, `subgraphGeneoWithConst`, `subgraphGeneo_isGeneo`, `subgraphGeneoWithConst_isGeneo`: Subgraph GENEO `F_Λ` (`prop:SGPop`, `eqn:SGPop`).
  - `literalEdgeMapPermutant_counterexample`: counterexample for the vertex-induced embedding clarification in `## Formalization Notes`.
- [`Papers/arxiv-2406.08045/DifferenceNetwork.lean`](Papers/arxiv_2406_08045/DifferenceNetwork.lean):
  - `PairEdgeDomain`, `pairFunc`, `binaryGraphPairSpace`: disjoint-sum representation of `Φ × Φ` with the max-norm under `Equiv.Perm V × Equiv.Perm V`.
  - `subgraphDiffOp`, `subgraphDiffOp_isGeneo`: difference operator `F^d_Λ` (`def:diffop`, `eqn:diffop`) and proof that it is a GENEO (`sections/methods.tex:157-207`).
  - `nonIsoScore`, `nonIsoScoreOp`, `nonIsoScoreOp_isGeneo`, `nonIsoScore_eq_of_edgeSet_nonempty`: subgraph non-isomorphism score `χ_Λ` (`sections/methods.tex:209`).
  - `nonIsoScoreVec`, `subgraphGeneoNetwork`, `subgraphGeneoNetworkOp`, `subgraphGeneoNetworkOp_isGeneo`: stacked score vector `χ_{1,...,p}` and aggregated GENEO `F_{1,...,p}` (`sections/methods.tex:213-228`).
  - `graph_iso_network_eq_zero`, `graph_not_iso_of_network_ne_zero`, `graph_iso_nonIsoScoreVec_eq_zero`, `graph_not_iso_of_nonIsoScoreVec_ne_zero`: Theorem 1 (`thm:iso`, `sections/methods.tex:232-242`).
  - `classificationAccuracy`, `classificationAccuracy_zero_false_positives`, `classificationAccuracy_mono`: classification accuracy (`eqn:acc`, `sections/methods.tex:262-265`), zero false positives, and monotonicity under adding patterns.
  - `forwardSelection`, `forwardSelection_subset`, `forwardSelection_nonempty`, `forwardSelection_locally_optimal`: greedy Forward Selection algorithm (`alg:forw`, `sections/methods.tex:270-280`) and termination optimality.
  - `twoTrianglesGraph`, `cycleSixGraph`, `twoTriangles_vs_cycleSix_distinguished`: concrete `2`-regular graphs (`2K_3` and `C_6`) distinguished by `Λ = K_3`.

## Paper Correspondence

| Source Reference (`arXiv:2406.08045v1`) | Lean Declaration(s) |
|:--- |:--- |
| Definition `def:geneo` (`sections/methods.tex:9-16`) | `IsGeneo` |
| Definition `def:genperm` (`sections/methods.tex:20-23`) | `IsPermutant` |
| Proposition `prop:geneogenperm`, `eqn:geneogenperm` (`sections/methods.tex:27-35`) | `permutantOperator`, `permutantOperator_isGeneo` |
| Definition `def:natdist`, `eqn:natsdist` (`sections/methods.tex:45-52`) | `naturalPseudoDist` |
| Isomorphism dichotomy `d_G ∈ {0, 1}` (`sections/methods.tex:54-59`) | `naturalPseudoDist_graphAdjacency_eq_zero_iff`, `naturalPseudoDist_graphAdjacency_eq_one_iff` |
| Definition `def:SGP`, `eqn:SGP` (`sections/methods.tex:65-72, 83`) | `embToEdgeMap`, `subgraphPermutant` |
| Proposition `prop:SGN` (`sections/methods.tex:74-81`) | `subgraphPermutant_isPermutant` |
| Orbit-stabilizer count `Ĉ = n_Λ \|G_Λ\|` (`sections/methods.tex:114, 145`) | `normConst`, `subgraphCountInComplete_mul_aut_card` |
| Proposition `prop:SGPop`, `eqn:SGPop` (`sections/methods.tex:107-145`) | `subgraphGeneo`, `subgraphGeneo_isGeneo`, `subgraphGeneoWithConst_isGeneo` |
| Definition `def:diffop`, `eqn:diffop` (`sections/methods.tex:150-155`) | `subgraphDiffOp` |
| Difference operator GENEO Proposition (`sections/methods.tex:157-207`) | `subgraphDiffOp_isGeneo` |
| Non-isomorphism score `χ_Λ` (`sections/methods.tex:209`) | `nonIsoScore`, `nonIsoScore_eq_of_edgeSet_nonempty` |
| Subgraph GENEO Network Proposition (`sections/methods.tex:220-228`) | `subgraphGeneoNetwork`, `subgraphGeneoNetworkOp_isGeneo` |
| Theorem `thm:iso` (`sections/methods.tex:232-242`) | `graph_iso_network_eq_zero`, `graph_not_iso_of_network_ne_zero` |
| Accuracy `eqn:acc` (`sections/methods.tex:262-265`) | `classificationAccuracy`, `classificationAccuracy_zero_false_positives` |
| Forward Selection `alg:forw` (`sections/methods.tex:270-280`) | `forwardSelection`, `forwardSelection_locally_optimal` |
