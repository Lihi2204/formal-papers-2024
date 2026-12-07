# Excluding a Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2405.04617` in `namespace Papers.arxiv_2405_04617`.

## Source & Attribution

- **Title**: *Excluding a Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth*
- **Author(s)**: Tara Abrishami, Marcin Briański, Jadwiga Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak
- **Copyright**: Copyright © 2025 Tara Abrishami, Marcin Briański, Jadwiga Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04617 (`arXiv:2405.04617v2`); DOI: https://doi.org/10.1137/24m1659960; *SIAM Journal on Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, auxiliary lemmas, internal claims, main theorems, corollaries, introductory structural consequences, and open-problem equivalences from `arXiv:2405.04617`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on Mathlib `SimpleGraph` carriers:

1. **Bounded tree-independence number when excluding a biclique (`thm:biclique`)**: For all positive integers $\mu$ and $t$, every finite induced-$K_{t,t}$-free graph $G$ with $\mathrm{tree}\text{-}\mu(G) \le \mu$ satisfies $\mathrm{tree}\text{-}\alpha(G) < \mathsf{K}(\mu, t)$, confirming Conjecture 8.2 of Lima et al. (`treeAlpha_lt_bicliqueTreeAlphaBound`, `exists_bound_treeAlpha_lt_of_bicliqueFree`).
2. **Functional equivalence in hereditary classes (`cor:funcEquiv`)**: In any hereditary graph class $\mathcal{G}$, the parameters $\mathrm{tree}\text{-}\alpha$ and $\mathrm{tree}\text{-}\mu$ are functionally equivalent if and only if $\mathcal{G}$ does not contain all complete bipartite graphs (`areFunctionallyEquivalentOn_treeAlpha_treeMu_iff`).
3. **$\chi$-boundedness under bounded induced matching treewidth (`thm:chibdd`)**: Every graph class of bounded induced matching treewidth is $\chi$-bounded (`isChiBoundedClass_of_hasBoundedTreeMuClass`), backed by an explicit recursive $\chi$-binding bound $\chi(G) \le f(\mu, \omega)$ whenever $\mathrm{tree}\text{-}\mu(G) \le \mu$ and $\omega(G) \le \omega$ (`chromaticNumber_le_treeMuChiBound`), confirming Conjecture 8.3 of Lima et al.
4. **Auxiliary Ramsey lemmas, layerings, and $t$-obstructions**:
   - Multicolor Ramsey extraction of induced $K_{t,t}$ or induced matchings in bipartite graphs (`lem:extract-induced-matching`) and simultaneous large independent-set extraction in $K_{t,t}$-free graphs (`lem:extract-independent-set`).
   - Graph layerings and parity product coloring $\chi(G) \le 2 \max_{0 \le i \le t} \chi(G[L_i])$ (`lem:layering`).
   - Complete bipartite evaluations $\mathrm{tree}\text{-}\alpha(K_{t,t}) = t$ and $\mathrm{tree}\text{-}\mu(K_{t,t}) = 1$ ($t \ge 1$), chordal characterization $\mathrm{tree}\text{-}\alpha(G) \le 1$, subgraph-$K_{t,t}$-free treewidth bounds, $t$-obstructions satisfying $\mathrm{tree}\text{-}\mu(G) \ge t$, and reductions among Open Problems 5.1, 5.2, and 5.3.

No external megatheorems or conditional hypotheses are used, and no mathematical discrepancies were found in the source (`## Formalization Notes` is `None.`).

## Module Structure

| Module | Source Sections | Principal Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2405_04617.Preliminaries` | §1 (`intro.tex`), §2 (`prelim.tex`), §5 (`open.tex`) | Neighborhoods $N_G[v], N_G[X], N_G(X)$; König's identity $\nu(G) = \lvert V(G)\rvert - \alpha(G)$; touching induced matchings, $\alpha(\mathcal{T})$, $\mu(\mathcal{T})$, $\mathrm{tree}\text{-}\alpha(G)$, and $\mathrm{tree}\text{-}\mu(G)$ (with arbitrary-index-tree lower bounds via finite-subtree pruning); $\mathrm{tree}\text{-}\mu(G) \le \mathrm{tree}\text{-}\alpha(G)$; chordal characterization; $\mathrm{tree}\text{-}\alpha(K_{t,t}) = t$ and $\mathrm{tree}\text{-}\mu(K_{t,t}) = 1$; graph-class predicates; $t$-obstructions with $\mathrm{tree}\text{-}\mu(G) \ge t$ and canonical realizations. |
| `Papers.arxiv_2405_04617.RamseyLemmas` | §3 (`ramsey.tex`), §4 (`chibdd.tex` l. 117) | Multicolor clique Ramsey lower bounds; threshold $\mathsf{M}(s, t) = \mathsf{R}(2t, 2t, s + 1)$ and `lem:extract-induced-matching`; threshold $\mathsf{N}(s, t, m)$ and `lem:extract-independent-set`. |
| `Papers.arxiv_2405_04617.BicliqueFree` | §1 (`intro.tex`), §3 (`bicliques.tex`), §5 (`open.tex`) | Light/heavy vertices; Claims 3.3–3.7 (`clm:max-ind-set-helper`, `clm:light`, `clm:heavy`, `clm:treedec`, `clm:treealpha`) and leaf-modified tree decomposition; Theorem 1.1 (`thm:biclique`); Corollary 1.2 (`cor:funcEquiv`); treewidth and polynomial $\chi$-boundedness consequences; equivalences among `prob:simw-biclique`, `prob:simw-biclique-2`, and `prob:simw-corona`; non-chordal joint witness on $C_5$. |
| `Papers.arxiv_2405_04617.ChiBounded` | §1 (`intro.tex`), §4 (`chibdd.tex`) | `IsLayering` and Lemma 4.1 (`lem:layering`); edge-seeded breadth-first search layering; recursive bound `treeMuChiBound`; shared-bag reduction $\mathrm{tree}\text{-}\mu(G[A]) \le \mu - 1$; closest-node separator and Claim 4.2 (`clm:dominating`); quantitative bound `chromaticNumber_le_treeMuChiBound` and Theorem 1.3 (`thm:chibdd`); intended-domain witnesses on $K_{t,t}$ and $C_5$. |
| `Papers.arxiv_2405_04617` | Umbrella (`Papers/arxiv_2405_04617.lean`) | Public re-export of all four modules. |
