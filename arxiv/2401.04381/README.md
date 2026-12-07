# Spaces Where All Bijections Are Morphisms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lucas H. R. de Souza**, *"Spaces where all bijections are morphisms"*, `arXiv:2401.04381v1` (2024).

## Formalization Notes

All numbered definitions, lemmas, theorems, and corollaries of Lucas H. R. de Souza, *"Spaces where all bijections are morphisms"* (`arXiv:2401.04381v1`, `main.tex`) hold as stated. Below we record two minor discrepancies in an introductory remark and an intermediate proof step, together with their Lean counterexamples and sharp statements.

### 1. Singular Cardinals of Countable Cofinality for $\kappa$-co-$\kappa$ $\sigma$-Algebras

- **Source location**: Section 1, remark immediately following Definition 2 (`main.tex`, line 92, `arXiv:2401.04381v1`).
- **Source statement**: After defining the $\kappa$-co-$\kappa$ $\sigma$-algebra on $X$ as the family $\mathcal{A}_\kappa(X) = \{M \subseteq X \mid \#M < \kappa \text{ or } \#(X \setminus M) < \kappa\}$, the remark states: *"This $\sigma$-algebra is not defined for $1 < \kappa \leqslant \aleph_0$."*
- **Note**: On a set $X$ with $\#X \ge \kappa$, closure of $\mathcal{A}_\kappa(X)$ under countable unions also fails whenever $\kappa > \aleph_0$ has countable cofinality $\mathrm{cof}(\kappa) = \aleph_0$ (for example $\kappa = \aleph_\omega = \sup_{n \in \mathbb{N}} \aleph_n$). Partitioning a subset $S \subseteq X$ of cardinality $\kappa$ into two disjoint subsets $U, V$ of cardinality $\kappa$ and writing $U = \bigcup_{n \in \mathbb{N}} A_n$ with $\#A_n < \kappa$ gives $A_n \in \mathcal{A}_\kappa(X)$ for every $n \in \mathbb{N}$, whereas $\#U = \kappa$ and $\#(X \setminus U) \ge \#V = \kappa$, so $\bigcup_{n \in \mathbb{N}} A_n \notin \mathcal{A}_\kappa(X)$.
- **Lean counterexample**: `Papers.arxiv_2401_04381.exists_not_iUnion_coCardinal_aleph_omega` and `Papers.arxiv_2401_04381.not_isCoCardinalMeasurableSpace_aleph_omega` (generalized to arbitrary $\mathrm{cof}(\kappa) \le \aleph_0$ in `exists_not_iUnion_coCardinal_of_cof_le_aleph0` and `not_isCoCardinalMeasurableSpace_of_cof_le_aleph0`) in `Papers/arxiv_2401_04381/Basic.lean`.
- **Sharp formulation**: Across arbitrary types $X$, the $\kappa$-co-$\kappa$ family forms a $\sigma$-algebra when $\kappa = 1$ or $\aleph_0 < \mathrm{cof}(\kappa)$ (`Papers.arxiv_2401_04381.coCardinalMeasurableSpace`). Because Definition 2 and Theorem 2 formulate cocardinality (`IsCocardinalMeasurableSpace X`) as a property of an already-given measurable space $(X, \Sigma)$, Theorem 2 holds verbatim without added hypotheses, and `isCocardinalMeasurableSpace_iff_exists_eq_coCardinalMeasurableSpace` proves that every cocardinal measurable space is realized by a parameter satisfying $\kappa = 1 \lor \aleph_0 < \mathrm{cof}(\kappa)$.

### 2. Finite-Case Intersection Identity in the Proof of Lemma 5

- **Source location**: Section 3, proof of Lemma 5 (`main.tex`, line 203, `arXiv:2401.04381v1`).
- **Source statement**: For a measurable space $(X, \Sigma)$ satisfying $\mathrm{Iso}(X) = \mathrm{bij}(X)$, a finite set $F \in \Sigma$ with $\#F < \#X$, and points $x \in F$ and $y \in X \setminus F$, line 203 writes:
  $$\{x\} = \bigcap_{z \in F - \{x\}} (F - \{z\}) \cup \{y\}.$$
- **Note**: Whenever $F \setminus \{x\}$ is nonempty (i.e., $\#F \ge 2$), every factor $(F - \{z\}) \cup \{y\}$ contains $y$, so the intersection evaluates to the two-element set $\{x, y\} \neq \{x\}$ rather than $\{x\}$.
- **Lean counterexample**: `Papers.arxiv_2401_04381.biInter_diff_singleton_union_singleton_fin3_counterexample` (and general formula `biInter_diff_singleton_union_singleton_eq_pair`) in `Papers/arxiv_2401_04381/Measurable.lean`, instantiated on $X = \mathrm{Fin}\ 3$ with the discrete $\sigma$-algebra (so $\mathrm{Iso}(X) = \mathrm{bij}(X)$), $F = \{0, 1\} \in \Sigma$ ($\#F = 2 < 3 = \#X$ and $F \setminus \{0\} = \{1\}$ nonempty), $x = 0 \in F$, and $y = 2 \in X \setminus F$, where $\bigcap_{z \in F \setminus \{0\}} ((F \setminus \{z\}) \cup \{2\}) = \{0, 2\} \neq \{0\}$.
- **Sharp formulation**: Since $F \in \Sigma$ by hypothesis and $y \notin F$, intersecting additionally with $F$ yields the exact identity
  $$F \cap \bigcap_{z \in F - \{x\}} \bigl((F - \{z\}) \cup \{y\}\bigr) = \{x\}$$
  (`Papers.arxiv_2401_04381.inter_biInter_diff_singleton_union_singleton_eq_singleton`), establishing $\{x\} \in \Sigma$ so that the statement of Lemma 5 (`measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet`) holds unchanged.

## Source & Attribution

- **Title**: *Spaces where all bijections are morphisms*
- **Author(s)**: Lucas H. R. de Souza
- **Copyright**: Copyright © 2024 Lucas H. R. de Souza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04381 (`arXiv:2401.04381v1`, submitted 2024-01-09); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, lemma, theorem, and corollary of `arXiv:2401.04381v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external theorem assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_2401_04381`.

## Mathematical Summary & Main Results

Let $X$ be a type. The paper characterizes when every self-bijection of $X$ is an isomorphism (and as a corollary, when every self-map of $X$ is a morphism) in both the category of topological spaces and the category of measurable spaces:

1. **Topological classification (`Papers/arxiv_2401_04381/Topological.lean`)**:
   - **Co-$\kappa$ and cocardinal topologies**: A topological space $X$ has the *co-$\kappa$ topology* (`IsCoCardinalTopology X κ`) if its open sets are $\emptyset$ and the subsets $U \subseteq X$ with $\#(X \setminus U) < \kappa$, and is *cocardinal* (`IsCocardinalTopologicalSpace X`) if it carries the co-$\kappa$ topology for some cardinal $\kappa$. Special cases include the indiscrete topology ($\kappa = 1$), the discrete topology ($\kappa > \#X$), Mathlib's `CofiniteTopology X` ($\kappa = \aleph_0$), and `TopologicalSpace.cocountableTopology X` ($\kappa = \aleph_0^+$).
   - **Theorem 1** (`homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace` and `setOf_isHomeomorph_eq_setOf_bijective_iff`):
     $$\mathrm{Homeo}(X) = \mathrm{bij}(X) \iff X \text{ is cocardinal}.$$
   - **Corollary 1** (`continuousEndoSet_eq_mapEndoSet_iff` and `setOf_continuous_eq_univ_iff`):
     $$\mathcal{C}(X, X) = \mathrm{Map}(X, X) \iff \mathrm{IndiscreteTopology}\ X \lor \mathrm{DiscreteTopology}\ X.$$

2. **Measurable classification (`Papers/arxiv_2401_04381/Measurable.lean`)**:
   - **$\kappa$-co-$\kappa$ and cocardinal $\sigma$-algebras**: A measurable space $(X, \Sigma)$ has the *$\kappa$-co-$\kappa$ $\sigma$-algebra* (`IsCoCardinalMeasurableSpace X κ`) if its measurable sets are the subsets $M \subseteq X$ satisfying $\#M < \kappa$ or $\#(X \setminus M) < \kappa$, and is *cocardinal* (`IsCocardinalMeasurableSpace X`) if it carries the $\kappa$-co-$\kappa$ $\sigma$-algebra for some cardinal $\kappa$. Special cases include the trivial $\sigma$-algebra $\bot$ ($\kappa = 1$), the discrete $\sigma$-algebra $\top$ ($\kappa > \#X$), and `MeasurableSpace.countableCocountable X` ($\kappa = \aleph_0^+$).
   - **Theorem 2** (`measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace` and `range_measurableEquiv_eq_setOf_bijective_iff`):
     $$\mathrm{Iso}(X) = \mathrm{bij}(X) \iff (X, \Sigma) \text{ is cocardinal}.$$
   - **Corollary 2** (`measurableEndoSet_eq_mapEndoSet_iff` and `setOf_measurable_eq_univ_iff`):
     $$\mathrm{Mor}(X, X) = \mathrm{Map}(X, X) \iff \Sigma = \bot \lor \Sigma = \top.$$

## Section-to-Module Mapping

| Paper Section (`arXiv:2401.04381v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 — Introduction (Definitions 1 & 2, function-set notation, special cases, cardinal/cofinality admissibility) | `Papers/arxiv_2401_04381/Basic.lean` | `bijSet`, `mapEndoSet`, `homeoSet`, `continuousEndoSet`, `IsMeasurableIso`, `measurableIsoSet`, `measurableEndoSet`, `IsCoCardinalTopology`, `IsCocardinalTopologicalSpace`, `coCardinalTopology`, `IsCoCardinalMeasurableSpace`, `IsCocardinalMeasurableSpace`, `coCardinalMeasurableSpace` |
| Section 2 — Proof of Theorem 1 (Lemmas 1–3, Theorem 1, Corollary 1, and concrete witnesses on cofinite $\mathbb{N}$, cocountable $\mathbb{R}$, and Euclidean $\mathbb{R}$) | `Papers/arxiv_2401_04381/Topological.lean` | `isClosed_of_card_eq_of_homeoSet_eq_bijSet`, `isClosed_of_card_lt_of_homeoSet_eq_bijSet`, `exists_inter_eq_singleton_and_card_eq`, `homeoSet_eq_bijSet_iff_isCocardinalTopologicalSpace`, `setOf_isHomeomorph_eq_setOf_bijective_iff`, `continuousEndoSet_eq_mapEndoSet_iff`, `setOf_continuous_eq_univ_iff` |
| Section 3 — Proof of Theorem 2 (Lemmas 4–6, Theorem 2, Corollary 2, and concrete witnesses on countable-cocountable $\mathbb{R}$ and Borel $\mathbb{R}$) | `Papers/arxiv_2401_04381/Measurable.lean` | `measurableSet_of_card_eq_of_measurableIsoSet_eq_bijSet`, `measurableSet_of_card_lt_of_measurableIsoSet_eq_bijSet`, `measurableSet_of_card_lt_of_card_eq_and_compl_card_eq`, `measurableIsoSet_eq_bijSet_iff_isCocardinalMeasurableSpace`, `range_measurableEquiv_eq_setOf_bijective_iff`, `measurableEndoSet_eq_mapEndoSet_iff`, `setOf_measurable_eq_univ_iff` |
| Paper Umbrella | `Papers/arxiv_2401_04381.lean` | Re-exports all three modules above |

See `## Formalization Notes` for two formalization notes concerning uncountable singular cardinals of countable cofinality in the remark after Definition 2 and an intersection step in the finite branch of Lemma 5.
