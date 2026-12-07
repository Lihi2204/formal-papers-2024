# Formalization of *A note on test elements for monomorphisms of free groups* (`arXiv:2408.13449`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Dongxiao Zhao and Qiang Zhang's paper
*A note on test elements for monomorphisms of free groups* (`arXiv:2408.13449v5`), proved
under standard Lean axioms.

## Source & Attribution

- **Title**: *A note on test elements for monomorphisms of free groups*
- **Author(s)**: Dongxiao Zhao, Qiang Zhang
- **Copyright**: Copyright © 2024 Dongxiao Zhao, Qiang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13449 (`arXiv:2408.13449v5`; published in *Journal of Groups, Complexity, Cryptology*, DOI: https://doi.org/10.46298/jgcc.2026.18.2.18259)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, corollaries,
and remarks in Sections 1–3 of `arXiv:2408.13449v5` on canonical free-group, Stallings-graph,
Whitehead-graph, and Cayley-tree carriers:

- **Section 1 (Introduction)**: retracts, free factors, simple elements, Shpilrain test elements,
  test elements for monomorphisms, Turner groups, automorphism invariance, Zieschang's
  power-product and commutator-product test elements (`Example 1.1`), Turner's retract property
  for finite-rank free groups, and O'Neill's counterexample showing $\mathrm{BS}(1, 2)$ is not a
  Turner group.
- **Section 2 (Simple words and Whitehead graphs)**: reduced word length, prefixes, cyclic
  reductions, proper free factors, simple and primitive elements (`Section 2.1`), automorphism
  characterization and cyclic reducedness of length-minimizing bases (`Lemmas 2.1, 2.2`), length
  minimality of $x_1^2 \cdots x_r^2$ and $[x_1, x_2]\cdots[x_{2n-1}, x_{2n}]$ via the
  characteristic square-commutator subgroup $\widetilde{F}_r = \{x^2 y \mid x \in F_r, y \in [F_r, F_r]\}$
  (`Proposition 2.3`), cyclic Whitehead graphs $Wh_{\mathcal{S}}(w)$ and their conjugacy/inversion
  invariance and subword monotonicity (`Lemma 2.4`), Whitehead's Cut-Vertex Lemma (`Lemma 2.5`),
  downward cut-vertex monotonicity under subgraph inclusion (`Lemma 2.6`), and the
  Bestvina–Bridson–Wade cut-vertex-free theorem for length-minimizing non-simple elements
  (`Lemmas 2.7, 2.8`).
- **Section 3 (Main results)**: Turner's retract and free-factor characterization of test elements
  and monomorphism test elements in free groups (`Proposition 3.1`), cyclic Whitehead graph
  inclusion $Wh_{\mathcal{S}}(w) \le Wh_{\mathcal{S}}(a^k)$ from Cayley-axis intersections of edge
  length $|X_a \cap X_w| \ge |w|_{\mathcal{S}} + 1$ (`Proposition 3.2`), the geometric
  non-simplicity and monomorphism test-element criteria (`Theorems 3.3, 3.4`), explicit families
  of monomorphism test elements containing $[x_1, x_2]\cdots[x_{2n-1}, x_{2n}] x_1$ and
  $x_1^2 \cdots x_n^2 x_1$ (`Corollaries 3.5, 3.6`), comparison with Gupta–Kapovich's criterion
  (`Remark 3.7`), concrete elements separating monomorphism test elements from Shpilrain test
  elements (`Example 3.8`), and joint intended-domain non-vacuity witnesses.

## Module Structure

- `Papers/arxiv-2408.13449.lean`: Root export module importing all paper formalization modules
  under `Papers.arxiv_2408_13449`.
- `Papers/arxiv-2408.13449/WhiteheadCutVertex.lean`: Whitehead's Cut-Vertex Lemma (`Lemma 2.5`)
  proved via Stallings graph folding and the two-vertex local star cover argument.
- `Papers/arxiv-2408.13449/WhiteheadSection.lean`: Sections 1 and 2 (`Example 1.1`, `Lemmas 2.1,
  2.2, 2.4, 2.5, 2.6, 2.7, 2.8`, `Proposition 2.3`, and rank-`1` primitive vs. simple sharpness).
- `Papers/arxiv-2408.13449/AxisCriteria.lean`: Section 3 (`Propositions 3.1, 3.2`, `Theorems 3.3,
  3.4`, `Corollaries 3.5, 3.6`, `Remark 3.7`, `Example 3.8`, rank-`1` boundary sharpness, and
  joint non-vacuity witnesses).
- Supporting `PaperLib/GroupTheory/FreeGroup/` modules:
  - `PaperLib/GroupTheory/FreeGroup/FreeFactor.lean`: Retracts, free factors, simple elements,
    test elements, monomorphism test elements, Turner groups, cyclic adjacent letter pairs, and
    basis length minimization.
  - `PaperLib/GroupTheory/FreeGroup/TakahasiTurner.lean`: Takahasi's descending-chain theorem,
    Imrich–Turner stable images, Turner's retract and free-factor theorem, and O'Neill's
    $\mathrm{BS}(1, 2)$ non-Turner counterexample.
  - `PaperLib/GroupTheory/FreeGroup/ZieschangTestWord.lean`: Characteristic square-commutator
    subgroup, Zieschang power-product and commutator-product test elements via Magnus expansions,
    and basis length minimality.
  - `PaperLib/GroupTheory/FreeGroup/WhiteheadGraph.lean`: Cyclic Whitehead graphs,
    vertex-deletion disconnection, omitted-generator cut-vertex criterion, and the
    Bestvina–Bridson–Wade cut-vertex-free theorem.
  - `PaperLib/GroupTheory/FreeGroup/CayleyAxis.lean`: Hyperbolic axes in the Cayley tree of a
    free group, conjugation/inversion/power invariance, integer parameterization, and
    order-convexity of axis intersections.
